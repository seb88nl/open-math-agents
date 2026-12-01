import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

private theorem height_eq (q k : ℕ) : 4^(q^(k+1))+1 = (4^(q^k))^q+1 := by
  rw [pow_succ,pow_mul]

private theorem adjacent {q : ℕ} (hp : q.Prime) (h : 5 < q) (k : ℕ) :
    (4^(q^k)+1)*(((4^(q^k))^q+1)/(4^(q^k)+1)) = 4^(q^(k+1))+1 := by
  rw [height_eq]; apply Nat.mul_div_cancel'
  simpa using (hp.odd_of_ne_two (by omega)).nat_add_dvd_pow_add_pow (4^(q^k)) 1

private theorem three_descends {a b : ℕ} (h : a ∣ b) (hs : IsSquare (3 : ZMod b)) :
    IsSquare (3 : ZMod a) := by
  simpa only [map_ofNat] using hs.map (ZMod.castHom h (ZMod a))

/-- Lift a square root of three at an odd prime different from three.
The doubling identity is (x²+3)² - 3(2x)² = (x²-3)². -/
private theorem three_lifts {p : ℕ} (hp : p.Prime) (big : 3 < p)
    (h : IsSquare (3 : ZMod p)) (n : ℕ) : IsSquare (3 : ZMod (p^(n+1))) := by
  let : Fact p.Prime := ⟨hp⟩
  induction n with
  | zero => rw [Nat.zero_add,pow_one]; exact h
  | succ n ih =>
    let d := n+1
    let : NeZero (p^d) := ⟨pow_ne_zero _ hp.ne_zero⟩
    obtain ⟨v,hv⟩ := ih
    let x : ℕ := v.val
    have liftEq : ((x : ℕ) : ZMod (p^d))^2 = 3 := by
      change ((v.val : ℕ) : ZMod (p^(n+1))) ^ 2 = 3
      simpa [pow_two] using hv.symm
    let e : ℤ := (x:ℤ)^2-3
    have he : ((p^d : ℕ):ℤ) ∣ e := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      simpa [e] using sub_eq_zero.mpr liftEq
    have hh : ((p^(d+1) : ℕ):ℤ) ∣ e^2 := by
      have dpos : 0 < d := Nat.succ_pos _
      have hd := pow_dvd_pow (p:ℤ) (show d+1 ≤ d*2 by omega)
      push_cast
      exact hd.trans (by rw [pow_mul]; exact pow_dvd_pow_of_dvd (by simpa using he) _)
    let R := ZMod (p^(d+1))
    have vanish : ((x:R)^2-3)^2 = 0 := by
      simpa [e,R] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hh
    have dp : p ∣ p^d := dvd_pow_self _ (Nat.succ_ne_zero n)
    have vmod : (x:ZMod p)^2=3 := by
      simpa only [map_pow,map_natCast,map_ofNat] using congrArg (ZMod.castHom dp (ZMod p)) liftEq
    have nz : ¬ p ∣ 2*x := by
      intro bad
      rcases hp.dvd_mul.mp bad with h2|hx
      · have := Nat.le_of_dvd (by decide : 0<2) h2; omega
      · have z := (ZMod.natCast_eq_zero_iff _ _).mpr hx
        rw [z] at vmod
        have eq : (3:ZMod p)=0 := by simpa using vmod.symm
        have dv := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using eq)
        have := Nat.le_of_dvd (by decide : 0<3) dv
        omega
    have unit : IsUnit (2*(x:R)) := by
      simpa [R] using (ZMod.isUnit_natCast_iff_not_dvd_pow hp (Nat.succ_pos d)).mpr nz
    obtain ⟨u,hu⟩ := unit
    change IsSquare (3:R)
    refine ⟨((x:R)^2+3)*↑u⁻¹, ?_⟩
    apply (Units.mul_right_inj (u*u)).mp
    change (↑(u*u):R)*3 = (↑(u*u):R)*_
    rw [Units.val_mul]
    calc
      (↑u:R)*↑u*3 = ((x:R)^2+3)^2 := by rw [hu]; linear_combination -vanish
      _ = (↑u:R)*↑u*(((x:R)^2+3)*↑u⁻¹*(((x:R)^2+3)*↑u⁻¹)) := by
        rw [show (↑u:R)*↑u*(((x:R)^2+3)*↑u⁻¹*(((x:R)^2+3)*↑u⁻¹)) =
          ((x:R)^2+3)^2*((↑u:R)*↑u⁻¹)^2 by ring]
        simp

theorem three_local_global {m : ℕ} (hm : 0 < m)
    (large : ∀ p, p.Prime → p ∣ m → 3<p) :
    IsSquare (3:ZMod m) ↔ ∀ p, p.Prime → p ∣ m → IsSquare (3:ZMod p) := by
  refine ⟨fun h _ _ hd => three_descends hd h,?_⟩
  intro localRoots
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact ⟨0,Subsingleton.elim _ _⟩
  | prime_pow p n hp hn =>
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have dv : p ∣ p^(t+1) := dvd_pow_self _ (Nat.succ_ne_zero t)
    exact three_lifts hp (large p hp dv) (localRoots p hp dv) t
  | coprime a b ha hb h ia ib =>
    have ad : a ∣ a*b := dvd_mul_right _ _
    have bd : b ∣ a*b := dvd_mul_left _ _
    obtain ⟨x,hx⟩ := ia (by omega) (fun p pp hd => large p pp (hd.trans ad))
      (fun p pp hd => localRoots p pp (hd.trans ad))
    obtain ⟨y,hy⟩ := ib (by omega) (fun p pp hd => large p pp (hd.trans bd))
      (fun p pp hd => localRoots p pp (hd.trans bd))
    have both : IsSquare (3:ZMod a × ZMod b) := ⟨(x,y),Prod.ext hx hy⟩
    simpa only [map_ofNat] using both.map (ZMod.chineseRemainder h).symm

private theorem three_reciprocity {p : ℕ} (hp : p.Prime) (_big : 3<p) (four : p%4=1) :
    IsSquare (3:ZMod p) ↔ p%3=1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have eq := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p:=p) (q:=3) four (by decide)
  have nz : p % 3 ≠ 0 := by
    intro e
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp (Nat.dvd_of_mod_eq_zero e)
    omega
  rw [show (3:ZMod p) = ((3:ℕ):ZMod p) by norm_num,eq,← ZMod.natCast_mod p 3]
  rcases (show p%3=1 ∨ p%3=2 by omega) with h|h <;> rw [h] <;> decide

/-- A factor with the required order is in the layer of that exact height. -/
private theorem in_exact_layer {q p : ℕ} (hq : q.Prime) (big : 5<q) (hp : p.Prime)
    (k : ℕ) (ord : orderOf (2:ZMod p)=4*q^(k+1)) :
    p ∣ ((4^(q^k))^q+1)/(4^(q^k)+1) := by
  let : Fact p.Prime := ⟨hp⟩
  have eq4 (d : ℕ) : (4:ZMod p)^d=2^(2*d) := by rw [pow_mul]; norm_num
  have sq : ((2:ZMod p)^(2*q^(k+1)))^2 = 1 := by
    rw [←pow_mul,show 2*q^(k+1)*2=4*q^(k+1) by ring,←ord,pow_orderOf_eq_one]
  have pos := pow_pos hq.pos (k+1)
  have ne : (2:ZMod p)^(2*q^(k+1)) ≠ 1 := by
    intro h
    have d := orderOf_dvd_iff_pow_eq_one.mpr h
    rw [ord] at d
    have := Nat.le_of_dvd (by omega : 0<2*q^(k+1)) d
    omega
  have neg := (sq_eq_one_iff.mp sq).resolve_left ne
  have div : p ∣ 4^(q^(k+1))+1 := by
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    push_cast
    rw [eq4,neg]; simp
  rw [←adjacent hq big k] at div
  apply (hp.dvd_mul.mp div).resolve_left
  intro old
  have eq := (ZMod.natCast_eq_zero_iff _ p).mpr old
  push_cast at eq
  rw [eq4] at eq
  have oldNeg : (2:ZMod p)^(2*q^k) = -1 := by linear_combination eq
  have prev : (2:ZMod p)^(4*q^k) = 1 := by
    rw [show 4*q^k=(2*q^k)*2 by ring,pow_mul,oldNeg]; norm_num
  have dvd := orderOf_dvd_iff_pow_eq_one.mpr prev
  rw [ord,pow_succ] at dvd
  have posk := pow_pos hq.pos k
  have le := Nat.le_of_dvd (by omega : 0<4*q^k) dvd
  nlinarith [Nat.mul_le_mul_left (q^k) (show 2≤q by omega)]

private theorem layer_prime_data {q p : ℕ} (hq : q.Prime) (big : 5<q) (hp : p.Prime)
    (k : ℕ) (hd : p ∣ ((4^(q^k))^q+1)/(4^(q^k)+1)) :
    3<p ∧ p%4=1 ∧ ∃ m : ℕ, p=4*m*q^(k+1)+1 := by
  let : Fact p.Prime := ⟨hp⟩
  have ord := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1.prime_in_layer hq big k hp hd
  have nz : (2:ZMod p)≠0 := by
    intro h
    rw [h,orderOf_zero] at ord
    have := pow_pos hq.pos (k+1)
    omega
  have d := ZMod.orderOf_dvd_card_sub_one nz
  rw [ord] at d
  obtain ⟨m,hm⟩ := d
  have ppos := hp.two_le
  have eq : p=4*m*q^(k+1)+1 := by rw [show 4*m*q^(k+1) = 4*q^(k+1)*m by ring]; omega
  have mult : p=4*(m*q^(k+1))+1 := by simpa [Nat.mul_assoc] using eq
  exact ⟨by omega,by omega,m,eq⟩

/-- H2 at an eligible q is equivalent to a quadratic nonresidue on one entire layer. -/
theorem square_criterion {q : ℕ} (pr : q.Prime) (big : 5<q) (qm : q%24=1)
    (noBase : ∀ j : ℕ, 0<j → ¬(4*q^j+1).Prime) :
    (∃ j t : ℕ, 0 < j ∧ 0 < t ∧
      let r := 4*(3*t+1)*q^j+1
      r.Prime ∧ orderOf (2 : ZMod r) = 4*q^j) ↔
    ∃ k : ℕ, ¬IsSquare (3 : ZMod (((4^(q^k))^q+1)/(4^(q^k)+1))) := by
  have pow3 (j : ℕ) : q^j % 3 = 1 := by
    rw [Nat.pow_mod,show q%3=1 by omega]; simp
  constructor
  · rintro ⟨j,t,hj,_,hp,ord⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    let p := 4*(3*t+1)*q^(k+1)+1
    change p.Prime at hp
    change orderOf (2:ZMod p) = _ at ord
    have dv := in_exact_layer pr big hp k ord
    obtain ⟨pb,p4,_⟩ := layer_prime_data pr big hp k dv
    refine ⟨k,fun square => ?_⟩
    have one := (three_reciprocity hp pb p4).mp (three_descends dv square)
    have two : p%3=2 := by
      have e := ((show q^(k+1) ≡ 1 [MOD 3] from pow3 _).mul_left (4*(3*t+1))).add_right 1
      change p%3 = (4*(3*t+1)*1+1)%3 at e
      omega
    omega
  · rintro ⟨k,bad⟩
    let c := ((4^(q^k))^q+1)/(4^(q^k)+1)
    have cp : 1<c := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1.primitive_layer pr big k).1
    have h := (three_local_global (m:=c) (by omega)
      (fun p pp hd => (layer_prime_data pr big pp k hd).1)).not.mp bad
    push Not at h
    obtain ⟨p,pp,hd,ns⟩ := h
    obtain ⟨pb,p4,m,eq⟩ := layer_prime_data pr big pp k hd
    have mod1 := mt (three_reciprocity pp pb p4).mpr ns
    have mod0 : p%3≠0 := by
      intro h0
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pp).mp (Nat.dvd_of_mod_eq_zero h0)
      omega
    have mod2 : p%3=2 := by omega
    have mult : m%3=1 := by
      have e := ((show q^(k+1) ≡ 1 [MOD 3] from pow3 _).mul_left (4*m)).add_right 1
      change (4*m*q^(k+1)+1)%3=(4*m*1+1)%3 at e
      rw [←eq] at e
      omega
    have not1 : m≠1 := by
      rintro rfl
      apply noBase (k+1) (by omega)
      simpa [eq] using pp
    have ord := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1.prime_in_layer pr big k pp hd
    refine ⟨k+1,m/3,by omega,by omega,?_⟩
    dsimp only
    rw [show 3*(m/3)+1=m by omega,←eq]
    exact ⟨pp,ord⟩

private theorem prime_two_mod_three {s : ℕ} (hs : s%3=2) :
    ∃ r, r.Prime ∧ r ∣ s ∧ r%3=2 := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    let p := s.minFac
    have pp : p.Prime := Nat.minFac_prime (by omega)
    have div : p ∣ s := Nat.minFac_dvd s
    by_cases matchClass : p%3=2
    · exact ⟨p,pp,div,matchClass⟩
    obtain ⟨b,eq⟩ := div
    have m := congrArg (fun v : ℕ => v%3) eq
    change s%3=(p*b)%3 at m
    rw [Nat.mul_mod] at m
    have b2 : b%3=2 := by
      rcases (show p%3=0 ∨ p%3=1 by omega) with e|e <;> rw [e] at m <;> simp_all
    have blt : b<s := by
      have pos : 0<b := by omega
      have bound := Nat.mul_le_mul_right b pp.two_le
      omega
    obtain ⟨r,rp,rd,rc⟩ := ih b blt b2
    exact ⟨r,rp,rd.trans (eq ▸ dvd_mul_left _ _),rc⟩

/-- A winning primitive layer has a second qualifying prime factor, counted with multiplicity. -/
theorem companion_factor {q p : ℕ} (hq : q.Prime) (big : 5<q) (k : ℕ)
    (hp : p.Prime) (pc : p%3=2)
    (hd : p ∣ ((4^(q^k))^q+1)/(4^(q^k)+1)) :
    let c := ((4^(q^k))^q+1)/(4^(q^k)+1)
    ∃ r, r.Prime ∧ r%3=2 ∧ p*r ∣ c ∧ orderOf (2:ZMod r)=4*q^(k+1) ∧
      (¬p^2 ∣ c → r≠p) := by
  intro c
  have mod1 : c%3=1 := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1.primitive_layer hq big k).2.2
  obtain ⟨b,eq⟩ := hd
  change c=p*b at eq
  have m : (p*b)%3=1 := eq ▸ mod1
  rw [Nat.mul_mod,pc] at m
  have b2 : b%3=2 := by omega
  obtain ⟨r,rp,rd,rc⟩ := prime_two_mod_three b2
  have pair : p*r ∣ c := eq ▸ Nat.mul_dvd_mul_left p rd
  have dvd : r ∣ c := (dvd_mul_left r p).trans pair
  refine ⟨r,rp,rc,pair,OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1.prime_in_layer hq big k rp dvd,?_⟩
  rintro no rfl
  exact no (by simpa [pow_two] using pair)

private theorem symbol_one {m : ℕ} (h : m%12=1) : jacobiSym 3 m=1 := by
  have h4 : m%4=1 := by omega
  have h3 : m%3=1 := by omega
  rw [show (3:ℤ)=((3:ℕ):ℤ) by norm_num,
    jacobiSym.quadratic_reciprocity_one_mod_four' (by decide : Odd 3) h4,
    jacobiSym.mod_left]
  change jacobiSym ((m:ℤ)%3) 3=1
  rw [show (m:ℤ)%3=1 by exact_mod_cast h3]
  exact jacobiSym.one_left _

private theorem signs_mod {d : ℕ} (dm : d%4=1) :
    (2^d+1-2^(d/2+1))%12=1 ∧ (2^d+1+2^(d/2+1))%12=5 := by
  rcases eq_or_ne d 1 with rfl | other
  · decide
  have odd_pow (a : ℕ) (ha : 3≤a) (odd : a%2=1) : (2^a)%12=8 := by
    obtain ⟨t,ht⟩ : ∃ t, a=2*t+3 := ⟨(a-3)/2,by omega⟩
    rw [ht]
    clear ht ha odd
    induction t with
    | zero => decide
    | succ t ih =>
      rw [show 2*(t+1)+3=(2*t+3)+2 by omega,pow_add,Nat.mul_mod,ih]
      decide
  have A := odd_pow d (by omega) (by omega)
  have B := odd_pow (d/2+1) (by omega) (by omega)
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show d/2+1≤d by omega)
  omega

private theorem sign_product {d : ℕ} (dm : d%4=1) :
    (2^d+1-2^(d/2+1))*(2^d+1+2^(d/2+1))=4^d+1 := by
  have a := Nat.pow_le_pow_right (by decide : 0<2) (show d/2+1≤d by omega)
  have sub := Nat.sub_add_cancel (show 2^(d/2+1) ≤ 2^d+1 by omega)
  have sq : (2^(d/2+1))^2=2*2^d := by
    rw [←pow_mul,show (d/2+1)*2=d+1 by omega,pow_succ]; ring
  rw [show (4:ℕ)^d=(2^d)^2 by rw [←pow_mul,show d*2=2*d by omega,pow_mul]; norm_num]
  nlinarith only [sq,congrArg (fun t : ℕ => t*(2^d+1+2^(d/2+1))) sub]

/-- Both signs at the old height divide the same signs at the new height. -/
private theorem sign_divisors {d q : ℕ} (dm : d%4=1) (qm : q%8=1) :
    (2^d+1-2^(d/2+1)) ∣ (2^(d*q)+1-2^((d*q)/2+1)) ∧
    (2^d+1+2^(d/2+1)) ∣ (2^(d*q)+1+2^((d*q)/2+1)) := by
  let D := 4^d+1
  let R := ZMod D
  let u : R := 2^d
  have neg : u^2 = -1 := by
    have h := ZMod.natCast_self D
    change ((4^d+1:ℕ):R)=0 at h
    push_cast at h
    rw [show u^2 = (4:R)^d by dsimp [u]; rw [←pow_mul,show d*2=2*d by omega,pow_mul]; norm_num]
    linear_combination h
  have four : u^4=1 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,neg]; norm_num
  obtain ⟨v,eq⟩ : ∃ v, q=8*v+1 := ⟨q/8,by omega⟩
  have power : (2:R)^(d*q)=u := by
    rw [pow_mul,eq,show 8*v+1=4*(2*v)+1 by omega,pow_succ]
    change u^(4*(2*v))*u=u
    rw [pow_mul,four,one_pow,one_mul]
  have exp : (d*q)/2+1=d*(4*v)+(d/2+1) := by
    rw [eq,show d*(8*v+1) = (d*(4*v))*2+d by ring]
    omega
  have half : (2:R)^((d*q)/2+1)=(2:R)^(d/2+1) := by
    rw [exp,pow_add,pow_mul]
    change u^(4*v)*_=_
    rw [pow_mul,four,one_pow,one_mul]
  have pm : d*q%4=1 := by rw [Nat.mul_mod,dm,show q%4=1 by omega]
  have le (a : ℕ) (h : a%4=1) : 2^(a/2+1)≤2^a+1 := by
    have := Nat.pow_le_pow_right (by decide : 0<2) (show a/2+1≤a by omega)
    omega
  have lm : 2^(d*q)+1-2^((d*q)/2+1) ≡ 2^d+1-2^(d/2+1) [MOD D] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast [Nat.cast_sub (le (d*q) pm),Nat.cast_sub (le d dm)]
    rw [power,half]
  have um : 2^(d*q)+1+2^((d*q)/2+1) ≡ 2^d+1+2^(d/2+1) [MOD D] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    rw [power,half]
  have prod : (2^d+1-2^(d/2+1))*(2^d+1+2^(d/2+1))=D := sign_product dm
  have left := lm.of_dvd (prod ▸ dvd_mul_right _ _)
  have right := um.of_dvd (prod ▸ dvd_mul_left _ _)
  exact ⟨Nat.dvd_of_mod_eq_zero (Eq.trans left (Nat.mod_self _)),
         Nat.dvd_of_mod_eq_zero (Eq.trans right (Nat.mod_self _))⟩

/-- Both normalized Aurifeuillean factors are 1 modulo 12, so neither Jacobi symbol detects a witness. -/
theorem signed_layer_symbols {q : ℕ} (qm : q%24=1) (k : ℕ) :
    let d := q^k
    let l := (2^(d*q)+1-2^((d*q)/2+1))/(2^d+1-2^(d/2+1))
    let u := (2^(d*q)+1+2^((d*q)/2+1))/(2^d+1+2^(d/2+1))
    l*u=((4^d)^q+1)/(4^d+1) ∧ l%12=1 ∧ u%12=1 ∧ jacobiSym 3 l=1 ∧ jacobiSym 3 u=1 := by
  intro d l u
  have q4 : q%4=1 := by omega
  have d4 : d%4=1 := by dsimp [d]; rw [Nat.pow_mod,q4]; simp
  have dq4 : d*q%4=1 := by rw [Nat.mul_mod,d4,q4]
  obtain ⟨ld,ud⟩ := sign_divisors d4 (show q%8=1 by omega)
  have leq := Nat.mul_div_cancel' ld
  have ueq := Nat.mul_div_cancel' ud
  change (2^d+1-2^(d/2+1))*l=_ at leq
  change (2^d+1+2^(d/2+1))*u=_ at ueq
  obtain ⟨lo,up⟩ := signs_mod d4
  obtain ⟨lo',up'⟩ := signs_mod dq4
  have left := congrArg (fun x : ℕ => x%12) leq
  have right := congrArg (fun x : ℕ => x%12) ueq
  change (_*l)%12=_%12 at left
  change (_*u)%12=_%12 at right
  rw [Nat.mul_mod,lo,lo'] at left
  rw [Nat.mul_mod,up,up'] at right
  have l1 : l%12=1 := by omega
  have u1 : u%12=1 := by omega
  refine ⟨?_,l1,u1,symbol_one l1,symbol_one u1⟩
  have e : (4^d+1)*(l*u)=(4^d)^q+1 := by
    rw [←sign_product d4,←pow_mul,←sign_product dq4,←leq,←ueq]
    ring
  rw [←e,Nat.mul_div_cancel_left _ (Nat.succ_pos _)]

theorem whole_layer_symbol {q : ℕ} (qm : q%24=1) (k : ℕ) :
    jacobiSym 3 (((4^(q^k))^q+1)/(4^(q^k)+1))=1 := by
  obtain ⟨eq,left,right,_,_⟩ := signed_layer_symbols qm k
  apply symbol_one
  rw [←eq,Nat.mul_mod,left,right]

/-- Squareness on the layer is equivalent to squareness on both normalized signs. -/
theorem signed_square_iff {q : ℕ} (hp : q.Prime) (big : 5<q) (qm : q%24=1) (k : ℕ) :
    let d := q^k
    let l := (2^(d*q)+1-2^((d*q)/2+1))/(2^d+1-2^(d/2+1))
    let u := (2^(d*q)+1+2^((d*q)/2+1))/(2^d+1+2^(d/2+1))
    IsSquare (3:ZMod (((4^d)^q+1)/(4^d+1))) ↔
      IsSquare (3:ZMod l) ∧ IsSquare (3:ZMod u) := by
  intro d l u
  let c := ((4^d)^q+1)/(4^d+1)
  have eq : l*u=c := (signed_layer_symbols qm k).1
  have pos : 1<c := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1.primitive_layer hp big k).1
  change IsSquare (3:ZMod c) ↔ IsSquare (3:ZMod l) ∧ IsSquare (3:ZMod u)
  refine ⟨fun h => ⟨three_descends (eq ▸ dvd_mul_right _ _) h,
    three_descends (eq ▸ dvd_mul_left _ _) h⟩,?_⟩
  rintro ⟨left,right⟩
  apply (three_local_global (m:=c) (by omega)
    (fun p pp hd => (layer_prime_data hp big pp k hd).1)).mpr
  intro p pp hd
  rw [←eq] at hd
  exact (pp.dvd_mul.mp hd).elim (fun dv => three_descends dv left) (fun dv => three_descends dv right)
private theorem sign_form {d : ℕ} (dm : d%4=1) :
    let z := 4^(d/4)
    2^d+1-2^(d/2+1) = 2*z*z+1-2*z ∧
    2^d+1+2^(d/2+1) = 2*z*z+1+2*z := by
  intro z
  have pow : (2:ℕ)^d=2*z*z := by
    rw [show d=(d/4*2)*2+1 by omega,pow_succ,pow_mul,pow_two]
    have eq : (2:ℕ)^(d/4*2)=z := by dsimp [z]; rw [Nat.mul_comm (d/4) 2,pow_mul]; norm_num
    rw [eq]; ring
  have half : (2:ℕ)^(d/2+1)=2*z := by
    rw [pow_succ,show d/2=2*(d/4) by omega,pow_mul]; dsimp [z]; ring
  rw [pow,half]; exact ⟨rfl,rfl⟩

private theorem increment_valuation {q d : ℕ} (qm : q%24=1) (big : 5<q) (dm : d%24=1) :
    let z := 4^(d/4)
    let t := 4^((d*q)/4)
    0<z ∧ z<t ∧ z%9=1 ∧ t%9=1 ∧ padicValNat 3 (t-z)=1+padicValNat 3 (q-1) := by
  intro z t
  let b := q/4
  have qeq : q=4*b+1 := by dsimp [b];omega
  have bpos : 0<b := by dsimp [b];omega
  have dpos : 0<d := by omega
  have exp : d*q/4 = d/4+d*b := by rw [qeq,show d*(4*b+1)=d+4*(d*b) by ring];omega
  have teq : t=z*4^(d*b) := by dsimp [z,t];rw [exp,pow_add]
  have zp : 0<z := pow_pos (by decide) _
  have large : 1<(4:ℕ)^(d*b) := Nat.one_lt_pow (Nat.mul_pos dpos bpos).ne' (by decide)
  have inc : t-z=z*(4^(d*b)-1) := by rw [teq,Nat.mul_sub_one]
  have residue (u : ℕ) (um : u%24=1) : (4^(u/4):ℕ)%9=1 := by
    rw [show u/4=3*(u/12) by omega,pow_mul,Nat.pow_mod];norm_num
  have dm' : (d*q)%24=1 := by rw [Nat.mul_mod,dm,qm]
  have zr := residue d dm
  have tr := residue (d*q) dm'
  have qv : padicValNat 3 (q-1)=padicValNat 3 b := by
    rw [show q-1=4*b by omega,padicValNat.mul (by decide) bpos.ne']; norm_num
  have dv : padicValNat 3 d=0 := padicValNat.eq_zero_of_not_dvd (by omega)
  have zv : padicValNat 3 z=0 := padicValNat.eq_zero_of_not_dvd (by change ¬3 ∣ 4^(d/4); omega)
  have lift := padicValNat.pow_sub_pow (p:=3) (by decide) (x:=4) (y:=1) (by decide) (by decide)
    (by decide) (Nat.mul_pos dpos bpos).ne'
  rw [one_pow,padicValNat.mul dpos.ne' bpos.ne',dv,zero_add] at lift
  refine ⟨zp,by rw [teq]; nlinarith,zr,tr,?_⟩
  rw [inc,padicValNat.mul zp.ne' (by omega),zv,zero_add,lift,qv]
  norm_num

/-- The two signed primitive factors differ by one full 3-adic digit at every height. -/
theorem signed_three_valuations {q : ℕ} (big : 5<q) (qm : q%24=1) (k : ℕ) :
    let d := q^k
    let l := (2^(d*q)+1-2^((d*q)/2+1))/(2^d+1-2^(d/2+1))
    let u := (2^(d*q)+1+2^((d*q)/2+1))/(2^d+1+2^(d/2+1))
    1<l ∧ 1<u ∧ padicValNat 3 (l-1)=1+padicValNat 3 (q-1) ∧
      padicValNat 3 (u-1)=2+padicValNat 3 (q-1) ∧
      3^(3+padicValNat 3 (q-1)) ∣ (u-1)+3*(l-1) := by
  intro d l u
  have dm : d%24=1 := by dsimp [d];rw [Nat.pow_mod,qm];simp
  have dm' : (d*q)%24=1 := by rw [Nat.mul_mod,dm,qm]
  let z := 4^(d/4)
  let t := 4^(d*q/4)
  obtain ⟨zp,tg,zr,tr,inc⟩ := increment_valuation qm big dm
  change 0<z at zp
  change z<t at tg
  change z%9=1 at zr
  change t%9=1 at tr
  change padicValNat 3 (t-z)=_ at inc
  obtain ⟨dl,du⟩ := sign_divisors (show d%4=1 by omega) (show q%8=1 by omega)
  have leq := Nat.mul_div_cancel' dl
  have ueq := Nat.mul_div_cancel' du
  change _*l=_ at leq
  change _*u=_ at ueq
  obtain ⟨lf,uf⟩ := sign_form (show d%4=1 by omega)
  obtain ⟨lf',uf'⟩ := sign_form (show (d*q)%4=1 by omega)
  rw [lf,lf'] at leq
  rw [uf,uf'] at ueq
  let a := 2*z*z+1-2*z
  let b := 2*z*z+1+2*z
  change a*l = 2*t*t+1-2*t at leq
  change b*u = 2*t*t+1+2*t at ueq
  have az : a+2*z=2*z*z+1 := by dsimp [a]; have : 2*z≤2*z*z := Nat.le_mul_of_pos_right _ zp;omega
  have at' : 2*t*t+1-2*t+2*t=2*t*t+1 := by have : 2*t≤2*t*t := Nat.le_mul_of_pos_right _ (by omega);omega
  let h := t-z
  have th : t=h+z := by dsimp [h];omega
  have ap : 0<a := by nlinarith [Nat.le_mul_of_pos_right (2*z) zp]
  have bp : 0<b := by dsimp [b];omega
  have diffL : a*l=a+2*h*(t+z-1) := by
    have f : t+z-1+1=t+z := by omega
    have af : a*l+2*t=2*t*t+1 := by rw [leq];exact at'
    have ef := congrArg (fun v : ℕ => 2*h*v) f
    rw [th] at af ef ⊢
    nlinarith only [af,az,ef]
  have diffU : b*u=b+2*h*(t+z+1) := by
    rw [ueq];dsimp [b];rw [th];ring
  have hp : 0<h := by dsimp [h];omega
  have gl : 1<l := by by_contra! bad;have e := Nat.mul_le_mul_left a bad; rw [Nat.mul_one] at e; have f := Nat.mul_pos (Nat.mul_pos (by decide : 0<2) hp) (show 0<t+z-1 by omega); omega
  have gu : 1<u := by by_contra! bad;have e := Nat.mul_le_mul_left b bad; rw [Nat.mul_one] at e; have f := Nat.mul_pos (Nat.mul_pos (by decide : 0<2) hp) (show 0<t+z+1 by omega); omega
  have eql : a*(l-1)=2*h*(t+z-1) := by rw [Nat.mul_sub_one,diffL];omega
  have equ : b*(u-1)=2*h*(t+z+1) := by rw [Nat.mul_sub_one,diffU];omega
  have unitL : ¬3∣a := by
    have e := (signs_mod (show d%4=1 by omega)).1
    rw [lf] at e
    change a%12=1 at e
    omega
  have unitU : ¬3∣b := by
    have e := (signs_mod (show d%4=1 by omega)).2
    rw [uf] at e
    change b%12=5 at e
    omega
  have one : padicValNat 3 (t+z+1)=1 := by
    have nz : t+z+1≠0 := by omega
    have lo := (padicValNat_dvd_iff_le (p:=3) (n:=1) nz).mp (by simp;omega)
    have hi : ¬2≤padicValNat 3 (t+z+1) := by
      rw [←padicValNat_dvd_iff_le nz]; norm_num;omega
    omega
  have vl := congrArg (padicValNat 3) eql
  have vu := congrArg (padicValNat 3) equ
  rw [padicValNat.mul ap.ne' (by omega),padicValNat.mul (Nat.mul_pos (by decide) hp).ne' (by omega),
    padicValNat.mul (by decide) hp.ne',padicValNat.eq_zero_of_not_dvd unitL,
    padicValNat.eq_zero_of_not_dvd (show ¬3∣t+z-1 by omega)] at vl
  rw [padicValNat.mul bp.ne' (by omega),padicValNat.mul (Nat.mul_pos (by decide) hp).ne' (by omega),
    padicValNat.mul (by decide) hp.ne',padicValNat.eq_zero_of_not_dvd unitU,one] at vu
  change padicValNat 3 h=_ at inc
  rw [padicValNat.eq_zero_of_not_dvd (show ¬(3:ℕ)∣2 by decide)] at vl vu
  norm_num at vl vu
  refine ⟨gl,gu,by omega,by omega,?_⟩
  have a9 : a%9=1 := by
    have e := congrArg (fun v : ℕ => (v : ZMod 9)) az
    have z9 := (ZMod.natCast_eq_natCast_iff z 1 9).mpr (by exact zr)
    push_cast at e z9
    rw [z9] at e
    apply (ZMod.natCast_eq_natCast_iff a 1 9).mp
    linear_combination e
  have b9 : b%9=5 := by dsimp [b]; simp [Nat.add_mod,Nat.mul_mod,zr]
  let B := a*(t+z+1)+3*b*(t+z-1)
  have bdiv : 9 ∣ B := by
    have tm : (t+z+1)%9=3 := by omega
    have tn : (t+z-1)%9=1 := by omega
    change 9∣a*(t+z+1)+3*b*(t+z-1)
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod,Nat.mul_mod a, a9,tm,Nat.mul_mod (3*b),tn,Nat.mul_mod 3 b,b9]
  let w := padicValNat 3 (q-1)
  have hh : 3^(1+w) ∣ h := (padicValNat_dvd_iff_le (p:=3) hp.ne').mpr inc.ge
  have product : a*b*((u-1)+3*(l-1))=h*B*2 := by
    calc
      _ = a*(b*(u-1))+3*b*(a*(l-1)) := by ring
      _ = _ := by rw [equ,eql];dsimp [B];ring
  have dvd : 3^(3+w) ∣ a*b*((u-1)+3*(l-1)) := by
    rw [product]
    apply dvd_mul_of_dvd_left
    rw [show 3+w=1+w+2 by omega,pow_add]
    exact Nat.mul_dvd_mul hh bdiv
  have cop : Nat.Coprime (3^(3+w)) (a*b) :=
    (((Nat.prime_three.coprime_iff_not_dvd.mpr unitL).mul_right
        (Nat.prime_three.coprime_iff_not_dvd.mpr unitU))).pow_left _
  exact cop.dvd_of_dvd_mul_left dvd

/-- For a product of split primes, some maximal prime power has
3-adic depth no greater than that of the product. This includes repeated primes. -/
private theorem split_divisor_depth {s : ℕ} (sg : 1<s)
    (split : ∀ p, p.Prime → p∣s → p%3=1) :
    ∃ p : ℕ, p.Prime ∧ p∣s ∧ p%3=1 ∧
      padicValNat 3 (p-1)+padicValNat 3 (s.factorization p) ≤ padicValNat 3 (s-1) := by
  classical
  let v := padicValNat 3 (s-1)
  let m := 3^(v+1)
  have sn : s≠0 := by omega
  by_contra none
  have each (p : ℕ) (mem : p∈s.primeFactors) :
      ((p^(s.factorization p):ℕ):ZMod m)=1 := by
    obtain ⟨pp,hd,_⟩ := Nat.mem_primeFactors.mp mem
    have res := split p pp hd
    have large : v+1 ≤ padicValNat 3 (p-1)+padicValNat 3 (s.factorization p) := by
      by_contra! small
      exact none ⟨p,pp,hd,res,by change _≤v;omega⟩
    have pos := pp.factorization_pos_of_dvd sn hd
    have pg := pp.one_lt
    have g := Nat.one_lt_pow pos.ne' pg
    have lv := padicValNat.pow_sub_pow (p:=3) (by decide) (y:=1) pg
      (by omega) (by omega) pos.ne'
    rw [one_pow] at lv
    have dvd : m∣p^(s.factorization p)-1 :=
      (padicValNat_dvd_iff_le (p:=3) (by omega : p^(s.factorization p)-1≠0)).mpr (lv ▸ large)
    simpa using (ZMod.natCast_eq_natCast_iff _ 1 m).mpr ((Nat.modEq_iff_dvd' g.le).mpr dvd).symm
  have prod := congrArg (fun z : ℕ => (z:ZMod m)) (Nat.prod_factorization_pow_eq_self sn)
  change ((∏ p ∈ s.factorization.support,p^(s.factorization p):ℕ):ZMod m)=(s:ZMod m) at prod
  rw [Nat.cast_prod] at prod
  have ones := Finset.prod_eq_one (s:=s.factorization.support)
    (f:=fun p => ((p^(s.factorization p):ℕ):ZMod m)) (fun p hp => each p (by simpa using hp))
  rw [ones] at prod
  have e := (ZMod.natCast_eq_natCast_iff 1 s m).mp (by simpa using prod)
  have hi := (padicValNat_dvd_iff_le (p:=3) (by omega : s-1≠0)).mp ((Nat.modEq_iff_dvd' sg.le).mp e)
  change v+1≤v at hi
  omega

theorem signed_split_primes {q : ℕ} (hq : q.Prime) (big : 5<q) (qm : q%24=1) (k : ℕ) :
    let d := q^k
    let l := (2^(d*q)+1-2^((d*q)/2+1))/(2^d+1-2^(d/2+1))
    let u := (2^(d*q)+1+2^((d*q)/2+1))/(2^d+1+2^(d/2+1))
    IsSquare (3:ZMod (((4^d)^q+1)/(4^d+1))) →
    (∃ p : ℕ, p.Prime ∧ p∣l ∧ p%3=1 ∧ padicValNat 3 (p-1)+padicValNat 3 (l.factorization p) ≤ 1+padicValNat 3 (q-1)) ∧
    (∃ p : ℕ, p.Prime ∧ p∣u ∧ p%3=1 ∧ padicValNat 3 (p-1)+padicValNat 3 (u.factorization p) ≤ 2+padicValNat 3 (q-1)) := by
  intro d l u sq
  let c := ((4^d)^q+1)/(4^d+1)
  have eq : l*u=c := (signed_layer_symbols qm k).1
  have split (p : ℕ) (pp : p.Prime) (hd : p∣c) : p%3=1 := by
    obtain ⟨big',four,_⟩ := layer_prime_data hq big pp k hd
    exact (three_reciprocity pp big' four).mp (three_descends hd sq)
  obtain ⟨lg,ug,lv,uv,_⟩ := signed_three_valuations big qm k
  change 1<l at lg
  change 1<u at ug
  change padicValNat 3 (l-1)=_ at lv
  change padicValNat 3 (u-1)=_ at uv
  rw [←lv,←uv]
  exact ⟨split_divisor_depth lg (fun p pp hd => split p pp (hd.trans (eq ▸ dvd_mul_right _ _))),
    split_divisor_depth ug (fun p pp hd => split p pp (hd.trans (eq ▸ dvd_mul_left _ _)))⟩

/-- Every prime newly introduced by cubing the exponent splits modulo 3.
This holds for arbitrary x ≥ 1 when p is 2 modulo 3. -/
theorem cubic_cofactor_excludes {p : ℕ} (pp : p.Prime) (res : p%3=2)
    {x : ℕ} (xp : 0<x) : ¬p∣x*x+1-x := by
  let : Fact p.Prime := ⟨pp⟩
  intro dv
  have le : x≤x*x+1 := by have := Nat.le_mul_of_pos_right x xp; omega
  have e := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  rw [Nat.cast_sub le] at e
  push_cast at e
  let z : ZMod p := -(x:ZMod p)
  have cube : z^3=1 := by dsimp [z];linear_combination (-(x:ZMod p)-1)*e
  have nz : z≠0 := by intro eq;rw [eq] at cube;norm_num at cube
  have fermat := ZMod.pow_card_sub_one_eq_one nz
  have idx : 3*((2*p-1)/3)=(p-1)*2+1 := by have := pp.two_le;omega
  have zz : z=1 := by
    have h := congrArg (fun n : ℕ => z^n) idx
    change z^(3*((2*p-1)/3))=z^((p-1)*2+1) at h
    rw [pow_mul,cube,one_pow,pow_succ,pow_mul,fermat,one_pow,one_mul] at h
    exact h.symm
  have three : (3:ZMod p)=0 := by dsimp [z] at zz;linear_combination e+((x:ZMod p)-2)*zz
  have pd := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using three)
  have eq := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp pd
  omega

theorem cube_height_preserves_valuation {p : ℕ} (pp : p.Prime) (res : p%3=2)
    {x : ℕ} (xp : 0<x) (s : ℕ) :
    padicValNat p (x^(3^s)+1)=padicValNat p (x+1) := by
  let : Fact p.Prime := ⟨pp⟩
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ,pow_mul]
    let t := x^(3^s)
    have tp : 0<t := pow_pos xp _
    have sq := Nat.le_mul_of_pos_right t tp
    have pos : 0<t*t+1-t := by omega
    have ident : t^3+1=(t+1)*(t*t+1-t) := by
      have e : t*t+1-t+t=t*t+1 := by omega
      nlinarith only [congrArg (fun n : ℕ => (t+1)*n) e]
    change padicValNat p (t^3+1)=_
    rw [ident,padicValNat.mul (Nat.succ_ne_zero _) pos.ne',
      padicValNat.eq_zero_of_not_dvd (cubic_cofactor_excludes pp res tp),add_zero]
    exact ih

/-- Every 2 modulo 3 prime has exactly the same multiplicity in the
primitive q layer after any number of triplings of the exponent. -/
theorem expanded_layer_valuation {q p : ℕ} (hq : q.Prime) (big : 5<q)
    (pp : p.Prime) (res : p%3=2) (k s : ℕ) :
    let x := 4^(q^k)
    let y := x^(3^s)
    padicValNat p ((y^q+1)/(y+1)) = padicValNat p ((x^q+1)/(x+1)) := by
  intro x y
  let : Fact p.Prime := ⟨pp⟩
  have xp : 0<x := pow_pos (by decide) _
  have ident (t : ℕ) : (t+1)*((t^q+1)/(t+1))=t^q+1 := by
    apply Nat.mul_div_cancel'
    simpa using (hq.odd_of_ne_two (by omega)).nat_add_dvd_pow_add_pow t 1
  have pos (t : ℕ) : (t^q+1)/(t+1) ≠ 0 := by
    intro e
    have v := ident t
    rw [e,Nat.mul_zero] at v
    omega
  have value (t : ℕ) := congrArg (padicValNat p) (ident t)
  have value' (t : ℕ) : padicValNat p (t+1)+padicValNat p ((t^q+1)/(t+1))=padicValNat p (t^q+1) := by
    rw [←value t,padicValNat.mul (Nat.succ_ne_zero _) (pos t)]
  have den : padicValNat p (y+1)=padicValNat p (x+1) := cube_height_preserves_valuation pp res xp s
  have num : padicValNat p (y^q+1)=padicValNat p (x^q+1) := by
    dsimp only [y]
    rw [←pow_mul,Nat.mul_comm (3^s) q,pow_mul]
    exact cube_height_preserves_valuation pp res (pow_pos xp q) s
  have left := value' y
  have right := value' x
  omega

theorem expanded_witness_iff {q : ℕ} (hq : q.Prime) (big : 5<q) (k s : ℕ) :
    let x := 4^(q^k)
    let y := x^(3^s)
    (∃ p : ℕ, p.Prime ∧ p%3=2 ∧ p∣((y^q+1)/(y+1))) ↔
      ¬ IsSquare (3 : ZMod ((x^q+1)/(x+1))) := by
  intro x y
  let c := (x^q+1)/(x+1)
  let b := (y^q+1)/(y+1)
  have pos (t : ℕ) : (t^q+1)/(t+1) ≠ 0 := by
    have dv : t+1∣t^q+1 := by simpa using (hq.odd_of_ne_two (by omega)).nat_add_dvd_pow_add_pow t 1
    have e := Nat.mul_div_cancel' dv
    intro bad
    rw [bad,Nat.mul_zero] at e
    omega
  have same {p : ℕ} (pp : p.Prime) (res : p%3=2) : p∣b ↔ p∣c := by
    have eq := expanded_layer_valuation hq big pp res k s
    change padicValNat p b=padicValNat p c at eq
    simpa using (show p^1∣b ↔ p^1∣c by
      rw [padicValNat_dvd_iff_le_of_ne_one pp.ne_one (pos y),
        padicValNat_dvd_iff_le_of_ne_one pp.ne_one (pos x),eq])
  have roots := three_local_global (m:=c) (Nat.pos_of_ne_zero (pos x))
    (fun p pp hd => (layer_prime_data hq big pp k hd).1)
  constructor
  · rintro ⟨p,pp,res,dv⟩ sq
    have hd := (same pp res).mp dv
    obtain ⟨pg,four,_⟩ := layer_prime_data hq big pp k hd
    have one := (three_reciprocity pp pg four).mp (roots.mp sq p pp hd)
    omega
  · intro noRoot
    have neg := roots.not.mp noRoot
    push Not at neg
    obtain ⟨p,pp,hd,ns⟩ := neg
    obtain ⟨pg,four,_⟩ := layer_prime_data hq big pp k hd
    have other := mt (three_reciprocity pp pg four).mpr ns
    have nz : p%3≠0 := by
      intro z
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.dvd_of_mod_eq_zero z)
      omega
    have res : p%3=2 := by omega
    exact ⟨p,pp,res,(same pp res).mpr hd⟩

/-- For primes that are 1 modulo 5 the base-prime exclusion is automatic. -/
def H1 : Prop := ∀ q : ℕ, q.Prime → 100000 < q → q % 24 = 1 → q % 5 = 1 →
    (∀ k : ℕ, let d := q^k
    let l := (2^(d*q)+1-2^((d*q)/2+1))/(2^d+1-2^(d/2+1))
    let u := (2^(d*q)+1+2^((d*q)/2+1))/(2^d+1+2^(d/2+1))
    (∃ p : ℕ, p.Prime ∧ p∣l ∧ p%3=1 ∧ padicValNat 3 (p-1)+padicValNat 3 (l.factorization p) ≤ 1+padicValNat 3 (q-1)) ∧
    (∃ p : ℕ, p.Prime ∧ p∣u ∧ p%3=1 ∧ padicValNat 3 (p-1)+padicValNat 3 (u.factorization p) ≤ 2+padicValNat 3 (q-1))) → ∃ k s p : ℕ, p.Prime ∧ p%3=2 ∧ p ∣ ((((4^(q^k))^(3^s))^q+1)/((4^(q^k))^(3^s)+1))

/-- The other primes retain the upstream exclusion. -/
def H2 : Prop := ∀ q : ℕ, q.Prime → 100000 < q → q % 24 = 1 → q % 5 ≠ 1 →
    (∀ j : ℕ, 0 < j → ¬(4*q^j+1).Prime) → (∀ k : ℕ, let d := q^k
    let l := (2^(d*q)+1-2^((d*q)/2+1))/(2^d+1-2^(d/2+1))
    let u := (2^(d*q)+1+2^((d*q)/2+1))/(2^d+1+2^(d/2+1))
    (∃ p : ℕ, p.Prime ∧ p∣l ∧ p%3=1 ∧ padicValNat 3 (p-1)+padicValNat 3 (l.factorization p) ≤ 1+padicValNat 3 (q-1)) ∧
    (∃ p : ℕ, p.Prime ∧ p∣u ∧ p%3=1 ∧ padicValNat 3 (p-1)+padicValNat 3 (u.factorization p) ≤ 2+padicValNat 3 (q-1))) → ∃ k s p : ℕ, p.Prime ∧ p%3=2 ∧ p ∣ ((((4^(q^k))^(3^s))^q+1)/((4^(q^k))^(3^s)+1))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro left right q hp big qm nb
  apply (square_criterion hp (by omega) qm nb).mpr
  classical
  by_contra! sq
  have cond := fun k => signed_split_primes hp (by omega) qm k (sq k)
  by_cases mod5 : q%5=1
  · obtain ⟨k,t,p,pr,res,hd⟩ := left q hp big qm mod5 cond
    exact (expanded_witness_iff hp (by omega) k t).mp ⟨p,pr,res,hd⟩ (sq k)
  · obtain ⟨k,t,p,pr,res,hd⟩ := right q hp big qm mod5 nb cond
    exact (expanded_witness_iff hp (by omega) k t).mp ⟨p,pr,res,hd⟩ (sq k)

private theorem noBasePrime {q : ℕ} (hq : 100000 < q) (hm : q % 5 = 1)
    {j : ℕ} (hj : 0 < j) : ¬ (4*q^j+1).Prime := by
  have residue : q^j % 5 = 1 := by rw [Nat.pow_mod, hm]; simp
  have factor : 5 ∣ 4*q^j+1 := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have pos : 0 < q^i := pow_pos (by omega) _
  intro hp
  have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp factor
  rw [pow_succ] at eq
  nlinarith


/-- The two residual statements are jointly equivalent to the exact parent. -/
theorem split_iff : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.H2 ↔ H1 ∧ H2 := by
  constructor
  · intro parent
    constructor
    · intro q hp big qm five _
      have nb := fun j hj => noBasePrime big five (j:=j) hj
      obtain ⟨k,ns⟩ := (square_criterion hp (by omega) qm nb).mp (parent q hp big qm nb)
      obtain ⟨p,pr,res,hd⟩ := (expanded_witness_iff hp (by omega) k 0).mpr ns
      exact ⟨k,0,p,pr,res,hd⟩
    · intro q hp big qm _ nb _
      obtain ⟨k,ns⟩ := (square_criterion hp (by omega) qm nb).mp (parent q hp big qm nb)
      obtain ⟨p,pr,res,hd⟩ := (expanded_witness_iff hp (by omega) k 0).mpr ns
      exact ⟨k,0,p,pr,res,hd⟩
  · rintro ⟨one,other⟩
    exact main one other

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
