import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.Data.ZMod.QuotientRing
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

-- Order descent from the upstream reduction by Denyven.
private theorem order_descent {u n : ℕ} (hd : u ∣ 2*n) (hn : ¬ u∣n) :
    ∃ v : ℕ, u=2*v ∧ v∣n := by
  have he : 2 ∣ u := by
    by_contra! h
    exact hn ((Nat.prime_two.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left hd)
  obtain ⟨v,rfl⟩ := he
  exact ⟨v,rfl,(Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) hd)⟩

private theorem full_two_part {q u k : ℕ} (hq : q.Prime) (hd : u ∣ 4*q^k) (hn : ¬ u ∣ 2*q^k) :
    ∃ j ≤ k, u=4*q^j := by
  have dbl : u ∣ 2*(2*q^k) := by rwa [show 2*(2*q^k)=4*q^k by ring]
  obtain ⟨v,he,vd⟩ := order_descent dbl hn
  have vh : ¬ v ∣ q^k := fun h => hn (he ▸ Nat.mul_dvd_mul_left 2 h)
  obtain ⟨w,fw,wd⟩ := order_descent vd vh
  obtain ⟨j,hj,hv⟩ := (Nat.dvd_prime_pow hq).mp wd
  exact ⟨j,hj,by rw [he,fw,hv]; ring⟩

/-- Local power tests account for the complete 2-part and q-part. Every
other factor comes from the indicated residual cofactor. -/
theorem rough_order {p q k s : ℕ} (pp : p.Prime) (qpr : q.Prime) (pg : 2 < p)
    (half : (2:ZMod p)^(2*q^(k+1)*s) = -1)
    (lower : (2:ZMod p)^(4*q^k*s) ≠ 1) :
    ∃ u : ℕ, u ∣ s ∧ orderOf (2:ZMod p)=4*q^(k+1)*u := by
  let : Fact p.Prime := ⟨pp⟩
  have nz : (2:ZMod p) ≠ 0 := by
    intro h
    have d := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0<2) d
    omega
  let z := (2:ZMod p)^s
  have hz : z^(2*q^(k+1)) = -1 := by simpa [z,←pow_mul,mul_comm s] using half
  have hl : z^(4*q^k) ≠ 1 := by simpa [z,←pow_mul,mul_comm s] using lower
  have full : z^(4*q^(k+1))=1 := by
    rw [show 4*q^(k+1)=(2*q^(k+1))*2 by ring,pow_mul,hz]; norm_num
  have nd : ¬orderOf z ∣ 2*q^(k+1) := by
    intro d
    have e := hz.symm.trans (orderOf_dvd_iff_pow_eq_one.mp d)
    apply nz
    linear_combination -e
  obtain ⟨i,hi,oi⟩ := full_two_part qpr (orderOf_dvd_iff_pow_eq_one.mpr full) nd
  have ie : i=k+1 := by
    by_contra! h
    apply hl
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [oi]
    exact Nat.mul_dvd_mul_left _ (pow_dvd_pow q (by omega))
  rw [ie] at oi
  change orderOf ((2:ZMod p)^s) = _ at oi
  have sn : s ≠ 0 := by
    rintro rfl
    simp [z] at hl
  rw [orderOf_pow' _ sn] at oi
  refine ⟨(orderOf (2:ZMod p)).gcd s, Nat.gcd_dvd_right _ _, ?_⟩
  rw [←oi,Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]

theorem gap_on_progression {B ℓ : ℕ} (large : 2 < ℓ)
    (congr : ℓ ≡ 1 [MOD (B+3).factorial]) :
    ∀ p : ℕ, p.Prime → p ≤ B * ℓ + 1 → ¬ ℓ ∣ p-1 := by
  intro p pp le hd
  obtain ⟨j,hj⟩ := hd
  have pl := pp.two_le
  have eq : p = ℓ * j + 1 := by omega
  have jp : 0 < j := by by_contra! h; simp [show j=0 by omega] at eq; omega
  have jb : j ≤ B := by
    exact Nat.le_of_mul_le_mul_left (show ℓ*j ≤ ℓ*B by rw [Nat.mul_comm ℓ B]; omega) (by omega)
  have cm := Nat.ModEq.of_dvd (Nat.dvd_factorial (by omega : 0 < j+1) (by omega : j+1 ≤ B+3)) congr
  have mp := (cm.mul_right j).add_right 1
  have dj : j+1 ∣ p := by
    rw [eq]
    apply Nat.modEq_zero_iff_dvd.mp
    have e : ℓ*j+1 ≡ j+1 [MOD j+1] := by simpa using mp
    exact e.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
  rcases pp.eq_one_or_self_of_dvd (j+1) dj with h|h
  · omega
  · nlinarith

/-- For any prescribed ratio, choose an auxiliary prime whose positive
multiples plus one are composite up to that ratio. The choice is independent
of the tower, the height, and even the integer base. -/
theorem auxiliary_prime_gap (B T : ℕ) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ T < ℓ ∧ 2 < ℓ ∧ ℓ % 3 = 1 ∧
      ∀ p : ℕ, p.Prime → p ≤ B * ℓ + 1 → ¬ ℓ ∣ p-1 := by
  obtain ⟨ℓ, hp, gt, congr⟩ := Nat.exists_prime_gt_modEq_one (max T 2) (Nat.factorial_pos (B+3)).ne'
  have large : 2 < ℓ := by omega
  have three := Nat.ModEq.of_dvd (Nat.dvd_factorial (by decide : 0 < 3) (by omega : 3 ≤ B+3)) congr
  refine ⟨ℓ,hp,by omega,large,three,?_⟩
  exact gap_on_progression large congr

/-- Raising to an auxiliary prime exponent preserves the congruence x=-1
whenever that exponent is coprime to the order of the residue field. -/
theorem twist_support {p ℓ : ℕ} (pp : p.Prime) (lp : ℓ.Prime) (lo : Odd ℓ)
    (gap : ¬ ℓ ∣ p-1) (x : ℕ) : p ∣ x^ℓ+1 ↔ p ∣ x+1 := by
  let : Fact p.Prime := ⟨pp⟩
  constructor
  · intro h
    have zero := (ZMod.natCast_eq_zero_iff _ _).mpr h
    push_cast at zero
    have hpow : (-(x:ZMod p))^ℓ = 1 := by
      rw [lo.neg_pow]
      linear_combination -zero
    have nonzero : -(x:ZMod p) ≠ 0 := by
      intro z
      simp [z,zero_pow lp.ne_zero] at hpow
    have d := orderOf_dvd_iff_pow_eq_one.mpr hpow
    have one : orderOf (-(x:ZMod p)) = 1 := by
      rcases lp.eq_one_or_self_of_dvd _ d with h|h
      · exact h
      · exact False.elim (gap (h ▸ ZMod.orderOf_dvd_card_sub_one nonzero))
    have z := pow_orderOf_eq_one (-(x:ZMod p))
    rw [one,pow_one] at z
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination -z
  · intro h
    apply h.trans
    simpa using lo.nat_add_dvd_pow_add_pow x 1

/-- The equality includes all repeated prime factors away from the auxiliary
prime itself. -/
theorem twist_multiplicity {p ℓ : ℕ} (pp : p.Prime) (po : Odd p)
    (lp : ℓ.Prime) (lo : Odd ℓ) (ne : p ≠ ℓ) (gap : ¬ ℓ ∣ p-1) (x : ℕ) :
    padicValNat p (x^ℓ+1) = padicValNat p (x+1) := by
  let : Fact p.Prime := ⟨pp⟩
  by_cases divides : p ∣ x+1
  · have nx : ¬ p ∣ x := by
      intro h
      exact pp.not_dvd_one ((Nat.dvd_add_iff_right h).mpr divides)
    have nl : ¬ p ∣ ℓ := fun h => ne ((Nat.prime_dvd_prime_iff_eq pp lp).mp h)
    simpa [padicValNat.eq_zero_of_not_dvd nl] using padicValNat.pow_add_pow po divides nx lo
  · rw [padicValNat.eq_zero_of_not_dvd divides,
        padicValNat.eq_zero_of_not_dvd (fun h => divides ((twist_support pp lp lo gap x).mp h))]

/-- One and the same auxiliary prime preserves every qualifying odd valuation
in the whole size window for all bases and all heights. -/
theorem uniform_twist_window (B T : ℕ) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ T < ℓ ∧ 2 < ℓ ∧ ℓ%3=1 ∧
      ∀ p : ℕ, p.Prime → 2 < p → p%3=2 → p ≤ B*ℓ+1 →
      ∀ x : ℕ, padicValNat p (x^ℓ+1) = padicValNat p (x+1) := by
  obtain ⟨ℓ,lp,gt,lg,l3,gap⟩ := auxiliary_prime_gap B T
  refine ⟨ℓ,lp,gt,lg,l3,?_⟩
  intro p pp pg p3 le x
  exact twist_multiplicity pp (pp.odd_of_ne_two (by omega)) lp
    (lp.odd_of_ne_two (by omega)) (by omega) (gap p pp le) x

/-- The primitive quotient is an integer since q is odd. -/
private theorem layer_ne_zero {q : ℕ} (oddq : Odd q) (x : ℕ) :
    (x^q+1)/(x+1) ≠ 0 := by
  have d : x+1 ∣ x^q+1 := by simpa using oddq.nat_add_dvd_pow_add_pow x 1
  have eq := Nat.mul_div_cancel' d
  intro h
  rw [h,Nat.mul_zero] at eq
  omega

/-- The same prime progression works simultaneously for each primitive layer. -/
theorem primitive_preservation {ℓ q p : ℕ} (lp : ℓ.Prime) (large : 2 < ℓ)
    (oddq : Odd q) (pp : p.Prime) (pg : 2 < p) (ne : p ≠ ℓ)
    (gap : ¬ ℓ ∣ p-1) (x : ℕ) :
    padicValNat p (((x^ℓ)^q+1)/(x^ℓ+1)) = padicValNat p ((x^q+1)/(x+1)) := by
  let : Fact p.Prime := ⟨pp⟩
  have keep := twist_multiplicity pp (pp.odd_of_ne_two (by omega)) lp
    (lp.odd_of_ne_two (by omega)) ne gap
  have val (z : ℕ) : padicValNat p (z+1) + padicValNat p ((z^q+1)/(z+1)) = padicValNat p (z^q+1) := by
    rw [←padicValNat.mul (Nat.succ_ne_zero _) (layer_ne_zero oddq z)]
    congr 1
    apply Nat.mul_div_cancel'
    simpa using oddq.nat_add_dvd_pow_add_pow z 1
  have num : padicValNat p ((x^ℓ)^q+1) = padicValNat p (x^q+1) := by
    rw [←pow_mul,Nat.mul_comm ℓ q,pow_mul]
    exact keep (x^q)
  have left := val (x^ℓ)
  have right := val x
  have den := keep x
  omega

theorem primitive_window {B ℓ q p : ℕ} (lp : ℓ.Prime) (large : 2 < ℓ)
    (congr : ℓ ≡ 1 [MOD (B+3).factorial]) (oddq : Odd q)
    (pp : p.Prime) (pg : 2 < p) (res : p%3=2) (le : p ≤ B*ℓ+1) (x : ℕ) :
    padicValNat p (((x^ℓ)^q+1)/(x^ℓ+1)) = padicValNat p ((x^q+1)/(x+1)) := by
  have l3 : ℓ%3=1 := Nat.ModEq.of_dvd
    (Nat.dvd_factorial (by decide : 0 < 3) (by omega : 3 ≤ B+3)) congr
  exact primitive_preservation lp large oddq pp pg (by omega)
    (gap_on_progression large congr p pp le) x

theorem primitive_window_dvd {B ℓ q p : ℕ} (lp : ℓ.Prime) (large : 2 < ℓ)
    (congr : ℓ ≡ 1 [MOD (B+3).factorial]) (oq : Odd q)
    (pp : p.Prime) (pg : 2 < p) (res : p%3=2) (le : p ≤ B*ℓ+1) (x : ℕ) :
    p ∣ ((x^ℓ)^q+1)/(x^ℓ+1) ↔ p ∣ (x^q+1)/(x+1) := by
  let : Fact p.Prime := ⟨pp⟩
  rw [dvd_iff_padicValNat_ne_zero (layer_ne_zero oq _),
      dvd_iff_padicValNat_ne_zero (layer_ne_zero oq _),
      primitive_window lp large congr oq pp pg res le x]

/-- A spurious qualifying divisor at any height gives a simultaneous
prime pair. Its slope is bounded independently of the height and q. -/
theorem spurious_prime_pair {B ℓ q p : ℕ} (lp : ℓ.Prime) (large : 2 < ℓ)
    (l3 : ℓ%3=1) (oq : Odd q) (pp : p.Prime) (pg : 2 < p)
    (res : p%3=2) (le : p ≤ B*ℓ+1) (x : ℕ)
    (hit : p ∣ ((x^ℓ)^q+1)/(x^ℓ+1)) (miss : ¬ p ∣ (x^q+1)/(x+1)) :
    ∃ j : ℕ, 0 < j ∧ j ≤ B ∧ j%6=4 ∧ p=j*ℓ+1 := by
  let : Fact p.Prime := ⟨pp⟩
  have d : ℓ ∣ p-1 := by
    by_contra gap
    have eq := primitive_preservation lp large oq pp pg (by omega) gap x
    have v := (dvd_iff_padicValNat_ne_zero (layer_ne_zero oq _)).mp hit
    exact miss ((dvd_iff_padicValNat_ne_zero (layer_ne_zero oq _)).mpr (eq ▸ v))
  obtain ⟨j,hj⟩ := d
  have eq : p=j*ℓ+1 := by rw [Nat.mul_comm j ℓ]; omega
  have jp : 0 < j := by by_contra! h; simp [show j=0 by omega] at eq; omega
  have jb : j ≤ B := Nat.le_of_mul_le_mul_left
    (show ℓ*j ≤ ℓ*B by rw [Nat.mul_comm ℓ B]; omega) (by omega)
  obtain ⟨hp,hpEq⟩ := pp.odd_of_ne_two (by omega)
  have p2 : p%2=1 := by omega
  obtain ⟨hl,hlEq⟩ := lp.odd_of_ne_two (by omega)
  have l2 : ℓ%2=1 := by omega
  have m2 := ((show ℓ ≡ 1 [MOD 2] from l2).mul_left j).add_right 1
  have m3 := ((show ℓ ≡ 1 [MOD 3] from l3).mul_left j).add_right 1
  simp only [←eq,Nat.mul_one] at m2 m3
  change p%2=(j+1)%2 at m2
  change p%3=(j+1)%3 at m3
  exact ⟨j,jp,jb,by omega,eq⟩

/-- An original winning prime survives at its original height for every
auxiliary prime larger than itself. -/
theorem persistent_hit {ℓ q p : ℕ} (lp : ℓ.Prime) (oq : Odd q) (pp : p.Prime)
    (pg : 2 < p) (lt : p < ℓ) (x : ℕ) (hit : p ∣ (x^q+1)/(x+1)) :
    p ∣ ((x^ℓ)^q+1)/(x^ℓ+1) := by
  let : Fact p.Prime := ⟨pp⟩
  have gap : ¬ ℓ ∣ p-1 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have eq := primitive_preservation lp (by omega) oq pp pg (by omega) gap x
  apply (dvd_iff_padicValNat_ne_zero (layer_ne_zero oq _)).mpr
  rw [eq]
  exact (dvd_iff_padicValNat_ne_zero (layer_ne_zero oq _)).mp hit

/-- Under absence on the entire original tower, a finite family of prime
twists with small qualifying factors is covered, with reciprocal weights, by
the same finite list of prime pairs regardless of the heights witnessing it. -/
theorem reciprocal_cover {q B : ℕ} (oq : Odd q) (A : Finset ℕ)
    (absent : ∀ k p : ℕ, p.Prime → 2 < p → p%3=2 →
      ¬ p ∣ ((4^(q^k))^q+1)/(4^(q^k)+1))
    (hits : ∀ ℓ ∈ A, ℓ.Prime ∧ 2 < ℓ ∧ ℓ%3=1 ∧
      ∃ k p : ℕ, p.Prime ∧ 2 < p ∧ p%3=2 ∧ p ≤ B*ℓ+1 ∧
        let y := (4^(q^k))^ℓ
        p ∣ (y^q+1)/(y+1)) :
    ∑ ℓ ∈ A, (1:ℚ)/ℓ ≤
      ∑ j ∈ (Finset.range (B+1)).filter (fun j => j%6=4),
        ∑ ℓ ∈ A, if (j*ℓ+1).Prime then (1:ℚ)/ℓ else 0 := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro ℓ mem
  obtain ⟨lp,lg,l3,k,p,pp,pg,res,le,hd⟩ := hits ℓ mem
  obtain ⟨j,_,jb,j6,he⟩ := spurious_prime_pair lp lg l3 oq pp pg res le
    (4^(q^k)) hd (absent k p pp pg res)
  have jp : (j*ℓ+1).Prime := he ▸ pp
  have jm : j ∈ (Finset.range (B+1)).filter (fun j => j%6=4) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),j6⟩
  calc
    (1:ℚ)/ℓ = (if (j*ℓ+1).Prime then (1:ℚ)/ℓ else 0) := by simp [jp]
    _ ≤ _ := Finset.single_le_sum (f:=fun i : ℕ => if (i*ℓ+1).Prime then (1:ℚ)/ℓ else 0)
      (fun i _ => by split <;> positivity) jm

/-- At a genuine prime divisor of a twisted primitive layer the only possible
extra factor in the order is the twisting prime itself. -/
theorem twisted_order_alternative {q p ℓ : ℕ} (qp : q.Prime) (qg : 5 < q)
    (pp : p.Prime) (pg : 2 < p) (pq : p ≠ q) (lp : ℓ.Prime) (k : ℕ)
    (hit : let y := (4^(q^k))^ℓ; p ∣ (y^q+1)/(y+1)) :
    orderOf (2:ZMod p) = 4*q^(k+1) ∨ orderOf (2:ZMod p) = 4*q^(k+1)*ℓ := by
  let : Fact p.Prime := ⟨pp⟩
  let y := (4^(q^k))^ℓ
  let C := (y^q+1)/(y+1)
  change p ∣ C at hit
  have oq := qp.odd_of_ne_two (by omega)
  have mult : (y+1)*C = y^q+1 := Nat.mul_div_cancel' (by
    simpa using oq.nat_add_dvd_pow_add_pow y 1)
  have num : p ∣ y^q+1 := mult ▸ hit.trans (dvd_mul_left C (y+1))
  have den : ¬ p ∣ y+1 := by
    intro d
    have nd : ¬ p ∣ y := fun h => pp.not_dvd_one ((Nat.dvd_add_iff_right h).mpr d)
    have nq : ¬ p ∣ q := fun h => pq ((Nat.prime_dvd_prime_iff_eq pp qp).mp h)
    have v : padicValNat p (y^q+1)=padicValNat p (y+1) := by
      simpa [padicValNat.eq_zero_of_not_dvd nq] using
        padicValNat.pow_add_pow (pp.odd_of_ne_two (by omega)) d nd oq
    have cn : C ≠ 0 := layer_ne_zero oq y
    have e : padicValNat p (y+1)+padicValNat p C=padicValNat p (y+1) :=
      (padicValNat.mul (p:=p) (Nat.succ_ne_zero y) cn).symm.trans ((congrArg (padicValNat p) mult).trans v)
    exact (dvd_iff_padicValNat_ne_zero cn).mp hit (by omega)
  have neg : (y:ZMod p)^q = -1 := by
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr num
    push_cast at z
    linear_combination z
  have square : (y:ZMod p)^2 ≠ 1 := by
    intro eq
    have same : (y:ZMod p)^q = (y:ZMod p) := by
      obtain ⟨t,ht⟩ := oq
      rw [ht,pow_succ,pow_mul,eq,one_pow,one_mul]
    apply den
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [←same,neg]; simp
  have castY : (y:ZMod p) = (2:ZMod p)^(2*q^k*ℓ) := by
    dsimp [y]; push_cast; rw [pow_mul,pow_mul]; norm_num
  have hi : (2:ZMod p)^(2*q^(k+1)*ℓ) = -1 := by
    rw [show 2*q^(k+1)*ℓ=(2*q^k*ℓ)*q by ring,pow_mul,←castY]
    exact neg
  have lo : (2:ZMod p)^(4*q^k*ℓ) ≠ 1 := by
    rw [show 4*q^k*ℓ=(2*q^k*ℓ)*2 by ring,pow_mul,←castY]
    exact square
  obtain ⟨u,du,ord⟩ := rough_order pp qp pg hi lo
  rcases lp.eq_one_or_self_of_dvd u du with h|h
  · exact Or.inl (by simpa [h] using ord)
  · exact Or.inr (by simpa [h] using ord)
theorem excess_iff {q : ℕ} (oq : Odd q) :
    (∃ (B : ℕ) (A : Finset ℕ),
    (∀ ℓ ∈ A, ℓ.Prime ∧ 2 < ℓ ∧ ℓ%3=1 ∧
      ∃ k p : ℕ, p.Prime ∧ 2 < p ∧ p%3=2 ∧ p ≤ B*ℓ+1 ∧
        let y := (4^(q^k))^ℓ
        p ∣ (y^q+1)/(y+1)) ∧
    (∑ j ∈ (Finset.range (B+1)).filter (fun j => j%6=4),
      ∑ ℓ ∈ A, if (j*ℓ+1).Prime then (1:ℚ)/ℓ else 0) <
      ∑ ℓ ∈ A, (1:ℚ)/ℓ) ↔ ∃ k p : ℕ, p.Prime ∧ 2 < p ∧ p%3=2 ∧ p ∣ ((4^(q^k))^q+1)/(4^(q^k)+1) := by
  constructor
  · rintro ⟨B,A,hits,high⟩
    by_contra! missing
    exact (not_lt_of_ge (reciprocal_cover oq A missing hits)) high
  · rintro ⟨k,p,pp,pg,res,hit⟩
    obtain ⟨ℓ,lp,lt,lg,l3,_⟩ := auxiliary_prime_gap 1 p
    refine ⟨1,{ℓ},?_,?_⟩
    · intro t mem
      have same : t=ℓ := Finset.mem_singleton.mp mem
      subst t
      exact ⟨lp,lg,l3,k,p,pp,pg,res,by omega,persistent_hit lp oq pp pg lt _ hit⟩
    · have empty : ((Finset.range (1+1)).filter (fun j => j%6=4)) = ∅ := by decide
      rw [empty,Finset.sum_empty,Finset.sum_singleton]
      positivity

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


/-- The two linear forms remove one residue at p dividing j and two otherwise. -/
theorem prime_root_count (j p : ℕ) (hp : p.Prime) :
    Nat.card {x : ZMod p // x*((j:ZMod p)*x+1)=0} =
      (if p ∣ j then 1 else 2) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  by_cases hd : p ∣ j
  · have hz := (ZMod.natCast_eq_zero_iff j p).mpr hd
    have sing : Finset.univ.filter (fun x : ZMod p => x*(j*x+1)=0) = {0} := by
      ext x; simp [hz]
    rw [sing,if_pos hd,Finset.card_singleton]
  · have nz : (j:ZMod p) ≠ 0 := fun h => hd ((ZMod.natCast_eq_zero_iff j p).mp h)
    have roots : Finset.univ.filter (fun x : ZMod p => x*(j*x+1)=0) =
        {0,-(j:ZMod p)⁻¹} := by
      ext x
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,
        Finset.mem_singleton,mul_eq_zero]
      apply or_congr_right
      constructor
      · intro h
        field_simp
        linear_combination h
      · rintro rfl
        field_simp
        ring
    rw [roots,if_neg hd]
    simp [nz]

/-- Chinese remaindering gives the exact number of roots for every squarefree
sieving modulus, including slopes that share prime factors with the modulus. -/
theorem squarefree_root_count (j d : ℕ) (sf : Squarefree d) :
    Nat.card {x : ZMod d // x*((j:ZMod d)*x+1)=0} =
      ∏ p ∈ d.primeFactors, (if p ∣ j then 1 else 2) := by
  classical
  let I := ↥d.primeFactors
  let f : I → ℕ := Subtype.val
  have cop : Pairwise (fun i k : I => (f i).Coprime (f k)) := by
    intro i k ne
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors i.2)
      (Nat.prime_of_mem_primeFactors k.2)).mpr (fun h => ne (Subtype.ext h))
  have prod : (∏ i : I, f i) = d := by
    exact (Finset.prod_attach d.primeFactors (fun p => p)).trans (Nat.prod_primeFactors_of_squarefree sf)
  let e : ZMod d ≃+* (∀ i : I, ZMod (f i)) :=
    (ZMod.ringEquivCongr prod.symm).trans (ZMod.prodEquivPi f cop)
  have loc (x : ZMod d) : x*(j*x+1)=0 ↔ ∀ i : I, e x i*(j*e x i+1)=0 := by
    have eq := e.injective.eq_iff (a:=x*(j*x+1)) (b:=0)
    rw [map_mul,map_add,map_mul,map_natCast,map_one,map_zero] at eq
    exact eq.symm.trans funext_iff
  let eqv : {x : ZMod d // x*(j*x+1)=0} ≃ (∀ i : I, {x : ZMod (f i) // x*(j*x+1)=0}) :=
    (e.toEquiv.subtypeEquiv (p:=fun x : ZMod d => x*(j*x+1)=0) (q:=fun y : (∀ i : I, ZMod (f i)) => ∀ i : I, y i*(j*y i+1)=0) loc).trans (Equiv.subtypePiEquivPi (p:=fun (i : I) (x : ZMod (f i)) => x*(j*x+1)=0))
  rw [Nat.card_congr eqv, Nat.card_pi]
  calc
    _ = ∏ i : I, (if f i ∣ j then 1 else 2) := Finset.prod_congr rfl (fun i _ => prime_root_count j _ (Nat.prime_of_mem_primeFactors i.2))
    _ = _ := Finset.prod_attach d.primeFactors (fun p => if p ∣ j then 1 else 2)

private theorem interval_append (j d a n m : ℕ) :
    (fun (j d a n : ℕ) => ∑ i ∈ Finset.range n, if d ∣ (a+i)*(j*(a+i)+1) then 1 else (0:ℕ)) j d a (n+m) =
      (fun (j d a n : ℕ) => ∑ i ∈ Finset.range n, if d ∣ (a+i)*(j*(a+i)+1) then 1 else (0:ℕ)) j d a n + (fun (j d a n : ℕ) => ∑ i ∈ Finset.range n, if d ∣ (a+i)*(j*(a+i)+1) then 1 else (0:ℕ)) j d (a+n) m := by
  dsimp only
  rw [Finset.sum_range_add]
  simp only [Nat.add_assoc]

/-- Every complete block has the exact CRT root count, regardless of its start. -/
theorem whole_interval (j d a : ℕ) (sf : Squarefree d) :
    (fun (j d a n : ℕ) => ∑ i ∈ Finset.range n, if d ∣ (a+i)*(j*(a+i)+1) then 1 else (0:ℕ)) j d a d = ∏ p ∈ d.primeFactors, (if p ∣ j then 1 else 2) := by
  classical
  let : NeZero d := ⟨sf.ne_zero⟩
  rw [← squarefree_root_count j d sf, Nat.card_eq_fintype_card, Fintype.card_subtype]
  dsimp only
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  let f (i : ℕ) := (a:ZMod d) + (i:ZMod d)
  have hit (i : ℕ) : d ∣ (a+i)*(j*(a+i)+1) ↔ f i*((j:ZMod d)*f i+1)=0 := by
    rw [← ZMod.natCast_eq_zero_iff]
    simp [f]
  apply Finset.card_bij (fun i _ => f i)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hit i).mp (Finset.mem_filter.mp hi).2⟩
  · intro i hi k hk eq
    have h := congrArg ZMod.val (add_left_cancel (show (a:ZMod d)+i=a+k from eq))
    simpa [ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hi).1),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)] using h
  · intro x hx
    let y := x - (a:ZMod d)
    have hy : f y.val = x := by simp [f,y]
    exact ⟨y.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr y.val_lt,
      (hit _).mpr (hy ▸ (Finset.mem_filter.mp hx).2)⟩, hy⟩

/-- A partial final block contributes between zero and one complete block of roots. -/
theorem interval_bracket (j d a n : ℕ) (sf : Squarefree d) :
    let rho := ∏ p ∈ d.primeFactors, (if p ∣ j then 1 else 2)
    (n/d)*rho ≤ (fun (j d a n : ℕ) => ∑ i ∈ Finset.range n, if d ∣ (a+i)*(j*(a+i)+1) then 1 else (0:ℕ)) j d a n ∧
      (fun (j d a n : ℕ) => ∑ i ∈ Finset.range n, if d ∣ (a+i)*(j*(a+i)+1) then 1 else (0:ℕ)) j d a n ≤ (n/d+1)*rho := by
  let intervalCount := (fun (j d a n : ℕ) => ∑ i ∈ Finset.range n, if d ∣ (a+i)*(j*(a+i)+1) then 1 else (0:ℕ))
  let rho := ∏ p ∈ d.primeFactors, (if p ∣ j then 1 else 2)
  change (n/d)*rho ≤ _ ∧ _ ≤ (n/d+1)*rho
  have blocks (k : ℕ) : intervalCount j d a (k*d) = k*rho := by
    induction k with
    | zero => simp [intervalCount]
    | succ k ih =>
      rw [Nat.succ_mul]
      calc
        _ = intervalCount j d a (k*d) + intervalCount j d (a+k*d) d := interval_append j d a (k*d) d
        _ = _ := by rw [ih, show intervalCount j d (a+k*d) d = rho from whole_interval j d _ sf, Nat.succ_mul]
  have mono (u v : ℕ) (uv : u ≤ v) : intervalCount j d a u ≤ intervalCount j d a v := by
    obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le uv
    exact (Nat.le_add_right _ _).trans_eq (interval_append j d a u w).symm
  rw [← blocks, ← blocks]
  exact ⟨mono _ _ (Nat.div_mul_le_self n d),
    mono _ _ (by have := Nat.mod_lt n (Nat.pos_of_ne_zero sf.ne_zero)
                 have := Nat.div_add_mod n d
                 rw [Nat.add_mul, Nat.mul_comm (n/d) d, one_mul]; omega)⟩

/-- The absolute error from the sieve density is at most one unit per
root class, uniformly in both the interval endpoints and the modulus. -/
theorem interval_remainder (j d a n : ℕ) (sf : Squarefree d) :
    let rho : ℕ := ∏ p ∈ d.primeFactors, (if p ∣ j then 1 else 2)
    |((fun (j d a n : ℕ) => ∑ i ∈ Finset.range n, if d ∣ (a+i)*(j*(a+i)+1) then 1 else (0:ℕ)) j d a n : ℚ) - n*(rho:ℚ)/d| ≤ rho := by
  let intervalCount := (fun (j d a n : ℕ) => ∑ i ∈ Finset.range n, if d ∣ (a+i)*(j*(a+i)+1) then 1 else (0:ℕ))
  let rho : ℕ := ∏ p ∈ d.primeFactors, (if p ∣ j then 1 else 2)
  change |(intervalCount j d a n : ℚ) - n*(rho:ℚ)/d| ≤ rho
  obtain ⟨lo,hi⟩ := interval_bracket j d a n sf
  change (n/d)*rho ≤ _ at lo
  change _ ≤ (n/d+1)*rho at hi
  have lower : ((n/d:ℕ):ℚ)*rho ≤ (intervalCount j d a n:ℚ) := by exact_mod_cast lo
  have upper : (intervalCount j d a n:ℚ) ≤ (((n/d:ℕ):ℚ)+1)*rho := by exact_mod_cast hi
  have dpos : (0:ℚ) < d := by exact_mod_cast Nat.pos_of_ne_zero sf.ne_zero
  have left : ((n/d:ℕ):ℚ)*d ≤ (n:ℚ) := by exact_mod_cast Nat.div_mul_le_self n d
  have rightNat : n ≤ (n/d+1)*d := by
    have := Nat.mod_lt n (Nat.pos_of_ne_zero sf.ne_zero)
    have := Nat.div_add_mod n d
    rw [Nat.add_mul,Nat.mul_comm (n/d) d,one_mul]; omega
  have right : (n:ℚ) ≤ (((n/d:ℕ):ℚ)+1)*d := by exact_mod_cast rightNat
  have hL := mul_le_mul_of_nonneg_right ((le_div_iff₀ dpos).mpr left) (Nat.cast_nonneg (α:=ℚ) rho)
  have hR := mul_le_mul_of_nonneg_right ((div_le_iff₀ dpos).mpr right) (Nat.cast_nonneg (α:=ℚ) rho)
  rw [show (n:ℚ)*rho/d = (n/d:ℚ)*rho by ring]
  apply abs_le.mpr
  constructor <;> linarith

/-- Any signed upper-sieve weights give this explicit finite estimate on the
number of prime pairs. Both the main term and the endpoint error are explicit. -/
theorem finite_upper_sieve (j a n : ℕ) {ι : Type*} (D : Finset ι) (m : ι → ℕ) (w : ι → ℚ)
    (sq : ∀ d ∈ D, Squarefree (m d))
    (major : ∀ i < n, (if (a+i).Prime ∧ (j*(a+i)+1).Prime then (1:ℚ) else 0) ≤
       ∑ d ∈ D, if m d ∣ (a+i)*(j*(a+i)+1) then w d else 0) :
    (((Finset.Ico a (a+n)).filter (fun l : ℕ => l.Prime ∧ (j*l+1).Prime)).card : ℚ) ≤
      ∑ d ∈ D, (w d * (n*(fun (j d : ℕ) => (((∏ p ∈ d.primeFactors, (if p ∣ j then 1 else 2 : ℕ)):ℕ):ℚ)) j (m d)/m d) + |w d| *(fun (j d : ℕ) => (((∏ p ∈ d.primeFactors, (if p ∣ j then 1 else 2 : ℕ)):ℕ):ℚ)) j (m d)) := by
  let rootWeight := (fun (j d : ℕ) => (((∏ p ∈ d.primeFactors, (if p ∣ j then 1 else 2 : ℕ)):ℕ):ℚ))
  let intervalCount := (fun (j d a n : ℕ) => ∑ i ∈ Finset.range n, if d ∣ (a+i)*(j*(a+i)+1) then 1 else (0:ℕ))
  classical
  have count : (((Finset.Ico a (a+n)).filter (fun l : ℕ => l.Prime ∧ (j*l+1).Prime)).card : ℚ) =
      ∑ i ∈ Finset.range n, if (a+i).Prime ∧ (j*(a+i)+1).Prime then (1:ℚ) else 0 := by
    trans ∑ l ∈ Finset.Ico a (a+n), if l.Prime ∧ (j*l+1).Prime then (1:ℚ) else 0
    · simp
    rw [Finset.sum_Ico_eq_sum_range]
    simp
  rw [count]
  apply le_trans (Finset.sum_le_sum (fun i hi => major i (Finset.mem_range.mp hi)))
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro d hd
  have rem := interval_remainder j (m d) a n (sq d hd)
  change |(intervalCount j (m d) a n:ℚ) - n*rootWeight j (m d)/m d| ≤ rootWeight j (m d) at rem
  have est := mul_le_mul_of_nonneg_left rem (abs_nonneg (w d))
  rw [← abs_mul] at est
  have ub := (le_abs_self _).trans est
  have eq : (∑ i ∈ Finset.range n, if m d ∣ (a+i)*(j*(a+i)+1) then w d else 0) =
      w d * (intervalCount j (m d) a n : ℚ) := by
    simp [intervalCount, ← Finset.sum_filter, mul_comm]
  rw [eq]
  linarith

/-- Selberg's square majorizes all prime pairs on this interval. The weights
are arbitrary rationals with w(1)=1 supported on small squarefree divisors. -/
theorem square_sieve (j a n P : ℕ) (jp : 0 < j) (sP : Squarefree P)
    (D : Finset ℕ) (w : ℕ → ℚ) (one : 1 ∈ D) (norm : w 1 = 1)
    (support : ∀ d ∈ D, d ∣ P ∧ (d = 1 ∨ d < a)) :
    (((Finset.Ico a (a+n)).filter (fun l : ℕ => l.Prime ∧ (j*l+1).Prime)).card : ℚ)
      ≤ (∑ v ∈ D ×ˢ D, let m := Nat.lcm v.1 v.2
                       let c := w v.1 * w v.2
                       let r : ℚ := ((∏ p ∈ m.primeFactors, (if p ∣ j then 1 else 2 : ℕ)) : ℕ)
                       c * ((n:ℚ) * r / m) + |c| * r) := by
  classical
  apply finite_upper_sieve j a n (D ×ˢ D) (fun v => Nat.lcm v.1 v.2) (fun v => w v.1 * w v.2)
  · intro v hv
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hv
    exact sP.squarefree_of_dvd (Nat.lcm_dvd (support _ h₁).1 (support _ h₂).1)
  · intro i _
    let F := (a+i)*(j*(a+i)+1)
    let g := fun d : ℕ => if d ∣ F then w d else 0
    have expand : (∑ v ∈ D ×ˢ D, if Nat.lcm v.1 v.2 ∣ F then w v.1 * w v.2 else 0) =
        (∑ d ∈ D, g d)^2 := by
      rw [Finset.sum_product, pow_two, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e he
      by_cases h : d ∣ F <;> by_cases h' : e ∣ F <;> simp [g,Nat.lcm_dvd_iff,h,h']
    rw [show (a+i)*(j*(a+i)+1) = F from rfl, expand]
    split_ifs with primes
    · have single : ∑ d ∈ D, g d = 1 := by
        rw [Finset.sum_eq_single 1]
        · simp [g,norm]
        · intro d hd ne
          have lt := (support d hd).2.resolve_left ne
          have pos : 0 < d := Nat.pos_of_dvd_of_pos (support d hd).1 (Nat.pos_of_ne_zero sP.ne_zero)
          have pf := Nat.minFac_prime ne
          have le := Nat.minFac_le (n:=d) pos
          have large : a+i ≤ j*(a+i)+1 := by nlinarith [Nat.mul_le_mul_right (a+i) (show 1 ≤ j by omega)]
          have no : ¬ d ∣ F := by
            intro dv
            rcases pf.dvd_mul.mp ((Nat.minFac_dvd d).trans dv) with h | h
            · rcases primes.1.eq_one_or_self_of_dvd _ h with e | e <;> have := pf.two_le <;> omega
            · rcases primes.2.eq_one_or_self_of_dvd _ h with e | e <;> have := pf.two_le <;> omega
          simp [g,no]
        · exact fun h => False.elim (h one)
      simp [single]
    · exact sq_nonneg _

/-- On a dyadic shell a counting estimate bounds every truncated reciprocal sum.
The denominator (h+1)(h+2) makes the sum telescope exactly. -/
theorem dyadic_mass (P : ℕ → Prop) [DecidablePred P] (C : ℕ)
    (bound : ∀ h : ℕ,
      ((Finset.Ico (2^h) (2^(h+1))).filter P).card * ((h+1)*(h+2)) ≤ C*2^h)
    (n : ℕ) (A : Finset ℕ) (inside : ∀ l ∈ A, 0 < l ∧ l < 2^n ∧ P l) :
    (∑ l ∈ A, (1:ℚ)/l) ≤ C - C/((n:ℚ)+1) := by
  classical
  induction n generalizing A with
  | zero =>
    have empty : A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro l hl
      have v := inside l hl
      simp only [pow_zero] at v
      omega)
    simp [empty]
  | succ n ih =>
    let lo := A.filter (fun l => l < 2^n)
    let hi := A.filter (fun l => ¬ l < 2^n)
    have lower := ih lo (by
      intro l hl
      obtain ⟨mem,lt⟩ := Finset.mem_filter.mp hl
      exact ⟨(inside l mem).1,lt,(inside l mem).2.2⟩)
    have sub : hi ⊆ (Finset.Ico (2^n) (2^(n+1))).filter P := by
      intro l hl
      obtain ⟨mem,ge⟩ := Finset.mem_filter.mp hl
      have h := inside l mem
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,h.2.1⟩,h.2.2⟩
    have cnt := (Nat.mul_le_mul_right ((n+1)*(n+2)) (Finset.card_le_card sub)).trans (bound n)
    have rat : (hi.card:ℚ)*(((n:ℚ)+1)*(n+2)) ≤ C*(2:ℚ)^n := by exact_mod_cast cnt
    have shell : (∑ l ∈ hi, (1:ℚ)/l) ≤ hi.card/(2:ℚ)^n := by
      calc
        _ ≤ ∑ l ∈ hi, 1/(2:ℚ)^n := by
          apply Finset.sum_le_sum
          intro l hl
          have ge : 2^n ≤ l := le_of_not_gt (Finset.mem_filter.mp hl).2
          exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast ge)
        _ = _ := by simp [div_eq_mul_inv]
    have est : (hi.card:ℚ)/(2:ℚ)^n ≤ C/(((n:ℚ)+1)*(n+2)) :=
      (div_le_div_iff₀ (by positivity) (by positivity)).mpr rat
    have split : (∑ l ∈ lo, (1:ℚ)/l)+(∑ l ∈ hi, (1:ℚ)/l) = ∑ l ∈ A, (1:ℚ)/l :=
      Finset.sum_filter_add_sum_filter_not A _ _
    rw [←split]
    calc
      _ ≤ C-C/((n:ℚ)+1)+C/(((n:ℚ)+1)*(n+2)) := add_le_add lower (shell.trans est)
      _ = _ := by push_cast; field_simp; ring

theorem pair_mass (j C : ℕ)
    (bound : ∀ h : ℕ, ((Finset.Ico (2^h) (2^(h+1))).filter
      (fun l : ℕ => l.Prime ∧ (j*l+1).Prime)).card * ((h+1)*(h+2)) ≤ C*2^h)
    (A : Finset ℕ) (pr : ∀ l ∈ A, l.Prime) :
    (∑ l ∈ A, if (j*l+1).Prime then (1:ℚ)/l else 0) ≤ C := by
  classical
  let T := A.filter (fun l => (j*l+1).Prime)
  let n := T.sup id + 1
  have inside (l : ℕ) (hl : l ∈ T) : 0 < l ∧ l < 2^n ∧ l.Prime ∧ (j*l+1).Prime := by
    have p := pr l (Finset.mem_filter.mp hl).1
    have le : l ≤ T.sup id := Finset.le_sup (f:=id) hl
    exact ⟨p.pos, lt_trans (Nat.lt_succ_of_le le) (Nat.lt_two_pow_self (n:=n)),
      p,(Finset.mem_filter.mp hl).2⟩
  have mass := dyadic_mass _ C bound n T inside
  rw [←Finset.sum_filter]
  exact mass.trans (sub_le_self _ (by positivity))



/-- The outstanding upper-sieve input is a bound on an explicit quadratic form.
This statement involves only rational weights and divisibility, with no prime-pair count. -/
def H1 : Prop := ∀ j : ℕ, j%6=4 → ∃ C : ℕ, ∀ h : ℕ,
    ∃ (P : ℕ) (D : Finset ℕ) (w : ℕ → ℚ), Squarefree P ∧ 1 ∈ D ∧ w 1 = 1 ∧
      (∀ d ∈ D, d ∣ P ∧ (d = 1 ∨ d < 2^h)) ∧
      (∑ v ∈ D ×ˢ D, let m := Nat.lcm v.1 v.2
                       let c := w v.1 * w v.2
                       let r : ℚ := ((∏ p ∈ m.primeFactors, (if p ∣ j then 1 else 2 : ℕ)) : ℕ)
                       c * (((2^h:ℕ):ℚ) * r / m) + |c| * r) * (((h+1)*(h+2):ℕ):ℚ) ≤ ((C*2^h:ℕ):ℚ)

theorem shell_of_weights (weights : H1) : ∀ j : ℕ, j%6=4 → ∃ C : ℕ, ∀ h : ℕ,
    ((Finset.Ico (2^h) (2^(h+1))).filter
      (fun l : ℕ => l.Prime ∧ (j*l+1).Prime)).card * ((h+1)*(h+2)) ≤ C*2^h := by
  intro j hj
  obtain ⟨C,hC⟩ := weights j hj
  refine ⟨C,fun h => ?_⟩
  obtain ⟨P,D,w,sP,one,norm,supp,est⟩ := hC h
  have sieve := square_sieve j (2^h) (2^h) P (by omega) sP D w one norm supp
  rw [show 2^h+2^h = 2^(h+1) by rw [pow_succ]; omega] at sieve
  have result := (mul_le_mul_of_nonneg_right sieve
    (Nat.cast_nonneg (α:=ℚ) ((h+1)*(h+2)))).trans est
  exact_mod_cast result

def H2 : Prop := ∀ q : ℕ, q.Prime → 100000 < q → q%24=1 →
    (∀ j : ℕ, 0 < j → ¬(4*q^j+1).Prime) → ∃ B : ℕ, ∀ M : ℚ, ∃ A : Finset ℕ,
    (∀ ℓ ∈ A, ℓ.Prime ∧ 2 < ℓ ∧ ℓ%3=1 ∧
      ∃ k p : ℕ, p.Prime ∧ 2 < p ∧ p%3=2 ∧ p ≤ B*ℓ+1 ∧
        let y := (4^(q^k))^ℓ
        p ∣ (y^q+1)/(y+1)) ∧ M < ∑ l ∈ A, (1:ℚ)/l

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro weights supply q qp big qm nb
  have sieve := shell_of_weights weights
  obtain ⟨B,rich⟩ := supply q qp big qm nb
  classical
  let J := (Finset.range (B+1)).filter (fun j => j%6=4)
  let C := fun j => if h : j%6=4 then (sieve j h).choose else 0
  obtain ⟨A,hits,large⟩ := rich (∑ j ∈ J, (C j : ℚ))
  have cap : (∑ j ∈ J, ∑ l ∈ A, if (j*l+1).Prime then (1:ℚ)/l else 0) ≤
      ∑ j ∈ J, (C j : ℚ) := by
    apply Finset.sum_le_sum
    intro j hj
    have res : j%6=4 := (Finset.mem_filter.mp hj).2
    apply pair_mass j (C j) _ A (fun l hl => (hits l hl).1)
    simpa [C,res] using (sieve j res).choose_spec
  obtain ⟨k,p,pp,pg,res,d⟩ := (excess_iff (qp.odd_of_ne_two (by omega))).mp
    ⟨B,A,hits,lt_of_le_of_lt cap large⟩
  obtain ⟨pb,p4,_⟩ := layer_prime_data qp (by omega) pp k d
  apply (square_criterion qp (by omega) qm nb).mpr
  refine ⟨k,fun sq => ?_⟩
  have one := (three_reciprocity pp pb p4).mp (three_descends d sq)
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
