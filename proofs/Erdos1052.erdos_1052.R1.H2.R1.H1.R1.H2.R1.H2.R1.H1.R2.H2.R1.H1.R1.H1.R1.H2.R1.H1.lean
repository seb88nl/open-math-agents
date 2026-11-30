import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1

-- Six exceptional cases of the proposed reduction in PR 105418.
private def modPower (m : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1 % m
  | f + 1, a, e => (modPower m f a (e / 16)) ^ 16 * a ^ (e % 16) % m

private theorem modPower_eq (m : Nat) : ∀ f a e : Nat,
    e < 16 ^ f → modPower m f a e = a ^ e % m
  | 0, a, e, h => by
    have he : e = 0 := by simpa using h
    subst e
    simp [modPower]
  | f + 1, a, e, h => by
    have hlt : e / 16 < 16 ^ f := by
      apply (Nat.div_lt_iff_lt_mul (by decide)).2
      simpa [Nat.pow_succ] using h
    unfold modPower
    rw [modPower_eq _ _ _ _ hlt]
    have hpow : a ^ e = (a ^ (e / 16)) ^ 16 * a ^ (e % 16) := by
      calc
        a ^ e = a ^ (16 * (e / 16) + e % 16) := congrArg (a ^ ·) (Nat.div_add_mod e 16).symm
        _ = _ := by rw [Nat.pow_add, Nat.mul_comm 16 (e / 16), Nat.pow_mul]
    rw [hpow, Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

private def inputs (q h k : Nat) : Prop :=
  let Q := q ^ (h + 1)
  let r := 4 * k * Q + 1
  k ≤ 4 * Q ∧ (2 ^ (2 * Q) % r + 1) % r = 0 ∧
    Nat.gcd r (2 ^ (4 * q ^ h) % r + r - 1) = 1

set_option maxRecDepth 150000 in
set_option maxHeartbeats 4000000 in
private theorem case36241 : inputs 36241 4 766465 := by
  let r : Nat := 4 * 766465 * 36241 ^ (4 + 1) + 1
  have half := modPower_eq r 20 2 (2 * 36241 ^ (4 + 1)) (by decide)
  have lower := modPower_eq r 20 2 (4 * 36241 ^ 4) (by decide)
  change 766465 ≤ 4 * 36241 ^ (4 + 1) ∧ (2 ^ (2 * 36241 ^ (4 + 1)) % r + 1) % r = 0 ∧
    Nat.gcd r (2 ^ (4 * 36241 ^ 4) % r + r - 1) = 1
  rw [← half, ← lower]
  decide

set_option maxRecDepth 150000 in
set_option maxHeartbeats 4000000 in
private theorem case78121 : inputs 78121 592 49 := by
  let r : Nat := 4 * 49 * 78121 ^ (592 + 1) + 1
  have half := modPower_eq r 2410 2 (2 * 78121 ^ (592 + 1)) (by decide)
  have lower := modPower_eq r 2410 2 (4 * 78121 ^ 592) (by decide)
  change 49 ≤ 4 * 78121 ^ (592 + 1) ∧ (2 ^ (2 * 78121 ^ (592 + 1)) % r + 1) % r = 0 ∧
    Nat.gcd r (2 ^ (4 * 78121 ^ 592) % r + r - 1) = 1
  rw [← half, ← lower]
  decide

set_option maxRecDepth 150000 in
set_option maxHeartbeats 4000000 in
private theorem case88129 : inputs 88129 616 1 := by
  let r : Nat := 4 * 1 * 88129 ^ (616 + 1) + 1
  have half := modPower_eq r 2535 2 (2 * 88129 ^ (616 + 1)) (by decide)
  have lower := modPower_eq r 2535 2 (4 * 88129 ^ 616) (by decide)
  change 1 ≤ 4 * 88129 ^ (616 + 1) ∧ (2 ^ (2 * 88129 ^ (616 + 1)) % r + 1) % r = 0 ∧
    Nat.gcd r (2 ^ (4 * 88129 ^ 616) % r + r - 1) = 1
  rw [← half, ← lower]
  decide

set_option maxRecDepth 150000 in
set_option maxHeartbeats 4000000 in
private theorem case89017 : inputs 89017 8 176617 := by
  let r : Nat := 4 * 176617 * 89017 ^ (8 + 1) + 1
  have half := modPower_eq r 38 2 (2 * 89017 ^ (8 + 1)) (by decide)
  have lower := modPower_eq r 38 2 (4 * 89017 ^ 8) (by decide)
  change 176617 ≤ 4 * 89017 ^ (8 + 1) ∧ (2 ^ (2 * 89017 ^ (8 + 1)) % r + 1) % r = 0 ∧
    Nat.gcd r (2 ^ (4 * 89017 ^ 8) % r + r - 1) = 1
  rw [← half, ← lower]
  decide

set_option maxRecDepth 150000 in
set_option maxHeartbeats 4000000 in
private theorem case89041 : inputs 89041 6 2787712 := by
  let r : Nat := 4 * 2787712 * 89041 ^ (6 + 1) + 1
  have half := modPower_eq r 30 2 (2 * 89041 ^ (6 + 1)) (by decide)
  have lower := modPower_eq r 30 2 (4 * 89041 ^ 6) (by decide)
  change 2787712 ≤ 4 * 89041 ^ (6 + 1) ∧ (2 ^ (2 * 89041 ^ (6 + 1)) % r + 1) % r = 0 ∧
    Nat.gcd r (2 ^ (4 * 89041 ^ 6) % r + r - 1) = 1
  rw [← half, ← lower]
  decide

set_option maxRecDepth 150000 in
set_option maxHeartbeats 4000000 in
private theorem case94057 : inputs 94057 3 2500930 := by
  let r : Nat := 4 * 2500930 * 94057 ^ (3 + 1) + 1
  have half := modPower_eq r 17 2 (2 * 94057 ^ (3 + 1)) (by decide)
  have lower := modPower_eq r 17 2 (4 * 94057 ^ 3) (by decide)
  change 2500930 ≤ 4 * 94057 ^ (3 + 1) ∧ (2 ^ (2 * 94057 ^ (3 + 1)) % r + 1) % r = 0 ∧
    Nat.gcd r (2 ^ (4 * 94057 ^ 3) % r + r - 1) = 1
  rw [← half, ← lower]
  decide

private theorem fromInputs {q h k : Nat} (hq : q.Prime) (hk : 0 < k) (c : inputs q h k) :
    let r := 4 * k * q ^ (h + 1) + 1
    r.Prime ∧ orderOf (2 : ZMod r) = 4 * q ^ (h + 1) :=
  PositiveOrder.residue_certificate hq rfl hk (Or.inl c.1) c.2.1 c.2.2

set_option maxRecDepth 150000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro q hq noBase
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨5, 255488, by decide, by decide, fromInputs (q := 36241) (h := 4) (k := 766465) (by norm_num) (by decide) case36241⟩
  · exact ⟨593, 16, by decide, by decide, fromInputs (q := 78121) (h := 592) (k := 49) (by norm_num) (by decide) case78121⟩
  · exact (noBase 617 (by decide) (fromInputs (q := 88129) (h := 616) (k := 1) (by norm_num) (by decide) case88129).1).elim
  · exact ⟨9, 58872, by decide, by decide, fromInputs (q := 89017) (h := 8) (k := 176617) (by norm_num) (by decide) case89017⟩
  · exact ⟨7, 929237, by decide, by decide, fromInputs (q := 89041) (h := 6) (k := 2787712) (by norm_num) (by decide) case89041⟩
  · exact ⟨4, 833643, by decide, by decide, fromInputs (q := 94057) (h := 3) (k := 2500930) (by norm_num) (by decide) case94057⟩
