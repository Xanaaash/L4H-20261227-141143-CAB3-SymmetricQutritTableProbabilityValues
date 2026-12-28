import Target

theorem Rout.grid (i : Fin 100) : 0 < routGridVisibility i ∧ routGridVisibility i ≤ 1 := by
  have hi : (i.val : ℝ) ≤ 99 := by exact_mod_cast (show i.val ≤ 99 by omega)
  unfold routGridVisibility
  constructor
  · positivity
  linarith

theorem Rout.nonneg (p u : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (a b : Fin 5) : 0 ≤ routTable7 p u a b := by
  have hq : 0 ≤ p * u ^ 2 := by positivity
  have hql : p * u ^ 2 ≤ p * u :=
    mul_le_mul_of_nonneg_left (by nlinarith) hp
  have hl : p * u ≤ 1 := (mul_le_of_le_one_right hp hu').trans hp'
  apply div_nonneg _ (by norm_num : (0 : ℝ) ≤ 144)
  fin_cases a <;> fin_cases b <;> norm_num [routTable7Numerator] <;>
    linarith only [hq, hql, hl]

theorem Rout.mass (p u : ℝ) : (∑ a : Fin 5, ∑ b : Fin 5, routTable7 p u a b) = 1 := by
  simp [Fin.sum_univ_succ, routTable7, routTable7Numerator]
  ring

theorem wishpool_solution : wishpool_target_prop := by
  have prob (p u : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1) :
      routTable7IsProbability p u :=
    ⟨Rout.nonneg p u hp hp' hu hu', Rout.mass p u⟩
  refine ⟨?_, prob, Rout.grid, ?_, ?_, ?_, ?_⟩
  · intro a b
    fin_cases a <;> fin_cases b <;>
      norm_num [routEquation38, routEquation38Numerator, routTable7, routTable7Numerator]
  · norm_num [routGridVisibility]
  · norm_num [routGridVisibility]
  · norm_num [routGridVisibility]
  · intro i j
    exact prob _ _ (Rout.grid i).1.le (Rout.grid i).2 (Rout.grid j).1.le (Rout.grid j).2
