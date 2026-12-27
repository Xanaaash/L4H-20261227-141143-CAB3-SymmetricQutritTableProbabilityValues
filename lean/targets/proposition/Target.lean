import Mathlib

open scoped BigOperators

/-- Numerators of the publisher's Table 7 over the common denominator 144.
The arguments are the state visibility p and the measurement visibility u. -/
def routTable7Numerator (p u : ℝ) : Fin 5 → Fin 5 → ℝ :=
  let l := p * u
  let q := p * u ^ 2
  ![ ![16 - 16*q, 8 + 4*q, 8 + 4*q, 8 + 4*l + 12*q, 8 - 4*l - 4*q],
     ![8 + 4*q, 4 - 4*q, 4 + 2*q, 4 + 2*l - 3*q, 4 - 2*l + q],
     ![8 + 4*q, 4 + 2*q, 4 - 4*q, 4 + 2*l - 3*q, 4 - 2*l + q],
     ![8 + 4*l + 12*q, 4 + 2*l - 3*q, 4 + 2*l - 3*q, 4 + 4*l - 8*q, 4 + 2*q],
     ![8 - 4*l - 4*q, 4 - 2*l + q, 4 - 2*l + q, 4 + 2*q, 4 - 4*l] ]

noncomputable def routTable7 (p u : ℝ) (a b : Fin 5) : ℝ :=
  routTable7Numerator p u a b / 144

/-- The independent transcription of arXiv v2 Eq. (38), with denominator 48. -/
def routEquation38Numerator : Fin 5 → Fin 5 → ℝ :=
  ![ ![0, 4, 4, 8, 0],
     ![4, 0, 2, 1, 1],
     ![4, 2, 0, 1, 1],
     ![8, 1, 1, 0, 2],
     ![0, 1, 1, 2, 0] ]

noncomputable def routEquation38 (a b : Fin 5) : ℝ :=
  routEquation38Numerator a b / 48

/-- These labels enumerate 1/100 through 100/100 with both endpoints included. -/
noncomputable def routGridVisibility (i : Fin 100) : ℝ :=
  ((i.val : ℝ) + 1) / 100

def routTable7IsProbability (p u : ℝ) : Prop :=
  (∀ a b, 0 ≤ routTable7 p u a b) ∧
    (∑ a : Fin 5, ∑ b : Fin 5, routTable7 p u a b) = 1

def wishpool_target_prop : Prop :=
  (∀ a b : Fin 5, routEquation38 a b = routTable7 1 1 a b) ∧
  (∀ p u : ℝ, 0 ≤ p → p ≤ 1 → 0 ≤ u → u ≤ 1 → routTable7IsProbability p u) ∧
  (∀ i : Fin 100, 0 < routGridVisibility i ∧ routGridVisibility i ≤ 1) ∧
  routGridVisibility 0 = 1 / 100 ∧
  routGridVisibility 19 = 1 / 5 ∧
  routGridVisibility 99 = 1 ∧
  (∀ i j : Fin 100, routTable7IsProbability (routGridVisibility i) (routGridVisibility j))
