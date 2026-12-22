import Mathlib.Analysis.SpecialFunctions.Log.Basic

open scoped BigOperators

noncomputable def binaryFormationEntropy (p : ℝ) : ℝ :=
  -(p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2

def twoAmplitudeMoment (z : Fin 2 → ℂ) : ℝ :=
  2 * (z 0 * star (z 1)).re

def twoAmplitudeCosts (t : ℝ) : Set ℝ :=
  { x | ∃ (n : ℕ) (weight : Fin n → ℝ) (z : Fin n → Fin 2 → ℂ),
    (∀ j, 0 ≤ weight j) ∧
    (∑ j, weight j) = 1 ∧
    (∀ j, (∑ k, Complex.normSq (z j k)) = 1) ∧
    (∑ j, weight j * twoAmplitudeMoment (z j)) = t ∧
    x = ∑ j, weight j * binaryFormationEntropy (Complex.normSq (z j 0)) }

/-- The physical and Gaussian costs of each active two-mode parity block coincide.
In each fixed parity all two-amplitude unit vectors are Gaussian. -/
noncomputable def activeParityFormation (t : ℝ) : ℝ :=
  sInf (twoAmplitudeCosts t)

/-- After the fixed local Gaussian rotation and spectator removal, the even
and odd blocks have weights (1+s²)/2 and (1-s²)/2 and moments 2s/(1+s²) and zero. -/
noncomputable def balancedTwoFormation (s : ℝ) : ℝ :=
  (1 + s ^ 2) / 2 * activeParityFormation (2 * s / (1 + s ^ 2)) +
  (1 - s ^ 2) / 2 * activeParityFormation 0

def wishpool_target_prop : Prop :=
  (∀ s : ℝ, 0 ≤ s → s ≤ 1 →
    activeParityFormation s = binaryFormationEntropy ((1 + Real.sqrt (1 - s ^ 2)) / 2)) ∧
  (∀ s : ℝ, 0 ≤ s → s ≤ 1 →
    balancedTwoFormation s =
      (1 + s ^ 2) / 2 * binaryFormationEntropy (s ^ 2 / (1 + s ^ 2)))
