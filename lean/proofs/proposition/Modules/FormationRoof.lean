import Target
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace Formation

noncomputable def f (s : ℝ) : ℝ :=
  binaryFormationEntropy ((1 + Real.sqrt (1 - s ^ 2)) / 2)

theorem entropy_complement (p : ℝ) :
    binaryFormationEntropy (1 - p) = binaryFormationEntropy p := by
  have h : 1 - (1 - p) = p := by ring
  simp only [binaryFormationEntropy, h, add_comm]

private theorem amplitude_pair {z : Fin 2 → ℂ}
    (h : (∑ k, Complex.normSq (z k)) = 1) :
    Complex.normSq (z 0) + Complex.normSq (z 1) = 1 := by
  simpa only [Fin.sum_univ_two] using h

private theorem pure_entropy_bound (hmono : MonotoneOn f (Set.Icc 0 1)) (z : Fin 2 → ℂ)
    (hz : (∑ k, Complex.normSq (z k)) = 1) :
    |twoAmplitudeMoment z| ∈ Set.Icc (0 : ℝ) 1 ∧
      f |twoAmplitudeMoment z| ≤ binaryFormationEntropy (Complex.normSq (z 0)) := by
  let p := Complex.normSq (z 0)
  let q := Complex.normSq (z 1)
  let c := 2 * Real.sqrt (p * q)
  let r := z 0 * star (z 1)
  have hp : 0 ≤ p := Complex.normSq_nonneg _
  have hq : 0 ≤ q := Complex.normSq_nonneg _
  have hpq : p + q = 1 := amplitude_pair hz
  have hc : 0 ≤ c := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hc2 : c ^ 2 = 4 * p * q := by
    dsimp only [c]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hp hq)]
    ring
  have hc1 : c ≤ 1 := by
    apply (sq_le_sq₀ hc zero_le_one).mp
    rw [hc2]
    have hsum : (p + q) ^ 2 = 1 := by
      rw [hpq, one_pow]
    nlinarith only [sq_nonneg (p - q), hsum]
  have hr : Complex.normSq r = p * q := by
    simp only [r, p, q, Complex.normSq_mul, Complex.star_def, Complex.normSq_conj]
  have habs : |twoAmplitudeMoment z| ≤ c := by
    apply abs_le_of_sq_le_sq _ hc
    change (2 * r.re) ^ 2 ≤ c ^ 2
    rw [hc2, mul_assoc, ← hr, Complex.normSq_apply]
    nlinarith only [sq_nonneg r.im]
  have hpre : |twoAmplitudeMoment z| ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨abs_nonneg _, habs.trans hc1⟩
  have hfc : f c = binaryFormationEntropy p := by
    have hrad : 1 - c ^ 2 = (2 * p - 1) ^ 2 := by
      rw [hc2]
      linear_combination (-4 * p) * hpq
    unfold f
    rw [hrad, Real.sqrt_sq_eq_abs]
    by_cases hs : 0 ≤ 2 * p - 1
    · rw [abs_of_nonneg hs, show (1 + (2 * p - 1)) / 2 = p by ring]
    · rw [abs_of_neg (lt_of_not_ge hs),
        show (1 + -(2 * p - 1)) / 2 = 1 - p by ring, entropy_complement]
  refine ⟨hpre, ?_⟩
  exact (hmono hpre ⟨hc, hc1⟩ habs).trans_eq hfc

private theorem one_atom_cost (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    f s ∈ twoAmplitudeCosts s := by
  let p := (1 + Real.sqrt (1 - s ^ 2)) / 2
  have hs2 : s ^ 2 ≤ 1 := by
    simpa only [one_pow] using (sq_le_sq₀ hs zero_le_one).mpr hs1
  have hrad : 0 ≤ 1 - s ^ 2 := sub_nonneg.mpr hs2
  have hp0 : 0 ≤ p := by
    dsimp only [p]
    linarith only [Real.sqrt_nonneg (1 - s ^ 2)]
  have hp1 : p ≤ 1 := by
    have h := Real.sqrt_le_sqrt (show 1 - s ^ 2 ≤ 1 by nlinarith only [sq_nonneg s])
    rw [Real.sqrt_one] at h
    dsimp only [p]
    linarith only [h]
  let a := Real.sqrt p
  let b := Real.sqrt (1 - p)
  let z : Fin 2 → ℂ := ![(a : ℂ), (b : ℂ)]
  have ha : a ^ 2 = p := Real.sq_sqrt hp0
  have hb : b ^ 2 = 1 - p := Real.sq_sqrt (sub_nonneg.mpr hp1)
  have hnorm0 : Complex.normSq (z 0) = p := by
    change Complex.normSq (a : ℂ) = p
    simpa only [Complex.normSq_ofReal, ← pow_two] using ha
  have hnorm1 : Complex.normSq (z 1) = 1 - p := by
    change Complex.normSq (b : ℂ) = 1 - p
    simpa only [Complex.normSq_ofReal, ← pow_two] using hb
  have hprod : 4 * p * (1 - p) = s ^ 2 := by
    dsimp only [p]
    linear_combination -(Real.sq_sqrt hrad)
  have hsum : (2 * a * b) ^ 2 = s ^ 2 := by
    rw [mul_pow, mul_pow, ha, hb]
    calc
      _ = 4 * p * (1 - p) := by ring
      _ = _ := hprod
  have hnonneg : 0 ≤ 2 * a * b :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg p)) (Real.sqrt_nonneg (1 - p))
  have hm : 2 * a * b = s := by
    calc
      _ = Real.sqrt ((2 * a * b) ^ 2) := (Real.sqrt_sq hnonneg).symm
      _ = _ := by rw [hsum, Real.sqrt_sq hs]
  have hz : twoAmplitudeMoment z = s := by
    change 2 * ((a : ℂ) * star (b : ℂ)).re = s
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re,
      ← mul_assoc, hm]
  refine ⟨1, fun _ => 1, fun _ => z, fun _ => zero_le_one, ?_, ?_, ?_, ?_⟩
  · simp
  · intro j
    rw [Fin.sum_univ_two, hnorm0, hnorm1]
    ring
  · simp [hz]
  · rw [Fin.sum_univ_one, one_mul, hnorm0]
    rfl

theorem active_of_convex_monotone
    (hconv : ConvexOn ℝ (Set.Icc 0 1) f) (hmono : MonotoneOn f (Set.Icc 0 1))
    (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) : activeParityFormation s = f s := by
  have hmem : f s ∈ twoAmplitudeCosts s := one_atom_cost s hs hs1
  have hlower : ∀ x ∈ twoAmplitudeCosts s, f s ≤ x := by
    rintro x ⟨n, weight, z, hw, hmass, hnorm, hmoment, rfl⟩
    let a (j : Fin n) := |twoAmplitudeMoment (z j)|
    have hterm (j : Fin n) :
        a j ∈ Set.Icc (0 : ℝ) 1 ∧
          f (a j) ≤ binaryFormationEntropy (Complex.normSq (z j 0)) :=
      pure_entropy_bound hmono (z j) (hnorm j)
    have havg : (∑ j, weight j * a j) ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨Finset.sum_nonneg (fun j _ => mul_nonneg (hw j) (hterm j).1.1), ?_⟩
      calc
        _ ≤ ∑ j, weight j * 1 :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hterm j).1.2 (hw j)
        _ = 1 := by simpa only [mul_one] using hmass
    have horder : s ≤ ∑ j, weight j * a j := by
      rw [← hmoment]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le_abs_self _) (hw j)
    have hjensen : f (∑ j, weight j * a j) ≤ ∑ j, weight j * f (a j) := by
      simpa only [smul_eq_mul] using
        (hconv.map_sum_le (t := Finset.univ) (w := weight) (p := a)
          (fun j _ => hw j) hmass (fun j _ => (hterm j).1))
    calc
      f s ≤ f (∑ j, weight j * a j) := hmono ⟨hs, hs1⟩ havg horder
      _ ≤ ∑ j, weight j * f (a j) := hjensen
      _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hterm j).2 (hw j)
  unfold activeParityFormation
  exact le_antisymm (csInf_le ⟨f s, hlower⟩ hmem) (le_csInf ⟨f s, hmem⟩ hlower)

private theorem f_zero : f 0 = 0 := by
  norm_num [f, binaryFormationEntropy]

private theorem transformed_f (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    f (2 * s / (1 + s ^ 2)) = binaryFormationEntropy (s ^ 2 / (1 + s ^ 2)) := by
  have hd : 0 < 1 + s ^ 2 := by nlinarith only [sq_nonneg s]
  have hs2 : s ^ 2 ≤ 1 := by
    simpa only [one_pow] using (sq_le_sq₀ hs zero_le_one).mpr hs1
  have hn : 0 ≤ (1 - s ^ 2) / (1 + s ^ 2) :=
    div_nonneg (sub_nonneg.mpr hs2) hd.le
  have hrad : 1 - (2 * s / (1 + s ^ 2)) ^ 2 = ((1 - s ^ 2) / (1 + s ^ 2)) ^ 2 := by
    field_simp [ne_of_gt hd]
    ring
  have hprob : (1 + (1 - s ^ 2) / (1 + s ^ 2)) / 2 = 1 - s ^ 2 / (1 + s ^ 2) := by
    field_simp [ne_of_gt hd]
    ring
  unfold f
  rw [hrad, Real.sqrt_sq hn, hprob, entropy_complement]

theorem balanced_of_convex_monotone
    (hconv : ConvexOn ℝ (Set.Icc 0 1) f) (hmono : MonotoneOn f (Set.Icc 0 1)) :
    ∀ s : ℝ, 0 ≤ s → s ≤ 1 → balancedTwoFormation s =
      (1 + s ^ 2) / 2 * binaryFormationEntropy (s ^ 2 / (1 + s ^ 2)) := by
  have hactive := active_of_convex_monotone hconv hmono
  intro s hs hs1
  have hd : 0 < 1 + s ^ 2 := by nlinarith only [sq_nonneg s]
  have ht0 : 0 ≤ 2 * s / (1 + s ^ 2) := div_nonneg (mul_nonneg (by norm_num) hs) hd.le
  have ht1 : 2 * s / (1 + s ^ 2) ≤ 1 := by
    apply (div_le_iff₀ hd).mpr
    nlinarith only [sq_nonneg (s - 1)]
  unfold balancedTwoFormation
  rw [hactive _ ht0 ht1, hactive 0 le_rfl zero_le_one, f_zero, mul_zero, add_zero,
    transformed_f s hs hs1]

end Formation
