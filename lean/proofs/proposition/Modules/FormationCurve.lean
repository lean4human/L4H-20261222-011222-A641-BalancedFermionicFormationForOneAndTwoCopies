import Target
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Set Filter
open scoped Topology

namespace Formation

noncomputable def formationCurve (s : ℝ) : ℝ :=
  binaryFormationEntropy ((1 + Real.sqrt (1 - s ^ 2)) / 2)

private noncomputable def radical (s : ℝ) : ℝ := Real.sqrt (1 - s ^ 2)

private noncomputable def probability (s : ℝ) : ℝ := (1 + radical s) / 2

private noncomputable def logRatio (a : ℝ) : ℝ := Real.log (1 + a) - Real.log (1 - a)

private noncomputable def slope (s : ℝ) : ℝ :=
  (s * logRatio (radical s) / radical s) / (2 * Real.log 2)

private noncomputable def curvature (s : ℝ) : ℝ :=
  ((logRatio (radical s) - 2 * radical s) / radical s ^ 3) / (2 * Real.log 2)

private theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private theorem logRatio_hasDerivAt {a : ℝ} (hplus : 0 < 1 + a) (hminus : 0 < 1 - a) :
    HasDerivAt logRatio (2 / ((1 + a) * (1 - a))) a := by
  have hp : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + a)) a :=
    ((hasDerivAt_id' a).const_add 1).log hplus.ne'
  have hm : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - a)) a :=
    ((hasDerivAt_id' a).const_sub 1).log hminus.ne'
  have hh : HasDerivAt logRatio (1 / (1 + a) - (-1) / (1 - a)) a := hp.sub hm
  apply hh.congr_deriv
  field_simp [hplus.ne', hminus.ne']
  all_goals ring

private theorem two_mul_le_logRatio {a : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) :
    2 * a ≤ logRatio a := by
  let g : ℝ → ℝ := fun x => logRatio x - 2 * x
  have hg (x : ℝ) (hx : x ∈ Ico (0 : ℝ) 1) :
      HasDerivAt g (2 / ((1 + x) * (1 - x)) - 2) x :=
    (logRatio_hasDerivAt (add_pos_of_pos_of_nonneg zero_lt_one hx.1)
      (sub_pos.mpr hx.2)).sub (hasDerivAt_const_mul (x := x) (2 : ℝ))
  have hcont : ContinuousOn g (Ico (0 : ℝ) 1) :=
    fun x hx => (hg x hx).continuousAt.continuousWithinAt
  have hmono : MonotoneOn g (Ico (0 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico _ _) hcont
    · rw [interior_Ico]
      exact fun x hx => (hg x ⟨hx.1.le, hx.2⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Ico]
      intro x hx
      have hi : x ∈ Ico (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
      rw [(hg x hi).deriv]
      apply sub_nonneg.mpr
      apply (le_div_iff₀ (mul_pos (add_pos zero_lt_one hx.1) (sub_pos.mpr hx.2))).mpr
      nlinarith only [sq_nonneg x]
  have hzero : g 0 = 0 := by simp [g, logRatio]
  have h := hmono (show (0 : ℝ) ∈ Ico 0 1 from ⟨le_rfl, zero_lt_one⟩) ha ha.1
  rw [hzero] at h
  exact sub_nonneg.mp h

private theorem radicand_pos {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : 0 < 1 - s ^ 2 := by
  apply sub_pos.mpr
  simpa only [one_pow] using (sq_lt_sq₀ hs.1.le zero_le_one).mpr hs.2

private theorem radical_mem {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    radical s ∈ Ioo (0 : ℝ) 1 := by
  have hlt : 1 - s ^ 2 < 1 := by nlinarith only [mul_pos hs.1 hs.1]
  exact ⟨Real.sqrt_pos.2 (radicand_pos hs),
    by simpa only [radical, Real.sqrt_one] using Real.sqrt_lt_sqrt (radicand_pos hs).le hlt⟩

private theorem radical_hasDerivAt {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt radical (-s / radical s) s := by
  have hid := hasDerivAt_id' s
  have hmul : HasDerivAt (fun x : ℝ => x * x) (1 * s + s * 1) s := hid.mul hid
  have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by
    simpa only [← pow_two, one_mul, mul_one, two_mul] using hmul
  have h := (hsq.const_sub 1).sqrt (radicand_pos hs).ne'
  have h' : HasDerivAt radical (-(2 * s) / (2 * radical s)) s := h
  apply h'.congr_deriv
  have ha : radical s ≠ 0 := (radical_mem hs).1.ne'
  field_simp [ha]

private theorem entropy_hasDerivAt {p : ℝ} (hp : 0 < p) (hcomp : 0 < 1 - p) :
    HasDerivAt binaryFormationEntropy
      (-(Real.log p - Real.log (1 - p)) / Real.log 2) p := by
  have hleft := Real.hasDerivAt_mul_log hp.ne'
  have hright := (Real.hasDerivAt_mul_log hcomp.ne').comp p ((hasDerivAt_id' p).const_sub 1)
  have h : HasDerivAt binaryFormationEntropy
      (-((Real.log p + 1) + (Real.log (1 - p) + 1) * (-1)) / Real.log 2) p :=
    ((hleft.add hright).neg).div_const (Real.log 2)
  apply h.congr_deriv
  ring

private theorem formationCurve_hasDerivAt {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt formationCurve (slope s) s := by
  have ha := radical_mem hs
  have hplus : 0 < 1 + radical s := add_pos zero_lt_one ha.1
  have hminus : 0 < 1 - radical s := sub_pos.mpr ha.2
  have hcomp : 1 - probability s = (1 - radical s) / 2 := by
    unfold probability
    ring
  have hp : 0 < probability s := half_pos hplus
  have hq : 0 < 1 - probability s := by
    rw [hcomp]
    exact half_pos hminus
  have hlog : Real.log (probability s) - Real.log (1 - probability s) =
      logRatio (radical s) := by
    rw [hcomp]
    unfold probability logRatio
    have htwo : (2 : ℝ) ≠ 0 := by norm_num
    rw [Real.log_div hplus.ne' htwo, Real.log_div hminus.ne' htwo]
    ring
  have hprob : HasDerivAt probability ((-s / radical s) / 2) s :=
    ((radical_hasDerivAt hs).const_add 1).div_const 2
  have h : HasDerivAt formationCurve
      ((-(Real.log (probability s) - Real.log (1 - probability s)) / Real.log 2) *
        ((-s / radical s) / 2)) s := (entropy_hasDerivAt hp hq).comp s hprob
  apply h.congr_deriv
  rw [hlog]
  unfold slope
  field_simp [ha.1.ne', log_two_pos.ne']

private theorem slope_hasDerivAt {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt slope (curvature s) s := by
  let a := radical s
  have ha : a ∈ Ioo (0 : ℝ) 1 := radical_mem hs
  have hsum : a ^ 2 + s ^ 2 = 1 := by
    change Real.sqrt (1 - s ^ 2) ^ 2 + s ^ 2 = 1
    rw [Real.sq_sqrt (radicand_pos hs).le]
    ring
  have hprod : (1 + a) * (1 - a) = s ^ 2 := by nlinarith only [hsum]
  have hL := (logRatio_hasDerivAt (add_pos zero_lt_one ha.1)
    (sub_pos.mpr ha.2)).comp s (radical_hasDerivAt hs)
  have hnum : HasDerivAt (fun t : ℝ => t * logRatio (radical t))
      (1 * logRatio a + s * ((2 / ((1 + a) * (1 - a))) * (-s / a))) s :=
    (hasDerivAt_id' s).mul hL
  have h := (hnum.fun_div (radical_hasDerivAt hs) ha.1.ne').div_const (2 * Real.log 2)
  apply h.congr_deriv
  change
    ((1 * logRatio a + s * ((2 / ((1 + a) * (1 - a))) * (-s / a))) * a -
      (s * logRatio a) * (-s / a)) / a ^ 2 / (2 * Real.log 2) =
        (logRatio a - 2 * a) / a ^ 3 / (2 * Real.log 2)
  rw [hprod]
  calc
    _ = (logRatio a * (a ^ 2 + s ^ 2) - 2 * a) / a ^ 3 / (2 * Real.log 2) := by
      field_simp [hs.1.ne', ha.1.ne', log_two_pos.ne']
      all_goals ring
    _ = _ := by rw [hsum, mul_one]

private theorem deriv_formationCurve_hasDerivAt {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (deriv formationCurve) (curvature s) s := by
  apply (slope_hasDerivAt hs).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
  exact (formationCurve_hasDerivAt ht).deriv

private theorem formationCurve_continuous : Continuous formationCurve := by
  have hsub : Continuous (fun x : ℝ => 1 - x) := continuous_const.sub continuous_id
  have hEnt : Continuous binaryFormationEntropy :=
    ((Real.continuous_mul_log.add (Real.continuous_mul_log.comp hsub)).neg).div_const (Real.log 2)
  have hrad : Continuous radical := (continuous_const.sub (continuous_id.pow 2)).sqrt
  have hp : Continuous probability := (continuous_const.add hrad).div_const 2
  exact hEnt.comp hp

/-- The frozen formation curve is convex on the entire admissible interval. -/
theorem formationCurve_convexOn : ConvexOn ℝ (Icc 0 1) formationCurve := by
  apply convexOn_of_deriv2_nonneg (convex_Icc _ _) formationCurve_continuous.continuousOn
  · rw [interior_Icc]
    exact fun s hs => (formationCurve_hasDerivAt hs).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    exact fun s hs =>
      (deriv_formationCurve_hasDerivAt hs).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro s hs
    simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp, Function.comp_apply]
    rw [(deriv_formationCurve_hasDerivAt hs).deriv]
    have ha := radical_mem hs
    unfold curvature
    exact div_nonneg (div_nonneg
      (sub_nonneg.mpr (two_mul_le_logRatio ⟨ha.1.le, ha.2⟩)) (pow_nonneg ha.1.le _))
      (mul_nonneg (by norm_num) log_two_pos.le)

/-- The frozen formation curve is nondecreasing on the entire admissible interval. -/
theorem formationCurve_monotoneOn : MonotoneOn formationCurve (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) formationCurve_continuous.continuousOn
  · rw [interior_Icc]
    exact fun s hs => (formationCurve_hasDerivAt hs).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro s hs
    rw [(formationCurve_hasDerivAt hs).deriv]
    have ha := radical_mem hs
    have hlog : 0 ≤ logRatio (radical s) :=
      (mul_nonneg (by norm_num) ha.1.le).trans (two_mul_le_logRatio ⟨ha.1.le, ha.2⟩)
    unfold slope
    exact div_nonneg (div_nonneg (mul_nonneg hs.1.le hlog) ha.1.le)
      (mul_nonneg (by norm_num) log_two_pos.le)

end Formation
