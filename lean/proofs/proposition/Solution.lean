import Target
import FormationRoof
import FormationCurve

theorem wishpool_solution : wishpool_target_prop := by
  have hconv : ConvexOn ℝ (Set.Icc 0 1) Formation.f := Formation.formationCurve_convexOn
  have hmono : MonotoneOn Formation.f (Set.Icc 0 1) := Formation.formationCurve_monotoneOn
  exact ⟨Formation.active_of_convex_monotone hconv hmono,
    Formation.balanced_of_convex_monotone hconv hmono⟩
