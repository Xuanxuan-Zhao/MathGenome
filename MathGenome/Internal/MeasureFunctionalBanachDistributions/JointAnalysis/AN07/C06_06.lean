import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C06_06
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.WeakCompactHull
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C24KreinMilman

namespace JointAnalysis.AN07.C06_06

universe u v

theorem absoluteHull_eq (𝕜 : Type u) {E : Type v} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (K : Set E) :
    Spec.absoluteHull 𝕜 K = ExpandedFA.P1.WeakCompactHull.Spec.absolutelyConvexHull 𝕜 K := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  obtain ⟨hz, hk, hc, hb, hmin⟩ :=
    ExpandedFA.P1.WeakCompactHull.absolutely_convex_hull_characterization 𝕜 E K
  ext x
  constructor
  · exact fun hx => hx _ hz hk ⟨hb, hc⟩
  · exact fun hx A ha hs hA => hmin A ha hs hA.2 hA.1 hx

open ExpandedFA.P1.WeakCompactHull in
theorem krein : JointAnalysis.AN07.C06_06.Spec.krein.{u,v} := by
  intro 𝕜 E _ _ _ _ K hK
  have hw := (weak_isCompact_iff (𝕜 := 𝕜) K).mpr hK
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  constructor
  · exact (weak_isCompact_iff _).mp (convex_hull_compact 𝕜 E K hw)
  · rw [absoluteHull_eq]
    exact (weak_isCompact_iff _).mp (absolutely_convex_hull_compact 𝕜 E K hw)

theorem kreinMilman : Spec.kreinMilman.{u,v} := by
  intro 𝕜 E _ _ _ _ _ _ _ h K hne hcompact hconv
  let := h.1.1
  let := h.1.2
  let := h.2
  let : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  exact ExpandedFA.P1.real_krein_milman K hne hcompact hconv

end JointAnalysis.AN07.C06_06
