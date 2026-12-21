import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.IsotropyCriteria
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.InvariantMetrics
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.InvariantDensity
import Batteries.Tactic.OpenPrivate

open scoped ContDiff Manifold

namespace GeoEleven

open private cosetDifferential_intertwines from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.Isotropy

/-- The evaluation correspondences and both density criteria on the same
smooth homogeneous quotient. -/
theorem invariantTensorsMetricsDensities :
    Specs.GeoEleven.IsotropyCriteria.invariantTensorsMetricsDensitiesType := by
  intro E G _ _ _ _ _ _ _ _ _ _ H hH
  obtain ⟨t, s, A, B, hA, hAB, c, cH, m, mH, lH, hp, hi, hs, e, ρ, he, hρ, hEval, hDet, hMod⟩ :=
    InvariantDensity.homogeneous_density (E := E) H hH
  let := t
  let := s
  let := c
  let := cH
  let := m
  let := mH
  let := lH
  have hIntertwine (h : H) (w : E ⧸ A) :
      e (ρ h w) = mfderiv 𝓘(ℝ, B) 𝓘(ℝ, B) (fun x : G ⧸ H => (h : G) • x)
        (QuotientGroup.mk (1 : G)) (e w) := by
    obtain ⟨v, rfl⟩ := A.mkQ_surjective w
    rw [hρ, he, he]
    exact cosetDifferential_intertwines H hp.1 hs h v
  have hTensor r s := invariantTensorCorrespondence hs A e ρ hp hIntertwine r s
  have hMetric := invariantMetricCorrespondences H hs A e ρ hρ (hTensor 0 2)
  refine ⟨t, s, A, B, hA, hAB, c, cH, m, mH, lH, hp, hi, hs, e, ρ, he, hρ,
    hIntertwine, hTensor, hMetric, hEval, hDet, ?_⟩
  intro μG μH hG hHaar
  exact hDet.symm.trans (hMod μG μH hG hHaar).2

end GeoEleven
