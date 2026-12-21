import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.LeviCivitaBasic
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.CurvatureDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.GenomeCurvature
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Geodesics
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.PartnerData
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0202

open scoped ContDiff Manifold
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
open P202.ConnectionData P202.MetricData P202.TorsionMetricData
open P202.SecondBianchiData
open P202.Geometry.CurvatureAlgebra (bracket_cov fieldLift fieldLift_value)
open P202.Geometry.ConnectionForms (section_ext)
open Specs.GeoEleven.AffineDefs Specs.GeoEleven.CurvatureDefs
open Specs.GeoEleven.LeviCivitaBasic Specs.GeoEleven.GenomeMetrics
open Specs.GeoEleven.GenomeCurvature
open Specs.Geo0702.Core.Geodesics Specs.Geo0702.Holonomy.PartnerData

namespace GeoEleven.GenomeCurvature

open GenomeAtlas
noncomputable section

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000
set_option backward.isDefEq.respectTransparency false

private theorem tensor_ext
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {U R : CurvatureTensorData (M := M) 𝓘(ℝ, E)} (h : U.val = R.val) : U = R := by
  cases U
  cases R
  cases h
  rfl

/-- A change of tangent coordinates preserves curvature and its metric contractions. -/
theorem comparison : comparisonType := by
  intro E M _ _ _ _ _ _ _ _ n a S hS
  obtain ⟨L, F, D, e, hL, hF, hCov, hMetric, hLC⟩ :=
    LeviCivitaBasic.canonicalComparison a S hS
  refine ⟨L, F, D, e, hL, hF, hCov, hMetric, hLC, ?_⟩
  intro g C hC
  let B := leviCivitaConnectionValue (e g)
  let T := riemannianCurvatureValue (e g)
  have hB : P202.LeviCivitaData.IsLeviCivita (e g) B :=
    Geo0702.leviCivitaConnection_spec (e g)
  have hT : P202.CurvatureData.RepresentsCurvature B T :=
    Geo0702.riemannianCurvature_spec (e g)
  have hcov (X Y : SmoothVectorFieldValue (M := M) 𝓘(ℝ, E)) :
      F (C.cov X Y) = B.cov (F X) (F Y) := by
    rw [hCov, (hLC g C).mp hC]
  have hneg (X : SmoothVectorFieldValue (M := M) 𝓘(ℝ, E)) :
      F (-X) = (-1 : ℝ) • F X := by
    rw [← map_smul, neg_one_smul]
  have hb (X Y : SmoothVectorFieldValue (M := M) 𝓘(ℝ, E)) :
      F (smoothFieldBracketValue X Y) = bracket (F X) (F Y) := by
    have htor := hC.1 X Y
    change C.cov X Y - C.cov Y X - smoothFieldBracketValue X Y = 0 at htor
    rw [← sub_eq_zero.mp htor, bracket_cov B hB.1]
    simp only [sub_eq_add_neg, map_add, hneg, hcov]
  have hcurv (X Y Z : SmoothVectorFieldValue (M := M) 𝓘(ℝ, E)) :
      F (affineCurvatureValue C X Y Z) = P202.CurvatureData.curvature B (F X) (F Y) (F Z) := by
    simp only [affineCurvatureValue, sub_eq_add_neg, map_add, hneg, hcov, hb,
      P202.CurvatureData.curvature]
  let val (p : M) :=
    (L p).symm.arrowCongr ((L p).symm.arrowCongr ((L p).symm.arrowCongr (L p).symm)) (T.val p)
  have hval (p : M) (x y z : TangentSpace 𝓘(ℝ, E) p) :
      L p (val p x y z) = T.val p (L p x) (L p y) (L p z) := by
    simp only [val, LinearEquiv.arrowCongr_apply, LinearEquiv.symm_symm,
      LinearEquiv.apply_symm_apply]
  have hrep (X Y Z : SmoothVectorFieldValue (M := M) 𝓘(ℝ, E)) (p : M) :
      val p (X p) (Y p) (Z p) = affineCurvatureValue C X Y Z p := by
    apply (L p).injective
    rw [hval, ← hF, ← hF, ← hF, hT, ← hcurv, hF]
  let R : CurvatureTensorData (M := M) 𝓘(ℝ, E) :=
    ⟨val, fun X Y Z => by
      convert (affineCurvatureValue C X Y Z).contMDiff using 1
      funext p
      rw [hrep X Y Z p]⟩
  have hsection (X Y Z : SmoothVectorFieldValue (M := M) 𝓘(ℝ, E)) :
      F (curvatureFieldValue R X Y Z) = tensorSection T (F X) (F Y) (F Z) := by
    apply section_ext
    intro p
    rw [hF]
    change L p (val p (X p) (Y p) (Z p)) =
      T.val p ((F X).val p) ((F Y).val p) ((F Z).val p)
    simp only [hF, hval]
  have hs (p : M) (v : TangentSpace 𝓘(ℝ, E) p) :
      ∃ X : SmoothVectorFieldValue (M := M) 𝓘(ℝ, E), X p = v := by
    refine ⟨F.symm (fieldLift p (L p v)), (L p).injective ?_⟩
    rw [← hF, F.apply_symm_apply, fieldLift_value]
  have hderiv (W X Y Z : SmoothVectorFieldValue (M := M) 𝓘(ℝ, E)) (p : M) :
      L p (covariantCurvatureDerivativeValue C R W X Y Z p) =
        covariantDerivative B T p ((F W).val p) ((F X).val p) ((F Y).val p) ((F Z).val p) := by
    rw [(Geo0701.C0201.curvature_and_commutators.2.2.2.2.2.1 B T p).1
      (F W) (F X) (F Y) (F Z), ← hF]
    apply congrArg (fun U : Field S => U.val p)
    simp only [covariantCurvatureDerivativeValue, sub_eq_add_neg, map_add, hneg, hcov,
      hsection, tensorDerivativeField]
  have hRicci (p : M) (y z : TangentSpace 𝓘(ℝ, E) p) :
      ricciValue R p y z = P202.RicciData.ricci T p (L p y) (L p z) := by
    let A := ((R.val p).flip y).flip z
    let A' := ((T.val p).flip (L p y)).flip (L p z)
    have heq : (L p).conj A = A' := by
      apply LinearMap.ext
      intro x
      change L p (R.val p ((L p).symm x) y z) = T.val p x (L p y) (L p z)
      rw [show R.val = val from rfl, hval, LinearEquiv.apply_symm_apply]
    change LinearMap.trace ℝ _ A = LinearMap.trace ℝ _ A'
    rw [← heq]
    exact (LinearMap.trace_conj' (R := ℝ)
      (N := SmoothManifolds.TangentData.TangentSpace S p) A (L p)).symm
  have hForm (p : M) (x y z w : TangentSpace 𝓘(ℝ, E) p) :
      P202.CurvatureData.curvatureForm (e g) T p (L p x) (L p y) (L p z) (L p w) =
        g.inner p (R.val p x y z) w := by
    rw [P202.CurvatureData.curvatureForm, ← hval, hMetric g p]
  refine ⟨R, ⟨hrep, ?_, hval, hderiv, ?_, ?_, ?_, ?_, hRicci, ?_⟩⟩
  · intro U hU
    have heq : U.val = R.val := by
      funext p
      apply LinearMap.ext; intro x
      apply LinearMap.ext; intro y
      apply LinearMap.ext; intro z
      obtain ⟨X, rfl⟩ := hs p x
      obtain ⟨Y, rfl⟩ := hs p y
      obtain ⟨Z, rfl⟩ := hs p z
      exact (hU X Y Z p).trans (hrep X Y Z p).symm
    exact tensor_ext heq
  · constructor
    · intro hp p
      symm
      apply (Geo0701.C0201.curvature_and_commutators.2.2.2.2.2.1 B T p).2 0
      intro W X Y Z
      obtain ⟨W, rfl⟩ := F.surjective W
      obtain ⟨X, rfl⟩ := F.surjective X
      obtain ⟨Y, rfl⟩ := F.surjective Y
      obtain ⟨Z, rfl⟩ := F.surjective Z
      have hd := hderiv W X Y Z p
      rw [hp W X Y Z] at hd
      rw [← (Geo0701.C0201.curvature_and_commutators.2.2.2.2.2.1 B T p).1
        (F W) (F X) (F Y) (F Z), ← hd]
      simp
    · intro hp W X Y Z
      apply ContMDiffSection.ext
      intro p
      apply (L p).injective
      rw [hderiv, hp p]
      simp
  · intro p x y z w
    have h := (Geo0701.C0201.curvature_and_commutators.2.2.2.1
      (e g) B hB T hT p (L p x) (L p y) (L p z) (L p w)).2.1
    rw [hForm, hForm] at h
    exact h.trans (congrArg Neg.neg (g.symm p (R.val p x y w) z))
  · intro p x y z
    apply (L p).injective
    simp only [map_add, map_zero, show R.val = val from rfl, hval]
    exact Geo0701.C0201.curvature_and_commutators.2.2.2.2.1
      (e g) B hB T hT p (L p x) (L p y) (L p z)
  · intro p x y hxy
    have hxy' : LinearIndependent ℝ ![L p x, L p y] := by
      have hk : LinearMap.ker (L p).toLinearMap = ⊥ :=
        LinearMap.ker_eq_bot_of_injective (show Function.Injective ⇑(L p).toLinearMap
          from (L p).injective)
      have hm := hxy.map' (M' := SmoothManifolds.TangentData.TangentSpace S p)
        (L p).toLinearMap hk
      convert hm using 1
      funext i
      fin_cases i <;> rfl
    refine ⟨hxy', ?_⟩
    rw [sectionalCurvatureValue, curvatureFormValue, P202.CurvatureData.sectionalCurvature,
      hForm, hMetric g p, hMetric g p, hMetric g p]
  · intro p y z
    rw [hRicci, hRicci]
    exact Geo0701.C0202.ricciSymmetric (e g) B hB T hT p (L p y) (L p z)

end
end GeoEleven.GenomeCurvature
