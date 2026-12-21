import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.HolonomyDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.GenomeCurvature
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.GeodesicNaturality
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.ProductCurvature
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.ProductGeometry
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OpenSubmanifoldsAndProducts
import Batteries.Tactic.OpenPrivate

open scoped ContDiff Manifold Specs.GeoEleven.ProductCurvature
open Specs.GeoEleven.ProductCurvature
open Specs.GeoEleven.AffineDefs Specs.GeoEleven.CurvatureDefs Specs.GeoEleven.LeviCivitaBasic
open Specs.Geo0702.Core.Geodesics Specs.Geo0702.Holonomy.PartnerData
open Specs.GeoEleven.GenomeMetrics (FiberComparison PairingsAgree)
open P202.ConnectionData (Field Connection tangentBundle)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.ProductData
open SmoothManifolds.MapData SmoothManifolds.BoundaryData
open Specs.Geo06.ProductTangentSpaces (IsOrdinaryProduct)
open Specs.Geo0702.Holonomy.ProductMetric (HasProductPairing)
open Specs.Geo0702.Holonomy.ProductGeometry (IsFieldLift projections)

namespace GeoEleven.ProductCurvature

noncomputable section

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

open private productMapProperty from MathGenome.Internal.SmoothManifoldCalculus.Geo06.OpenSubmanifoldsAndProducts

private theorem geometryComparison (A : Geometry)
    {n : ℕ} (a : A.Model ≃L[ℝ] Euclidean n) (S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean A.Space)
    (hS : GenomeAtlas.Matches a S) :
    ∃ (L : FiberComparison A.Model S)
      (F : SmoothVectorFieldValue (M := A.Space) 𝓘(ℝ, A.Model) ≃ₗ[ℝ] Field S)
      (D : AffineConnectionValue (M := A.Space) 𝓘(ℝ, A.Model) ≃ Connection (tangentBundle S))
      (e : RiemannianMetricData (M := A.Space) 𝓘(ℝ, A.Model) ≃ P202.MetricData.RiemannianMetric S),
      (∀ p, GenomeTangent.Evaluates p (L p)) ∧
      (∀ X p, (F X).val p = L p (X p)) ∧
      (∀ (C : AffineConnectionValue (M := A.Space) 𝓘(ℝ, A.Model)) X Y,
        F (C.cov X Y) = (D C).cov (F X) (F Y)) ∧
      (∀ g, PairingsAgree L g (e g)) ∧
      D A.connection = leviCivitaConnectionValue (e A.metric) ∧
      Specs.GeoEleven.GenomeCurvature.ComparisonLaws L F A.metric A.connection (e A.metric)
        A.curvature := by
  obtain ⟨L, F, D, e, hL, hF, hc, hg, hlc, hr⟩ := GenomeCurvature.comparison a S hS
  obtain ⟨R, hR⟩ := hr A.metric A.connection A.leviCivita
  have he : A.curvature = R := hR.unique _ A.represents
  subst R
  exact ⟨L, F, D, e, hL, hF, hc, hg, (hlc A.metric A.connection).mp A.leviCivita, hR⟩

/-- Transport the pointwise covariant derivative from the intrinsic tangent model. -/
theorem fiberDerivative : fiberDerivativeType := by
  intro A
  obtain ⟨a⟩ := GenomeAtlas.coordinates A.Model
  obtain ⟨S, hS⟩ := GenomeAtlas.toGenome (M := A.Space) a
  obtain ⟨L, F, D, e, _, hF, _, _, _, hR⟩ := geometryComparison A a S hS
  refine ⟨fun p =>
    (L p).symm.arrowCongr ((L p).symm.arrowCongr ((L p).symm.arrowCongr
      ((L p).symm.arrowCongr (L p).symm)))
        (P202.SecondBianchiData.covariantDerivative (leviCivitaConnectionValue (e A.metric))
          (riemannianCurvatureValue (e A.metric)) p), ?_⟩
  intro W X Y Z p
  apply (L p).injective
  simp only [LinearEquiv.arrowCongr_apply, LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply]
  simpa only [hF] using (hR.derivative W X Y Z p).symm

private theorem fieldAt (A : Geometry) (p : A.Space) (v : TangentSpace 𝓘(ℝ, A.Model) p) :
    ∃ X : SmoothVectorFieldValue (M := A.Space) 𝓘(ℝ, A.Model), X p = v := by
  obtain ⟨a⟩ := GenomeAtlas.coordinates A.Model
  obtain ⟨S, hS⟩ := GenomeAtlas.toGenome (M := A.Space) a
  obtain ⟨L, F, _, _, _, hF, _, _, _, _⟩ := geometryComparison A a S hS
  obtain ⟨U, hU⟩ := P202.Geometry.ConnectionForms.section_evaluation_surjective
    (tangentBundle S) p (L p v)
  refine ⟨F.symm U, (L p).injective ?_⟩
  rw [← hF, F.apply_symm_apply, hU]

/-- Transfer the product formulas through matching atlases and metric pairings. -/
private theorem connectionAndCurvature
    (A B : Geometry) {g C hC R hR} (hg : OrthogonalSum A.metric B.metric g) :
  let _P := A.Product B g C hC R hR
  (∀ (X : SmoothVectorFieldValue (M := A.Space) 𝓘(ℝ, A.Model))
      (Y : SmoothVectorFieldValue (M := B.Space) 𝓘(ℝ, B.Model)), ∃ U, IsLift X Y U) ∧
  (∀ {X X' Y Y' U U'}, IsLift (M := A.Space) (N := B.Space) X Y U → IsLift X' Y' U' →
    IsLift (A.connection.cov X X') (B.connection.cov Y Y') (C.cov U U')) ∧
  (∀ (p : A.Space × B.Space) (x y z : TangentSpace 𝓘(ℝ, A.Model × B.Model) p),
    R.val p x y z =
      (A.curvature.val p.1 x.1 y.1 z.1, B.curvature.val p.2 x.2 y.2 z.2)) := by
  let P := A.Product B g C hC R hR
  obtain ⟨a⟩ := GenomeAtlas.coordinates A.Model
  obtain ⟨b⟩ := GenomeAtlas.coordinates B.Model
  obtain ⟨S, hS⟩ := GenomeAtlas.toGenome (M := A.Space) a
  obtain ⟨T, hT⟩ := GenomeAtlas.toGenome (M := B.Space) b
  obtain ⟨K⟩ := SmoothManifolds.exists_euclidean_productCoordinates _ _
  obtain ⟨Q, hQ, hmax, hQm⟩ := GenomeAtlas.product hS hT K
  let c := (a.prodCongr b).trans K.linearEquiv
  obtain ⟨LA, FA, DA, eA, hLA, hFA, hCA, hmA, hlA, hrA⟩ := geometryComparison A a S hS
  obtain ⟨LB, FB, DB, eB, hLB, hFB, hCB, hmB, hlB, hrB⟩ := geometryComparison B b T hT
  obtain ⟨LP, FP, DP, eP, hLP, hFP, hCP, hmP, hlP, hrP⟩ := geometryComparison P c Q hQm
  have hmax' : Q.smoothStructure.val = maximalExtension ⊤
      (productAtlas K S.smoothStructure.val T.smoothStructure.val) :=
    hmax.trans (congrArg (maximalExtension ⊤) hQ)
  have hOrd : IsOrdinaryProduct S T Q := by
    have hs : IsSmoothMap S S id :=
      Geo06.ManifoldMaps.manifoldContDiff_id _ _ S.smoothStructure.property.1
    have ht : IsSmoothMap T T id :=
      Geo06.ManifoldMaps.manifoldContDiff_id _ _ T.smoothStructure.property.1
    exact ⟨productMapProperty S T K Q hmax', Or.inr
      ⟨SmoothManifolds.intrinsicBoundary_euclidean S, SmoothManifolds.intrinsicBoundary_euclidean T,
        rfl, S, T, hs, hs, ht, ht, K, hQ, hmax'⟩⟩
  have hf (p : A.Space × B.Space) (v : TangentSpace 𝓘(ℝ, A.Model × B.Model) p) :
      SmoothManifolds.differential Q S Prod.fst hOrd.1.1 p (LP p v) = LA p.1 v.1 := by
    have hf : ContMDiff 𝓘(ℝ, A.Model × B.Model) 𝓘(ℝ, A.Model) ∞
        (@Prod.fst A.Space B.Space) := by
      rw [modelWithCornersSelf_prod]
      exact contMDiff_fst
    have hd := GenomeTangent.naturality c a Q S hQm hS LP LA hLP hLA Prod.fst hf p _
      (SmoothManifolds.differential_spec Q S Prod.fst hOrd.1.1 p) v
    have he : (mfderiv 𝓘(ℝ, A.Model × B.Model) 𝓘(ℝ, A.Model) Prod.fst p :
        A.Model × B.Model →L[ℝ] A.Model) = ContinuousLinearMap.fst ℝ _ _ := by
      rw [modelWithCornersSelf_prod]
      exact mfderiv_fst
    rw [he] at hd
    exact hd
  have hs (p : A.Space × B.Space) (v : TangentSpace 𝓘(ℝ, A.Model × B.Model) p) :
      SmoothManifolds.differential Q T Prod.snd hOrd.1.2.1 p (LP p v) = LB p.2 v.2 := by
    have hs : ContMDiff 𝓘(ℝ, A.Model × B.Model) 𝓘(ℝ, B.Model) ∞
        (@Prod.snd A.Space B.Space) := by
      rw [modelWithCornersSelf_prod]
      exact contMDiff_snd
    have hd := GenomeTangent.naturality c b Q T hQm hT LP LB hLP hLB Prod.snd hs p _
      (SmoothManifolds.differential_spec Q T Prod.snd hOrd.1.2.1 p) v
    have he : (mfderiv 𝓘(ℝ, A.Model × B.Model) 𝓘(ℝ, B.Model) Prod.snd p :
        A.Model × B.Model →L[ℝ] B.Model) = ContinuousLinearMap.snd ℝ _ _ := by
      rw [modelWithCornersSelf_prod]
      exact mfderiv_snd
    rw [he] at hd
    exact hd
  have hproj (p : A.Space × B.Space) (v : TangentSpace 𝓘(ℝ, A.Model × B.Model) p) :
      projections hOrd p (LP p v) = (LA p.1 v.1, LB p.2 v.2) :=
    Prod.ext (hf p v) (hs p v)
  have hpair : HasProductPairing hOrd (eA A.metric) (eB B.metric) (eP P.metric) := by
    intro p v w
    obtain ⟨v, rfl⟩ := (LP p).surjective v
    obtain ⟨w, rfl⟩ := (LP p).surjective w
    rw [hf, hf, hs, hs, hmP, hmA, hmB]
    exact hg p v w
  have lift_iff (X : SmoothVectorFieldValue (M := A.Space) 𝓘(ℝ, A.Model))
      (Y : SmoothVectorFieldValue (M := B.Space) 𝓘(ℝ, B.Model))
      (U : SmoothVectorFieldValue (M := P.Space) 𝓘(ℝ, P.Model)) :
      IsFieldLift hOrd (FA X) (FB Y) (FP U) ↔ IsLift X Y U := by
    constructor
    · intro h p
      have hp := h p
      rw [hFP, hproj, hFA, hFB] at hp
      exact Prod.ext ((LA p.1).injective (congrArg Prod.fst hp))
        ((LB p.2).injective (congrArg Prod.snd hp))
    · intro h p
      rw [hFP, hproj, hFA, hFB, h p]
  have lcA := Geo0702.leviCivitaConnection_spec (eA A.metric)
  have lcB := Geo0702.leviCivitaConnection_spec (eB B.metric)
  have lcP := Geo0702.leviCivitaConnection_spec (eP P.metric)
  refine ⟨?_, ?_, ?_⟩
  · intro X Y
    obtain ⟨V, hV⟩ := Geo0702.Holonomy.ProductGeometry.fieldLifts hOrd (FA X) (FB Y)
    refine ⟨FP.symm V, (lift_iff X Y _).mp ?_⟩
    rwa [FP.apply_symm_apply]
  · intro X X' Y Y' U U' hU hU'
    apply (lift_iff _ _ _).mp
    rw [hCA, hCB, hCP, hlA, hlB, hlP]
    exact Geo0702.Holonomy.ProductGeometry.connection_splits hOrd hpair lcA lcB lcP
      ((lift_iff _ _ _).mpr hU) ((lift_iff _ _ _).mpr hU')
  · intro p x y z
    have h := Geo0702.Holonomy.ProductGeometry.curvature_splits hOrd hpair lcA lcB lcP
      (Geo0702.riemannianCurvature_spec (eA A.metric))
      (Geo0702.riemannianCurvature_spec (eB B.metric))
      (Geo0702.riemannianCurvature_spec (eP P.metric)) p (LP p x) (LP p y) (LP p z)
    dsimp only at h
    rw [← hrP.curvature, hproj, hproj, hproj, hproj] at h
    change (LA p.1 (R.val p x y z).1, LB p.2 (R.val p x y z).2) = _ at h
    rw [← hrA.curvature, ← hrB.curvature] at h
    exact Prod.ext ((LA p.1).injective (congrArg Prod.fst h))
      ((LB p.2).injective (congrArg Prod.snd h))

/-- The connection on lifted fields and both curvature tensors split by factor. -/
theorem splits : splitsType := by
  intro A B g C hC R hR hg
  dsimp only
  obtain ⟨lift, cov, curv⟩ := connectionAndCurvature (C := C) (hC := hC) (R := R) (hR := hR) A B hg
  refine ⟨lift, cov, curv, ?_⟩
  intro DA DB DP hDA hDB hDP p w x y z
  have extend (v : TangentSpace 𝓘(ℝ, A.Model × B.Model) p) :
      ∃ (X : SmoothVectorFieldValue (M := A.Space) 𝓘(ℝ, A.Model))
        (Y : SmoothVectorFieldValue (M := B.Space) 𝓘(ℝ, B.Model))
        (U : SmoothVectorFieldValue (M := A.Space × B.Space) 𝓘(ℝ, A.Model × B.Model)),
        IsLift X Y U ∧ U p = v := by
    obtain ⟨X, hX⟩ := fieldAt A p.1 v.1
    obtain ⟨Y, hY⟩ := fieldAt B p.2 v.2
    obtain ⟨U, hU⟩ := lift X Y
    exact ⟨X, Y, U, hU, (hU p).trans (Prod.ext hX hY)⟩
  obtain ⟨WA, WB, WP, hW, rfl⟩ := extend w
  obtain ⟨XA, XB, XP, hX, rfl⟩ := extend x
  obtain ⟨YA, YB, YP, hY, rfl⟩ := extend y
  obtain ⟨ZA, ZB, ZP, hZ, rfl⟩ := extend z
  have tensor {X X' Y Y' Z Z'} {U V W}
      (hU : IsLift (M := A.Space) (N := B.Space) X X' U)
      (hV : IsLift Y Y' V) (hW : IsLift Z Z' W) :
      IsLift (curvatureFieldValue A.curvature X Y Z) (curvatureFieldValue B.curvature X' Y' Z')
        (curvatureFieldValue R U V W) := by
    intro q
    change R.val q (U q) (V q) (W q) = _
    rw [curv, hU q, hV q, hW q]
    rfl
  have sub
      {X Y : SmoothVectorFieldValue (M := A.Space) 𝓘(ℝ, A.Model)}
      {X' Y' : SmoothVectorFieldValue (M := B.Space) 𝓘(ℝ, B.Model)}
      {U V : SmoothVectorFieldValue (M := A.Space × B.Space) 𝓘(ℝ, A.Model × B.Model)}
      (hU : IsLift X X' U)
      (hV : IsLift Y Y' V) : IsLift (X - Y) (X' - Y') (U - V) := by
    intro q
    change U q - V q = _
    rw [hU q, hV q]
    rfl
  have hd := sub (sub (sub (cov hW (tensor hX hY hZ)) (tensor (cov hW hX) hY hZ))
      (tensor hX (cov hW hY) hZ)) (tensor hX hY (cov hW hZ))
  rw [hDP WP XP YP ZP p]
  have ew := hW p
  have ex := hX p
  have ey := hY p
  have ez := hZ p
  rw [ew, ex, ey, ez]
  rw [hDA WA XA YA ZA p.1, hDB WB XB YB ZB p.2]
  exact hd p

/-- Vanishing of the covariant derivative of curvature pulls back along an isometry. -/
theorem parallelOfIsometry : parallelOfIsometryType := by
  intro A B φ hφ hB
  have hc := GeodesicNaturality.connection A.leviCivita B.leviCivita φ hφ
  have hr := GeodesicNaturality.curvature A.leviCivita B.leviCivita φ hφ
  let push := pushforwardFieldValue φ
  have sub (U V : SmoothVectorFieldValue (M := A.Space) 𝓘(ℝ, A.Model)) :
      push (U - V) = push U - push V := by
    apply ContMDiffSection.ext
    intro p
    change mfderiv 𝓘(ℝ, A.Model) 𝓘(ℝ, B.Model) φ (φ.symm p)
      (U (φ.symm p) - V (φ.symm p)) = _
    exact map_sub _ _ _
  have tensor (U V W : SmoothVectorFieldValue (M := A.Space) 𝓘(ℝ, A.Model)) :
      push (curvatureFieldValue A.curvature U V W) =
        curvatureFieldValue B.curvature (push U) (push V) (push W) := by
    have ha : curvatureFieldValue A.curvature U V W = affineCurvatureValue A.connection U V W := by
      apply ContMDiffSection.ext
      exact A.represents U V W
    have hb : curvatureFieldValue B.curvature (push U) (push V) (push W) =
        affineCurvatureValue B.connection (push U) (push V) (push W) := by
      apply ContMDiffSection.ext
      exact B.represents (push U) (push V) (push W)
    rw [ha, hb]
    exact hr U V W
  have hcov (U V : SmoothVectorFieldValue (M := A.Space) 𝓘(ℝ, A.Model)) :
      push (A.connection.cov U V) = B.connection.cov (push U) (push V) := hc U V
  intro W X Y Z
  have hpush : push (covariantCurvatureDerivativeValue A.connection A.curvature W X Y Z) =
      covariantCurvatureDerivativeValue B.connection B.curvature (push W) (push X) (push Y) (push Z) := by
    simp only [covariantCurvatureDerivativeValue, sub, hcov, tensor]
  rw [hB (push W) (push X) (push Y) (push Z)] at hpush
  apply ContMDiffSection.ext
  intro p
  have hpres := GeoEleven.pushforwardField_related φ
    (covariantCurvatureDerivativeValue A.connection A.curvature W X Y Z) p
  change mfderiv 𝓘(ℝ, A.Model) 𝓘(ℝ, B.Model) φ p
      (covariantCurvatureDerivativeValue A.connection A.curvature W X Y Z p) =
    push (covariantCurvatureDerivativeValue A.connection A.curvature W X Y Z) (φ p) at hpres
  rw [hpush] at hpres
  let L := φ.mfderivToContinuousLinearEquiv (x := p) (by simp)
  apply L.injective
  change mfderiv 𝓘(ℝ, A.Model) 𝓘(ℝ, B.Model) φ p
      (covariantCurvatureDerivativeValue A.connection A.curvature W X Y Z p) =
    mfderiv 𝓘(ℝ, A.Model) 𝓘(ℝ, B.Model) φ p 0
  rw [map_zero]
  exact hpres

private theorem derivativeZero (A : Geometry) (D : ∀ p : A.Space, FiberDerivative A.Model p)
    (hD : RepresentsDerivative A.connection A.curvature D) (h : A.Parallel)
    (p : A.Space) (w x y z : TangentSpace 𝓘(ℝ, A.Model) p) : D p w x y z = 0 := by
  obtain ⟨W, rfl⟩ := fieldAt A p w
  obtain ⟨X, rfl⟩ := fieldAt A p x
  obtain ⟨Y, rfl⟩ := fieldAt A p y
  obtain ⟨Z, rfl⟩ := fieldAt A p z
  rw [hD W X Y Z p, h W X Y Z]
  rfl

/-- The two slices through a product point recover the factor curvature derivatives. -/
theorem factorsParallel : factorsParallelType := by
  intro A B g C hC R hR hg hp hpar
  let P := A.Product B g C hC R hR
  obtain ⟨⟨a,b⟩⟩ := hp
  obtain ⟨DA, hDA⟩ := fiberDerivative A
  obtain ⟨DB, hDB⟩ := fiberDerivative B
  obtain ⟨DP, hDP⟩ := fiberDerivative P
  have hd := (splits A B (C := C) (hC := hC) (R := R) (hR := hR) hg).2.2.2
    DA DB DP hDA hDB hDP
  constructor
  · intro W X Y Z
    apply ContMDiffSection.ext
    intro p
    have hs := hd (p,b) (W p,0) (X p,0) (Y p,0) (Z p,0)
    rw [derivativeZero P DP hDP hpar] at hs
    exact (hDA W X Y Z p).symm.trans (congrArg Prod.fst hs).symm
  · intro W X Y Z
    apply ContMDiffSection.ext
    intro p
    have hs := hd (a,p) (0,W p) (0,X p) (0,Y p) (0,Z p)
    rw [derivativeZero P DP hDP hpar] at hs
    exact (hDB W X Y Z p).symm.trans (congrArg Prod.snd hs).symm

/-- Parallel curvature descends to every factor of a nonempty iterated product. -/
theorem finiteFactorsParallel : finiteFactorsParallelType := by
  intro P as h
  induction h with
  | single A =>
      intro _ h A' hA'
      rw [List.mem_singleton.mp hA']
      exact h
  | @pair A B as bs ha hb g C hC R hR hg ihA ihB =>
      intro hpoint hpar F hF
      obtain ⟨⟨a,b⟩⟩ := hpoint
      obtain ⟨hA, hB⟩ := factorsParallel A B hg ⟨(a,b)⟩ hpar
      rcases List.mem_append.mp hF with hF | hF
      · exact ihA ⟨a⟩ hA F hF
      · exact ihB ⟨b⟩ hB F hF

end
end GeoEleven.ProductCurvature
