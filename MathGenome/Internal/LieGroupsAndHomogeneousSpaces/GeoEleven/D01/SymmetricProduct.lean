import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.SymmetricProduct
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.SymmetricComplete
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.GlobalReflections
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.DeRhamSplit
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.ProductCurvature
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.ParallelCurvatureIsometry
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.HolonomyGroups
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Batteries.Tactic.OpenPrivate

open scoped ContDiff Manifold Specs.GeoEleven.ProductCurvature
open Specs.GeoEleven.ProductCurvature Specs.GeoEleven.SymmetricProduct
open Specs.GeoEleven.HolonomyDefs Specs.GeoEleven.LengthDistance
open Specs.GeoEleven.AffineDefs Specs.GeoEleven.CurvatureDefs
open Specs.GeoEleven.LeviCivitaBasic Specs.GeoEleven.RiemannianDefs
open Set

namespace GeoEleven.SymmetricProduct

universe u v w z

noncomputable section

set_option maxHeartbeats 650000
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false

open private agrees_on_normal_ball from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.GlobalReflections

private theorem parallel_of_symmetry (A : Geometry) (h : IsGloballySymmetric A.metric) :
    A.Parallel := by
  refine (GlobalReflections.localCriterion A.metric A.connection A.curvature
    A.leviCivita A.represents).mp ?_
  intro p
  obtain ⟨s, hs⟩ := h p
  obtain ⟨r, b, hr, hb, hzero, hcenter, hexp⟩ :=
    NormalCoordinates.normalBall A.metric A.connection A.leviCivita p
  refine ⟨r, b, s.val, hr, hb, hzero, hcenter, hexp,
    agrees_on_normal_ball A.leviCivita hs r b hb hexp, s.val.contMDiff.contMDiffOn, ?_⟩
  intro q _ v w
  exact congrArg (fun B : TangentBilinearForm 𝓘(ℝ, A.Model) => B q v w) s.property

private theorem symmetry_of_parallel (A : Geometry) [SimplyConnectedSpace A.Space]
    (hc : completeDef A.metric) (h : A.Parallel) : IsGloballySymmetric A.metric := by
  intro p
  obtain ⟨s, hs, _⟩ := GlobalReflections.globalExtension A.metric A.connection A.curvature
    A.leviCivita A.represents hc h p
  exact ⟨s, hs.1⟩

private theorem curvature_exists
    {E : Type v} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : RiemannianMetricData (M := M) 𝓘(ℝ, E))
    (C : AffineConnectionValue (M := M) 𝓘(ℝ, E)) (hC : IsLeviCivitaValue g C) :
    ∃ R, RepresentsAffineCurvatureValue C R := by
  obtain ⟨a⟩ := GenomeAtlas.coordinates E
  obtain ⟨S, hS⟩ := GenomeAtlas.toGenome (M := M) a
  obtain ⟨L, F, D, m, _, _, _, _, _, h⟩ := GenomeCurvature.comparison a S hS
  obtain ⟨R, hR⟩ := h g C hC
  exact ⟨R, hR.represents⟩

private noncomputable abbrev geometryOfMetric
    {E : Type v} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : RiemannianMetricData (M := M) 𝓘(ℝ, E)) : Geometry.{u,v} :=
  let hl : ∃ C : AffineConnectionValue (M := M) 𝓘(ℝ, E), IsLeviCivitaValue g C :=
    (LeviCivitaBasic.existsUnique g).exists
  let hr := curvature_exists g hl.choose hl.choose_spec
  { Model := E, Space := M
    modelNorm := inferInstance, modelScalar := inferInstance, finiteModel := inferInstance
    topology := inferInstance, hausdorff := inferInstance, secondCountable := inferInstance
    charts := inferInstance, smooth := inferInstance
    metric := g, connection := hl.choose, leviCivita := hl.choose_spec
    curvature := hr.choose, represents := hr.choose_spec }

private abbrev I (A : Geometry) := 𝓘(ℝ, A.Model)

private abbrev GeoIso (A : Geometry.{u,v}) (B : Geometry.{u,w}) :=
  RiemannianIsometryValue A.metric B.metric

private theorem pairing {A : Geometry.{u,v}} {B : Geometry.{u,w}} (f : GeoIso A B)
    (p : A.Space) (x y : A.Model) :
    B.metric.inner (f.val p) (mfderiv (I A) (I B) f.val p x)
      (mfderiv (I A) (I B) f.val p y) = A.metric.inner p x y :=
  congrArg (fun k : TangentBilinearForm (M := A.Space) (I A) => k p x y) f.property

private def GeoIso.trans {A : Geometry.{u,v}} {B : Geometry.{u,w}} {D : Geometry.{u,z}}
    (f : GeoIso A B) (g : GeoIso B D) : GeoIso A D := by
  refine ⟨f.val.trans g.val, ?_⟩
  ext p x y
  change D.metric.inner (g.val (f.val p))
    (mfderiv (I A) (I D) (g.val ∘ f.val) p x)
    (mfderiv (I A) (I D) (g.val ∘ f.val) p y) = _
  rw [mfderiv_comp p (g.val.mdifferentiable (by simp) _) (f.val.mdifferentiable (by simp) p)]
  exact (pairing g _ _ _).trans (pairing f _ _ _)

open private basedTransport_preserves from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.HolonomyGroups
open private symmetric_of_isometry differential_inverse from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.SymmetricComplete

private theorem holonomy_pairing (A : Geometry) (p : A.Space)
    (T : TangentSpace (I A) p ≃ₗ[ℝ] TangentSpace (I A) p)
    (hT : T ∈ fullHolonomyValue A.metric A.connection A.leviCivita p)
    (v w : TangentSpace (I A) p) :
    A.metric.inner p (T v) (T w) = A.metric.inner p v w := by
  obtain ⟨e⟩ := GenomeAtlas.coordinates A.Model
  obtain ⟨S, hS⟩ := GenomeAtlas.toGenome (M := A.Space) e
  obtain ⟨L, m, _, hm, _, _, _, hh⟩ := HolonomyTransportBridge.comparison hS
  obtain ⟨a, b, γ, hγ⟩ := ((hh A.metric A.connection A.leviCivita p).1 T).mp hT
  rw [← hm A.metric p (T v) (T w), ← hm A.metric p v w, ← hγ v, ← hγ w]
  exact basedTransport_preserves (Geo0702.leviCivitaConnection_spec (m A.metric)).2 γ
    (L p v) (L p w)

private theorem invariant_complement (A : Geometry) (p : A.Space)
    (U : Submodule ℝ (TangentSpace (I A) p)) (h1 : U ≠ ⊤)
    (hU : HolonomyInvariantValue A.metric A.connection A.leviCivita p U) :
    ∃ V : Submodule ℝ (TangentSpace (I A) p), IsCompl U V ∧ V ≠ ⊥ ∧
      (∀ v ∈ U, ∀ w ∈ V, A.metric.inner p v w = 0) ∧
      HolonomyInvariantValue A.metric A.connection A.leviCivita p V := by
  let B := (A.metric.inner p).toBilinForm
  let V := B.orthogonal U
  have href : B.IsRefl := fun x y h => (A.metric.symm p y x).trans h
  have hUV : IsCompl U V := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint href).mpr (by
    rw [Submodule.disjoint_def]
    intro x hx hxo
    by_contra h
    exact (ne_of_gt (A.metric.pos p x h)) (hxo x hx))
  have hV : V ≠ ⊥ := fun h => h1 (by simpa [h] using hUV.sup_eq_top)
  refine ⟨V, hUV, hV, fun v hv w hw => hw v hv, ?_⟩
  intro T hT
  apply Submodule.eq_of_le_of_finrank_le
  · intro w hw
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hw
    intro x hx
    have hx' : x ∈ U.map T.toLinearMap := (hU T hT).symm ▸ hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx'
    exact (holonomy_pairing A p T hT y z).trans (hz y hy)
  · exact (LinearEquiv.finrank_map_eq T V).ge

private def changeMetricModel {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {J K : ModelWithCorners ℝ E E}
    [IsManifold J ∞ M] [IsManifold K ∞ M] (hJK : J = K)
    (g : RiemannianMetricData (M := M) J) : RiemannianMetricData (M := M) K := by
  subst K
  exact g

private theorem changeMetricModel_inner {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {J K : ModelWithCorners ℝ E E}
    [IsManifold J ∞ M] [IsManifold K ∞ M] (hJK : J = K)
    (g : RiemannianMetricData (M := M) J) :
    ∀ (p : M) (x y : E), (changeMetricModel hJK g).inner p x y = g.inner p x y := by
  subst K
  intro p x y
  rfl

local instance isManifold_prodModels
    {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace F N]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N] :
    IsManifold ((𝓘(ℝ, E)).prod 𝓘(ℝ, F)) ∞ (M × N) := IsManifold.prod M N

private noncomputable abbrev productGeometry (A B : Geometry.{u,0}) : Geometry.{u,0} :=
  letI : IsManifold ((I A).prod (I B)) ∞ (A.Space × B.Space) :=
    IsManifold.prod (I := I A) (I' := I B) A.Space B.Space
  geometryOfMetric (E := A.Model × B.Model) (M := A.Space × B.Space)
    (changeMetricModel modelWithCornersSelf_prod.symm
      (GeoEleven.exists_productRiemannianMetric A.metric B.metric).choose)

private theorem productGeometry_sum (A B : Geometry.{u,0}) :
    OrthogonalSum A.metric B.metric (productGeometry A B).metric := by
  intro p x y
  letI : IsManifold ((I A).prod (I B)) ∞ (A.Space × B.Space) :=
    IsManifold.prod (I := I A) (I' := I B) A.Space B.Space
  let h := GeoEleven.exists_productRiemannianMetric A.metric B.metric
  exact (changeMetricModel_inner _ h.choose p x y).trans <|
    (congrArg (fun k => k p x y) h.choose_spec).trans
      (GeoEleven.productTangentForm_apply A.metric B.metric p x y)

private def changeDiffeomorph {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace F N] {J J' : ModelWithCorners ℝ E E}
    {K K' : ModelWithCorners ℝ F F} (hJ : J = J') (hK : K = K')
    (f : M ≃ₘ^∞⟮J, K⟯ N) : M ≃ₘ^∞⟮J', K'⟯ N :=
  ⟨f.toEquiv, hJ ▸ hK ▸ f.contMDiff, hJ ▸ hK ▸ f.symm.contMDiff⟩

private def productModelDiffeomorph {A B : Geometry.{u,0}} {D : Geometry.{u,v}}
    (f : (A.Space × B.Space) ≃ₘ^∞⟮(I A).prod (I B), I D⟯ D.Space) :
    (productGeometry A B).Space ≃ₘ^∞⟮I (productGeometry A B), I D⟯ D.Space :=
  changeDiffeomorph modelWithCornersSelf_prod.symm rfl f

private theorem mfderiv_change_model {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace F N] {J J' : ModelWithCorners ℝ E E}
    {K K' : ModelWithCorners ℝ F F} (hJ : J = J') (hK : K = K')
    (f : M → N) (p : M) :
    mfderiv J K f p = mfderiv J' K' f p := by
  subst J'
  subst K'
  rfl

-- The marked axes in the de Rham theorem identify the dimensions of both factors.
private theorem split_of_invariant (A : Geometry.{u,0}) [SimplyConnectedSpace A.Space]
    (hc : completeDef A.metric) (hpar : A.Parallel)
    (p : A.Space) (U : Submodule ℝ (TangentSpace (I A) p))
    (h0 : U ≠ ⊥) (h1 : U ≠ ⊤)
    (hU : HolonomyInvariantValue A.metric A.connection A.leviCivita p U) :
    ∃ B D : Geometry.{u,0},
      Module.finrank ℝ B.Model < Module.finrank ℝ A.Model ∧
      Module.finrank ℝ D.Model < Module.finrank ℝ A.Model ∧
      SimplyConnectedSpace B.Space ∧ SimplyConnectedSpace D.Space ∧
      completeDef B.metric ∧ completeDef D.metric ∧
      B.Parallel ∧ D.Parallel ∧ Nonempty (GeoIso (productGeometry B D) A) := by
  obtain ⟨V, hUV, hV, hort, hVin⟩ := invariant_complement A p U h1 hU
  obtain ⟨k, l, X, Y, tX, tY, t2X, t2Y, scX, scY, cX, cY, mX, mY, g, h, x, y, f,
    _, _, hsX, hsY, hg, hh, hf, he, hX, hY⟩ :=
    DeRhamSplit.split A.metric A.connection A.leviCivita hc p U V hUV h0 hV hort hU hVin
  subst p
  letI := tX
  letI := tY
  letI := t2X
  letI := t2Y
  letI := scX
  letI := scY
  letI := cX
  letI := cY
  letI := mX
  letI := mY
  let B := geometryOfMetric g
  let D := geometryOfMetric h
  let P := productGeometry B D
  let f' := productModelDiffeomorph (A := B) (B := D) (D := A) f
  have hfm : pullbackTangentFormValue f' A.metric.inner = P.metric.inner := by
    funext p
    ext x y
    have hpull := congrArg (fun t => t p x y) hf
    change A.metric.inner (f p)
      (mfderiv 𝓘(ℝ, (Fin k → ℝ) × (Fin l → ℝ)) (I A) f p x)
      (mfderiv 𝓘(ℝ, (Fin k → ℝ) × (Fin l → ℝ)) (I A) f p y) = _
    erw [mfderiv_change_model modelWithCornersSelf_prod rfl (⇑f) p]
    exact hpull.trans ((GeoEleven.productTangentForm_apply g h p x y).trans
      (productGeometry_sum B D p x y).symm)
  have hp := ProductCurvature.parallelOfIsometry P A f' hfm hpar
  have hn : Nonempty P.Space := ⟨(x, y)⟩
  obtain ⟨hpB, hpD⟩ := ProductCurvature.factorsParallel B D
    (g := P.metric) (C := P.connection) (hC := P.leviCivita) (R := P.curvature)
    (hR := P.represents) (productGeometry_sum B D) hn hp
  have hVtop : V ≠ ⊤ := fun ht => h0 (by simpa [ht] using hUV.disjoint)
  have hdimX : Module.finrank ℝ B.Model = Module.finrank ℝ U := by
    let φ : X → A.Space := fun z => f (z, y)
    have hd : Function.Injective (mfderiv (I B) (I A) φ x) := by
      change Function.Injective (mfderiv (I B) (I A) (f ∘ fun z => (z, y)) x)
      rw [mfderiv_comp x (f.mdifferentiable (by simp) (x,y))
        (show MDifferentiableAt (I B) ((I B).prod (I D)) (fun z : X => (z,y)) x from
          mdifferentiableAt_id.prodMk mdifferentiableAt_const), mfderiv_prod_left]
      exact (f.mfderivToContinuousLinearEquiv (x := (x,y)) (by simp)).injective.comp
        (fun a b hab => congrArg Prod.fst hab)
    change LinearMap.range (mfderiv (I B) (I A) φ x).toLinearMap = U at hX
    rw [← hX]
    exact (LinearMap.finrank_range_of_inj hd).symm
  have hdimY : Module.finrank ℝ D.Model = Module.finrank ℝ V := by
    let φ : Y → A.Space := fun z => f (x, z)
    have hd : Function.Injective (mfderiv (I D) (I A) φ y) := by
      change Function.Injective (mfderiv (I D) (I A) (f ∘ fun z => (x, z)) y)
      rw [mfderiv_comp y (f.mdifferentiable (by simp) (x,y))
        (show MDifferentiableAt (I D) ((I B).prod (I D)) (fun z : Y => (x,z)) y from
          mdifferentiableAt_const.prodMk mdifferentiableAt_id), mfderiv_prod_right]
      exact (f.mfderivToContinuousLinearEquiv (x := (x,y)) (by simp)).injective.comp
        (fun a b hab => congrArg Prod.snd hab)
    change LinearMap.range (mfderiv (I D) (I A) φ y).toLinearMap = V at hY
    rw [← hY]
    exact (LinearMap.finrank_range_of_inj hd).symm
  exact ⟨B, D, hdimX.trans_lt (Submodule.finrank_lt h1), hdimY.trans_lt (Submodule.finrank_lt hVtop),
    hsX, hsY, hg, hh, hpB, hpD, ⟨⟨f', hfm⟩⟩⟩


private theorem normal_model (A : Geometry.{u,v}) :
    ∃ B : Geometry.{u,0}, B.Space = A.Space ∧
      (SimplyConnectedSpace A.Space → SimplyConnectedSpace B.Space) ∧
      Nonempty (GeoIso B A) := by
  obtain ⟨a⟩ := GenomeAtlas.coordinates A.Model
  obtain ⟨S, hS⟩ := GenomeAtlas.toGenome (M := A.Space) a
  let b := ContinuousLinearEquiv.refl ℝ
    (SmoothManifolds.ModelData.Euclidean (Module.finrank ℝ A.Model))
  obtain ⟨c, hm, ht⟩ := GenomeAtlas.fromGenome b S
  letI := c
  letI := hm
  have hforward := (GenomeAtlas.smoothMaps ht hS id).1.mpr
    ((GenomeAtlas.smoothMaps hS hS id).1.mp contMDiff_id)
  have hback := (GenomeAtlas.smoothMaps hS ht id).1.mpr
    ((GenomeAtlas.smoothMaps hS hS id).1.mp contMDiff_id)
  let f : A.Space ≃ₘ^∞⟮𝓘(ℝ, _), I A⟯ A.Space := ⟨Equiv.refl _, hforward, hback⟩
  have hImm : SmoothImmersion 𝓘(ℝ, _) (I A) f :=
    ⟨f.contMDiff, fun p => (f.mfderivToContinuousLinearEquiv (x := p) (by simp)).injective⟩
  obtain ⟨g, hg⟩ := exists_riemannianMetric_pullback hImm A.metric
  exact ⟨geometryOfMetric g, rfl, id, ⟨⟨f, hg.symm⟩⟩⟩

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
open Specs.Geo0702.Holonomy.PartnerData (riemannianCurvatureValue)
open P202.Geometry.EuclideanSphericalModels
open private maximalExtension_image from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.GenomeAtlas
open private mdifferentiableAt_rep from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.GenomeTangent

private theorem euclidean_matches (n : ℕ) :
    GenomeAtlas.Matches (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ))
      (euclideanManifold n) := by
  let a := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  rw [GenomeAtlas.Matches, ← maximalExtension_image a _ Subset.rfl IsManifold.subset_maximalAtlas]
  change maximalExtension ⊤ (transportAtlas (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).symm
    (SmoothManifolds.StandardCoveringData.euclideanAtlas n)) =
      maximalExtension ⊤ (GenomeAtlas.chart a '' atlas _ _)
  apply congrArg (maximalExtension ⊤)
  rw [transportAtlas, SmoothManifolds.StandardCoveringData.euclideanAtlas, Set.image_singleton]
  change {euclideanChart n} = _
  change {euclideanChart n} = GenomeAtlas.chart a '' {OpenPartialHomeomorph.refl _}
  rw [Set.image_singleton]
  apply congrArg Set.singleton
  apply OpenPartialHomeomorph.ext
  · intro x
    apply Subtype.ext
    rfl
  · intro x
    rfl
  · ext x
    simp [GenomeAtlas.chart, euclideanChart]

private theorem flat_isEuclidean (A : Geometry) [SimplyConnectedSpace A.Space]
    (hc : completeDef A.metric) (hz : ∀ p, A.curvature.val p = 0) : IsEuclidean A := by
  obtain ⟨a⟩ := GenomeAtlas.coordinates A.Model
  obtain ⟨S, hS⟩ := GenomeAtlas.toGenome (M := A.Space) a
  obtain ⟨L, F, _, m, hL, _, _, hm, _, hr⟩ := GenomeCurvature.comparison a S hS
  obtain ⟨R, hR⟩ := hr A.metric A.connection A.leviCivita
  let n := Module.finrank ℝ A.Model
  let E := EuclideanSpace ℝ (Fin n)
  let b := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  have hflat : ∀ p, (riemannianCurvatureValue (m A.metric)).val p = 0 := by
    intro p
    apply LinearMap.ext fun x => LinearMap.ext fun y => LinearMap.ext fun z => ?_
    have h := hR.curvature p ((L p).symm x) ((L p).symm y) ((L p).symm z)
    have he := hR.unique A.curvature A.represents
    simpa only [← he, hz, LinearMap.zero_apply, map_zero, LinearEquiv.apply_symm_apply] using h.symm
  obtain ⟨K⟩ := ParallelCurvatureIsometry.flat (m A.metric)
    ((LengthDistance.complete_iff hS L hL A.metric (m A.metric) (hm A.metric)).mp hc) hflat
  have hT := euclidean_matches n
  have hsm := (GenomeAtlas.smoothMaps hS hT K.homeomorph).1.mpr K.smooth
  have hsi := (GenomeAtlas.smoothMaps hT hS K.homeomorph.symm).1.mpr K.smooth_inverse
  let f : A.Space ≃ₘ^∞⟮I A, 𝓘(ℝ, E)⟯ E := ⟨K.homeomorph.toEquiv, hsm, hsi⟩
  obtain ⟨J, hJ, hchart⟩ := GenomeTangent.fiberComparison b (euclideanManifold n) hT
  have hcoord (p : E) (x : TangentSpace 𝓘(ℝ, E) p) :
      euclideanCoordinates n p (J p x) = tangentSpaceCastModel 𝓘(ℝ, E) p x := by
    let c := OpenPartialHomeomorph.refl E
    have hcm : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ E := IsManifold.chart_mem_maximalAtlas p
    let C := (P202.MetricData.tangentStructure
      (euclideanManifold n)).fiberCoordinates
    let D := C.equiv (euclideanChart n) (euclideanChart_mem n) p (by simp)
    have hD := C.isCoordinates (euclideanChart n) (euclideanChart_mem n) p (by simp)
    have he := hchart c hcm p (by simp [c]) D hD x
    change (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm (D (J p x)) = _
    rw [he]
    change (b.symm (b (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) id p x))) = _
    rw [mfderiv_id]
    exact b.symm_apply_apply x
  have hd (p : A.Space) (x : TangentSpace (I A) p) :
      K.linear p (L p x) = J (f p) (mfderiv (I A) 𝓘(ℝ, E) f p x) := by
    apply Subtype.ext
    ext g
    obtain ⟨r, _, hrg⟩ := (SmoothManifolds.mem_smoothGermAlgebra_iff
      (euclideanManifold n) (f p) g.val).mp g.property
    let k := P202.Geometry.KillingHopf.Transport.smoothGermPullback
      S (euclideanManifold n) K.homeomorph K.smooth p g
    have hk := (P202.Geometry.KillingHopf.Transport.smoothGermPullback_rep
      S (euclideanManifold n) K.homeomorph K.smooth p g r hrg.symm).symm
    exact (K.differential p (L p x) g k r hrg.symm hk).trans
      ((hL p x k _ hk).trans ((mfderiv_comp_apply p (mdifferentiableAt_rep hT g r hrg.symm)
        (f.mdifferentiable (by simp) p) x).trans (hJ (f p) _ g r hrg.symm).symm))
  refine ⟨n, f, fun p x y => ?_⟩
  rw [← hm A.metric p x y, ← K.preserves p (L p x) (L p y),
    euclideanMetric_standard, hd, hd]
  change inner ℝ (euclideanCoordinates n (f p) _) (euclideanCoordinates n (f p) _) = _
  rw [hcoord, hcoord]

private noncomputable def GeoIso.refl (A : Geometry.{u,0}) : GeoIso A A := by
  refine ⟨Diffeomorph.refl (I A) A.Space ∞, ?_⟩
  funext p
  ext x y
  change A.metric.inner p (mfderiv (I A) (I A) id p x) (mfderiv (I A) (I A) id p y) = _
  simp

private noncomputable def GeoIso.symm {A B : Geometry.{u,0}} (f : GeoIso A B) : GeoIso B A := by
  refine ⟨f.val.symm, ?_⟩
  funext p
  ext x y
  have h := differential_inverse f.val.symm p
  have hx := congrArg (fun D : B.Model →L[ℝ] B.Model => D x) h
  have hy := congrArg (fun D : B.Model →L[ℝ] B.Model => D y) h
  exact ((pairing f (f.val.symm p) _ _).symm.trans (by
    change B.metric.inner (f.val (f.val.symm p)) _ _ = _
    change (mfderiv (I A) (I B) f.val (f.val.symm p))
      (mfderiv (I B) (I A) f.val.symm p x) = x at hx
    change (mfderiv (I A) (I B) f.val (f.val.symm p))
      (mfderiv (I B) (I A) f.val.symm p y) = y at hy
    exact congrArg₂ (B.metric.inner (f.val (f.val.symm p)) · ·) hx hy |>.trans
      (congrArg (fun q => B.metric.inner q x y) (f.val.apply_symm_apply p))))

private noncomputable def GeoIso.prod {A B C D : Geometry.{u,0}}
    (f : GeoIso A C) (g : GeoIso B D) : GeoIso (productGeometry A B) (productGeometry C D) := by
  let d : (A.Space × B.Space) ≃ₘ^∞⟮(I A).prod (I B), (I C).prod (I D)⟯
      (C.Space × D.Space) :=
    ⟨f.val.toEquiv.prodCongr g.val.toEquiv,
      (f.val.contMDiff.comp contMDiff_fst).prodMk (g.val.contMDiff.comp contMDiff_snd),
      (f.val.symm.contMDiff.comp contMDiff_fst).prodMk
        (g.val.symm.contMDiff.comp contMDiff_snd)⟩
  let q := changeDiffeomorph modelWithCornersSelf_prod.symm modelWithCornersSelf_prod.symm d
  refine ⟨q, ?_⟩
  funext p
  ext x y
  change (productGeometry C D).metric.inner (Prod.map f.val g.val p)
    (mfderiv 𝓘(ℝ, A.Model × B.Model) 𝓘(ℝ, C.Model × D.Model) (Prod.map f.val g.val) p x)
    (mfderiv 𝓘(ℝ, A.Model × B.Model) 𝓘(ℝ, C.Model × D.Model) (Prod.map f.val g.val) p y) = _
  erw [mfderiv_change_model modelWithCornersSelf_prod modelWithCornersSelf_prod, mfderiv_prodMap (f.val.mdifferentiable (by simp) p.1) (g.val.mdifferentiable (by simp) p.2),
    productGeometry_sum, productGeometry_sum]
  exact congrArg₂ (· + ·) (pairing f p.1 x.1 y.1) (pairing g p.2 x.2 y.2)

private noncomputable def productComm (A B : Geometry.{u,0}) : GeoIso (productGeometry A B) (productGeometry B A) := by
  let f := changeDiffeomorph modelWithCornersSelf_prod.symm modelWithCornersSelf_prod.symm
    (Diffeomorph.prodComm (I A) (I B) A.Space B.Space ∞)
  refine ⟨f, ?_⟩
  funext p
  ext x y
  change (productGeometry B A).metric.inner (p.2, p.1)
    (mfderiv 𝓘(ℝ, A.Model × B.Model) 𝓘(ℝ, B.Model × A.Model) (fun z : A.Space × B.Space => (z.2,z.1)) p x)
    (mfderiv 𝓘(ℝ, A.Model × B.Model) 𝓘(ℝ, B.Model × A.Model) (fun z : A.Space × B.Space => (z.2,z.1)) p y) = _
  erw [mfderiv_change_model modelWithCornersSelf_prod modelWithCornersSelf_prod, mfderiv_prodMk mdifferentiableAt_snd mdifferentiableAt_fst, mfderiv_fst, mfderiv_snd,
    productGeometry_sum, productGeometry_sum]
  exact add_comm _ _

private noncomputable def productAssoc (A B C : Geometry.{u,0}) :
    GeoIso (productGeometry (productGeometry A B) C) (productGeometry A (productGeometry B C)) := by
  let d : ((A.Space × B.Space) × C.Space) ≃ₘ^∞⟮((I A).prod (I B)).prod (I C),
      (I A).prod ((I B).prod (I C))⟯ (A.Space × (B.Space × C.Space)) :=
    ⟨Equiv.prodAssoc _ _ _,
      (contMDiff_fst.comp contMDiff_fst).prodMk
        ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd),
      (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
        (contMDiff_snd.comp contMDiff_snd)⟩
  let f := changeDiffeomorph
    (show (((I A).prod (I B)).prod (I C)) = 𝓘(ℝ, (A.Model × B.Model) × C.Model) by
      simp only [modelWithCornersSelf_prod, I])
    (show ((I A).prod ((I B).prod (I C))) = 𝓘(ℝ, A.Model × (B.Model × C.Model)) by
      simp only [modelWithCornersSelf_prod, I])
    d
  refine ⟨f, ?_⟩
  funext p
  ext x y
  have da := mdifferentiableAt_fst (I := (I A).prod (I B)) (I' := I C) (x := p)
  have db := mdifferentiableAt_snd (I := (I A).prod (I B)) (I' := I C) (x := p)
  have d1 := (mdifferentiableAt_fst (I := I A) (I' := I B) (x := p.1)).comp p da
  have d2 := (mdifferentiableAt_snd (I := I A) (I' := I B) (x := p.1)).comp p da
  have hd : ∀ x : (A.Model × B.Model) × C.Model,
      mfderiv (I (productGeometry (productGeometry A B) C)) (I (productGeometry A (productGeometry B C))) f p x =
        (x.1.1, x.1.2, x.2) := by
    intro x
    change mfderiv 𝓘(ℝ, (A.Model × B.Model) × C.Model) 𝓘(ℝ, A.Model × (B.Model × C.Model))
      (fun z : (A.Space × B.Space) × C.Space => ((Prod.fst ∘ Prod.fst) z,
        (Prod.snd ∘ Prod.fst) z, z.2)) p x = _
    have e1 : 𝓘(ℝ, (A.Model × B.Model) × C.Model) = ((I A).prod (I B)).prod (I C) := by
      simp only [I, modelWithCornersSelf_prod]
    have e2 : 𝓘(ℝ, A.Model × (B.Model × C.Model)) = (I A).prod ((I B).prod (I C)) := by
      simp only [I, modelWithCornersSelf_prod]
    erw [mfderiv_change_model e1 e2, mfderiv_prodMk d1 (d2.prodMk db), mfderiv_prodMk d2 db,
      mfderiv_comp p mdifferentiableAt_fst da, mfderiv_comp p mdifferentiableAt_snd da,
      mfderiv_fst, mfderiv_fst, mfderiv_snd, mfderiv_snd]
    rfl
  change (productGeometry A (productGeometry B C)).metric.inner (f p) _ _ = _
  erw [hd, hd, productGeometry_sum, productGeometry_sum, productGeometry_sum, productGeometry_sum]
  exact (add_assoc _ _ _).symm

private noncomputable def regroup (A B C D : Geometry.{u,0}) :
    GeoIso (productGeometry (productGeometry A C) (productGeometry B D)) (productGeometry (productGeometry A B) (productGeometry C D)) :=
  (productAssoc A C (productGeometry B D)).trans <|
    (GeoIso.prod (GeoIso.refl A) <|
      (productAssoc C B D).symm.trans <|
        (GeoIso.prod (productComm C B) (GeoIso.refl D)).trans (productAssoc B C D)).trans <|
    (productAssoc A B (productGeometry C D)).symm

private noncomputable def removePoint (A B : Geometry.{u,0})
    [Unique B.Space] [Subsingleton B.Model] : GeoIso (productGeometry A B) A := by
  let f : (A.Space × B.Space) ≃ₘ^∞⟮(I A).prod (I B), I A⟯ A.Space :=
    ⟨⟨Prod.fst, fun a => (a, default), fun p => Prod.ext rfl (Subsingleton.elim _ _), fun _ => rfl⟩,
      contMDiff_fst, contMDiff_id.prodMk contMDiff_const⟩
  refine ⟨changeDiffeomorph modelWithCornersSelf_prod.symm rfl f, ?_⟩
  funext p
  ext x y
  change A.metric.inner p.1
    (mfderiv 𝓘(ℝ, A.Model × B.Model) (I A) Prod.fst p x)
    (mfderiv 𝓘(ℝ, A.Model × B.Model) (I A) Prod.fst p y) = _
  erw [mfderiv_change_model modelWithCornersSelf_prod rfl, mfderiv_fst, productGeometry_sum]
  have hx : x.2 = 0 := Subsingleton.elim _ _
  rw [hx, map_zero, zero_apply, add_zero]
  rfl

private abbrev PointModel := Fin 0 → ℝ

private noncomputable abbrev pointGeometry : Geometry.{u,0} := by
  letI : ChartedSpace PointModel PUnit.{u+1} := ChartedSpace.ofDiscreteTopology
  letI : IsManifold 𝓘(ℝ, PointModel) ∞ PUnit.{u+1} := IsManifold.of_discreteTopology _
  refine geometryOfMetric (E := PointModel) (M := PUnit.{u+1}) ⟨fun _ => 0, fun _ _ _ => rfl, ?_, ?_⟩
  · exact fun _ v hn => (hn (Subsingleton.elim (α := PointModel) v 0)).elim
  · intro p
    have hz : TangentBilinearForm.inFrame (I := 𝓘(ℝ, PointModel)) (fun _ : PUnit.{u+1} => 0) p =
        fun _ => (0 : PointModel →L[ℝ] PointModel →L[ℝ] ℝ) := by
      funext q
      ext x y
      rfl
    rw [hz]
    exact
      (contMDiffAt_const (c := (0 : PointModel →L[ℝ] PointModel →L[ℝ] ℝ))
        (I := 𝓘(ℝ, PointModel)) (I' := 𝓘(ℝ, PointModel →L[ℝ] PointModel →L[ℝ] ℝ)) (x := p))

private theorem pointEuclidean : IsEuclidean (pointGeometry.{u}) := by
  let G := pointGeometry.{u}
  letI := G.charts
  let E := EuclideanSpace ℝ (Fin 0)
  let f : G.Space ≃ₘ^∞⟮I G, 𝓘(ℝ, E)⟯ E :=
    ⟨⟨fun _ => 0, fun _ => PUnit.unit, fun _ => Subsingleton.elim _ _,
      fun _ => Subsingleton.elim _ _⟩, contMDiff_const, contMDiff_const⟩
  refine ⟨0, f, fun p x y => ?_⟩
  have hx : x = 0 := Subsingleton.elim (α := PointModel) x 0
  rw [hx]
  simp

open WithLp

private theorem productEuclidean (A B : Geometry.{u,0}) (ha : IsEuclidean A) (hb : IsEuclidean B) :
    IsEuclidean (productGeometry A B) := by
  obtain ⟨k, f, hf⟩ := ha
  obtain ⟨l, g, hg⟩ := hb
  let X := EuclideanSpace ℝ (Fin k)
  let Y := EuclideanSpace ℝ (Fin l)
  let V := WithLp 2 (X × Y)
  let d := Module.finrank ℝ V
  let e := (stdOrthonormalBasis ℝ V).repr
  let L := (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.trans e.toContinuousLinearEquiv
  let T := EuclideanSpace ℝ (Fin d)
  let XY := 𝓘(ℝ, X).prod 𝓘(ℝ, Y)
  let pmap : (A.Space × B.Space) ≃ₘ^∞⟮(I A).prod (I B), XY⟯ (X × Y) :=
    ⟨f.toEquiv.prodCongr g.toEquiv,
      (f.contMDiff.comp contMDiff_fst).prodMk (g.contMDiff.comp contMDiff_snd),
      (f.symm.contMDiff.comp contMDiff_fst).prodMk (g.symm.contMDiff.comp contMDiff_snd)⟩
  let Ld : (X × Y) ≃ₘ^∞⟮XY, 𝓘(ℝ, T)⟯ T := by
    refine ⟨L.toEquiv, ?_, ?_⟩
    · unfold XY
      rw [← modelWithCornersSelf_prod]
      change @ContMDiff ℝ _ (X × Y) _ _ _ _ _ (X × Y) _ (prodChartedSpace X X Y Y)
        T _ _ _ _ _ T _ _ ∞ L
      rw [chartedSpaceSelf_prod]
      exact L.contDiff.contMDiff
    · have a := ((_root_.ContinuousLinearMap.fst ℝ X Y).comp L.symm.toContinuousLinearMap).contDiff.contMDiff (n := ∞)
      have b := ((_root_.ContinuousLinearMap.snd ℝ X Y).comp L.symm.toContinuousLinearMap).contDiff.contMDiff (n := ∞)
      exact a.prodMk b
  let q := changeDiffeomorph modelWithCornersSelf_prod.symm rfl (pmap.trans Ld)
  refine ⟨d, q, ?_⟩
  intro p x y
  rw [productGeometry_sum, hf, hg]
  change _ = inner ℝ (show T from mfderiv 𝓘(ℝ, A.Model × B.Model) 𝓘(ℝ, T)
    (L ∘ Prod.map f g) p x) (show T from mfderiv 𝓘(ℝ, A.Model × B.Model) 𝓘(ℝ, T)
    (L ∘ Prod.map f g) p y)
  have hL (z : X × Y) : mfderiv XY 𝓘(ℝ, T) L z = L.toContinuousLinearMap := by
    unfold XY
    rw [mfderiv_change_model modelWithCornersSelf_prod.symm rfl]
    change @mfderiv ℝ _ (X × Y) _ _ _ _ _ (X × Y) _ (prodChartedSpace X X Y Y)
      T _ _ _ _ _ T _ _ L z = _
    rw [chartedSpaceSelf_prod]
    letI : ChartedSpace (X × Y) (X × Y) := chartedSpaceSelf _
    exact L.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt.mfderiv
  erw [mfderiv_change_model modelWithCornersSelf_prod rfl, mfderiv_comp p
    (Ld.mdifferentiable (by simp) (pmap p)) (pmap.mdifferentiable (by simp) p),
    hL, mfderiv_prodMap (f.mdifferentiable (by simp) p.1) (g.mdifferentiable (by simp) p.2)]
  change _ = inner ℝ (e _) (e _)
  rw [e.inner_map_map, WithLp.prod_inner_apply]
  rfl

-- A block with no nonflat factors is represented by a point with zero tangent space.
private def NonflatBlock (B : Geometry.{u,0}) (bs : List Geometry.{u,0}) : Prop :=
  Factors B bs ∨ bs = [] ∧ Nonempty B.Space ∧ Subsingleton B.Space ∧ Subsingleton B.Model

private theorem combineBlocks (B C : Geometry.{u,0}) {bs cs : List Geometry.{u,0}}
    (hb : NonflatBlock B bs) (hc : NonflatBlock C cs) :
    ∃ D, NonflatBlock D (bs ++ cs) ∧ Nonempty (GeoIso D (productGeometry B C)) := by
  rcases hb with hb | ⟨rfl, hn, hs, hm⟩
  · rcases hc with hc | ⟨rfl, hn, hs, hm⟩
    · refine ⟨productGeometry B C, Or.inl ?_, ⟨GeoIso.refl _⟩⟩
      exact Factors.pair hb hc (productGeometry_sum B C)
    · letI : Unique C.Space := ⟨⟨Classical.choice hn⟩, fun _ => Subsingleton.elim _ _⟩
      exact ⟨B, Or.inl (by simpa using hb), ⟨(removePoint B C).symm⟩⟩
  · letI : Unique B.Space := ⟨⟨Classical.choice hn⟩, fun _ => Subsingleton.elim _ _⟩
    exact ⟨C, hc, ⟨((productComm B C).trans (removePoint C B)).symm⟩⟩

private theorem no_holonomy_split_irreducible (A : Geometry)
    (hn : ∃ p, A.curvature.val p ≠ 0)
    (hs : ¬ ∃ p U, U ≠ ⊥ ∧ U ≠ ⊤ ∧
      HolonomyInvariantValue A.metric A.connection A.leviCivita p U) :
    ∀ p, HolonomyIrreducibleAtValue A.metric A.connection A.leviCivita p := by
  have hp : 0 < Module.finrank ℝ A.Model := by
    by_contra! h
    letI : Subsingleton A.Model := Module.finrank_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    obtain ⟨p, hp⟩ := hn
    apply hp
    ext x y z
    exact Subsingleton.elim (α := A.Model) _ _
  intro p
  refine ⟨hp, fun U hU => ?_⟩
  by_contra! hab
  exact hs ⟨p, U, hab.1, hab.2, hU⟩

private def HasDecomposition (A : Geometry.{u,0}) : Prop :=
  ∃ (F N : Geometry.{u,0}) (as : List Geometry.{u,0}),
    IsEuclidean F ∧ NonflatBlock N as ∧ (∀ B ∈ as, IsNonflatFactor B) ∧
    Nonempty (GeoIso (productGeometry F N) A)

-- Keep the Euclidean factor separate throughout the induction so that all flat
-- factors contribute to a single Euclidean space.
private theorem decomposition_of_parallel (A : Geometry.{u,0}) [SimplyConnectedSpace A.Space]
    (hc : completeDef A.metric) (hp : A.Parallel) : HasDecomposition A := by
  classical
  let P (d : ℕ) := ∀ B : Geometry.{u,0}, Module.finrank ℝ B.Model = d →
    ∀ [SimplyConnectedSpace B.Space], completeDef B.metric → B.Parallel → HasDecomposition B
  suffices h : ∀ d, P d from h _ A rfl hc hp
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro B hd sc hB hpar
    by_cases hz : ∀ p, B.curvature.val p = 0
    · exact ⟨B, pointGeometry, [], flat_isEuclidean B hB hz,
        Or.inr ⟨rfl, ⟨PUnit.unit⟩, inferInstance, inferInstance⟩,
        by simp, ⟨removePoint B pointGeometry⟩⟩
    by_cases hs : ∃ p U, U ≠ ⊥ ∧ U ≠ ⊤ ∧
        HolonomyInvariantValue B.metric B.connection B.leviCivita p U
    · obtain ⟨p, U, hU0, hU1, hU⟩ := hs
      obtain ⟨C, D, hCdim, hDdim, hCsc, hDsc, hC, hD, hCp, hDp, ⟨f⟩⟩ :=
        split_of_invariant B hB hpar p U hU0 hU1 hU
      letI := hCsc
      letI := hDsc
      obtain ⟨F, N, as, hF, hN, ha, ⟨g⟩⟩ := ih _ (hCdim.trans_eq hd) C rfl hC hCp
      obtain ⟨G, Q, bs, hG, hQ, hb, ⟨k⟩⟩ := ih _ (hDdim.trans_eq hd) D rfl hD hDp
      obtain ⟨W, hW, ⟨j⟩⟩ := combineBlocks N Q hN hQ
      refine ⟨productGeometry F G, W, as ++ bs, productEuclidean F G hF hG, hW, ?_, ?_⟩
      · intro T ht
        exact (List.mem_append.mp ht).elim (ha T) (hb T)
      · exact ⟨(GeoIso.prod (GeoIso.refl (productGeometry F G)) j).trans <|
          (regroup F N G Q).trans <| (GeoIso.prod g k).trans f⟩
    · haveI : ConnectedSpace B.Space := inferInstance
      have hnf : IsNonflatFactor B :=
        ⟨inferInstance, sc, hB, symmetry_of_parallel B hB hpar,
          not_forall.mp hz, B.leviCivita, no_holonomy_split_irreducible B (not_forall.mp hz) hs⟩
      refine ⟨pointGeometry, B, [B], pointEuclidean, Or.inl (Factors.single B), ?_, ?_⟩
      · simpa using hnf
      · exact ⟨(productComm pointGeometry B).trans (removePoint B pointGeometry)⟩

theorem decomposition : decompositionType.{u,v} := by
  intro E M _ _ _ _ _ _ _ _ _ _ g hs
  let A := geometryOfMetric g
  obtain ⟨B, _, hsc, ⟨i⟩⟩ := normal_model A
  letI := hsc (show SimplyConnectedSpace M from inferInstance)
  letI : ConnectedSpace B.Space := inferInstance
  have hB := symmetric_of_isometry i hs
  obtain ⟨F, N, as, hF, hN, ha, ⟨f⟩⟩ :=
    decomposition_of_parallel B (SymmetricComplete.complete hB) (parallel_of_symmetry B hB)
  rcases hN with hN | ⟨rfl, hn, hs, hm⟩
  · let P := productGeometry F N
    let e := f.trans i
    refine ⟨P, F, as, e.val, ?_, hF, ha, e.property⟩
    exact Factors.pair (Factors.single F) hN (productGeometry_sum F N)
  · letI : Unique N.Space := ⟨⟨Classical.choice hn⟩, fun _ => Subsingleton.elim _ _⟩
    let e := ((removePoint F N).symm.trans f).trans i
    exact ⟨F, F, [], e.val, Factors.single F, hF, ha, e.property⟩

theorem decomposition_halfSpace : decompositionHalfSpaceType.{u} := by
  intro n _ M _ _ _ _ _ _ _ g hs
  obtain ⟨c, hc, h, e, _, hh, _⟩ :=
    SymmetricComplete.complete_boundarylessPresentation hs
  letI := c
  letI := hc
  obtain ⟨P, F, as, f, hP, hF, hAs, hf⟩ := decomposition h hh
  refine ⟨P, F, as, f.trans e.val, hP, hF, hAs, ?_⟩
  funext p
  ext x y
  change g.inner (e.val (f p))
    (mfderiv (I P) (𝓡∂ n) (e.val ∘ f) p x)
    (mfderiv (I P) (𝓡∂ n) (e.val ∘ f) p y) = _
  rw [mfderiv_comp p (e.val.mdifferentiable (by simp) (f p))
    (f.mdifferentiable (by simp) p)]
  exact (congrArg (fun B => B (f p) (mfderiv (I P) (𝓡 n) f p x)
    (mfderiv (I P) (𝓡 n) f p y)) e.property).trans
    (congrArg (fun B => B p x y) hf)

end

end GeoEleven.SymmetricProduct
