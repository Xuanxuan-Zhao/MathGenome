import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SignedFundamental
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.FundamentalIntegration
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.DeRhamCompare
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DeRhamSquare
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.DeRhamBridge
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Integration
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.CupProduct

noncomputable section
open CategoryTheory P202Specs.SingularChains P202Specs.AlexanderWhitney
open P202.SingularChains
namespace IndexGeometry.GEO12.DeRhamCompare
open TOP05.ProductSpec
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 600000
variable {K : Type} [RCLike K] {X Y : TopCat.{0}} {p q : ℕ}

abbrev KC (K : Type) [RCLike K] (X : TopCat.{0}) (q : ℕ) :=
  P202Specs.CupProduct.Cochain K X q

/-- Restrict scalars on the simplex basis, with inverse given by K-linear extension. -/
def restrictIntegral (K : Type) [RCLike K] (X : TopCat.{0}) (q : ℕ) :
    KC K X q ≃ₗ[K] Co X q K :=
  (Finsupp.llift K K K (Simplex X q)).symm.trans (Finsupp.llift K ℤ K _)

@[simp] theorem restrict_single (a : KC K X q) (s : Simplex X q) :
    restrictIntegral K X q a (Finsupp.single s 1) = a (Finsupp.single s 1) := by
  simp [restrictIntegral]

theorem co_ext {a b : Co X q K}
    (h : ∀ s, a (Finsupp.single s 1) = b (Finsupp.single s 1)) : a = b := by
  apply (Finsupp.llift K ℤ K (Simplex X q)).symm.injective
  exact funext h

theorem restrict_delta (a : KC K X q) :
    restrictIntegral K X (q+1) (P202Specs.CupProduct.delta K X q a) =
      d (restrictIntegral K X q a) := by
  apply co_ext
  intro s
  rw [restrict_single]
  change a (boundary K K X q (Finsupp.single s 1)) =
    restrictIntegral K X q a (boundary ℤ ℤ X q (Finsupp.single s 1))
  rw [boundary_single, boundary_single]
  simp only [map_sum, map_zsmul, restrict_single]

theorem restrict_pullback (f : X ⟶ Y) (a : KC K Y q) :
    restrictIntegral K X q (P202Specs.CupProduct.pullback K f q a) =
      pull f (restrictIntegral K Y q a) := by
  apply co_ext
  intro s
  rw [restrict_single]
  change a (((chainMap K K f).f q).hom (Finsupp.single s 1)) =
    restrictIntegral K Y q a (((chainMap ℤ ℤ f).f q).hom (Finsupp.single s 1))
  rw [chainMap_single, chainMap_single, restrict_single]

theorem restrict_cup (a : KC K X p) (b : KC K X q) :
    restrictIntegral K X (p+q) (P202Specs.CupProduct.cup K X p q a b) =
      cup (LinearMap.mul ℤ K) rfl (restrictIntegral K X p a) (restrictIntegral K X q b) := by
  apply co_ext
  intro s
  rw [restrict_single, (P202.CupProduct.cochainLaws K).1]
  change _ = TensorProduct.lift (LinearMap.mul ℤ K)
    (TensorProduct.map (restrictIntegral K X p a) (restrictIntegral K X q b)
      (P202Specs.CupProduct.chainDiagonal ℤ X (p+q) (Finsupp.single s 1) ⟨(p,q),rfl⟩))
  rw [P202.CupProduct.chainDiagonal_single, one_smul, TensorProduct.map_tmul,
    TensorProduct.lift.tmul, restrict_single, restrict_single]
  rfl

variable {M : Manifold}
open P202Specs.CohomologyPairs
open P202Specs.CupProduct (cocycleValue delta)
open P202.CupProduct (homologyπ_eq_zero_iff_positive homologyπ_eq_zero_iff_zero
  cocycleValueLinear cocycleValue_injective cocycleValue_delta cycleOfCochain
  cocycleValue_cycleOfCochain)

abbrev Z (K : Type) [RCLike K] (M : Manifold) (q : ℕ) :=
  (ordinaryCochains K K (TopCat.of M)).cycles (q : ℤ)

def representative (M : Manifold) (K : Type) [RCLike K] (q : ℕ) :
    Z K M q →ₗ[K] SC M K q :=
  (restrictIntegral K (TopCat.of M) q).toLinearMap.comp
    (cocycleValueLinear K (TopCat.of M) q)

theorem representative_closed (a : Z K M q) : d (representative M K q a) = 0 := by
  unfold representative
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [← restrict_delta]
  exact (congrArg (restrictIntegral K (TopCat.of M) (q+1))
    (cocycleValue_delta K (TopCat.of M) q a)).trans (map_zero _)

theorem representative_surjective (a : SC M K q) (ha : d a = 0) :
    ∃ z : Z K M q, representative M K q z = a := by
  let e := restrictIntegral K (TopCat.of M) q
  have hz : delta K (TopCat.of M) q (e.symm a) = 0 := by
    apply (restrictIntegral K (TopCat.of M) (q+1)).injective
    rw [restrict_delta, map_zero]
    simpa [e] using ha
  refine ⟨cycleOfCochain K (TopCat.of M) q _ hz, ?_⟩
  change e (cocycleValue K (TopCat.of M) q (cycleOfCochain K (TopCat.of M) q _ hz)) = _
  rw [cocycleValue_cycleOfCochain, LinearEquiv.apply_symm_apply]

theorem representative_exact (a : Z K M q) :
    (ordinaryCochains K K (TopCat.of M)).homologyπ (q : ℤ) a = 0 ↔
    Coboundary q (representative M K q a) := by
  cases q with
  | zero =>
    refine (homologyπ_eq_zero_iff_zero K (TopCat.of M) a).trans ?_
    rw [Coboundary]
    constructor
    · rintro rfl
      exact map_zero _
    · intro h
      apply cocycleValue_injective K (TopCat.of M) 0
      apply (restrictIntegral K (TopCat.of M) 0).injective
      exact h.trans (map_zero (representative M K 0)).symm
  | succ n =>
    rw [homologyπ_eq_zero_iff_positive, Coboundary]
    constructor
    · rintro ⟨b,hb⟩
      refine ⟨restrictIntegral K (TopCat.of M) n b, ?_⟩
      rw [← restrict_delta, hb]
      rfl
    · rintro ⟨b,hb⟩
      refine ⟨(restrictIntegral K (TopCat.of M) n).symm b, ?_⟩
      apply (restrictIntegral K (TopCat.of M) (n+1)).injective
      rw [restrict_delta, LinearEquiv.apply_symm_apply]
      exact hb

theorem coboundary_eval {a : SC M K q} (ha : Coboundary q a)
    {z : IC M q} (hz : Cycle q z) : a z = 0 := by
  cases q with
  | zero =>
    rw [Coboundary] at ha
    rw [ha]
    rfl
  | succ n =>
    rw [Coboundary] at ha
    obtain ⟨b,rfl⟩ := ha
    rw [Cycle] at hz
    exact (congrArg b hz).trans (map_zero b)

open Forms
theorem above_dimension (h : M.dim < q) (α : ScalarForm M K q) : α = 0 := by
  funext x
  apply AlternatingMap.ext
  intro v
  apply (α x).map_linearDependent
  intro hv
  have le := hv.fintype_card_le_finrank
  rw [Module.finrank_eq_card_basis (Geometry.basis x), Fintype.card_fin, Fintype.card_fin] at le
  exact h.not_ge le

theorem top_closed (h : Closed M) (α : ScalarForm M K M.dim) (ha : SmoothScalar α) :
    DeRham α 0 := by
  obtain ⟨β,hβ,_⟩ := DeRhamSquare.scalarSquare h α ha
  exact above_dimension (Nat.lt_succ_self _) β ▸ hβ.1

abbrev classOf (a : Z K M q) :=
  (ordinaryCochains K K (TopCat.of M)).homologyπ (q : ℤ) a

theorem classOf_eq (a b : Z K M q) :
    classOf a = classOf b ↔
    Coboundary q (representative M K q a - representative M K q b) := by
  unfold classOf
  rw [← sub_eq_zero, ← map_sub, representative_exact, map_sub]

theorem product_representative
    (r : P202Specs.CupProduct.CohomologyRing K (TopCat.of M)) (a : Z K M p) (b : Z K M q) :
    ∃ c : Z K M (p+q), classOf c = r.product p q (classOf a) (classOf b) ∧
      representative M K (p+q) c =
        cup (LinearMap.mul ℤ K) rfl (representative M K p a) (representative M K q b) := by
  obtain ⟨c,hc,he⟩ := r.represents p q a b
  refine ⟨c,he.symm,?_⟩
  exact (congrArg (restrictIntegral K (TopCat.of M) (p+q)) hc).trans (restrict_cup _ _)

abbrev H (M : Manifold) (K : Type) [RCLike K] (q : ℕ) :=
  P202Specs.CupProduct.H K (TopCat.of M) q

theorem class_surjective : Function.Surjective (classOf (M := M) (K := K) (q := q)) :=
  (ModuleCat.epi_iff_surjective ((ordinaryCochains K K (TopCat.of M)).homologyπ (q : ℤ))).mp
    inferInstance

def liftClass (x : H M K q) : Z K M q := (class_surjective x).choose

theorem class_liftClass (x : H M K q) : classOf (liftClass x) = x :=
  (class_surjective x).choose_spec

/-- A choice of TOP05 cocycle for each P202 class. -/
def realize (x : H M K q) : SC M K q := representative M K q (liftClass x)

theorem realize_closed (x : H M K q) : d (realize x) = 0 :=
  representative_closed _

theorem realize_eq (x y : H M K q) :
    Coboundary q (realize x - realize y) ↔ x = y := by
  unfold realize
  rw [← classOf_eq, class_liftClass, class_liftClass]

theorem realize_onto (a : SC M K q) (ha : d a = 0) :
    ∃ x : H M K q, Coboundary q (realize x - a) := by
  obtain ⟨z,rfl⟩ := representative_surjective a ha
  exact ⟨classOf z, (classOf_eq _ _).mp (class_liftClass _)⟩

theorem realize_linear (x y : H M K q) (k : K) :
    Coboundary q (realize (k • x + y) - (k • realize x + realize y)) := by
  unfold realize
  rw [← map_smul, ← map_add, ← classOf_eq, class_liftClass]
  have hx := class_liftClass x
  have hy := class_liftClass y
  unfold classOf at *
  rw [map_add, map_smul, hx, hy]

theorem realize_product (r : P202Specs.CupProduct.CohomologyRing K (TopCat.of M))
    (x : H M K p) (y : H M K q) :
    Coboundary (p+q) (realize (r.product p q x y) -
      cup (LinearMap.mul ℤ K) rfl (realize x) (realize y)) := by
  obtain ⟨c,he,hc⟩ := product_representative r (liftClass x) (liftClass y)
  unfold realize
  rw [← hc, ← classOf_eq, class_liftClass, he, class_liftClass, class_liftClass]

theorem realize_pullback {N : Manifold} (f : TopCat.of M ⟶ TopCat.of N) (x : H N K q) :
    Coboundary q (realize (M := M) (P202Specs.CupProduct.hPullback K f q x) -
      pull f (realize x)) := by
  let a : Z K M q := HomologicalComplex.cyclesMap
    ((ordinaryCochainFunctor K K).map f.op) (q : ℤ) (liftClass x)
  have ha : representative M K q a = pull f (realize x) :=
    (congrArg (restrictIntegral K (TopCat.of M) q)
      (P202.CupProduct.cocycleValue_pullback K f q (liftClass x))).trans (restrict_pullback _ _)
  rw [← ha, realize, ← classOf_eq, class_liftClass]
  exact (congrArg (P202Specs.CupProduct.hPullback K f q) (class_liftClass x).symm).trans
    (P202.CupProduct.hPullback_homologyπ K f q (liftClass x))

section Intrinsic
open Specs.Geo0702.Euler.ExteriorCalculus
open Specs.Geo0702.Euler.DeRhamBridge (comparisonValue singularRing)
open Geo0702.Euler.DeRhamBridge (wedgeCup naturality)
open P202Specs.DeRhamComparison (IsIntegrationClass)
open P202Specs.SmoothSingularComparison (underlyingMap)

abbrev DR (M : Manifold) (q : ℕ) := deRhamValue M.presentation (q : ℤ)

/-- The intrinsic de Rham comparison, represented on project integral chains. -/
def intrinsic (M : Manifold) (q : ℕ) (x : DR M q) : SC M ℝ q :=
  realize (M := M) (comparisonValue M.presentation q x)

theorem intrinsic_closed (x : DR M q) : d (intrinsic M q x) = 0 :=
  realize_closed _

theorem intrinsic_eq (x y : DR M q) :
    Coboundary q (intrinsic M q x - intrinsic M q y) ↔ x = y :=
  (realize_eq _ _).trans (comparisonValue M.presentation q).injective.eq_iff

theorem intrinsic_onto (a : SC M ℝ q) (ha : d a = 0) :
    ∃ x : DR M q, Coboundary q (intrinsic M q x - a) := by
  obtain ⟨b,hb⟩ := realize_onto a ha
  obtain ⟨x,rfl⟩ := (comparisonValue M.presentation q).surjective b
  exact ⟨x,hb⟩

theorem intrinsic_linear (x y : DR M q) (k : ℝ) :
    Coboundary q (intrinsic M q (k • x + y) - (k • intrinsic M q x + intrinsic M q y)) := by
  unfold intrinsic
  rw [map_add, map_smul]
  exact realize_linear _ _ _

theorem intrinsic_product (x : DR M p) (y : DR M q) :
    Coboundary (p+q) (intrinsic M (p+q)
      ((deRhamAlgebraValue M.presentation).val.mul (.ofNat p) (.ofNat q) x y) -
      cup (LinearMap.mul ℤ ℝ) rfl (intrinsic M p x) (intrinsic M q y)) := by
  unfold intrinsic
  rw [wedgeCup M.presentation p q x y]
  exact realize_product (singularRing (TopCat.of M)) _ _

theorem intrinsic_natural {N : Manifold} (f : M → N)
    (hf : SmoothManifolds.MapData.IsSmoothMap M.presentation N.presentation f)
    (x : DR N q) :
    Coboundary q (intrinsic M q (deRhamPullbackValue f hf (q : ℤ) x) -
      pull (underlyingMap M.presentation N.presentation f hf) (intrinsic N q x)) := by
  unfold intrinsic
  rw [naturality f hf q x]
  exact realize_pullback (M := M) (N := N) _ _

open SmoothManifolds Atlas Set
open private cb cbSmooth E from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Integration
attribute [local irreducible] SmoothManifolds.TangentData.smoothGermAlgebra
  SmoothManifolds.TangentData.pointDerivations
set_option maxHeartbeats 1200000

abbrev SF (M : Manifold) (q : ℕ) := smoothFormValue M.presentation q

def readsAs (w : ExteriorData.Field M.presentation q) (α : ScalarForm M ℝ q) : Prop :=
  ∀ x v, ExteriorData.evaluate (TangentData.TangentSpace M.presentation x) q (w x)
    (fun i => tangentEquiv M x (v i)) = α x v

theorem readsAs_unique {w u : ExteriorData.Field M.presentation q} {α : ScalarForm M ℝ q}
    (hw : readsAs w α) (hu : readsAs u α) : w = u := by
  funext x
  apply (Geo06.DifferentialForms.fiber_evaluation_bijective (cotangentValue M.presentation) x q).1
  apply AlternatingMap.ext
  intro v
  simpa using (hw x (fun i => (tangentEquiv M x).symm (v i))).trans
    (hu x (fun i => (tangentEquiv M x).symm (v i))).symm

theorem readsAs_smooth {w : ExteriorData.Field M.presentation q} {α : ScalarForm M ℝ q}
    (hw : readsAs w α) (ha : SmoothScalar α) :
    w ∈ (canonicalCalculusValue M.presentation).val.forms q := by
  apply ((canonicalCalculusValue M.presentation).val.mem_forms q w).mpr
  apply (Geo06.DifferentialForms.smooth_iff_regular _ _ _ _).mpr
  intro c hc
  apply (ExteriorDerivativeResults.locallySmoothAlong_chart_iff c hc _).mpr
  intro p
  apply FrameData.VectorSmoothAt.pi
  intro I
  let C := cotangentValue M.presentation
  let J := C.tangent.fiberCoordinates
  let j := powersetCard.ofFinEmbEquiv.symm I
  let g := fun x => α x (fun i => cb J c hc x (j i))
  have hg : ScalarOn M c.source g :=
    ha _ c.open_source (fun i x => cb J c hc x (j i)) (fun i => cbSmooth J c hc (j i))
  have he : (fun y : c.source => ExteriorData.coefficients C q c hc w y I) =
      (fun y : c.source => g y.val) := by
    funext y
    rw [Geo06.DifferentialForms.coefficients_evaluate]
    refine Eq.trans ?_ (hw y.val (fun i => cb J c hc y.val (j i)))
    simp only [cb,dite_eq_left y.property,Module.Basis.map_apply,E,LinearEquiv.symm_trans_apply,
      LinearEquiv.apply_symm_apply,j,J,Pi.basisFun_apply]
  rw [he]
  exact ExteriorDerivativeResults.vectorSmoothAt_restrict _ _ c.open_source g p
    ((scalarContDiffAt_iff _ _ _ _).mp
      ((Support.AtlasComparison.scalars M _ c.open_source g).mp hg p.val p.property))

theorem transport_exists (α : ScalarForm M ℝ q) (ha : SmoothScalar α) :
    ∃ w : SF M q, readsAs w.val α ∧
      ∀ β, DeRham α β → readsAs (exteriorDerivativeValue M.presentation q w).val β := by
  let C := cotangentValue M.presentation
  let A := (canonicalCalculusValue M.presentation).val
  obtain ⟨w,_,_,hw,hd⟩ := Support.Integration.formTransport M C q ℝ
    (ContinuousLinearMap.id ℝ ℝ) α ha
  have he : readsAs w α := by
    intro x v
    simpa using hw x (fun i => tangentEquiv M x (v i))
  have hmem := readsAs_smooth he ha
  refine ⟨⟨w,hmem⟩,he,?_⟩
  intro β hβ x v
  rw [hβ.2.2 x v]
  exact hd (A.D q w) (A.coordinates q w ((A.mem_forms q w).mp hmem)) x v

def transport (α : ScalarForm M ℝ q) (ha : SmoothScalar α) : SF M q :=
  (transport_exists α ha).choose

theorem transport_eval (α : ScalarForm M ℝ q) (ha : SmoothScalar α) :
    readsAs (transport α ha).val α := (transport_exists α ha).choose_spec.1

theorem transport_d {α : ScalarForm M ℝ q} {β : ScalarForm M ℝ (q+1)}
    (h : DeRham α β) :
    exteriorDerivativeValue M.presentation q (transport α h.1) = transport β h.2.1 := by
  apply Subtype.ext
  exact readsAs_unique ((transport_exists α h.1).choose_spec.2 β h) (transport_eval β h.2.1)

theorem transport_zero (ha : SmoothScalar (0 : ScalarForm M ℝ q)) :
    transport 0 ha = 0 := by
  apply Subtype.ext
  apply readsAs_unique (transport_eval _ ha)
  intro x v
  change ExteriorData.evaluate _ _ 0 _ = _
  rw [map_zero]
  rfl

def closedTransport (α : ScalarForm M ℝ q) (ha : DeRham α 0) :
    (canonicalCalculusValue M.presentation).val.closed q :=
  ⟨transport α ha.1, (transport_d ha).trans (transport_zero _)⟩

open scoped Classical in
def realComparison : Family ℝ := fun M _ q α =>
  if h : DeRham α 0 then
    intrinsic M q (deRhamClassValue M.presentation q (closedTransport α h))
  else 0

theorem real_cocycle (h : Closed M) (α : ScalarForm M ℝ q) (ha : DeRham α 0) :
    d (realComparison M h q α) = 0 := by
  unfold realComparison
  rw [dite_eq_left ha]
  exact intrinsic_closed _

open private compEq evaluateCoefficients from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Integration
open scoped _root_.Manifold ContDiff Topology
open Geometry

def fromIntrinsic (w : SF M q) : ScalarForm M ℝ q :=
  fun x => (ExteriorData.evaluate _ q (w.val x)).compLinearMap (tangentEquiv M x).toLinearMap

theorem fromIntrinsic_eval (w : SF M q) : readsAs w.val (fromIntrinsic w) := fun _ _ => rfl

theorem fromIntrinsic_smooth (w : SF M q) : SmoothScalar (fromIntrinsic w) := by
  let C := cotangentValue M.presentation
  let A := (canonicalCalculusValue M.presentation).val
  have hr := (Geo06.DifferentialForms.smooth_iff_regular C q (formBundleValue M.presentation q)
    w.val).mp ((A.mem_forms q w.val).mp w.property)
  intro U hu X hX x hx
  let c := chart M x
  have hc := M.compatible (chart_mem_atlas _ x)
  have hx' : x ∈ c.source := mem_chart_source _ _
  obtain ⟨V,ho,hv,F,hF,he⟩ := hr c hc ⟨x,hx'⟩
  let e := ExteriorDerivativeResults.Euclidean.coefficientAlternatingEquiv M.dim q
  have hf : ContDiffAt ℝ ∞ (fun t => e (F t)) (extChartAt M.model x x) := by
    rw [show extChartAt M.model x x = (c x).val from M.inclusion _]
    exact
      e.contDiff.contDiffAt.comp _ (hF.contDiffAt (ho.mem_nhds hv))
  have ht : ContMDiffAt M.model 𝓘(ℝ, Geometry.Model M) ∞ (extChartAt M.model x) x :=
    contMDiffAt_extChartAt' (mem_chart_source _ _)
  have hvec (i : Fin q) : ContMDiffAt M.model 𝓘(ℝ, Geometry.Model M) ∞
      (fun y => components x y (X i y)) x := by
    have h := ht.contMDiffAt_tangentMap (X := (⟨x, X i x⟩ : TangentBundle M.model M))
      (m := ∞) (by simp)
    exact (contMDiff_snd_tangentBundle_modelSpace (Geometry.Model M) 𝓘(ℝ, Geometry.Model M)
      (n := ∞)).contMDiffAt.comp x (h.comp x ((hX i).contMDiffAt (hu.mem_nhds hx)))
  apply ContMDiffAt.contMDiffWithinAt
  apply ((contMDiffAt_iff_contDiffAt.mpr hf).comp x ht).continuousAlternatingMap_apply
    hvec |>.congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hx',
    (continuous_subtype_val.continuousAt.comp (c.continuousAt hx')).preimage_mem_nhds
      (ho.mem_nhds hv)] with y hy hyV
  simp only [Function.comp_apply]
  rw [show extChartAt M.model x y = (c y).val from M.inclusion _]
  change fromIntrinsic w y (fun i => X i y) = e (F (c y).val) (fun i => components x y (X i y))
  rw [he ⟨y,hy⟩ hyV, evaluateCoefficients C w.val c hc ⟨y,hy⟩]
  rw [← fromIntrinsic_eval w y]
  congr 1
  funext i
  exact (LinearEquiv.eq_symm_apply _).mpr (compEq C.tangent.fiberCoordinates x y hy (X i y)).symm

theorem transport_inverse (w : SF M q) :
    transport (fromIntrinsic w) (fromIntrinsic_smooth w) = w := by
  apply Subtype.ext
  exact readsAs_unique (transport_eval _ _) (fromIntrinsic_eval w)

theorem transport_injective {α β : ScalarForm M ℝ q} {ha : SmoothScalar α} {hb : SmoothScalar β}
    (he : transport α ha = transport β hb) : α = β := by
  funext x
  apply AlternatingMap.ext
  intro v
  rw [← transport_eval α ha x v, ← transport_eval β hb x v, he]

theorem fromIntrinsic_d (h : Closed M) (w : SF M q) :
    DeRham (fromIntrinsic w) (fromIntrinsic (exteriorDerivativeValue M.presentation q w)) := by
  obtain ⟨β,hβ,_⟩ := DeRhamSquare.scalarSquare h _ (fromIntrinsic_smooth w)
  have ht := transport_d hβ.1
  rw [transport_inverse] at ht
  have he := transport_injective ((transport_inverse _).trans ht)
  rw [he]
  exact hβ.1

theorem readsAs_sub {α β : ScalarForm M ℝ q} {w u : ExteriorData.Field M.presentation q}
    (hw : readsAs w α) (hu : readsAs u β) : readsAs (w-u) (α-β) := by
  intro x v
  rw [Pi.sub_apply, map_sub]
  exact congrArg₂ (fun a b : ℝ => a - b) (hw x v) (hu x v)

set_option maxHeartbeats 180000

theorem fromIntrinsic_zero : fromIntrinsic (M := M) (q := q) 0 = 0 := by
  have h := readsAs_sub (fromIntrinsic_eval (M := M) (q := q) 0) (fromIntrinsic_eval (M := M) (q := q) 0)
  rw [sub_self, sub_self] at h
  funext x
  apply AlternatingMap.ext
  exact h x

theorem fromIntrinsic_transport (α : ScalarForm M ℝ q) (ha : SmoothScalar α) :
    fromIntrinsic (transport α ha) = α := by
  funext x
  apply AlternatingMap.ext
  exact transport_eval α ha x

theorem fromIntrinsic_sub (w u : SF M q) :
    fromIntrinsic (w-u) = fromIntrinsic w - fromIntrinsic u := by
  funext x
  apply AlternatingMap.ext
  exact readsAs_sub (fromIntrinsic_eval w) (fromIntrinsic_eval u) x

set_option maxHeartbeats 520000

theorem real_apply (h : Closed M) {α : ScalarForm M ℝ q} (ha : DeRham α 0) :
    realComparison M h q α = intrinsic M q (deRhamClassValue M.presentation q (closedTransport α ha)) := by
  unfold realComparison
  rw [dite_eq_left ha]

theorem real_reflects (h : Closed M) {α β : ScalarForm M ℝ q}
    (ha : DeRham α 0) (hb : DeRham β 0) :
    Coboundary q (realComparison M h q α - realComparison M h q β) ↔ Exact q (α - β) := by
  rw [real_apply h ha, real_apply h hb]
  refine (intrinsic_eq _ _).trans ?_
  refine (Submodule.Quotient.eq _).trans ?_
  change transport α ha.1 - transport β hb.1 ∈ (canonicalCalculusValue M.presentation).val.exact q ↔ _
  cases q with
  | zero =>
    change transport α ha.1 - transport β hb.1 = 0 ↔ α - β = 0
    constructor
    · intro hh
      exact sub_eq_zero.mpr (transport_injective (sub_eq_zero.mp hh))
    · intro hh
      have he := sub_eq_zero.mp hh
      subst β
      exact sub_self (transport α ha.1)
  | succ n =>
    change (∃ w : SF M n, exteriorDerivativeValue M.presentation n w = transport α ha.1 - transport β hb.1) ↔ (∃ γ, DeRham γ (α-β))
    constructor
    · rintro ⟨w,hw⟩
      have hd := fromIntrinsic_d h w
      change exteriorDerivativeValue M.presentation n w = _ at hw
      rw [hw, fromIntrinsic_sub, fromIntrinsic_transport, fromIntrinsic_transport] at hd
      exact ⟨_,hd⟩
    · rintro ⟨γ,hγ⟩
      refine ⟨transport γ hγ.1, (transport_d hγ).trans ?_⟩
      apply Subtype.ext
      exact readsAs_unique (transport_eval _ _) (readsAs_sub (transport_eval α ha.1)
        (transport_eval β hb.1))


theorem class_exists (x : DR M q) :
    ∃ w, deRhamClassValue M.presentation q w = x :=
  ((canonicalCalculusValue M.presentation).val.boundaries q).mkQ_surjective x

theorem native_closed (h : Closed M) (w : (canonicalCalculusValue M.presentation).val.closed q) :
    DeRham (fromIntrinsic (M := M) (q := q) w.val) 0 := by
  have ha := fromIntrinsic_d h w.val
  have hz : exteriorDerivativeValue M.presentation q w.val = 0 := w.property
  rw [hz, fromIntrinsic_zero] at ha
  exact ha

theorem native_apply (h : Closed M) (w : (canonicalCalculusValue M.presentation).val.closed q) :
    realComparison M h q (fromIntrinsic w.val) = intrinsic M q (deRhamClassValue M.presentation q w) := by
  have ha := native_closed h w
  have he : closedTransport _ ha = w := Subtype.ext (transport_inverse w.val)
  exact (real_apply h ha).trans (congrArg (fun z => intrinsic M q
    (deRhamClassValue M.presentation q z)) he)

theorem real_onto (h : Closed M) (c : SC M ℝ q) (hc : d c = 0) :
    ∃ α, DeRham α 0 ∧ Coboundary q (realComparison M h q α - c) := by
  obtain ⟨x,hx⟩ := intrinsic_onto c hc
  obtain ⟨w,rfl⟩ := class_exists x
  refine ⟨_,native_closed h w,?_⟩
  rw [native_apply h w]
  exact hx


theorem readsAs_linear {α β : ScalarForm M ℝ q} {w u : ExteriorData.Field M.presentation q}
    (hw : readsAs w α) (hu : readsAs u β) (k : ℝ) : readsAs (k • w + u) (k • α + β) := by
  intro x v
  rw [Pi.add_apply, Pi.smul_apply, map_add, map_smul]
  exact congrArg₂ (fun a b : ℝ => k • a + b) (hw x v) (hu x v)

theorem fromIntrinsic_linear (w u : SF M q) (k : ℝ) :
    fromIntrinsic (k • w + u) = k • fromIntrinsic w + fromIntrinsic u := by
  funext x
  apply AlternatingMap.ext
  exact readsAs_linear (fromIntrinsic_eval w) (fromIntrinsic_eval u) k x


theorem real_linear (h : Closed M) {α β : ScalarForm M ℝ q} (k : ℝ)
    (ha : DeRham α 0) (hb : DeRham β 0) :
    DeRham (k • α + β) 0 ∧ Coboundary q (realComparison M h q (k • α + β) -
      (k • realComparison M h q α + realComparison M h q β)) := by
  let w := k • closedTransport α ha + closedTransport β hb
  have he : fromIntrinsic (M := M) (q := q) w.val = k • α + β := by
    exact (fromIntrinsic_linear (transport α ha.1) (transport β hb.1) k).trans
      (congrArg₂ (fun a b : ScalarForm M ℝ q => k • a + b) (fromIntrinsic_transport α ha.1)
        (fromIntrinsic_transport β hb.1))
  rw [← he]
  refine ⟨native_closed h w,?_⟩
  have hm : deRhamClassValue M.presentation q w =
      k • deRhamClassValue M.presentation q (closedTransport α ha) +
        deRhamClassValue M.presentation q (closedTransport β hb) :=
    (map_add (deRhamClassValue M.presentation q) _ _).trans
      (congrArg (· + deRhamClassValue M.presentation q (closedTransport β hb))
        (map_smul (deRhamClassValue M.presentation q) k (closedTransport α ha)))
  let a := deRhamClassValue M.presentation q (closedTransport α ha)
  let b := deRhamClassValue M.presentation q (closedTransport β hb)
  have e₁ := (native_apply h w).trans (congrArg (intrinsic M q) hm)
  have e₂ := congrArg₂ (fun u v : SC M ℝ q => k • u + v) (real_apply h ha) (real_apply h hb)
  exact (congrArg (Coboundary q) (congrArg₂ (fun u v : SC M ℝ q => u - v) e₁ e₂)).mpr
    (intrinsic_linear a b k)

theorem real_natural {N : Manifold} (h : Closed M) (k : Closed N) (f : C(M,N))
    (hf : Smooth M N f) (α : ScalarForm N ℝ q) (ha : DeRham α 0) :
    ∃ β : ScalarForm M ℝ q, DeRham β 0 ∧
      (∀ x v, β x v = α (f x) (fun i => mfderiv M.model N.model f x (v i))) ∧
      Coboundary q (realComparison M h q β - pull (TopCat.ofHom f) (realComparison N k q α)) := by
  have hs := (Support.AtlasComparison.maps M N f).mp hf
  let P := Geo06.DeRhamComplex.pullback (canonicalCalculusValue M.presentation)
    (canonicalCalculusValue N.presentation) f hs
  let w := P.closed q (closedTransport α ha)
  refine ⟨_,native_closed h w,?_,?_⟩
  · intro x v
    rw [← fromIntrinsic_eval w.val x v]
    have ew : w.val.val = Specs.Geo06.FormPullback.smoothPullbackValue M.presentation N.presentation f hs (transport α ha.1).val := P.forms_apply q (transport α ha.1)
    rw [ew]
    refine (Support.Integration.restriction M.presentation N.presentation f
      (SmoothManifolds.differential M.presentation N.presentation f hs) q
      (transport α ha.1).val x (fun i => tangentEquiv M x (v i))).trans ?_
    rw [← transport_eval α ha.1 (f x)]
    simp only [Support.AtlasComparison.differentialComparison M N f hs]
  · have e₁ := native_apply h w
    have e₂ := congrArg (pull (TopCat.ofHom f) (p := q) (A := ℝ)) (real_apply k ha)
    exact (congrArg (Coboundary q) (congrArg₂ (fun u v : SC M ℝ q => u - v) e₁ e₂)).mpr
      (intrinsic_natural f hs (deRhamClassValue N.presentation q (closedTransport α ha)))

end Intrinsic
end IndexGeometry.GEO12.DeRhamCompare

end

noncomputable section
namespace IndexGeometry.GEO12.DeRhamCompare
open SmoothManifolds ExteriorData Equiv
variable {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]
private def blockPerm (a : Perm (Fin p)) (b : Perm (Fin q)) : Perm (Fin (p+q)) :=
  finSumFinEquiv.permCongr (a.sumCongr b)

private theorem block_left (a : Perm (Fin p)) (b : Perm (Fin q)) (i : Fin p) :
    blockPerm a b (Fin.castAdd q i) = Fin.castAdd q (a i) := by
  simp [blockPerm, Equiv.permCongr_apply, Equiv.Perm.sumCongr]

private theorem block_right (a : Perm (Fin p)) (b : Perm (Fin q)) (i : Fin q) :
    blockPerm a b (Fin.natAdd p i) = Fin.natAdd p (b i) := by
  simp [blockPerm, Equiv.permCongr_apply, Equiv.Perm.sumCongr]

private theorem expand_det {n : ℕ} (a : Fin n → Module.Dual ℝ V) (v : Fin n → V) :
    (Matrix.of fun i j => a i (v j)).det =
      ∑ σ : Perm (Fin n), ((σ.sign : ℤ) : ℝ) * ∏ i, a i (v (σ i)) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  rfl

private theorem double_det (a : Fin p → Module.Dual ℝ V) (b : Fin q → Module.Dual ℝ V)
    (v : Fin (p+q) → V) :
    (Matrix.of fun i j => Fin.append a b i (v j)).det =
      ((p.factorial : ℝ) * (q.factorial : ℝ))⁻¹ *
        ∑ σ : Perm (Fin (p+q)), ((σ.sign : ℤ) : ℝ) *
          (Matrix.of fun i j => a i (v (σ (Fin.castAdd q j)))).det *
          (Matrix.of fun i j => b i (v (σ (Fin.natAdd p j)))).det := by
  let f := fun σ : Perm (Fin (p+q)) => ((σ.sign : ℤ) : ℝ) *
    ∏ i, Fin.append a b i (v (σ i))
  rw [expand_det]
  symm
  calc
    _ = ((p.factorial : ℝ) * (q.factorial : ℝ))⁻¹ *
        ∑ σ : Perm (Fin (p+q)), ∑ τ : Perm (Fin p), ∑ ρ : Perm (Fin q),
          f (σ * blockPerm τ ρ) := by
        congr 1
        apply Finset.sum_congr rfl
        intro σ _
        rw [expand_det, expand_det, mul_assoc, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro τ _
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ρ _
        have hs : (blockPerm τ ρ).sign = τ.sign * ρ.sign := by
          rw [blockPerm, Perm.sign_permCongr, Perm.sign_sumCongr]
        unfold f
        rw [Fin.prod_univ_add, Perm.sign_mul, hs]
        simp only [Fin.append_left, Fin.append_right, Perm.mul_apply, block_left, block_right,
          Units.val_mul, Int.cast_mul]
        ring
    _ = ∑ σ, f σ := by
        rw [Finset.sum_comm]
        have e (τ : Perm (Fin p)) :
            (∑ σ, ∑ ρ : Perm (Fin q), f (σ * blockPerm τ ρ)) =
              ∑ _ : Perm (Fin q), ∑ σ, f σ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun ρ _ => Equiv.sum_comp (Equiv.mulRight (blockPerm τ ρ)) f)
        simp_rw [e]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul]
        rw [← mul_assoc (p.factorial : ℝ), inv_mul_cancel_left₀ (by positivity)]

private def evAt {n : ℕ} (v : Fin n → V) : Fiber V n →ₗ[ℝ] ℝ where
  toFun a := evaluate V n a v
  map_add' a b := by rw [map_add]; rfl
  map_smul' c a := by rw [map_smul]; rfl

private theorem wedge_eval (a : Fiber V p) (b : Fiber V q) (v : Fin (p+q) → V) :
    evaluate V (p+q) (wedge a b) v =
      ((p.factorial : ℝ) * (q.factorial : ℝ))⁻¹ *
        ∑ σ : Perm (Fin (p+q)), ((σ.sign : ℤ) : ℝ) *
          evaluate V p a (fun i => v (σ (Fin.castAdd q i))) *
          evaluate V q b (fun i => v (σ (Fin.natAdd p i))) := by
  let L : Fiber V p →ₗ[ℝ] Fiber V q →ₗ[ℝ] ℝ :=
    (LinearMap.llcomp ℝ _ _ _ (evAt v)).comp wedge
  let R : Fiber V p →ₗ[ℝ] Fiber V q →ₗ[ℝ] ℝ :=
    ((p.factorial : ℝ) * (q.factorial : ℝ))⁻¹ •
      ∑ σ : Perm (Fin (p+q)), ((σ.sign : ℤ) : ℝ) •
        (evAt (fun i : Fin p => v (σ (Fin.castAdd q i)))).smulRight
          (evAt (fun i : Fin q => v (σ (Fin.natAdd p i))))
  have r (x : Fiber V p) (y : Fiber V q) :
      R x y = ((p.factorial : ℝ) * (q.factorial : ℝ))⁻¹ *
        ∑ σ : Perm (Fin (p+q)), ((σ.sign : ℤ) : ℝ) *
          evaluate V p x (fun i => v (σ (Fin.castAdd q i))) *
          evaluate V q y (fun i => v (σ (Fin.natAdd p i))) := by
    simp only [R, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.smulRight_apply,
      smul_eq_mul, mul_assoc]
    rfl
  have eq : L = R := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro x
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro y
    change evaluate V (p+q) (wedge (exteriorPower.ιMulti ℝ p x) (exteriorPower.ιMulti ℝ q y)) v =
      R (exteriorPower.ιMulti ℝ p x) (exteriorPower.ιMulti ℝ q y)
    rw [r, ExteriorAlgebraResults.wedge_decomposable]
    simp_rw [ExteriorAlgebraResults.determinant_normalization V (p+q) (Fin.append x y),
      ExteriorAlgebraResults.determinant_normalization V p x,
      ExteriorAlgebraResults.determinant_normalization V q y]
    exact double_det x y v
  exact (congrArg (fun l : Fiber V p →ₗ[ℝ] Fiber V q →ₗ[ℝ] ℝ => l a b) eq).trans (r a b)

open Specs.Geo0702.Euler.ExteriorCalculus
open Forms Atlas TOP05.ProductSpec
open P202Specs.SingularChains P202Specs.AlexanderWhitney
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 500000
variable {M : Manifold}

attribute [local irreducible] SmoothManifolds.TangentData.smoothGermAlgebra
  SmoothManifolds.TangentData.pointDerivations

private theorem wedge_transfer {W : Type} (t : W → V) (a : Fiber V p) (b : Fiber V q) (c : Fiber V (p+q)) (eq : c = wedge a b)
    (f : (Fin p → W) → ℝ) (g : (Fin q → W) → ℝ)
    (h : (Fin (p+q) → W) → ℝ)
    (ha : ∀ v, evaluate V p a (fun i => t (v i)) = f v)
    (hb : ∀ v, evaluate V q b (fun i => t (v i)) = g v)
    (hc : ∀ v, evaluate V (p+q) c (fun i => t (v i)) = h v)
    (v : Fin (p+q) → W) :
    h v = ((p.factorial : ℝ) * (q.factorial : ℝ))⁻¹ *
      ∑ σ : Perm (Fin (p+q)), ((σ.sign : ℤ) : ℝ) *
        f (fun i => v (σ (Fin.castAdd q i))) * g (fun i => v (σ (Fin.natAdd p i))) := by
  rw [← hc,eq,wedge_eval]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  exact congrArg₂ (fun r s : ℝ => ((σ.sign : ℤ) : ℝ) * r * s)
    (ha (fun i => v (σ (Fin.castAdd q i)))) (hb (fun i => v (σ (Fin.natAdd p i))))

theorem readsAs_wedge {α : ScalarForm M ℝ p} {β : ScalarForm M ℝ q}
    {γ : ScalarForm M ℝ (p+q)} {a : ExteriorData.Field M.presentation p}
    {b : ExteriorData.Field M.presentation q} {c : ExteriorData.Field M.presentation (p+q)}
    (ha : readsAs a α) (hb : readsAs b β) (hc : readsAs c γ)
    (hw : c = fieldWedge a b) : Wedge α β γ := by

  intro x
  unfold fieldWedge at hw
  have eq : c x = wedge (V := TangentData.TangentSpace M.presentation x) (a x) (b x) := congrFun hw x
  have step := wedge_transfer (W := Tangent M x) (V := TangentData.TangentSpace M.presentation x)
    (p := p) (q := q) (tangentEquiv M x) (a x) (b x) (c x) eq (α x) (β x) (γ x)
  have st := step (ha x) (hb x) (hc x)
  exact st

theorem real_products (h : Closed M) {α : ScalarForm M ℝ p} {β : ScalarForm M ℝ q}
    (ha : DeRham α 0) (hb : DeRham β 0) :
    ∃ γ, Wedge α β γ ∧ DeRham γ 0 ∧
      Coboundary (p+q) (realComparison M h (p+q) γ -
        cup (LinearMap.mul ℤ ℝ) rfl (realComparison M h p α) (realComparison M h q β)) := by
  obtain ⟨w,hw,hm⟩ := (deRhamAlgebraValue M.presentation).property.wedge_class p q
    (closedTransport α ha) (closedTransport β hb)
  refine ⟨_,?_,native_closed h w,?_⟩
  · exact readsAs_wedge (transport_eval α ha.1) (transport_eval β hb.1)
      (fromIntrinsic_eval w.val) hw
  · let a := deRhamClassValue M.presentation p (closedTransport α ha)
    let b := deRhamClassValue M.presentation q (closedTransport β hb)
    have e₁ := (native_apply h w).trans (congrArg (intrinsic M (p+q)) hm.symm)
    have e₂ := congrArg₂ (fun u : SC M ℝ p => fun v : SC M ℝ q =>
      cup (LinearMap.mul ℤ ℝ) rfl u v) (real_apply h ha) (real_apply h hb)
    exact (congrArg (Coboundary (p+q)) (congrArg₂ (fun u v : SC M ℝ (p+q) => u - v) e₁ e₂)).mpr
      (intrinsic_product a b)

theorem cup_simplex {K : Type} [RCLike K] (a : SC M K p) (b : SC M K q)
    (s : Simplex (TopCat.of M) (p+q)) :
    cup (LinearMap.mul ℤ K) rfl a b (Finsupp.single s 1) =
    a (Finsupp.single (interval s 0 p (by omega)) 1) *
      b (Finsupp.single (interval s p q (by omega)) 1) := by
  change TensorProduct.lift (LinearMap.mul ℤ K) (TensorProduct.map a b
    (P202Specs.CupProduct.chainDiagonal ℤ (TopCat.of M) (p+q) (Finsupp.single s 1)
      ⟨(p,q),rfl⟩)) = _
  rw [P202.CupProduct.chainDiagonal_single, one_smul, TensorProduct.map_tmul,
    TensorProduct.lift.tmul]
  rfl

private theorem degree_zero_eq {a b : SC M ℝ 0} (h : Coboundary 0 (a-b)) : a = b :=
  sub_eq_zero.mp h

private theorem real_points_constant (h : Closed M) (α : ScalarForm M ℝ 0)
    (ha : DeRham α 0) (r : ℝ) (he : ∀ x v, α x v = r) (s : Simplex (TopCat.of M) 0) :
    realComparison M h 0 α (Finsupp.single s 1) = r := by
  let a := P202Specs.CupProduct.oneCochain ℝ (TopCat.of M)
  have hd : d (restrictIntegral ℝ (TopCat.of M) 0 a) = 0 := by
    rw [← restrict_delta, P202.CupProduct.oneCochain_cocycle, map_zero]
  obtain ⟨β,hb,h₁⟩ := real_onto h _ hd
  have hunit : realComparison M h 0 β (Finsupp.single s 1) = 1 := by
    rw [degree_zero_eq h₁, restrict_single]
    exact P202.SingularChains.augmentationLinear_single ℝ ℝ _ s 1
  obtain ⟨γ,hγ,_,hc⟩ := real_products h ha hb
  have eg : γ = (r-1) • β + β := by
    funext x
    apply AlternatingMap.ext
    intro v
    rw [hγ]
    simp [he,sub_mul]
  have hl := degree_zero_eq (real_linear h (r-1) hb hb).2
  have ec : realComparison M h 0 γ = cup (LinearMap.mul ℤ ℝ) rfl
      (realComparison M h 0 α) (realComparison M h 0 β) := degree_zero_eq hc
  rw [eg, hl] at ec
  have eq := DFunLike.congr_fun ec (Finsupp.single s 1)
  rw [cup_simplex, P202.AlexanderWhitney.interval_self] at eq
  simpa [hunit, P202.AlexanderWhitney.interval_self] using eq.symm

theorem real_points (h : Closed M) (α : ScalarForm M ℝ 0) (ha : DeRham α 0)
    (σ : Simplex (TopCat.of M) 0) (t : Convexity.StdSimplex ℝ (Fin (0+1))) :
    realComparison M h 0 α (Finsupp.single σ 1) =
      α (simplexEquiv (TopCat.of M) 0 σ t) Fin.elim0 := by
  let x := simplexEquiv (TopCat.of M) 0 σ t
  let f : C(M,M) := ContinuousMap.const M x
  obtain ⟨β,hb,he,hf⟩ := real_natural h h f (show Smooth M M f from contMDiff_const) α ha
  have e : postSimplex (TopCat.ofHom f) 0 σ = σ := by
    apply (simplexEquiv (TopCat.of M) 0).injective
    rw [show simplexEquiv (TopCat.of M) 0 (postSimplex (TopCat.ofHom f) 0 σ) = _ from
      P202.SingularChains.simplexEquiv_postcomp (TopCat.ofHom f) 0 σ]
    ext u
    change simplexEquiv (TopCat.of M) 0 σ t = simplexEquiv (TopCat.of M) 0 σ u
    rw [Subsingleton.elim t u]
  have hc := real_points_constant h β hb (α x Fin.elim0) (by
    intro y v
    refine (he y v).trans ?_
    exact congrArg (α x) (Subsingleton.elim _ _)) σ
  rw [degree_zero_eq hf] at hc
  change realComparison M h 0 α (((chainMap ℤ ℤ (TopCat.ofHom f)).f 0).hom
    (Finsupp.single σ 1)) = _ at hc
  rw [P202.SingularChains.chainMap_single] at hc
  exact (congrArg (fun τ => realComparison M h 0 α (Finsupp.single τ 1)) e.symm).trans hc

end IndexGeometry.GEO12.DeRhamCompare
end

noncomputable section
namespace IndexGeometry.GEO12.DeRhamCompare
open Forms TOP05.ProductSpec
open scoped _root_.Manifold ContDiff
variable {M : Manifold} {p q : ℕ}

def part (L : ℂ →L[ℝ] ℝ) (a : ScalarForm M ℂ q) : ScalarForm M ℝ q :=
  fun x => L.toLinearMap.compAlternatingMap (a x)

def combine (a b : ScalarForm M ℝ q) : ScalarForm M ℂ q :=
  fun x => Complex.ofRealCLM.toLinearMap.compAlternatingMap (a x) +
    Complex.I • Complex.ofRealCLM.toLinearMap.compAlternatingMap (b x)

@[simp] theorem part_apply (L : ℂ →L[ℝ] ℝ) (a : ScalarForm M ℂ q) (x : M) (v) :
    part L a x v = L (a x v) := rfl

@[simp] theorem combine_apply (a b : ScalarForm M ℝ q) (x : M) (v) :
    combine a b x v = (a x v : ℂ) + Complex.I * (b x v : ℂ) := rfl

@[simp] theorem part_re (a b : ScalarForm M ℝ q) :
    part Complex.reCLM (combine a b) = a := by
  funext x; apply AlternatingMap.ext; intro v; simp

@[simp] theorem part_im (a b : ScalarForm M ℝ q) :
    part Complex.imCLM (combine a b) = b := by
  funext x; apply AlternatingMap.ext; intro v; simp

@[simp] theorem combine_parts (a : ScalarForm M ℂ q) :
    combine (part Complex.reCLM a) (part Complex.imCLM a) = a := by
  funext x; apply AlternatingMap.ext; intro v; apply Complex.ext <;> simp

@[simp] theorem part_zero (L : ℂ →L[ℝ] ℝ) :
    part (M := M) (q := q) L 0 = 0 := by
  funext x; apply AlternatingMap.ext; intro v; simp

@[simp] theorem part_sub (L : ℂ →L[ℝ] ℝ) (a b : ScalarForm M ℂ q) :
    part L (a-b) = part L a - part L b := by
  funext x; apply AlternatingMap.ext; intro v; simp

theorem part_smooth (L : ℂ →L[ℝ] ℝ) {a : ScalarForm M ℂ q} (ha : SmoothScalar a) :
    SmoothScalar (part L a) := by
  intro U hu X hx
  exact L.contMDiff.comp_contMDiffOn (ha U hu X hx)

theorem combine_smooth {a b : ScalarForm M ℝ q} (ha : SmoothScalar a) (hb : SmoothScalar b) :
    SmoothScalar (combine a b) := by
  intro U hu X hx
  exact (Complex.ofRealCLM.contMDiff.comp_contMDiffOn (ha U hu X hx)).add
    ((Complex.I • Complex.ofRealCLM).contMDiff.comp_contMDiffOn (hb U hu X hx))

def projectCo (L : ℂ →L[ℝ] ℝ) (a : SC M ℂ q) : SC M ℝ q :=
  (L.toLinearMap.restrictScalars ℤ).comp a

def combineCo (a b : SC M ℝ q) : SC M ℂ q :=
  (Complex.ofRealCLM.toLinearMap.restrictScalars ℤ).comp a +
    Complex.I • (Complex.ofRealCLM.toLinearMap.restrictScalars ℤ).comp b

@[simp] theorem projectCo_apply (L : ℂ →L[ℝ] ℝ) (a : SC M ℂ q) (z : IC M q) :
    projectCo L a z = L (a z) := rfl

@[simp] theorem combineCo_apply (a b : SC M ℝ q) (z : IC M q) :
    combineCo a b z = (a z : ℂ) + Complex.I * (b z : ℂ) := rfl

@[simp] theorem combineCo_parts (a : SC M ℂ q) :
    combineCo (projectCo Complex.reCLM a) (projectCo Complex.imCLM a) = a := by
  apply LinearMap.ext; intro z; apply Complex.ext <;> simp

@[simp] theorem projectCo_re (a b : SC M ℝ q) : projectCo Complex.reCLM (combineCo a b) = a := by
  apply LinearMap.ext; intro z; simp

@[simp] theorem projectCo_im (a b : SC M ℝ q) : projectCo Complex.imCLM (combineCo a b) = b := by
  apply LinearMap.ext; intro z; simp

@[simp] theorem projectCo_sub (L : ℂ →L[ℝ] ℝ) (a b : SC M ℂ q) :
    projectCo L (a-b) = projectCo L a - projectCo L b := by
  apply LinearMap.ext; intro z; simp

@[simp] theorem projectCo_zero (L : ℂ →L[ℝ] ℝ) : projectCo (M := M) (q := q) L 0 = 0 := by
  apply LinearMap.ext; intro z; simp

theorem boundary_parts (a : SC M ℂ q) : Coboundary q a ↔
    Coboundary q (projectCo Complex.reCLM a) ∧ Coboundary q (projectCo Complex.imCLM a) := by
  cases q with
  | zero =>
    simp only [Coboundary]
    exact ⟨by rintro rfl; simp, fun ⟨u,v⟩ => by
      rw [← combineCo_parts a,u,v]; apply LinearMap.ext; intro z; simp⟩
  | succ n =>
    simp only [Coboundary]
    constructor
    · rintro ⟨b,rfl⟩
      exact ⟨⟨projectCo Complex.reCLM b,rfl⟩,⟨projectCo Complex.imCLM b,rfl⟩⟩
    · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
      refine ⟨combineCo u v, ?_⟩
      change combineCo (d u) (d v) = _
      rw [hu,hv,combineCo_parts]

private def differentialSum {K : Type} [RCLike K] (a : ScalarForm M K q)
    (x : M) (v : Fin (q+1) → Tangent M x) : K :=
  ∑ i : Fin (q+1), (-1 : K)^i.val *
    (@id K (mfderiv M.model 𝓘(ℝ, K)
      (fun y => a y (fun j => Geometry.extend x (v (i.succAbove j)) y)) x (v i)))

private theorem differentialSum_part (L : ℂ →L[ℝ] ℝ) {a : ScalarForm M ℂ q} (ha : SmoothScalar a)
    (x : M) (v : Fin (q+1) → Tangent M x) :
    L (differentialSum a x v) = differentialSum (part L a) x v := by
  unfold differentialSum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  let X := fun j => Geometry.extend x (v (i.succAbove j))
  let f := fun y => a y (fun j => X j y)
  have hf := (ha _ (isOpen_extChartAt_source x) X (fun _ =>
    Transport.Native.extend_smooth x _)).contMDiffAt
      ((isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x))
  have hl : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ L (f x) := L.contMDiff _
  change L ((-1:ℂ)^i.val * @id ℂ (mfderiv M.model 𝓘(ℝ,ℂ) f x (v i))) =
    (-1:ℝ)^i.val * @id ℝ (mfderiv M.model 𝓘(ℝ,ℝ) (L ∘ f) x (v i))
  rw [mfderiv_comp x (hl.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
  simpa only [Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
    smul_eq_mul] using! L.map_smul ((-1:ℝ)^i.val) (@id ℂ (mfderiv M.model 𝓘(ℝ,ℂ) f x (v i)))

theorem part_derivative (L : ℂ →L[ℝ] ℝ) {a : ScalarForm M ℂ q}
    {b : ScalarForm M ℂ (q+1)} (h : DeRham a b) : DeRham (part L a) (part L b) :=
  ⟨part_smooth L h.1,part_smooth L h.2.1,fun x v =>
    (congrArg L (h.2.2 x v)).trans (differentialSum_part L h.1 x v)⟩

theorem derivative_parts (a : ScalarForm M ℂ q) (b : ScalarForm M ℂ (q+1)) :
    DeRham a b ↔ DeRham (part Complex.reCLM a) (part Complex.reCLM b) ∧
      DeRham (part Complex.imCLM a) (part Complex.imCLM b) := by
  refine ⟨fun h => ⟨part_derivative _ h, part_derivative _ h⟩, ?_⟩
  rintro ⟨hr,hi⟩
  have ha : SmoothScalar a := by simpa using combine_smooth hr.1 hi.1
  refine ⟨ha, by simpa using combine_smooth hr.2.1 hi.2.1, fun x v => ?_⟩
  exact Complex.ext ((hr.2.2 x v).trans (differentialSum_part Complex.reCLM ha x v).symm)
    ((hi.2.2 x v).trans (differentialSum_part Complex.imCLM ha x v).symm)

theorem closed_parts (a : ScalarForm M ℂ q) : DeRham a 0 ↔
    DeRham (part Complex.reCLM a) 0 ∧ DeRham (part Complex.imCLM a) 0 := by
  simp only [derivative_parts a 0, part_zero]

theorem exact_parts (a : ScalarForm M ℂ q) : Exact q a ↔
    Exact q (part Complex.reCLM a) ∧ Exact q (part Complex.imCLM a) := by
  cases q with
  | zero =>
    simp only [Exact]
    exact ⟨by rintro rfl; simp, fun ⟨u,v⟩ => by
      rw [← combine_parts a,u,v]; funext x; apply AlternatingMap.ext; intro z; simp⟩
  | succ n =>
    simp only [Exact]
    constructor
    · rintro ⟨b,h⟩
      exact ⟨⟨_,part_derivative _ h⟩,⟨_,part_derivative _ h⟩⟩
    · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
      exact ⟨combine u v, (derivative_parts _ _).mpr (by simp [hu,hv])⟩

def complexify (R : Family ℝ) : Family ℂ := fun M h q a =>
  combineCo (R M h q (part Complex.reCLM a)) (R M h q (part Complex.imCLM a))

section
variable {R : Family ℝ} (H : Comparison R)
include H

theorem complex_cocycle (h : Closed M) (a : ScalarForm M ℂ q) (ha : DeRham a 0) :
    d (complexify R M h q a) = 0 := by
  obtain ⟨hr,hi⟩ := (closed_parts a).mp ha
  change combineCo (d (R M h q (part Complex.reCLM a))) (d (R M h q (part Complex.imCLM a))) = _
  rw [H.cocycle M h q _ hr, H.cocycle M h q _ hi]
  apply LinearMap.ext; intro z; simp

theorem complex_reflects (h : Closed M) (a b : ScalarForm M ℂ q)
    (ha : DeRham a 0) (hb : DeRham b 0) :
    Coboundary q (complexify R M h q a - complexify R M h q b) ↔ Exact q (a-b) := by
  obtain ⟨ar,ai⟩ := (closed_parts a).mp ha
  obtain ⟨br,bi⟩ := (closed_parts b).mp hb
  rw [boundary_parts,exact_parts]
  simp only [complexify,projectCo_sub,projectCo_re,projectCo_im,part_sub,
    H.reflects M h q _ _ ar br,H.reflects M h q _ _ ai bi]

theorem complex_onto (h : Closed M) (c : SC M ℂ q) (hc : d c = 0) :
    ∃ a, DeRham a 0 ∧ Coboundary q (complexify R M h q a - c) := by
  have hd (L : ℂ →L[ℝ] ℝ) : d (projectCo L c) = 0 := by
    change projectCo L (d c) = 0
    rw [hc,projectCo_zero]
  obtain ⟨a,ha,ea⟩ := H.onto M h q _ (hd Complex.reCLM)
  obtain ⟨b,hb,eb⟩ := H.onto M h q _ (hd Complex.imCLM)
  refine ⟨combine a b, (closed_parts _).mpr (by simp [ha,hb]), ?_⟩
  rw [boundary_parts]
  simp only [complexify,part_re,part_im,projectCo_sub,projectCo_re,projectCo_im]
  exact ⟨ea,eb⟩

theorem complex_points (h : Closed M) (a : ScalarForm M ℂ 0) (ha : DeRham a 0)
    (s : P202Specs.SingularChains.Simplex (TopCat.of M) 0)
    (t : Convexity.StdSimplex ℝ (Fin (0+1))) :
    complexify R M h 0 a (Finsupp.single s 1) =
      a (P202Specs.SingularChains.simplexEquiv (TopCat.of M) 0 s t) Fin.elim0 := by
  obtain ⟨hr,hi⟩ := (closed_parts _).mp ha
  unfold complexify
  rw [combineCo_apply, H.points M h _ hr s t, H.points M h _ hi s t]
  exact congrArg (fun u : ScalarForm M ℂ 0 =>
    u (P202Specs.SingularChains.simplexEquiv (TopCat.of M) 0 s t) Fin.elim0) (combine_parts a)

theorem complex_natural {N : Manifold} (h : Closed M) (k : Closed N) (f : C(M,N))
    (hf : Smooth M N f) (a : ScalarForm N ℂ q) (ha : DeRham a 0) :
    ∃ b : ScalarForm M ℂ q, DeRham b 0 ∧
      (∀ x v, b x v = a (f x) (fun i => mfderiv M.model N.model f x (v i))) ∧
      Coboundary q (complexify R M h q b - pull (TopCat.ofHom f) (complexify R N k q a)) := by
  obtain ⟨hr,hi⟩ := (closed_parts _).mp ha
  obtain ⟨u,hu,eu,cu⟩ := H.natural M N h k f hf q _ hr
  obtain ⟨v,hv,ev,cv⟩ := H.natural M N h k f hf q _ hi
  refine ⟨combine u v,(closed_parts _).mpr (by simp [hu,hv]),?_,?_⟩
  · intro x z
    rw [combine_apply,eu,ev]
    apply Complex.ext <;> simp
  · have hp (L : ℂ →L[ℝ] ℝ) (c : SC N ℂ q) :
        projectCo L (pull (TopCat.ofHom f) c) = pull (TopCat.ofHom f) (projectCo L c) := rfl
    rw [boundary_parts]
    simp only [complexify,part_re,part_im,projectCo_sub,hp,projectCo_re,projectCo_im]
    exact ⟨cu,cv⟩

theorem real_to_complex (h : Closed M) (a : ScalarForm M ℝ q) (ha : DeRham a 0) :
    ∃ b : ScalarForm M ℂ q, DeRham b 0 ∧ (∀ x v, b x v = (a x v : ℂ)) ∧
      Coboundary q (complexify R M h q b -
        (Complex.ofRealCLM.toLinearMap.restrictScalars ℤ).comp (R M h q a)) := by
  have hz := H.linear M h q a a (-1) ha ha
  simp only [neg_smul,one_smul,neg_add_cancel,sub_zero] at hz
  refine ⟨combine a 0,(closed_parts _).mpr (by simp [ha,hz.1]),by intros; simp,?_⟩
  rw [boundary_parts]
  let c := (Complex.ofRealCLM.toLinearMap.restrictScalars ℤ).comp (R M h q a)
  have hr : projectCo Complex.reCLM c = R M h q a := by
    apply LinearMap.ext; intro z; rfl
  have hi : projectCo Complex.imCLM c = 0 := by
    apply LinearMap.ext; intro z; rfl
  unfold c at hr hi
  simp only [complexify,part_re,part_im,projectCo_sub,projectCo_re,projectCo_im,hr,hi,
    sub_self,sub_zero]
  exact ⟨by cases q <;> simp [Coboundary]; exact ⟨0,rfl⟩,hz.2⟩
end

private theorem cb_linear {a b : SC M ℝ q} (k : ℝ) (ha : Coboundary q a) (hb : Coboundary q b) :
    Coboundary q (k • a + b) := by
  cases q with
  | zero =>
    simp only [Coboundary] at *
    simp [ha,hb]
  | succ n =>
    simp only [Coboundary] at *
    obtain ⟨u,rfl⟩ := ha
    obtain ⟨v,rfl⟩ := hb
    exact ⟨k • u + v,rfl⟩

private def Correspond (R : Family ℝ) (h : Closed M) (a : ScalarForm M ℝ q) (b : SC M ℝ q) :=
  DeRham a 0 ∧ Coboundary q (R M h q a - b)

private theorem correspond_linear {R : Family ℝ} (H : Comparison R) {h : Closed M}
    {a b : ScalarForm M ℝ q} {u v : SC M ℝ q} (k : ℝ)
    (ha : Correspond R h a u) (hb : Correspond R h b v) :
    Correspond R h (k • a + b) (k • u + v) := by
  obtain ⟨hc,he⟩ := H.linear M h q a b k ha.1 hb.1
  refine ⟨hc,?_⟩
  have e := cb_linear 1 he (cb_linear k ha.2 hb.2)
  rw [one_smul,smul_sub] at e
  convert e using 2
  abel

private theorem correspond_three {R : Family ℝ} (H : Comparison R) (h : Closed M)
    {a b c : ScalarForm M ℝ q} (r s : ℝ)
    (ha : DeRham a 0) (hb : DeRham b 0) (hc : DeRham c 0) :
    Correspond R h (r • a + (s • b + c))
      (r • R M h q a + (s • R M h q b + R M h q c)) := by
  have e (x : ScalarForm M ℝ q) (hx : DeRham x 0) : Correspond R h x (R M h q x) := by
    refine ⟨hx,?_⟩
    rw [sub_self]
    cases q <;> simp [Coboundary]
    exact ⟨0,rfl⟩
  exact correspond_linear H r (e a ha) (correspond_linear H s (e b hb) (e c hc))

theorem complex_linear {R : Family ℝ} (H : Comparison R) (h : Closed M)
    (a b : ScalarForm M ℂ q) (k : ℂ) (ha : DeRham a 0) (hb : DeRham b 0) :
    DeRham (k • a + b) 0 ∧ Coboundary q (complexify R M h q (k • a + b) -
      (k • complexify R M h q a + complexify R M h q b)) := by
  obtain ⟨ar,ai⟩ := (closed_parts _).mp ha
  obtain ⟨br,bi⟩ := (closed_parts _).mp hb
  have hr := correspond_three H h k.re (-k.im) ar ai br
  have hi := correspond_three H h k.re k.im ai ar bi
  have er : part Complex.reCLM (k • a + b) =
      k.re • part Complex.reCLM a + ((-k.im) • part Complex.imCLM a + part Complex.reCLM b) := by
    funext x; apply AlternatingMap.ext; intro v; simp; ring
  have ei : part Complex.imCLM (k • a + b) =
      k.re • part Complex.imCLM a + (k.im • part Complex.reCLM a + part Complex.imCLM b) := by
    funext x; apply AlternatingMap.ext; intro v; simp; ring
  rw [closed_parts, boundary_parts]
  simp only [complexify,projectCo_sub,projectCo_re,projectCo_im,er,ei]
  refine ⟨⟨hr.1,hi.1⟩,?_,?_⟩
  · convert hr.2 using 2
    apply LinearMap.ext; intro z; simp; ring
  · convert hi.2 using 2
    apply LinearMap.ext; intro z; simp; ring

private theorem combine_four {ι : Type} [Fintype ι] (c : ℝ)
    (f g u v : ι → ℝ) (w : ι → ℂ)
    (he : ∀ i, w i = (-(g i : ℂ) + f i) + Complex.I * ((u i : ℂ) + v i)) :
    ((-(c * ∑ i, g i) + c * ∑ i, f i : ℝ) : ℂ) +
      Complex.I * ((c * ∑ i, u i + c * ∑ i, v i : ℝ) : ℂ) =
    (c : ℂ) * ∑ i, w i := by
  simp only [he, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
    Complex.ofReal_add,Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_sum]
  ring

private theorem combine_wedge {a : ScalarForm M ℂ p} {b : ScalarForm M ℂ q}
    {f g u v : ScalarForm M ℝ (p+q)}
    (hf : Wedge (part Complex.reCLM a) (part Complex.reCLM b) f)
    (hg : Wedge (part Complex.imCLM a) (part Complex.imCLM b) g)
    (hu : Wedge (part Complex.reCLM a) (part Complex.imCLM b) u)
    (hv : Wedge (part Complex.imCLM a) (part Complex.reCLM b) v) :
    Wedge a b (combine (-g + f) (u+v)) := by
  intro x z
  rw [combine_apply]
  change ((-(g x z) + f x z : ℝ) : ℂ) + Complex.I * ((u x z + v x z : ℝ) : ℂ) = _
  rw [hf,hg,hu,hv]
  rw [show ((p.factorial : ℂ) * (q.factorial : ℂ))⁻¹ =
    (((p.factorial : ℝ) * (q.factorial : ℝ))⁻¹ : ℝ) by push_cast; rfl]
  apply combine_four
  intro σ
  simp only [part_apply,Complex.reCLM_apply,Complex.imCLM_apply]
  push_cast
  generalize a x (fun i => z (σ (Fin.castAdd q i))) = m
  generalize b x (fun i => z (σ (Fin.natAdd p i))) = n
  calc
    _ = ((σ.sign : ℤ) : ℂ) * (m.re + m.im * Complex.I : ℂ) *
        (n.re + n.im * Complex.I : ℂ) := by rw [Complex.re_add_im,Complex.re_add_im]
    _ = _ := by ring_nf; simp [Complex.I_sq]; ring
open P202Specs.SingularChains P202Specs.AlexanderWhitney
private theorem combine_cup (a c : SC M ℝ p) (b d : SC M ℝ q) :
    cup (LinearMap.mul ℤ ℂ) rfl (combineCo a c) (combineCo b d) =
      combineCo (-cup (LinearMap.mul ℤ ℝ) rfl c d + cup (LinearMap.mul ℤ ℝ) rfl a b)
        (cup (LinearMap.mul ℤ ℝ) rfl a d + cup (LinearMap.mul ℤ ℝ) rfl c b) := by
  apply co_ext
  intro s
  simp only [cup_simplex,combineCo_apply,LinearMap.add_apply,LinearMap.neg_apply]
  apply Complex.ext <;> simp; ring

theorem complex_products {R : Family ℝ} (H : Comparison R) (h : Closed M)
    (a : ScalarForm M ℂ p) (b : ScalarForm M ℂ q) (ha : DeRham a 0) (hb : DeRham b 0) :
    ∃ c, Wedge a b c ∧ DeRham c 0 ∧
      Coboundary (p+q) (complexify R M h (p+q) c -
        cup (LinearMap.mul ℤ ℂ) rfl (complexify R M h p a) (complexify R M h q b)) := by
  obtain ⟨ar,ai⟩ := (closed_parts _).mp ha
  obtain ⟨br,bi⟩ := (closed_parts _).mp hb
  obtain ⟨f,hf,df,cf⟩ := H.products M h p q _ _ ar br
  obtain ⟨g,hg,dg,cg⟩ := H.products M h p q _ _ ai bi
  obtain ⟨u,hu,du,cu⟩ := H.products M h p q _ _ ar bi
  obtain ⟨v,hv,dv,cv⟩ := H.products M h p q _ _ ai br
  have hr := correspond_linear H (h := h) (a := g) (b := f)
    (u := cup (LinearMap.mul ℤ ℝ) rfl (R M h p _) (R M h q _))
    (v := cup (LinearMap.mul ℤ ℝ) rfl (R M h p _) (R M h q _)) (-1) ⟨dg,cg⟩ ⟨df,cf⟩
  have hi := correspond_linear H (h := h) (a := u) (b := v)
    (u := cup (LinearMap.mul ℤ ℝ) rfl (R M h p _) (R M h q _))
    (v := cup (LinearMap.mul ℤ ℝ) rfl (R M h p _) (R M h q _)) 1 ⟨du,cu⟩ ⟨dv,cv⟩
  simp only [neg_smul,one_smul] at hr hi
  refine ⟨_,combine_wedge hf hg hu hv,?_,?_⟩
  · rw [closed_parts,part_re,part_im]
    exact ⟨hr.1,hi.1⟩
  · rw [boundary_parts]
    simp only [complexify,part_re,part_im,combine_cup,projectCo_sub,projectCo_re,projectCo_im]
    exact ⟨hr.2,hi.2⟩

open SmoothManifolds Atlas Geometry
open Specs.Geo0702.Euler.ExteriorCalculus (cotangentValue)

private theorem top_component (h : Closed M) (a : ScalarForm M ℂ M.dim)
    (ha : SmoothScalar a) (L : ℂ →L[ℝ] ℝ) :
    ∃ w : LocalIntegrationData.CompactTopForm M.presentation,
      ∀ y x (hx : x ∈ (chart M y).source), L (a x (chartFrame y x)) =
        FormPullbackData.topCoefficient (cotangentValue M.presentation).tangent.fiberCoordinates
          (chart M y) (M.compatible (chart_mem_atlas _ y)) x hx w.field := by
  let C := cotangentValue M.presentation
  obtain ⟨w,hr,_,he,_⟩ := Support.Integration.formTransport M C M.dim ℂ L a ha
  have : CompactSpace M := h.1
  have hc := (Geo06.OrientedIntegration.continuous_top_form_iff C w).mpr
    (ExteriorDerivativeResults.regular_continuous C M.dim 1 w hr)
  refine ⟨⟨w,hc,isClosed_closure.isCompact⟩,?_⟩
  intro y x hx
  let K := C.tangent.fiberCoordinates
  have e : CovectorData.coordinateVector K (chart M y) (M.compatible (chart_mem_atlas _ y)) x hx =
      fun i => tangentEquiv M x (chartFrame y x i) :=
    funext fun i => by simpa only [CovectorData.coordinateVector,Pi.basisFun_apply] using
      Support.Integration.frameCoords K y x hx i
  unfold FormPullbackData.topCoefficient
  rw [e,he]
  simp

theorem integral_components (h : Closed M) (o : Orientation M) (P : ChartPartition M)
    (a : ScalarForm M ℂ M.dim) (ha : SmoothScalar a) :
    integrateForm o P a = (integrateForm (V := ℝ) o P (part Complex.reCLM a) : ℂ) +
      Complex.I * (integrateForm (V := ℝ) o P (part Complex.imCLM a) : ℂ) := by
  obtain ⟨O,s,hs,hsgn⟩ := Support.Integration.signedCharts M o
  obtain ⟨I,hI,_⟩ := Support.Integration.stokes.1 M.presentation O
  let K := (cotangentValue M.presentation).tangent.fiberCoordinates
  obtain ⟨u,hu⟩ := top_component h a ha Complex.reCLM
  obtain ⟨v,hv⟩ := top_component h a ha Complex.imCLM
  have er := Support.Integration.formComparison M o O s hs I hI K u
    (part Complex.reCLM a) P hsgn hu
  have ei := Support.Integration.formComparison M o O s hs I hI K v
    (part Complex.imCLM a) P hsgn hv
  rw [← er,← ei,mul_comm Complex.I]
  exact (Support.Integration.complexFormComparison M o O s hs I hI K u v a P hsgn hu hv).symm

theorem complex_comparison {R : Family ℝ} (H : Comparison R) : Comparison (complexify R) where
  cocycle _ h _ := complex_cocycle H h
  reflects _ h _ := complex_reflects H h
  onto _ h _ := complex_onto H h
  linear _ h _ := complex_linear H h
  points _ h := complex_points H h
  natural _ _ h k f hf _ := complex_natural H h k f hf
  products _ h _ _ := complex_products H h
  integral M h o P z hz a ha := by
    have hr := H.integral M h o P z hz _ (part_smooth Complex.reCLM ha)
    have hi := H.integral M h o P z hz _ (part_smooth Complex.imCLM ha)
    refine ⟨(closed_parts _).mpr ⟨hr.1,hi.1⟩,?_⟩
    unfold complexify
    rw [combineCo_apply,hr.2,hi.2,integral_components h o P a ha]


/-- The real comparison and its integral normalization determine both coefficient cases. -/
theorem comparison_of_real_integral
    (existsCycle : ∀ M, Closed M → ∀ o : Orientation M, ∃ z, Fundamental o z)
    (evaluation : ∀ M (h : Closed M) (o : Orientation M) (P : ChartPartition M)
      (z : IC M M.dim), Fundamental o z → ∀ a : ScalarForm M ℝ M.dim,
      SmoothScalar a → realComparison M h M.dim a z = integrateForm o P a) :
    Specs.IndexGeometry.GEO12.DeRhamCompare.comparison := by
  have H : Comparison realComparison := {
    cocycle := fun _ h _ => real_cocycle h
    reflects := fun _ h _ _ _ => real_reflects h
    onto := fun _ h _ => real_onto h
    linear := fun _ h _ _ _ k => real_linear h k
    points := fun _ h => real_points h
    natural := fun _ _ h k f hf _ => real_natural h k f hf
    products := fun _ h _ _ _ _ => real_products h
    integral := fun M h o P z hz a ha => ⟨top_closed h a ha,evaluation M h o P z hz a ha⟩ }
  exact ⟨existsCycle, realComparison, complexify realComparison, H, complex_comparison H,
    fun _ h _ a ha => real_to_complex H h a ha⟩
end IndexGeometry.GEO12.DeRhamCompare
end

noncomputable section
open CategoryTheory HomologicalComplex
open P202Specs.SingularChains P202Specs.SmoothSingularComparison
open P202Specs.DeRhamComparison P202Specs.EilenbergZilber
open Specs.Geo0702.Euler.ExteriorCalculus
namespace IndexGeometry.GEO12.DeRhamCompare
open Forms
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 500000
variable {M : Manifold} {q : ℕ}

open FundamentalIntegration (realChains realChains_single realChains_boundary RC
  SmoothRep repChain Represents)

theorem restrict_realChains (a : KC ℝ (TopCat.of M) q) (z : IC M q) :
    restrictIntegral ℝ (TopCat.of M) q a z = a (realChains M q z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw => simp only [map_add,hz,hw]
  | single σ r =>
    have e : Finsupp.single σ r = r • Finsupp.single σ (1 : ℤ) := by simp
    rw [e,map_zsmul,map_zsmul,map_zsmul,realChains_single,restrict_single]

theorem realChains_cycle (z : IC M q) (hz : Cycle q z) :
    ∃ c : (RC M).cycles q, (RC M).iCycles q c = realChains M q z := by
  have hm : realChains M q z ∈ ((RC M).sc q).g.hom.ker := by
    change (RC M).d q ((ComplexShape.down ℕ).next q) (realChains M q z) = 0
    cases q with
    | zero =>
      rw [(RC M).shape _ _ (by simp)]
      rfl
    | succ n =>
      rw [(ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel (n+1) n by simp)]
      change boundary ℝ ℝ (TopCat.of M) n (realChains M (n+1) z) = 0
      rw [realChains_boundary]
      exact (congrArg (realChains M n) hz).trans (map_zero _)
  refine ⟨((RC M).sc q).moduleCatCyclesIso.inv ⟨_,hm⟩,?_⟩
  exact congrArg (fun f => f (⟨_,hm⟩ : ((RC M).sc q).g.hom.ker))
    ((RC M).sc q).moduleCatCyclesIso_inv_iCycles

theorem smooth_representative (z : IC M q) (hz : Cycle q z) :
    ∃ w, Represents w z := by
  obtain ⟨c,hc⟩ := realChains_cycle z hz
  let i := homologyMap (ordinaryInclusion M.presentation) (q : ℤ)
  have : IsIso i :=
    (P202.SmoothSingularComparison.smoothSingularComparison.1 M.presentation (q : ℤ)).1
  let a := (ordinaryHomologyIso ℝ (TopCat.of M) q).inv ((RC M).homologyπ q c)
  obtain ⟨w,hw⟩ := (ModuleCat.epi_iff_surjective
    ((smoothOrdinaryComplex M.presentation).homologyπ (q : ℤ))).mp inferInstance (inv i a)
  refine ⟨w,c,hc,?_⟩
  change a = i _
  rw [hw,IsIso.inv_hom_id_apply]

open Specs.Geo0702.Euler.DeRhamBridge (comparisonValue)
open P202Specs.DeRhamRing (integralCochain)

theorem evaluate_real (h : Closed M) {a : ScalarForm M ℝ q} (ha : DeRham a 0)
    (z : IC M q) (w : SmoothRep M q) (hw : Represents w z) :
    realComparison M h q a z =
      integralCochain M.presentation (cotangentValue M.presentation)
        (transport a ha.1).val (repChain w).val := by
  let x := comparisonValue M.presentation q
    (deRhamClassValue M.presentation q (closedTransport a ha))
  rw [real_apply h ha]
  exact (restrict_realChains (P202Specs.CupProduct.cocycleValue ℝ (TopCat.of M) q
    (liftClass x)) z).trans
    (FundamentalIntegration.evaluate_rep w z hw (closedTransport a ha)
      (liftClass x) (class_liftClass x)).symm

/-- Natural multiplicative de Rham comparisons over the reals and complexes,
normalized by integration on oriented closed manifolds. -/
theorem comparison : Specs.IndexGeometry.GEO12.DeRhamCompare.comparison := by
  apply comparison_of_real_integral SignedFundamental.existence
  intro M h o P z hz a ha
  obtain ⟨w,hw⟩ := smooth_representative z hz.1
  exact (evaluate_real h (top_closed h a ha) z w hw).trans
    (FundamentalIntegration.evaluation M h o P z hz w hw a ha
      (transport a ha) (transport_eval a ha))

end IndexGeometry.GEO12.DeRhamCompare
end
