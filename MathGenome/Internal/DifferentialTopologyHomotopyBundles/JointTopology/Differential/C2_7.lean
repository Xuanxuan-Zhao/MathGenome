import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.ThomNormalGerm
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.ThomNormalPullback
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DEndpointCount
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C2_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.ThomLocal
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DChartSign
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C2_7
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.CompactOrientation
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.UniversalCoefficientsCohomology
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.Pairs
noncomputable section
namespace JointTopology.ThomCount
open CategoryTheory SmoothManifolds ModelData OrientationData BundleOperationsData AbstractTubularData
open P202Specs.LocalOrientation P202Specs.CompactOrientation P202Specs.SingularChains
open P202Specs.RelativeSingularChains P202Specs.CohomologyPairs P202Specs.ThomClass
open DetData CountData
attribute [local instance] normalTopology
set_option backward.isDefEq.respectTransparency false
variable {r n k : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : JointTopology.Manifold r .euclidean X} {T : JointTopology.Manifold n .euclidean Y}
  {s : Set Y} {B : JointTopology.Manifold k .euclidean s}
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
variable (R : Type) [CommRing R]

def supportedMap (s : Set Y) (f : C(X,Y)) :
    supportedPair X (f ⁻¹' s) ⟶ ambientPair (@Subtype.val Y s) where
  map := TopCat.ofHom f
  mapsTo := by
    intro x hx h
    obtain ⟨y,hy⟩ := h
    exact hx (show f x ∈ s from hy ▸ y.property)

/-- The pair with empty subspace computes exactly the ordinary pairing
after forgetting the support of the Thom class. -/
theorem number_eq_ordinary (f : C(X,Y))
    (u : relativeCohomology R R (ambientPair (@Subtype.val Y s)) r)
    (z : homology R R (TopCat.of X) r) :
    number R f u z = Chains.ordinaryPairing_value R R (TopCat.of X) r
      ((ordinaryCohomologyFunctor R R r).map (TopCat.ofHom f).op
        (ThomSpec.forget R (ambientPair (@Subtype.val Y s)) r u)) z := by
  let P := supportedPair X Set.univ
  let Q := ambientPair (@Subtype.val Y s)
  let j := absoluteMap s f
  obtain ⟨_,_,hn⟩ := P202.CohomologyPairs.long_exact.{0,0,0} R R
  have h : ThomSpec.forget R Q r ≫ (ordinaryCohomologyFunctor R R r).map j.map.op =
      (relativeCohomologyFunctor R R r).map j.op ≫ ThomSpec.forget R P r :=
    (hn P Q j).1 r
  have he := P202.UniversalCoefficientsCohomology.evaluation_natural R R R
    (projection (ordinaryFunctor R R) P) LinearMap.id r
    ((relativeCohomologyFunctor R R r).map j.op u) z
  rw [P202.UniversalCoefficientsCohomology.dualMap_id] at he
  change _ = Chains.ordinaryPairing_value R R P.space r
    ((ThomSpec.forget R Q r ≫ (ordinaryCohomologyFunctor R R r).map j.map.op) u) z
  rw [h]
  exact he.symm

theorem number_homotopy (f g : C(X,Y)) (H : unitInterval × X → Y)
    (hc : Continuous H) (h0 : ∀ x, H (0,x) = f x) (h1 : ∀ x, H (1,x) = g x)
    (u : relativeCohomology R R (ambientPair (@Subtype.val Y s)) r)
    (z : homology R R (TopCat.of X) r) : number R f u z = number R g u z := by
  let L : TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g) :=
    { toFun := H, continuous_toFun := hc, map_zero_left := h0, map_one_left := h1 }
  rw [number_eq_ordinary, number_eq_ordinary, (P202.CohomologyPairs.homotopy_invariant R R).1 L r]

theorem pairing_map {P Q : Pair.{0}} (i : P ⟶ Q) (d : ℤ)
    (u : relativeCohomology R R Q d) (z : relativeHomology R R P d) :
    Chains.relativePairing_value R R P d ((relativeCohomologyFunctor R R d).map i.op u) z =
    Chains.relativePairing_value R R Q d u ((relativeHomologyFunctor R R d).map i z) := by
  have hn := P202.UniversalCoefficientsCohomology.evaluation_natural R R R
    ((relativeFunctor (ordinaryFunctor R R)).map i) LinearMap.id d u z
  rw [P202.UniversalCoefficientsCohomology.dualMap_id] at hn
  exact hn

theorem number_supported (f : C(X,Y))
    (u : relativeCohomology R R (ambientPair (@Subtype.val Y s)) r)
    (z : homology R R (TopCat.of X) r) :
    number R f u z =
      Chains.relativePairing_value R R (supportedPair X (f ⁻¹' s)) r
        ((relativeCohomologyFunctor R R r).map (supportedMap s f).op u)
        ((relativeHomologyFunctor R R r).map (supportMap (Set.subset_univ (f ⁻¹' s)))
          (absoluteToSupported R X r z)) := by
  unfold number
  rw [← pairing_map]
  have e := (relativeCohomologyFunctor R R r).map_comp (supportedMap s f).op
    (supportMap (Set.subset_univ (f ⁻¹' s))).op
  change Chains.relativePairing_value R R _ _ (((relativeCohomologyFunctor R R r).map
    ((supportedMap s f).op ≫ (supportMap (Set.subset_univ (f ⁻¹' s))).op)) u) _ = _
  rw [e]
  rfl

/-- Local homology classes with one prescribed nonzero component suffice.
The index type can be empty. -/
theorem sum_of_local (M : P202Specs.LocalOrientation.Manifold r X)
    (P : Set X) [Fintype P] (o : LocalChoice R r X)
    (z : homology R R (TopCat.of X) r)
    (hz : HasLocalValues R o Set.univ (absoluteToSupported R X r z))
    (a : SupportedGroup R X P r →ₗ[R] R) (d : P → R)
    (loc : ∀ x : P, ∃ b : SupportedGroup R X P r,
      restrictPoint R x.property r b = o x.val ∧
      (∀ y : P, y ≠ x → restrictPoint R y.property r b = 0) ∧ a b = d x) :
    a ((relativeHomologyFunctor R R r).map (supportMap (Set.subset_univ P))
      (absoluteToSupported R X r z)) = ∑ x, d x := by
  classical
  choose b hb using loc
  have he : (relativeHomologyFunctor R R r).map (supportMap (Set.subset_univ P))
      (absoluteToSupported R X r z) = ∑ x, b x := by
    apply P202.CompactOrientation.localDetection R r X M P (Set.toFinite P).isCompact
    funext y
    change restrictPoint R y.property r _ = restrictPoint R y.property r _
    rw [P202.LocalOrientation.restrictPoint_support, hz, map_sum,
      Finset.sum_eq_single y, (hb y).1]
    · intro x _ h
      exact (hb x).2.1 y (Ne.symm h)
    · simp
  rw [he, map_sum]
  exact Finset.sum_congr rfl fun x _ => (hb x).2.2

/-- A pair map isolating one hit, carrying the chosen local orientation there. -/
def LocalCalculation (f : C(X,Y))
    (u : relativeCohomology R R (ambientPair (@Subtype.val Y s)) r)
    (o : LocalChoice R r X) (x : ↥(f ⁻¹' s)) (d : R) : Prop :=
  ∃ (U : Pair.{0}) (j : U ⟶ supportedPair X (f ⁻¹' s)) (b : relativeHomology R R U r),
    (∀ y : ↥(f ⁻¹' s), y ≠ x → ∀ t, j.map t ≠ y.val) ∧
    (relativeHomologyFunctor R R r).map (j ≫ pointMap x.property) b = o x.val ∧
    Chains.relativePairing_value R R U r
      ((relativeCohomologyFunctor R R r).map (j ≫ supportedMap s f).op u) b = d

lemma misses_zero {U : Pair.{0}} {P : Set X} (j : U ⟶ supportedPair X P)
    (y : P) (h : ∀ t, j.map t ≠ y.val) (b : relativeHomology R R U r) :
    restrictPoint R y.property r ((relativeHomologyFunctor R R r).map j b) = 0 := by
  let g : U ⟶ supportedPair U.space ∅ := ⟨𝟙 _,fun _ _ e => e.elim⟩
  let l : supportedPair U.space ∅ ⟶ localPair X y.val := ⟨j.map,fun t _ => h t⟩
  let F := relativeHomologyFunctor R R r
  have he : j ≫ pointMap y.property = g ≫ l := rfl
  have : Subsingleton (F.obj (supportedPair U.space ∅)) := ModuleCat.subsingleton_of_isZero
    (P202.CompactOrientation.emptySupport_isZero R (M := U.space) r)
  have hz : F.map g b = 0 := Subsingleton.elim _ _
  change (F.map j ≫ F.map (pointMap y.property)) b = 0
  rw [← F.map_comp, he, F.map_comp, ModuleCat.comp_apply, hz, map_zero]

theorem number_sum (M : P202Specs.LocalOrientation.Manifold r X)
    (f : C(X,Y)) [Fintype ↥(f ⁻¹' s)]
    (u : relativeCohomology R R (ambientPair (@Subtype.val Y s)) r)
    (o : LocalChoice R r X) (z : homology R R (TopCat.of X) r)
    (hz : HasLocalValues R o Set.univ (absoluteToSupported R X r z))
    (d : ↥(f ⁻¹' s) → R) (loc : ∀ x, LocalCalculation R f u o x (d x)) :
    number R f u z = ∑ x, d x := by
  rw [number_supported]
  apply sum_of_local R M _ o z hz
  intro x
  obtain ⟨U,j,b,hm,hx,hd⟩ := loc x
  refine ⟨(relativeHomologyFunctor R R r).map j b, ?_, fun y h => misses_zero R j y (hm y h) b, ?_⟩
  · rw [CategoryTheory.Functor.map_comp] at hx
    exact hx
  · rw [pairing_map] at hd ⊢
    rw [CategoryTheory.Functor.map_comp] at hd
    exact hd

theorem modTwo_formula (N : NormalBundle B T Subtype.val)
    (o : P202Specs.LocalOrientation.Orientation (ZMod 2) (forgetSmooth A))
    (w : P202Specs.ThomClass.Orientation (ZMod 2) N r)
    (loc : ∀ u, ThomSpec.embedded (ZMod 2) N w u →
      ∀ g : C(X,Y), HasFiniteTransversePreimageValue A T B g →
      ∀ x, LocalCalculation (ZMod 2) g u o.val x 1) :
    formula (ZMod 2) A N o w (IsModTwoCountOfClassValue A T B) := by
  intro u hu z hz f _ d hd
  obtain ⟨g,h,H,hc,h0,h1,rfl⟩ := hd
  let G : C(X,Y) := ⟨g,continuous_iff_continuousAt.mpr fun x => (h.2.2.1 x).1⟩
  let _ : Fintype ↥(G ⁻¹' s) := h.2.2.2.2.fintype
  rw [number_homotopy _ f G H hc h0 h1, number_sum (s := s) _ (forgetSmooth A) G u o.val z hz
    (fun _ => 1) (loc u hu G h)]
  unfold modTwoCountValue
  rw [@Set.Finite.card_toFinset X _ h.2.2.2.2.fintype]
  simp
  rfl

theorem signed_formula (N : NormalBundle B T Subtype.val)
    (o : P202Specs.LocalOrientation.Orientation ℤ (forgetSmooth A))
    (w : P202Specs.ThomClass.Orientation ℤ N r)
    (v : SmoothOrientation A) (ν : Coorientation B T Subtype.val N.differential)
    (loc : ∀ u, ThomSpec.embedded ℤ N w u →
      ∀ (g : C(X,Y)) (h : HasFiniteTransversePreimageValue A T B g),
      ∀ x, LocalCalculation ℤ g u o.val x (normalSignValue A T B v ν g h.1 x)) :
    formula ℤ A N o w (IsSignedCountOfClassValue A T B v ν) := by
  intro u hu z hz f _ d hd
  obtain ⟨g,h,H,hc,h0,h1,rfl⟩ := hd
  let G : C(X,Y) := ⟨g,continuous_iff_continuousAt.mpr fun x => (h.2.2.1 x).1⟩
  let _ : Fintype ↥(G ⁻¹' s) := h.2.2.2.2.fintype
  rw [number_homotopy _ f G H hc h0 h1, number_sum (s := s) _ (forgetSmooth A) G u o.val z hz
    (normalSignValue A T B v ν G h.1) (loc u hu G h)]
  rfl

open ChartSignSpec LinearSignSpec

/-- In normal coordinates, evaluation on a local parametrization reduces to
the determinant of its normal derivative. The frame signs are separate even
when both coordinate spaces are zero-dimensional. -/
theorem chart_calculation (f : C(X,Y))
    (u : relativeCohomology R R (ambientPair (@Subtype.val Y s)) r)
    (o : LocalChoice R r X) (x : ↥(f ⁻¹' s))
    (U : Patch (ModelData.Euclidean r)) (j : U.cut.excised ⟶ supportedPair X (f ⁻¹' s))
    (hm : ∀ y : ↥(f ⁻¹' s), y ≠ x → ∀ t, j.map t ≠ y.val)
    (b : relativeHomology R R U.cut.excised r)
    (hx : (relativeHomologyFunctor R R r).map (j ≫ pointMap x.property) b = o x.val)
    (σ τ : ℤˣ)
    (hb : Oriented R (OrientationSpec.frame r) σ
      ((relativeHomologyFunctor R R r).map U.cut.inclusion b))
    (a : LocalGroup R (ModelData.Euclidean r) 0 r)
    (ha : Oriented R (OrientationSpec.frame r) τ a)
    (g : relativeCohomology R R (modelPair.{0} r) r)
    (hg : Chains.relativePairing_value R R (modelPair.{0} r) r g
      ((relativeHomologyFunctor R R r).map (liftModel r) a) = 1)
    (p : U.cut.excised ⟶ localPair (ModelData.Euclidean r) 0)
    (hp : (relativeCohomologyFunctor R R r).map (j ≫ supportedMap s f).op u =
      (relativeCohomologyFunctor R R r).map (p ≫ liftModel r).op g)
    (q : ModelData.Euclidean r → ModelData.Euclidean r) (D : ModelData.Euclidean r ≃L[ℝ] ModelData.Euclidean r)
    (hq : Germ q D) (he : ∀ z, p.map z = q z.val) :
    LocalCalculation R f u o x
      ((σ.val * τ.val * sign (((OrientationSpec.frame r).trans D).trans
        (OrientationSpec.frame r).symm) : ℤ) • (1 : R)) ∧
      (CharP R 2 → LocalCalculation R f u o x 1) := by
  let F := relativeHomologyFunctor R R r
  have hlin := (DChartSign.linearization R _ _ q D hq U p he r).2
  have hpair : Chains.relativePairing_value R R U.cut.excised r
      ((relativeCohomologyFunctor R R r).map (j ≫ supportedMap s f).op u) b =
      Chains.relativePairing_value R R (modelPair.{0} r) r g
        (F.map (liftModel r) (F.map (induced D) (F.map U.cut.inclusion b))) := by
    rw [hp, pairing_map, CategoryTheory.Functor.map_comp, hlin]
    rfl
  constructor
  · refine ⟨_,j,b,hm,hx,?_⟩
    rw [hpair, DLinearSign.action R r _ _ _ _ D σ τ _ _ hb ha, map_zsmul, map_zsmul, hg]
  · intro h
    refine ⟨_,j,b,hm,hx,?_⟩
    rw [hpair, DLinearSign.action_charTwo R _ _ D σ τ _ _ hb ha]
    exact hg

/-- Vanishing when a representative misses the support. -/
theorem misses_support (M : P202Specs.LocalOrientation.Manifold r X)
    (f : C(X,Y)) (h : ∀ x, f x ∉ s)
    (u : relativeCohomology R R (ambientPair (@Subtype.val Y s)) r)
    (o : LocalChoice R r X) (z : homology R R (TopCat.of X) r)
    (hz : HasLocalValues R o Set.univ (absoluteToSupported R X r z)) :
    number R f u z = 0 := by
  let _ : IsEmpty ↥(f ⁻¹' s) := ⟨fun x => h x.val x.property⟩
  let _ : Fintype ↥(f ⁻¹' s) := Fintype.ofIsEmpty
  rw [number_sum (s := s) R M f u o z hz (fun _ => 0)
    (fun x => (h x.val x.property).elim)]
  simp

/-- The full assertion for an empty embedded submanifold. -/
theorem empty_submanifold (N : NormalBundle B T Subtype.val) (hs : s = ∅) :
    (∀ o w, formula (ZMod 2) A N o w (IsModTwoCountOfClassValue A T B)) ∧
    ∀ (v : SmoothOrientation A) (ν : Coorientation B T Subtype.val N.differential),
      (∃ w : P202Specs.ThomClass.Orientation ℤ N r, Compatible N ν w) ∧
      ∀ (l : SignedCharts A), RepresentsSignedCharts v.val l →
      ∀ (o : P202Specs.LocalOrientation.Orientation ℤ (forgetSmooth A)),
        OrientationSpec.Matches ℤ l o.val → ∀ w, Compatible N ν w →
          formula ℤ A N o w (IsSignedCountOfClassValue A T B v ν) := by
  have no (y : Y) (hy : y ∈ s) : False := by simp [hs] at hy
  constructor
  · intro o w
    exact modTwo_formula N o w fun _ _ g _ x => (no (g x.val) x.property).elim
  intro v ν
  constructor
  · let w : P202Specs.ThomClass.Orientation ℤ N r :=
      { generator := fun p => (no p.val p.property).elim
        generates := fun p => (no p.val p.property).elim
        locally_constant := fun p => (no p.val p.property).elim }
    exact ⟨w, fun p => (no p.val p.property).elim⟩
  intro _ _ o _ w _
  exact signed_formula N o w v ν fun _ _ g _ x => (no (g x.val) x.property).elim

open P202.LocalOrientation
local notation "V" => ModelData.Euclidean

def modelIso (r : ℕ) : localPair (V r) 0 ≅ modelPair.{0} r where
  hom := liftModel r
  inv := { map := TopCat.ofHom ⟨ULift.down, Homeomorph.ulift.continuous⟩
           mapsTo := fun _ h => h }
  hom_inv_id := PairMap.ext _ _ rfl
  inv_hom_id := PairMap.ext _ _ rfl

def euclideanAtlas (r : ℕ) : P202Specs.LocalOrientation.Manifold r (V r) where
  hausdorff := inferInstance
  secondCountable := inferInstance
  atlas := Set.univ
  covers := fun _ => ⟨(Homeomorph.Set.univ (V r)).symm.toOpenPartialHomeomorph,
    Set.mem_univ _, Set.mem_univ _⟩

def modelEvaluation (z : LocalGroup R (V r) 0 r) :
    relativeCohomology R R (modelPair.{0} r) r →ₗ[R] R :=
  (LinearMap.applyₗ (R := R) (M₂ := R)
    ((relativeHomologyFunctor R R r).map (liftModel r) z)).comp
    (Chains.relativePairing_value R R (modelPair.{0} r) r)

theorem modelEvaluation_bijective [IsDomain R] [IsPrincipalIdealRing R]
    (z : LocalGroup R (V r) 0 r) (hz : IsGenerator R z) :
    Function.Bijective (modelEvaluation R z) := by
  let F := relativeCohomologyFunctor R R r
  have h := ConcreteCategory.bijective_of_isIso (F.map (modelIso r).hom.op)
  have e := FiniteSupport.eval_bijective R r (euclideanAtlas r) {0} (Set.finite_singleton _)
  have he := (FiniteSupport.generator_dual R z hz).comp (e.comp h)
  have eq : (modelEvaluation R z : _ → R) = fun g =>
      Chains.relativePairing_value R R _ r (F.map (modelIso r).hom.op g) z := by
    funext g
    exact (pairing_map R (liftModel r) r g z).symm
  rw [eq]
  exact he

theorem normalized_model [IsDomain R] [IsPrincipalIdealRing R] (r : ℕ) (σ : ℤˣ) :
    ∃ (z : LocalGroup R (V r) 0 r) (g : relativeCohomology R R (modelPair.{0} r) r),
      Oriented R (OrientationSpec.frame r) σ z ∧ IsGenerator R z ∧
      IsGenerator R g ∧ modelEvaluation R z g = 1 := by
  obtain ⟨z,⟨hz,hgen⟩,_⟩ := DLinearSign.generators R r _ (OrientationSpec.frame r) σ
  let e := LinearEquiv.ofBijective _ (modelEvaluation_bijective R z hgen)
  refine ⟨z,e.symm 1,hz,hgen,(generator_map_iff R e.symm 1).mpr (generator_one R),?_⟩
  exact e.apply_symm_apply 1

open OrientationSpec Filter Topology
open private smaller smallerIso from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DChartSign

/-- Over the field of two elements every chart represents the canonical
orientation, even if the manifold is not orientable over the integers. -/
theorem modTwo_chart
    (o : P202Specs.LocalOrientation.Orientation (ZMod 2) (forgetSmooth A))
    (c : Chart r X) (x : c.source) :
    ∃ a : relativeHomology (ZMod 2) (ZMod 2) (chartLocalPair c x) r,
      (relativeHomologyFunctor (ZMod 2) (ZMod 2) r).map (chartInclusion c x) a = o.val x.val ∧
      Oriented (ZMod 2) (frame r) 1
        ((relativeHomologyFunctor (ZMod 2) (ZMod 2) r).map (centered c x) a) := by
  let F := relativeHomologyFunctor (ZMod 2) (ZMod 2) r
  obtain ⟨z,⟨hz,hgen⟩,_⟩ := DLinearSign.generators (ZMod 2) r _ (frame r) 1
  have : IsIso (F.map (centered c x)) := JointTopology.Orientation.centered_iso c x _
  have : IsIso (F.map (chartInclusion c x)) :=
    chartExcision (ZMod 2) r X (forgetSmooth A) c x r
  let e := LinearEquiv.ofBijective (F.map (centered c x)).hom
    (ConcreteCategory.bijective_of_isIso _)
  let i := LinearEquiv.ofBijective (F.map (chartInclusion c x)).hom
    (ConcreteCategory.bijective_of_isIso _)
  refine ⟨e.symm z,?_,?_⟩
  · apply ((JointTopology.Orientation.modTwo r X (forgetSmooth A)).1 x.val).unique
    · exact (generator_map_iff _ i _).mpr ((generator_map_iff _ e.symm _).mpr hgen)
    · exact o.property.1 _
  · change Oriented _ _ _ (e (e.symm z))
    rwa [e.apply_symm_apply]

/-- Restrict a centered chart to any prescribed neighborhood of zero,
avoiding the other points of a finite support. -/
theorem isolate [T1Space X] (P : Set X) (hp : P.Finite) (x : P)
    (c : Chart r X) (hx : x.val ∈ c.source)
    (W : Set (V r)) (hW : W ∈ 𝓝 0)
    (o : LocalChoice R r X) (σ : ℤˣ)
    (a : relativeHomology R R (chartLocalPair c ⟨x.val,hx⟩) r)
    (ha : (relativeHomologyFunctor R R r).map (chartInclusion c ⟨x.val,hx⟩) a = o x.val)
    (hσ : Oriented R (frame r) σ
      ((relativeHomologyFunctor R R r).map (centered c ⟨x.val,hx⟩) a)) :
    ∃ (U : Patch (V r)) (j : U.cut.excised ⟶ supportedPair X P)
      (b : relativeHomology R R U.cut.excised r), U.carrier ⊆ W ∧
      (∀ z, j.map z = c.symm (JointTopology.Orientation.shift c ⟨x.val,hx⟩ z.val)) ∧
      (∀ y : P, y ≠ x → ∀ t, j.map t ≠ y.val) ∧
      (relativeHomologyFunctor R R r).map (j ≫ pointMap x.property) b = o x.val ∧
      Oriented R (frame r) σ ((relativeHomologyFunctor R R r).map U.cut.inclusion b) := by
  let v : c.source := ⟨x.val,hx⟩
  let D := JointTopology.Orientation.domain c v
  let t := JointTopology.Orientation.shift c v
  have ht : Continuous t := (continuous_id.add continuous_const).subtype_mk _
  have h0 : t 0 = c x.val := Subtype.ext (zero_add _)
  have hc : ContinuousAt (c.symm ∘ t) 0 :=
    (c.continuousAt_symm (by rw [h0]; exact c.map_source hx)).comp ht.continuousAt
  have hmem : (c.symm ∘ t) ⁻¹' (P \ {x.val})ᶜ ∈ 𝓝 0 := by
    apply hc.preimage_mem_nhds
    apply (hp.sdiff).isClosed.isOpen_compl.mem_nhds
    simp [Function.comp_apply,h0,c.left_inv hx]
  obtain ⟨L,hL,hopen,hz⟩ := mem_nhds_iff.mp
    (inter_mem (inter_mem hW (D.isOpen.mem_nhds D.origin)) hmem)
  let U : Patch (V r) := ⟨L,hopen,hz⟩
  have sub : U.carrier ⊆ D.carrier := fun _ h => (hL h).1.2
  let i := smaller (B := U) (U := D) sub
  let e := JointTopology.Orientation.chartIso c v
  let l := i ≫ e.inv ≫ chartInclusion c v
  have onlyHit (z : U.cut.excised.space) (h : l.map z ∈ P) : l.map z = x.val := by
    by_contra hne
    exact (hL (not_not.mp z.property)).2 ⟨h,hne⟩
  let j : U.cut.excised ⟶ supportedPair X P :=
    ⟨l.map,fun z hz h => l.mapsTo hz (onlyHit z h)⟩
  let F := relativeHomologyFunctor R R r
  have : IsIso (F.map i) := smallerIso R (B := U) (U := D) sub r
  obtain ⟨b,hb⟩ := (ConcreteCategory.bijective_of_isIso (F.map i)).2 (F.map e.hom a)
  refine ⟨U,j,b,fun _ h => (hL h).1.1,fun _ => rfl,?_,?_,?_⟩
  · intro y hy z h
    change l.map z = y.val at h
    exact hy (Subtype.ext (h.symm.trans (onlyHit z (h.symm ▸ y.property))))
  · change F.map (i ≫ e.inv ≫ chartInclusion c v) b = _
    rw [Functor.map_comp, ModuleCat.comp_apply, hb, ← ModuleCat.comp_apply,
      ← Functor.map_comp, Iso.hom_inv_id_assoc]
    exact ha
  · have eq : U.cut.inclusion = i ≫ D.cut.inclusion := rfl
    change Oriented R _ _ (F.map U.cut.inclusion b)
    rw [eq,Functor.map_comp, ModuleCat.comp_apply,hb,← ModuleCat.comp_apply,← Functor.map_comp]
    exact hσ

/-- Any mod-two orientation is represented in any fiber chart by the
unique normalized generator. -/
theorem modTwo_model (N : NormalBundle B T Subtype.val)
    (w : P202Specs.ThomClass.Orientation (ZMod 2) N (n-k))
    (a p : s) (h : p ∈ (normalBundle N).baseSet a) :
    ∃ (z : LocalGroup (ZMod 2) (V (n-k)) 0 (n-k))
      (g : relativeCohomology (ZMod 2) (ZMod 2) (modelPair.{0} (n-k)) (n-k : ℕ)),
      Oriented (ZMod 2) (frame (n-k)) 1 z ∧ modelEvaluation (ZMod 2) z g = 1 ∧
      (relativeCohomologyFunctor (ZMod 2) (ZMod 2) (n-k : ℕ)).map
        (fiberCoordinates N a p h).op g = w.generator p := by
  obtain ⟨z,g,hz,_,hg,he⟩ := normalized_model (ZMod 2) (n-k) 1
  refine ⟨z,g,hz,he,?_⟩
  let F := relativeCohomologyFunctor (ZMod 2) (ZMod 2) (n-k : ℕ)
  let i := F.map (P202.ThomClass.fiberCoordinatesIso N a p h).hom.op
  let e := LinearEquiv.ofBijective i.hom (ConcreteCategory.bijective_of_isIso i)
  apply (modTwo_generator_unique _ (generatorEquiv (ZMod 2) _ (w.generates p)).symm).unique
  · exact (generator_map_iff _ e g).mpr hg
  · exact w.generates p

open Module

def coordWedge {Q : Type} [AddCommGroup Q] [Module ℝ Q]
    (L : Q ≃ₗ[ℝ] V r) : ⋀[ℝ]^r Q :=
  exteriorPower.ιMulti ℝ r (fun i => L.symm ((Pi.basisFun ℝ (Fin r)) i))

def coordCoeff {Q : Type} [AddCommGroup Q] [Module ℝ Q]
    (L : Q ≃ₗ[ℝ] V r) : (⋀[ℝ]^r Q) →ₗ[ℝ] ℝ :=
  exteriorPower.alternatingMapLinearEquiv ((Pi.basisFun ℝ (Fin r)).map L.symm).det

lemma coeff_change {Q : Type} [AddCommGroup Q] [Module ℝ Q]
    (L M : Q ≃ₗ[ℝ] V r) :
    coordCoeff M (coordWedge L) = LinearMap.det (L.symm.trans M).toLinearMap := by
  unfold coordCoeff coordWedge
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, Basis.det_apply,
    ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin r))]
  congr 1
  ext i j
  simp [Basis.toMatrix_apply]

lemma coeff_self {Q : Type} [AddCommGroup Q] [Module ℝ Q] (L : Q ≃ₗ[ℝ] V r) :
    coordCoeff L (coordWedge L) = 1 := by
  simp [coeff_change]

open private sign_cancel from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Orientation

lemma wedge_sign {Q : Type} [AddCommGroup Q] [Module ℝ Q]
    (L M : Q ≃ₗ[ℝ] V r) (σ τ : Bool) (ray : Ray ℝ (⋀[ℝ]^r Q))
    (hL : IsPositive ray (signValue σ • coordWedge L))
    (hM : IsPositive ray (signValue τ • coordWedge M)) :
    let D := (L.symm.trans M).toContinuousLinearEquiv
    (unitSign σ).val * (unitSign τ).val *
      LinearSignSpec.sign (((frame r).trans D).trans (frame r).symm) = 1 := by
  obtain ⟨hne,rfl⟩ := hM
  obtain ⟨t,ht,he⟩ := (OrientationResults.positive_iff_pos_smul _ hne _).mp hL
  have h := congrArg (coordCoeff M) he
  rw [map_smul,map_smul,map_smul,coeff_self,coeff_change,smul_eq_mul,smul_eq_mul,
    smul_eq_mul,mul_one] at h
  apply sign_cancel
  change signValue τ = signValue σ * SignType.sign (LinearMap.det (L.symm.trans M).toLinearMap)
  let d := LinearMap.det (L.symm.trans M).toLinearMap
  change signValue σ * d = t * signValue τ at h
  rcases lt_trichotomy d 0 with hd|hd|hd
  · rw [sign_neg hd]
    cases σ <;> cases τ <;> simp [signValue] at h ⊢ <;> linarith
  · cases σ <;> cases τ <;> simp [signValue,hd] at h <;> linarith
  · rw [sign_pos hd]
    cases σ <;> cases τ <;> simp [signValue] at h ⊢ <;> linarith

open P202.ThomClass

/-- Evaluation on the signed normal generator is independent of the chart. -/
theorem fiber_agree (N : NormalBundle B T Subtype.val)
    (ν : Coorientation B T Subtype.val N.differential)
    (a b p : s) (ha : p ∈ (normalBundle N).baseSet a)
    (hb : p ∈ (normalBundle N).baseSet b) (σ τ : Bool)
    (hσ : IsPositive (ν.val p) (signValue σ • coordWedge (fiberLinearCoordinates N a p ha)))
    (hτ : IsPositive (ν.val p) (signValue τ • coordWedge (fiberLinearCoordinates N b p hb)))
    (z t : LocalGroup ℤ (V (n-k)) 0 (n-k))
    (hz : Oriented ℤ (frame (n-k)) (unitSign σ) z) (gen : IsGenerator ℤ z)
    (ht : Oriented ℤ (frame (n-k)) (unitSign τ) t)
    (g l : relativeCohomology ℤ ℤ (modelPair.{0} (n-k)) (n-k : ℕ))
    (hg : modelEvaluation ℤ z g = 1) (hl : modelEvaluation ℤ t l = 1) :
    (relativeCohomologyFunctor ℤ ℤ (n-k : ℕ)).map (fiberCoordinates N a p ha).op g =
    (relativeCohomologyFunctor ℤ ℤ (n-k : ℕ)).map (fiberCoordinates N b p hb).op l := by
  let F := relativeCohomologyFunctor ℤ ℤ (n-k : ℕ)
  let H := relativeHomologyFunctor ℤ ℤ (n-k : ℕ)
  let L := fiberLinearCoordinates N a p ha
  let M := fiberLinearCoordinates N b p hb
  let D := (L.symm.trans M).toContinuousLinearEquiv
  let e := fiberCoordinatesIso N a p ha
  let j := fiberCoordinates N b p hb
  have commute : liftModel (n-k) ≫ e.inv ≫ j = induced D ≫ liftModel (n-k) := by
    apply PairMap.ext
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro v
    let y : Fiber N p := ⟨⟨p,L.symm v⟩,rfl⟩
    have eq : e.inv.map (ULift.up v) = y := by
      apply (P202Specs.ThomClass.fiberChart N a p ha).injective
      rw [show e.inv.map (ULift.up v) =
        (P202Specs.ThomClass.fiberChart N a p ha).symm (ULift.up v) from rfl,
        Homeomorph.apply_symm_apply]
      exact ULift.ext (L.apply_symm_apply v).symm
    change j.map (e.inv.map (ULift.up v)) = _
    rw [eq]
    rfl
  have act : H.map (induced D) z = t := by
    rw [DLinearSign.action ℤ _ _ _ _ _ D _ _ _ _ hz ht, wedge_sign L M σ τ _ hσ hτ, one_smul]
  apply (ConcreteCategory.bijective_of_isIso (F.map e.inv.op)).1
  change F.map e.inv.op (F.map e.hom.op g) = F.map e.inv.op (F.map j.op l)
  rw [← ThomLocal.pull_comp, ← ThomLocal.pull_comp, Iso.inv_hom_id, op_id, CategoryTheory.Functor.map_id]
  change g = F.map (e.inv ≫ j).op l
  apply (modelEvaluation_bijective ℤ z gen).1
  rw [hg]
  change 1 = Chains.relativePairing_value ℤ ℤ _ (n-k : ℕ) _ (H.map (liftModel (n-k)) z)
  rw [pairing_map, ← ModuleCat.comp_apply, ← Functor.map_comp, commute,
    Functor.map_comp, ModuleCat.comp_apply, act]
  exact hl.symm

def stdCoeff (r : ℕ) : (⋀[ℝ]^r (V r)) →ₗ[ℝ] ℝ :=
  exteriorPower.alternatingMapLinearEquiv (Pi.basisFun ℝ (Fin r)).det

lemma stdCoeff_cont {p : X} (L : X → V n →ₗ[ℝ] V r)
    (hL : ∀ v, ContinuousAt (fun y => L y v) p) (ξ : ⋀[ℝ]^r (V n)) :
    ContinuousAt (fun y => stdCoeff r (exteriorPower.map r (L y) ξ)) p := by
  have hξ : ξ ∈ Submodule.span ℝ (Set.range (exteriorPower.ιMulti ℝ r (M := V n))) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction hξ using Submodule.span_induction with
  | zero => simp only [map_zero]; exact continuousAt_const
  | add x y _ _ hx hy => simp only [map_add]; exact hx.add hy
  | smul a x _ hx => simp only [map_smul]; exact hx.const_smul a
  | mem v h =>
    obtain ⟨v,rfl⟩ := h
    simp only [exteriorPower.map_apply_ιMulti,stdCoeff,
      exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,Pi.basisFun_det_apply]
    have h : ContinuousAt (fun y => (L y) ∘ v) p :=
      continuousAt_pi.mpr fun i => hL (v i)
    exact continuous_id.matrix_det.continuousAt.comp h

lemma normal_expansion {Q : Type} [AddCommGroup Q] [Module ℝ Q]
    (L : Q ≃ₗ[ℝ] V r) (ξ : ⋀[ℝ]^r Q) :
    stdCoeff r (exteriorPower.map r L.toLinearMap ξ) • coordWedge L = ξ := by
  have : FiniteDimensional ℝ Q := FiniteDimensional.of_injective L.toLinearMap L.injective
  have h : finrank ℝ (⋀[ℝ]^r Q) = 1 := by
    simp [exteriorPower.finrank_eq,L.finrank_eq,ModelData.Euclidean]
  have hn : coordWedge L ≠ 0 := by
    intro he
    have e := coeff_self L
    rw [he,map_zero] at e
    exact zero_ne_one e
  obtain ⟨t,rfl⟩ := exists_smul_eq_of_finrank_eq_one h hn ξ
  have he : stdCoeff r (exteriorPower.map r L.toLinearMap (coordWedge L)) = 1 := by
    unfold stdCoeff coordWedge
    rw [exteriorPower.map_apply_ιMulti,exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    simpa only [Function.comp_def, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using (Pi.basisFun ℝ (Fin r)).det_self
  rw [map_smul,map_smul,he,smul_eq_mul,mul_one]

/-- Chart coordinates of a locally positive multivector. Only the signed
scalar in top degree needs to be continuous at the center. -/
def LocalLift (N : NormalBundle B T Subtype.val)
    (ν : Coorientation B T Subtype.val N.differential) (p : s) : Prop :=
  ∃ (a : s) (f : s → ℝ), ContinuousAt f p ∧
    ∀ᶠ y in 𝓝 p, ∃ h : y ∈ (normalBundle N).baseSet a,
      IsPositive (ν.val y) (f y • coordWedge (fiberLinearCoordinates N a y h))

lemma local_sign (N : NormalBundle B T Subtype.val)
    (ν : Coorientation B T Subtype.val N.differential) (H : ∀ p, LocalLift N ν p) (p : s) :
    ∃ (a : s) (b : Bool) (U : Set s), IsOpen U ∧ p ∈ U ∧
      ∀ y ∈ U, ∃ h : y ∈ (normalBundle N).baseSet a,
        IsPositive (ν.val y) (signValue b • coordWedge (fiberLinearCoordinates N a y h)) := by
  obtain ⟨a,f,hc,hpos⟩ := H p
  have hne : f p ≠ 0 := by
    intro e
    obtain ⟨_,h,_⟩ := hpos.self_of_nhds
    exact h (by rw [e,zero_smul])
  obtain ⟨b,hb⟩ : ∃ b, 0 < signValue b * f p := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨false,by simpa [signValue]⟩
    · exact ⟨true,by simpa [signValue]⟩
  have hh := (continuousAt_const.mul hc).eventually (lt_mem_nhds hb)
  obtain ⟨U,hU,op,mem⟩ := mem_nhds_iff.mp (hpos.and hh)
  refine ⟨a,b,U,op,mem,?_⟩
  intro y hy
  obtain ⟨⟨h,hp⟩,hs⟩ := hU hy
  refine ⟨h,?_⟩
  obtain ⟨hne,rfl'⟩ := hp
  rw [← rfl']
  apply (OrientationResults.positive_iff_pos_smul _ hne _).mpr
  change 0 < signValue b * f y at hs
  have hn := right_ne_zero_of_mul hs.ne'
  refine ⟨signValue b / f y,?_,by rw [smul_smul,div_mul_cancel₀ _ hn]⟩
  rcases mul_pos_iff.mp hs with H|H
  · exact div_pos H.1 H.2
  · exact div_pos_of_neg_of_neg H.1 H.2

theorem compatible_exists (N : NormalBundle B T Subtype.val)
    (ν : Coorientation B T Subtype.val N.differential) (dim : k+r=n)
    (H : ∀ p, LocalLift N ν p) :
    ∃ w : P202Specs.ThomClass.Orientation ℤ N r, Compatible N ν w := by
  have ed : r = n-k := by omega
  subst r
  choose a b U ho hm h using local_sign N ν H
  choose sub hp using h
  choose z g hz gen hg he using fun p : s => normalized_model ℤ (n-k) (unitSign (b p))
  let C : ThomLocalSpec.ChartData ℤ N (n-k) :=
    { a := a
      U := U
      opened := ho
      mem := hm
      sub := fun p _ hx => sub p _ hx
      g := g
      generates := hg
      agree := fun p q x h₁ h₂ => fiber_agree N ν (a p) (a q) x (sub p x h₁) (sub q x h₂)
        (b p) (b q) (hp p x h₁) (hp q x h₂) (z p) (z q) (hz p) (gen p) (hz q)
        (g p) (g q) (he p) (he q) }
  obtain ⟨w,hw⟩ := ThomLocal.assemble ℤ N C
  exact ⟨w,fun p => ⟨a p,sub p p (hm p),b p,g p,z p,hp p p (hm p),hz p,
    hw p p (hm p),rfl,he p⟩⟩

section Projection
set_option backward.isDefEq.respectTransparency true
set_option backward.defeqAttrib.useBackward false
set_option maxHeartbeats 300000
open TangentData TangentBundleData
open scoped Classical

abbrev qAt (N : NormalBundle B T Subtype.val) (p : s) := Submodule.mkQ (R := ℝ) (M := TangentData.TangentSpace T p.val) (N.differential p).range
def normalProjectionAt (N : NormalBundle B T Subtype.val) (a : s)
    (K : FiberCoordinates T) (d : ModelData.ModelChart n .euclidean Y) (hd : d ∈ T.smoothStructure.val)
    (y : s) : V n →ₗ[ℝ] V (n-k) :=
  if h : y.val ∈ d.source ∧ y ∈ (normalBundle N).baseSet a then
    (fiberLinearCoordinates N a y h.2).toLinearMap.comp
      ((qAt N y).comp (K.equiv d hd y.val h.1).symm.toLinearMap)
  else 0
theorem projection_cont (N : NormalBundle B T Subtype.val) (a p : s)
    (hp : p ∈ (normalBundle N).baseSet a)
    (K : FiberCoordinates T) (d : ModelData.ModelChart n .euclidean Y) (hd : d ∈ T.smoothStructure.val)
    (hx : p.val ∈ d.source) (v : V n) :
    ContinuousAt (fun y => normalProjectionAt N a K d hd y v) p := by
  let := N.ambientRealization.space.topology
  let := N.pullback.space.topology
  let i : BundleOperationsData.TangentIndex T := ⟨d,hd⟩
  let e := N.pullback.space.bundle.trivialization i
  let : e.IsLinear ℝ := N.pullback.space.bundle.linear i
  let f := (normalBundle N).trivialization a
  have h₁ : p ∈ e.baseSet := by
    unfold e
    rw [N.pullback.space.bundle.trivialization_baseSet, N.pullback.baseSet,
      N.ambientRealization.baseSet]
    exact hx
  have h₂ : p ∈ f.baseSet := by
    unfold f
    rwa [(normalBundle N).trivialization_baseSet]
  let P := Bundle.TotalSpace (V n) (fun y : s => TangentData.TangentSpace T y.val)
  let lift : s → P := fun y => ⟨y,e.symm y v⟩
  let q : P → NormalTotal N := fun z => ⟨z.proj,qAt N z.proj z.snd⟩
  have hq : Continuous q := continuous_iff_continuousAt.mpr fun z => (N.quotient.projection_smooth z).1
  have hl : ContinuousAt lift p := by
    have he := e.continuousOn_symm.continuousAt ((e.open_baseSet.prod isOpen_univ).mem_nhds
      (show (p,v) ∈ e.baseSet ×ˢ (Set.univ : Set (V n)) from ⟨h₁,Set.mem_univ v⟩))
    exact he.comp (f := fun y => (y,v)) (continuous_id.prodMk continuous_const).continuousAt
  have hf : ContinuousAt f (q (lift p)) := f.toOpenPartialHomeomorph.continuousAt (f.mem_source.mpr h₂)
  apply (hf.comp (f := q ∘ lift) (hq.continuousAt.comp (f := lift) hl)).snd.congr
  filter_upwards [(d.open_source.preimage continuous_subtype_val).mem_nhds hx,
    f.open_baseSet.mem_nhds h₂, e.open_baseSet.mem_nhds h₁] with y hy hyf hye
  have hy' : y ∈ (normalBundle N).baseSet a := by
    rwa [← (normalBundle N).trivialization_baseSet]
  have hE : e.linearEquivAt ℝ y hye = K.equiv d hd y.val hy := by
    apply LinearEquiv.ext
    intro u
    have H : y.val ∈ N.ambientRealization.space.bundle.baseSet i := by
      rw [N.ambientRealization.baseSet]
      exact hy
    exact (N.pullback.coordinates i y H u).trans
      ((N.ambientRealization.coordinates i y.val hy u).trans
        (DFunLike.congr_fun (TangentBundle.chartCoordinates_unique
          (N.ambientTangent.fiberCoordinates.isCoordinates d hd y.val hy)
          (K.isCoordinates d hd y.val hy)) u))
  rw [normalProjectionAt,dite_eq_left ⟨hy,hy'⟩,← hE]
  rfl

lemma expansion_pos {Q : Type} [AddCommGroup Q] [Module ℝ Q]
    (L : Q ≃ₗ[ℝ] V r) (J : V n →ₗ[ℝ] Q) (ξ : ⋀[ℝ]^r (V n))
    (ray : Ray ℝ (⋀[ℝ]^r Q)) (h : IsPositive ray (exteriorPower.map r J ξ)) :
    IsPositive ray (stdCoeff r (exteriorPower.map r (L.toLinearMap.comp J) ξ) • coordWedge L) := by
  rw [exteriorPower.map_comp,LinearMap.comp_apply,normal_expansion]
  exact h

theorem coorientation_lift (N : NormalBundle B T Subtype.val)
    (ν : Coorientation B T Subtype.val N.differential) (p : s) :
    LocalLift N ν p := by
  obtain ⟨a,ha⟩ := (normalBundle N).covers p
  obtain ⟨K,d,hd,ξ,hξ⟩ := ν.property.2 p
  obtain ⟨hx,_⟩ := hξ.self_of_nhds
  let f := fun y => stdCoeff (n-k) (exteriorPower.map (n-k) (normalProjectionAt N a K d hd y) ξ)
  have hc : ContinuousAt f p := stdCoeff_cont _ (projection_cont N a p ha K d hd hx) ξ
  have ho : IsOpen ((normalBundle N).baseSet a) := by
    rw [← (normalBundle N).trivialization_baseSet]
    exact Bundle.Trivialization.open_baseSet _
  have hpos : ∀ᶠ y in 𝓝 p, ∃ h : y ∈ (normalBundle N).baseSet a,
      IsPositive (ν.val y) (f y • coordWedge (fiberLinearCoordinates N a y h)) := by
    filter_upwards [ho.mem_nhds ha,hξ] with y hy h
    obtain ⟨hy',hh⟩ := h
    refine ⟨hy,?_⟩
    unfold f normalProjectionAt
    rw [dite_eq_left ⟨hy',hy⟩]
    exact expansion_pos (fiberLinearCoordinates N a y hy)
      ((qAt N y).comp (K.equiv d hd y.val hy').symm.toLinearMap) ξ (ν.val y) hh
  exact ⟨a,f,hc,hpos⟩
end Projection

theorem compatible_orientation (N : NormalBundle B T Subtype.val)
    (ν : Coorientation B T Subtype.val N.differential) (dim : k+r=n) :
    ∃ w : P202Specs.ThomClass.Orientation ℤ N r, Compatible N ν w :=
  compatible_exists N ν dim (coorientation_lift N ν)

/-- Compare the scalar obtained from chart calculation with a sign specified
by a positive determinant vector and its signed image under the quotient
derivative. The argument works for the zeroth exterior power as well. -/
lemma derivative_scalar {U Q : Type} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup Q] [Module ℝ Q] (L : U ≃ₗ[ℝ] V r) (M : Q ≃ₗ[ℝ] V r)
    (q : U ≃ₗ[ℝ] Q) (σ τ : Bool) (o : Ray ℝ (⋀[ℝ]^r U)) (ν : Ray ℝ (⋀[ℝ]^r Q))
    (hL : IsPositive o (signValue σ • coordWedge L))
    (hM : IsPositive ν (signValue τ • coordWedge M))
    (ε : ℤ) (he : ε = 1 ∨ ε = -1)
    (ξ : ⋀[ℝ]^r U) (hξ : IsPositive o ξ)
    {J : U →ₗ[ℝ] Q} (hJ : q.toLinearMap = J)
    (hp : IsPositive ν ((ε : ℝ) • exteriorPower.map r J ξ)) :
    let D := ((L.symm.trans q).trans M).toContinuousLinearEquiv
    (unitSign σ).val * (unitSign τ).val *
      LinearSignSpec.sign (((frame r).trans D).trans (frame r).symm) = ε := by
  subst J
  let A := q.symm.trans L
  have eq : exteriorPower.map r q.toLinearMap (coordWedge L) = coordWedge A := by
    unfold coordWedge
    rw [exteriorPower.map_apply_ιMulti]
    rfl
  obtain ⟨hn,rfl⟩ := hξ
  obtain ⟨t,ht,heq⟩ := (OrientationResults.positive_iff_pos_smul _ hn _).mp hL
  have h : IsPositive ν ((ε : ℝ) • signValue σ • coordWedge A) := by
    rw [← eq,← map_smul,heq,map_smul,smul_comm (ε : ℝ) t]
    obtain ⟨h,rfl⟩ := hp
    exact (OrientationResults.positive_iff_pos_smul _ h _).mpr ⟨t,ht,rfl⟩
  rcases he with rfl|rfl
  · rw [Int.cast_one,one_smul] at h
    exact wedge_sign A M σ τ _ h hM
  · have h' : IsPositive ν (signValue (!σ) • coordWedge A) := by
      rw [Int.cast_neg,Int.cast_one,smul_smul] at h
      rw [show signValue (!σ) = -1 * signValue σ by cases σ <;> simp [signValue]]
      exact h
    have hs := wedge_sign A M (!σ) τ _ h' hM
    have e : (unitSign (!σ)).val = -(unitSign σ).val := by cases σ <;> decide
    dsimp only at hs
    rw [e,neg_mul,neg_mul,neg_eq_iff_eq_neg] at hs
    exact hs

section SignedPoint
set_option backward.isDefEq.respectTransparency true
set_option backward.defeqAttrib.useBackward false

/-- Transfer the signed image of a positive tangent multivector along the
quotient projection to the two chosen coordinate systems. -/
private lemma sign_at_point (A' : JointTopology.Manifold (n-k) .euclidean X)
    (N : NormalBundle B T Subtype.val)
    (v : SmoothOrientation A') (ν : Coorientation B T Subtype.val N.differential)
    (x : X) (p : s)
    (Df : TangentData.TangentSpace A' x →ₗ[ℝ] TangentData.TangentSpace T p.val)
    (Q : TangentData.TangentSpace A' x ≃ₗ[ℝ] AbstractTubularData.NormalFiber N p)
    (hQ : Q.toLinearMap = (qAt N p).comp Df)
    (L : TangentData.TangentSpace A' x ≃ₗ[ℝ] V (n-k))
    (M : AbstractTubularData.NormalFiber N p ≃ₗ[ℝ] V (n-k)) (σ τ : Bool)
    (hL : IsPositive (v.val x) (signValue σ • coordWedge L))
    (hM : IsPositive (ν.val p) (signValue τ • coordWedge M))
    (ε : ℤ) (he : ε = 1 ∨ ε = -1)
    (ξ : ⋀[ℝ]^(n-k) (TangentData.TangentSpace A' x)) (hξ : IsPositive (v.val x) ξ)
    (hpos : IsPositive (ν.val p) ((ε : ℝ) • exteriorPower.map (n-k)
      ((Submodule.mkQ (R := ℝ) (M := TangentData.TangentSpace T p.val)
        (LinearMap.range (N.differential p))).comp Df)
      (BoundaryOrientationData.castExterior rfl ξ))) :
    let D := ((L.symm.trans Q).trans M).toContinuousLinearEquiv
    (unitSign σ).val * (unitSign τ).val *
      LinearSignSpec.sign (((frame (n-k)).trans D).trans (frame (n-k)).symm) = ε := by
  have h1 := derivative_scalar (r := n-k) (U := TangentData.TangentSpace A' x)
    (Q := AbstractTubularData.NormalFiber N p) L M Q σ τ (v.val x) (ν.val p)
  have h2 := h1 hL hM ε he ξ hξ hQ
  exact h2 hpos

/-- The determinant sign in the two charts, corrected by the two orientation
signs, is precisely the sign of the normal derivative used in the count. -/
lemma normal_chart_sign (A' : JointTopology.Manifold (n-k) .euclidean X)
    (N : NormalBundle B T Subtype.val)
    (v : SmoothOrientation A') (ν : Coorientation B T Subtype.val N.differential)
    (f : C(X,Y)) (hf : HasFiniteTransversePreimageValue A' T B f)
    (x : ↥(f ⁻¹' s)) :
    let p : s := ⟨f x.val,x.property⟩
    ∀ (Df : TangentData.TangentSpace A' x.val →ₗ[ℝ] TangentData.TangentSpace T p.val),
    DifferentialData.IsDifferential A' T f x.val Df →
    ∀ (Q : TangentData.TangentSpace A' x.val ≃ₗ[ℝ] AbstractTubularData.NormalFiber N p),
    Q.toLinearMap = (qAt N p).comp Df →
    ∀ (L : TangentData.TangentSpace A' x.val ≃ₗ[ℝ] V (n-k))
      (M : AbstractTubularData.NormalFiber N p ≃ₗ[ℝ] V (n-k)) (σ τ : Bool),
    IsPositive (v.val x.val) (signValue σ • coordWedge L) →
    IsPositive (ν.val p) (signValue τ • coordWedge M) →
      let D := ((L.symm.trans Q).trans M).toContinuousLinearEquiv
      (unitSign σ).val * (unitSign τ).val *
        LinearSignSpec.sign (((frame (n-k)).trans D).trans (frame (n-k)).symm) =
        normalSignValue A' T B v ν f hf.1 x := by
  dsimp only
  intro Df hDf Q hQ L M σ τ hL hM
  obtain ⟨_,he,ξ,hξ,hpos⟩ := Endpoint.normalDerivativeSign v ν hf x Df hDf
  have h1 := sign_at_point A' N v ν x.val ⟨f x.val,x.property⟩ Df Q hQ L M σ τ hL hM
  have h2 := h1 (normalSignValue A' T B v ν f hf.1 x) he ξ hξ
  exact h2 hpos

/-- Write compatibility using the actual codimension on both sides, so the
transport of the local generator along the dimension equality disappears. -/
lemma signed_model (N : NormalBundle B T Subtype.val)
    (ν : Coorientation B T Subtype.val N.differential)
    (w : P202Specs.ThomClass.Orientation ℤ N (n-k)) (hw : Compatible N ν w) (p : s) :
    ∃ (b : s) (hb : p ∈ (normalBundle N).baseSet b) (τ : Bool)
      (g : relativeCohomology ℤ ℤ (modelPair.{0} (n-k)) ↑(n-k))
      (z : LocalGroup ℤ (V (n-k)) 0 (n-k)),
      IsPositive (ν.val p) (signValue τ • coordWedge (fiberLinearCoordinates N b p hb)) ∧
      Oriented ℤ (frame (n-k)) (unitSign τ) z ∧
      (relativeCohomologyFunctor ℤ ℤ ↑(n-k)).map (fiberCoordinates N b p hb).op g =
        w.generator p ∧ modelEvaluation ℤ z g = 1 := by
  obtain ⟨b,hb,τ,g,z,hM,hτ,hg,_,heval⟩ := hw p
  exact ⟨b,hb,τ,g,z,hM,hτ,hg,heval⟩

end SignedPoint

section Local
open TangentBundleData
variable [CompactSpace s]

/-- Read the restriction to a single hit in any chart representing the normal
orientation. The tubular derivative and the pullback use the same inverse
tubular map and the same change of fiber coordinates. -/
theorem normal_evaluation (A' : JointTopology.Manifold (n-k) .euclidean X)
    (N : NormalBundle B T Subtype.val)
    (w : P202Specs.ThomClass.Orientation R N (n-k))
    (u : relativeCohomology R R (ambientPair (@Subtype.val Y s)) ↑(n-k))
    (hu : ThomSpec.embedded R N w u)
    (f : C(X,Y)) (hf : HasFiniteTransversePreimageValue A' T B f)
    (x : ↥(f ⁻¹' s)) (o : LocalChoice R (n-k) X)
    (c : Chart (n-k) X) (hc : c ∈ A'.smoothStructure.val) (hx : x.val ∈ c.source)
    (E : FiberCoordinates A') (σ τ : ℤˣ)
    (v : relativeHomology R R (chartLocalPair c ⟨x.val,hx⟩) ↑(n-k))
    (hv : (relativeHomologyFunctor R R ↑(n-k)).map (chartInclusion c ⟨x.val,hx⟩) v = o x.val)
    (hσ : Oriented R (frame (n-k)) σ
      ((relativeHomologyFunctor R R ↑(n-k)).map (centered c ⟨x.val,hx⟩) v))
    (z : LocalGroup R (V (n-k)) 0 (n-k))
    (hτ : Oriented R (frame (n-k)) τ z)
    (g : relativeCohomology R R (modelPair.{0} (n-k)) ↑(n-k))
    (heval : modelEvaluation R z g = 1) :
    let p : s := ⟨f x.val,x.property⟩
    ∀ (b : s) (hb : p ∈ (normalBundle N).baseSet b),
    (relativeCohomologyFunctor R R ↑(n-k)).map (fiberCoordinates N b p hb).op g = w.generator p →
    ∃ (Df : TangentData.TangentSpace A' x.val →ₗ[ℝ] TangentData.TangentSpace T p.val),
      DifferentialData.IsDifferential A' T f x.val Df ∧
      ∃ (Q : TangentData.TangentSpace A' x.val ≃ₗ[ℝ] AbstractTubularData.NormalFiber N p),
        Q.toLinearMap = (qAt N p).comp Df ∧
        let C := E.equiv c hc x.val hx
        let M := fiberLinearCoordinates N b p hb
        let D := ((C.symm.trans Q).trans M).toContinuousLinearEquiv
        LocalCalculation R f u o x
          ((σ.val * τ.val * LinearSignSpec.sign (((frame (n-k)).trans D).trans
            (frame (n-k)).symm) : ℤ) • (1 : R)) ∧
        (CharP R 2 → LocalCalculation R f u o x 1) := by
  intro p b hb hg
  have hn : k ≤ n := Nat.le.intro hf.1
  obtain ⟨K,hK⟩ := (ThomLocal.normalized R hf.2.1 N (fun _ => rfl) w).1
  obtain ⟨_,G,_,hG,_,heG⟩ := tubular_smoothRepresentatives N K p
  obtain ⟨hcont,hzero,Df,hDf,Q,hQ,a,ha,hgerm⟩ :=
    ThomNormalGerm.normal_germ T B hn hf.2.1 N K hK G hG heG A' f hf x c hc hx E
  obtain ⟨W,hW,hpull⟩ := ThomNormalPullback.local_pullback hn hf.2.1 N K hK
    G hG heG p a b ha hb R w u hu g hg
  let m := fun t : V (n-k) => c.symm (JointTopology.Orientation.shift c ⟨x.val,hx⟩ t)
  have hm : (f ∘ m) ⁻¹' W ∈ 𝓝 0 := by
    apply hcont.preimage_mem_nhds
    rwa [hzero]
  let : T2Space X := A'.topologicalManifold.hausdorff
  obtain ⟨U,j,v',hsub,hj,hmiss,hx',hv'⟩ :=
    isolate R (f ⁻¹' s) hf.2.2.2.2 x c hx _ hm o σ v hv hσ
  have him (t : U.cut.excised.space) : (j ≫ supportedMap s f).map t ∈ W := by
    change f (j.map t) ∈ W
    rw [hj]
    exact hsub (not_not.mp t.property)
  obtain ⟨l,hl,he⟩ := hpull U.cut.excised (j ≫ supportedMap s f) him
  refine ⟨Df,hDf,Q,hQ,chart_calculation R f u o x U j hmiss v' hx' σ τ hv' z hτ
    g heval l he _ _ (hgerm b hb) ?_⟩
  intro t
  exact (hl t).trans (congrArg (fun y : X => fiberLinearCoordinates N b p hb
    ((fiberLinearCoordinates N a p ha).symm
      (((normalBundle N).trivialization a (G (f y))).2))) (hj t))

theorem modTwo_local (A' : JointTopology.Manifold (n-k) .euclidean X)
    (N : NormalBundle B T Subtype.val)
    (o : P202Specs.LocalOrientation.Orientation (ZMod 2) (forgetSmooth A'))
    (w : P202Specs.ThomClass.Orientation (ZMod 2) N (n-k))
    (u : relativeCohomology (ZMod 2) (ZMod 2) (ambientPair (@Subtype.val Y s)) ↑(n-k))
    (hu : ThomSpec.embedded (ZMod 2) N w u)
    (f : C(X,Y)) (hf : HasFiniteTransversePreimageValue A' T B f)
    (x : ↥(f ⁻¹' s)) : LocalCalculation (ZMod 2) f u o.val x 1 := by
  let p : s := ⟨f x.val,x.property⟩
  obtain ⟨c,hc,hx⟩ := A'.smoothStructure.property.1.1 x.val
  obtain ⟨E⟩ := TangentBundle.fiberCoordinates_exists A'
  obtain ⟨v,hv,hσ⟩ := modTwo_chart o c ⟨x.val,hx⟩
  obtain ⟨b,hb⟩ := (normalBundle N).covers p
  obtain ⟨z,g,hτ,heval,hg⟩ := modTwo_model N w b p hb
  obtain ⟨_,_,_,_,_,h⟩ := normal_evaluation (ZMod 2) A' N w u hu f hf x o.val
    c hc hx E 1 1 v hv hσ z hτ g heval b hb hg
  exact h inferInstance

private lemma integer_smul_one {a b : ℤ} (h : a = b) : a • (1 : ℤ) = b := by
  rw [zsmul_eq_mul, Int.cast_id, mul_one, h]

set_option backward.isDefEq.respectTransparency true in
set_option backward.defeqAttrib.useBackward false in
theorem signed_local (A' : JointTopology.Manifold (n-k) .euclidean X)
    (N : NormalBundle B T Subtype.val)
    (v : SmoothOrientation A') (ν : Coorientation B T Subtype.val N.differential)
    (l : SignedCharts A') (hl : RepresentsSignedCharts v.val l)
    (o : P202Specs.LocalOrientation.Orientation ℤ (forgetSmooth A'))
    (ho : OrientationSpec.Matches ℤ l o.val)
    (w : P202Specs.ThomClass.Orientation ℤ N (n-k)) (hw : Compatible N ν w)
    (u : relativeCohomology ℤ ℤ (ambientPair (@Subtype.val Y s)) ↑(n-k))
    (hu : ThomSpec.embedded ℤ N w u)
    (f : C(X,Y)) (hf : HasFiniteTransversePreimageValue A' T B f)
    (x : ↥(f ⁻¹' s)) :
    LocalCalculation ℤ f u o.val x (normalSignValue A' T B v ν f hf.1 x) := by
  let p : s := ⟨f x.val,x.property⟩
  obtain ⟨c,hc,hx⟩ := A'.smoothStructure.property.1.1 x.val
  obtain ⟨E⟩ := TangentBundle.fiberCoordinates_exists A'
  let σ := l.sign c hc ⟨x.val,hx⟩
  obtain ⟨v₀,hv,hσ⟩ := ho c hc ⟨x.val,hx⟩
  obtain ⟨b,hb,τ,g,z,hM,hτ,hg,heval⟩ := signed_model N ν w hw p
  obtain ⟨Df,hDf,Q,hQ,hcalc,_⟩ := normal_evaluation ℤ A' N w u hu f hf x o.val
    c hc hx E (unitSign σ) (unitSign τ) v₀ hv hσ z hτ g heval b hb hg
  let L := E.equiv c hc x.val hx
  let M := fiberLinearCoordinates N b p hb
  have hL : IsPositive (v.val x.val) (signValue σ • coordWedge L) :=
    hl E c hc ⟨x.val,hx⟩
  have eq := normal_chart_sign A' N v ν f hf x Df hDf Q hQ L M σ τ hL hM
  exact Eq.mp (congrArg (LocalCalculation ℤ f u o.val x) (integer_smul_one eq)) hcalc

end Local

/-- TOP02-2.7. The evaluation on the fundamental class computes the count
of any transverse representative of the smooth map's homotopy class. -/
theorem thomCount : thomCountType := by
  intro r n k X Y _ _ A T s B _ dim _ hs _ _ _ N
  have er : r = n-k := by omega
  subst r
  let : CompactSpace s := isCompact_iff_compactSpace.mp hs
  constructor
  · intro o w
    exact modTwo_formula N o w (modTwo_local A N o w)
  intro v ν
  refine ⟨compatible_orientation N ν dim, ?_⟩
  intro l hl o ho w hw
  exact signed_formula N o w v ν (signed_local A N v ν l hl o ho w hw)

end JointTopology.ThomCount
