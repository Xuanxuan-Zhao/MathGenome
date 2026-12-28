import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BCycleTest
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BSmoothClassify
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BDeRham
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.CellularComparison
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.UniversalCoefficients

noncomputable section
namespace JointTopology.Bundles.CycleTest
open CategoryTheory HomologicalComplex P202Specs.SingularChains P202Specs.RelativeSingularChains
open Geo0702.Cohomology.Spec
open P202.Homology.CellularComparison P202.UniversalCoefficientsCohomology
open scoped Simplicial
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

private lemma supported (X : TopCat.{0}) (q : ℕ) (z : homology ℝ ℝ X q) :
    ∃ C : Set X, IsCompact C ∧ ∀ U : Set X, C ⊆ U →
      ∃ w : homology ℝ ℝ (TopCat.of U) q,
        homologyMap ((ordinaryFunctor ℝ ℝ).map (inc U)) (q : ℤ) w = z := by
  classical
  let K := ordinaryComplex ℝ ℝ X
  let i : ℤ := q
  obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ i)).mp inferInstance z
  let c : Chains ℝ X q := (ordinaryNonnegativeIso ℝ ℝ X q).hom (K.iCycles i a)
  let C : Set X := ⋃ s : c.support, Set.range (simplexEquiv X q s.val)
  refine ⟨C, isCompact_iUnion (fun s =>
    isCompact_range (simplexEquiv X q s.val).continuous), ?_⟩
  intro U hU
  let P : Pair := ⟨X,U⟩
  obtain ⟨b,hb⟩ := (Finsupp.mem_range_mapDomain_iff _
    (P202.RelativeSingularChains.simplex_injective P q) c).mpr (by
      intro s hs
      by_contra h
      apply hs
      apply (P202.RelativeSingularChains.simplex_image P q s).mpr
      intro t
      exact hU (Set.mem_iUnion.mpr ⟨⟨s,Finsupp.mem_support_iff.mpr h⟩,t,rfl⟩))
  let F := inclusion (ordinaryFunctor ℝ ℝ) P
  let d := (ordinaryNonnegativeIso ℝ ℝ P.sub q).inv b
  have hd : F.f i d = K.iCycles i a := by
    have e := congrArg (fun g => g b) (P202.CupProduct.ordinary_chainMap_degree ℝ P.inclusion q)
    change F.f i d = (ordinaryNonnegativeIso ℝ ℝ X q).inv
      (Finsupp.mapDomain _ b) at e
    rw [hb] at e
    exact e.trans (Iso.hom_inv_id_apply _ _)
  obtain ⟨y,_,hy⟩ := lift_cycle_of_chain (ordinaryComplex ℝ ℝ P.sub) i F a d hd
  refine ⟨(ordinaryComplex ℝ ℝ P.sub).homologyπ i y, ?_⟩
  have e := congrArg (fun g => g y) (homologyπ_naturality F i)
  simp only [ModuleCat.comp_apply] at e
  exact e.trans (congrArg (K.homologyπ i) hy)

private lemma pairing {X Y : TopCat.{0}} (f : X ⟶ Y) (i : ℤ)
    (x : Absolute ℝ Y i) (z : homology ℝ ℝ X i) :
    eval ℝ X i (Geo0702.Cohomology.Spec.pullback ℝ f i x) z =
      eval ℝ Y i x (homologyMap ((ordinaryFunctor ℝ ℝ).map f) i z) := by
  have e := evaluation_natural ℝ ℝ ℝ ((ordinaryFunctor ℝ ℝ).map f) LinearMap.id i x z
  rw [dualMap_id] at e
  exact e

theorem compact : compactType := by
  intro X _ q x y h
  apply (P202.UniversalCoefficients.field_duality ℝ |>.1 (TopCat.of X) q).1
  apply LinearMap.ext
  intro z
  obtain ⟨C,hC,lift⟩ := supported (TopCat.of X) q z
  obtain ⟨U,_,sub,eq⟩ := h C hC
  obtain ⟨w, hw⟩ := lift U sub
  change eval ℝ (TopCat.of X) q x z = eval ℝ (TopCat.of X) q y z
  rw [← hw, ← pairing, ← pairing, eq]

open SmoothManifolds.ModelData SmoothManifolds.BundleData Frames Grass SmoothFrames SmoothGrass
open SmoothClassify Specs.Geo0702.Core.Principal

private theorem ordinary {K : Type} [RCLike K]
    {extra : ∀ {n : ℕ} {X : Type} [TopologicalSpace X] {S : Manifold n .euclidean X}
      {V : VBundle K X} {A : Lift S V} {m : V.Metric} {U : Set X} {N : ℕ},
      IsOpen U → Embedding A m U N → Geometry K N V.rank → (U → Plane K V.rank ↑N) → Prop}
    (classify : classificationType K extra) : ordinaryType K := by
  intro n X _ S V A m hm q B x y a b test natural
  apply compact q x y
  intro C hc
  obtain ⟨U,ho,sub,N,_,models⟩ := classify A m hm C hc
  obtain ⟨F,D,f,_,c,_⟩ := models (max B N) (le_max_right _ _)
  have h := le_max_left B N
  obtain ⟨hx,hy⟩ := natural _ h D U ho F f c
  refine ⟨U,ho,sub,?_⟩
  rw [hx,hy,test _ h D]

private theorem withOrientation (classify : SmoothClassify.realType) : orientedType := by
  intro n X _ S V A m hm o q B x y a b test natural
  apply compact q x y
  intro C hc
  obtain ⟨U,ho,sub,N,_,models⟩ := classify A m hm C hc
  obtain ⟨F,D,f,_,c,lift⟩ := models (max B N) (le_max_right _ _)
  obtain ⟨R,g,hg,cover,pos,_⟩ := lift o
  have h := le_max_left B N
  obtain ⟨hx,hy⟩ := natural _ h D U ho F f c R g hg cover pos
  refine ⟨U,ho,sub,?_⟩
  rw [hx,hy,test _ h D R]

private theorem comparison (laws : BDeRhamSpec.comparisonLaws.{0}) : transferType := by
  intro n d X Y _ _ S T U ho f hf q x a hi he
  exact (laws.2.1 Subtype.val hi q x).symm.trans
    ((congrArg (Specs.Geo0702.Euler.DeRhamBridge.comparisonValue (openManifold S U ho) q)
      he).trans (laws.2.1 f hf q a))

theorem real : CycleTest.realType := ordinary (K := ℝ) SmoothClassify.real

theorem complex : CycleTest.complexType := ordinary (K := ℂ) SmoothClassify.complex

theorem oriented : orientedType := withOrientation SmoothClassify.real

theorem transfer : transferType := comparison BDeRham.comparisonLaws

open Specs.Geo0702.Euler.DeRhamBridge (comparisonValue)
open Specs.Geo0702.Euler.ExteriorCalculus P202Specs.SmoothSingularComparison

/-- Compare a connection-independent de Rham class with a singular class.
Use real or complex for the first argument. The two naturality equations
can be checked with any convenient connections on the restriction. -/
theorem deRhamTest {K : Type} [RCLike K] (detect : ordinaryType K)
    {n : ℕ} {X : Type} [TopologicalSpace X] {S : Manifold n .euclidean X}
    {V : VBundle K X} (A : Lift S V) (m : V.Metric) (hm : Regular A (some m))
    (q B : ℕ) (x : deRhamValue S q) (y : Coh X q)
    (a : ∀ N ≥ B, ∀ D : Geometry K N V.rank, deRhamValue D.model q)
    (b : ∀ N ≥ B, Geometry K N V.rank → Coh (Plane K V.rank ↑N) q)
    (test : ∀ N h (D : Geometry K N V.rank), comparisonValue D.model q (a N h D) = b N h D)
    (natural : ∀ N h D (U : Set X) (ho : IsOpen U) (E : Embedding A m U N) f
      (c : Classified ho E D f) (hi : IsSmooth (openManifold S U ho) S Subtype.val),
      deRhamPullbackValue Subtype.val hi q x = deRhamPullbackValue f c.1 q (a N h D) ∧
      Geo0702.Cohomology.Spec.pullback ℝ (inc U) q y = Geo0702.Cohomology.Spec.pullback ℝ (underlyingMap _ _ f c.1) q (b N h D)) :
    comparisonValue S q x = y := by
  refine detect A m hm q B _ y (fun N h D => comparisonValue D.model q (a N h D)) b test ?_
  intro N h D U ho E f c
  have hi : IsSmooth (openManifold S U ho) S Subtype.val :=
    (SmoothManifolds.exists_openSubset_smoothManifold S U ho).choose_spec.2.2
  obtain ⟨hx,hy⟩ := natural N h D U ho E f c hi
  exact ⟨transfer S D.model U ho f c.1 q x (a N h D) hi hx,hy⟩

/-- Oriented comparison on the smooth oriented Grassmannian itself, as
used for the even positive ranks in the Euler form argument. -/
theorem orientedDeRhamTest
    {n : ℕ} {X : Type} [TopologicalSpace X] {S : Manifold n .euclidean X}
    {V : VBundle ℝ X} (A : Lift S V) (m : V.Metric) (hm : Regular A (some m))
    (o : Orientation A m) (q B : ℕ) (x : deRhamValue S q) (y : Coh X q)
    (a : ∀ N ≥ B, ∀ (D : Geometry ℝ N V.rank) (R : OrientedGeometry D), deRhamValue R.model q)
    (b : ∀ N ≥ B, ∀ D : Geometry ℝ N V.rank, OrientedGeometry D → Coh (Oriented V.rank ↑N) q)
    (test : ∀ N h D (R : OrientedGeometry D), comparisonValue R.model q (a N h D R) = b N h D R)
    (natural : ∀ N h D (U : Set X) (ho : IsOpen U) (E : Embedding A m U N) f,
      Classified ho E D f →
      ∀ (R : OrientedGeometry D) (g : U → Oriented V.rank ↑N)
        (hg : IsSmooth (openManifold S U ho) R.model g), (∀ z, forget (g z) = f z) →
      (∀ z, ∃ (u : Std ℝ V.rank ≃ₗ[ℝ] V.E z.val) (v : Stiefel ℝ V.rank ↑N),
        o.positive z.val u ∧ orientedSpan v = g z ∧ ∀ w, v.eval w = E.L z.val (u w)) →
      ∀ hi : IsSmooth (openManifold S U ho) S Subtype.val,
      deRhamPullbackValue Subtype.val hi q x = deRhamPullbackValue g hg q (a N h D R) ∧
      Geo0702.Cohomology.Spec.pullback ℝ (inc U) q y = Geo0702.Cohomology.Spec.pullback ℝ (underlyingMap _ _ g hg) q (b N h D R)) :
    comparisonValue S q x = y := by
  apply compact q
  intro C hc
  obtain ⟨U,ho,sub,N,_,models⟩ := SmoothClassify.real A m hm C hc
  obtain ⟨F,D,f,_,c,lift⟩ := models (max B N) (le_max_right _ _)
  obtain ⟨R,g,hg,cover,pos,_⟩ := lift o
  have h := le_max_left B N
  have hi : IsSmooth (openManifold S U ho) S Subtype.val :=
    (SmoothManifolds.exists_openSubset_smoothManifold S U ho).choose_spec.2.2
  obtain ⟨hx,hy⟩ := natural _ h D U ho F f c R g hg cover pos hi
  refine ⟨U,ho,sub,?_⟩
  rw [transfer S R.model U ho g hg q x (a _ h D R) hi hx, test, hy]

end JointTopology.Bundles.CycleTest
