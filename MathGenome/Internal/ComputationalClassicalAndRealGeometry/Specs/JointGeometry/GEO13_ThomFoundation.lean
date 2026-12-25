import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ThomIso
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Thom
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.ProjectiveTotalFormula
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Field.ZMod

noncomputable section
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Opposite Set
open SmoothManifolds.ModelData (Euclidean)
open Geo0702.ThomData.Spec Geo0702.Thom.Spec Geo0702.Cohomology.Spec
open P202Specs.RelativeSingularChains P202Specs.CohomologyPairs
open P202Specs.SmallChainHomology
open Geo0702.CoverComplex.Spec (intersection)

namespace JointGeometry.ThomIso.FoundationSpecs

open JointGeometry.ThomIso.Specs

open private coverOverBase from MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Thom
open private coverGrid from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Augmentation

universe u v

variable {M : Type u} [TopologicalSpace M] {d : ℕ} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean d) E)]

def chartCover (B : RealBundleAtlas d ι E) : OpenCover (TopCat.of M) ι :=
  ⟨B.baseSet, fun i => (B.trivialization i).open_baseSet, B.covers⟩

def chartCover_type :=
  ∀ {M : Type u} [TopologicalSpace M] {d : ℕ} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean d) E)]
    (_B : RealBundleAtlas d ι E), OpenCover (TopCat.of M) ι

def reducedIso_type : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {d : ℕ} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean d) E)]
    (B : RealBundleAtlas d ι E) (m : FiberNorm B) (k : ℤ),
    ∃ e : Homology.Specs.reducedHC F₂ (thomPair B m).space k ≅ Relative F₂ (diskPair B m) k,
      thomPairToReduced B m k ≫ e.hom =
        (Homology.Specs.relativeCohomologyFunctor F₂ k).map (collapse B m).op

def cohomology_below_rank_type : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {d : ℕ} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean d) E)]
    (B : RealBundleAtlas d ι E) (k : ℤ) (_hk : k < d),
    Limits.IsZero (Relative F₂ (bundlePair B) k)

def cupIsomorphism_rankZero_type : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {ι : Type v}
    {E₀ : M → Type u} [∀ p, AddCommGroup (E₀ p)]
    [∀ p, Module ℝ (E₀ p)] [TopologicalSpace (Bundle.TotalSpace (Euclidean 0) E₀)]
    (B : RealBundleAtlas 0 ι E₀) (t : Relative F₂ (bundlePair B) 0)
    (_ht : Normalized B t) (q : ℕ),
    Function.Bijective (multiply B q t)

section CupNaturality

open HomologicalComplex
open P202Specs.GoodPairQuotient (emptyPair)
open P202Specs.RelativeCupProduct (TwoSubspaces)
open scoped TensorProduct

def absoluteLift (X : TopCat.{u}) (q : ℕ) :
    Absolute F₂ X q ⟶ Relative F₂ (emptyPair X) q :=
  homologyMap ((dualComplexFunctor F₂ F₂ (ComplexShape.down ℤ)).map
    (P202.GoodPairQuotient.emptyRelativeIso F₂ X).hom.op) q

def absoluteLift_type :=
  ∀ (X : TopCat.{u}) (q : ℕ), Absolute F₂ X q ⟶ Relative F₂ (emptyPair X) q

def absoluteLift_bijective_type : Prop :=
  ∀ (X : TopCat.{u}) (q : ℕ),
    Function.Bijective (absoluteLift X q)

private def rightCupPair (P : Pair.{u}) : TwoSubspaces.{u} :=
  ⟨P.space, ∅, P.subspace⟩

private def rightCupInclusion (P : Pair.{u}) : P ⟶ (rightCupPair P).unionPair :=
  ⟨𝟙 _, fun _ h => Or.inr h⟩

private def rightCupMap (P : Pair.{u}) {X : TopCat.{u}} (f : P.space ⟶ X) :
    (rightCupPair P).leftPair ⟶ emptyPair X :=
  ⟨f, fun _ h => h⟩

def projectedCup (P : Pair.{u}) (hP : IsOpen P.subspace) {X : TopCat.{u}}
    (f : P.space ⟶ X) (q d : ℕ) (a : Relative F₂ (emptyPair X) q) (t : Relative F₂ P d) :
    Relative F₂ P ((q+d : ℕ) : ℤ) :=
  relativePullback F₂ (rightCupInclusion P) (q+d : ℕ)
    (Homology.Specs.relativeCup F₂ (rightCupPair P) ⟨isOpen_empty, hP⟩ q d
      (relativePullback F₂ (rightCupMap P f) q a ⊗ₜ[F₂] t))

def projectedCup_type :=
  ∀ (P : Pair.{u}) (_ : IsOpen P.subspace) {X : TopCat.{u}}
    (_ : P.space ⟶ X) (q d : ℕ), Relative F₂ (emptyPair X) q → Relative F₂ P d →
      Relative F₂ P ((q+d : ℕ) : ℤ)

set_option maxHeartbeats 850000 in
def localCup_bijective_type : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {d : ℕ} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean (d+1)) E)]
    (B : RealBundleAtlas (d+1) ι E)
    (i : ι) {S : Set M} (_hS : S ⊆ B.baseSet i) (q : ℕ)
    (t : Relative F₂ (bundlePair B) (d+1 : ℕ)) (_ht : Normalized B t),
    let P := localPair B S
    let f : P.space ⟶ TopCat.of S :=
      TopCat.ofHom ⟨fun x => ⟨x.val.proj, x.property⟩,
        ((project_continuous B).comp continuous_subtype_val).subtype_mk _⟩
    let hP : IsOpen P.subspace := (punctured_open B).preimage continuous_subtype_val
    Function.Bijective (fun a : Absolute F₂ (TopCat.of S) q =>
      projectedCup P hP f q (d+1) (absoluteLift _ q a)
        (relativePullback F₂ (localInclusion B S) (d+1 : ℕ) t))

end CupNaturality

section CoverCup

open HomologicalComplex ComplexShape
open P202Specs.CupProduct (Cochain delta)
open P202Specs.AlexanderWhitney (interval)
open Geo0702.CoverComplex.Spec (C Local LocalSimplex AbsolutePair horizontal vertical)
open Geo0702.CoverComplex (coverBicomplex column)
open Geo0702.Spin.ProjectiveGridOperator (coverCup localCup gridMapOfShiftedComponents)
open private intervalSupported from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.ProjectiveGridOperator
open private horizontal_apply vertical_apply from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CoverComplex

variable {P : Pair.{u}} {U : OpenCover P.space ι} [LinearOrder ι]

private def forgetCover (p q : ℕ) (a : C F₂ P U p q) :
    C F₂ (AbsolutePair P.space) U p q := fun t =>
  ⟨(a t).val, fun _s hs => (hs ⟨default, rfl⟩).elim⟩

private theorem forgetCover_injective (p q : ℕ) :
    Function.Injective (forgetCover (P := P) (U := U) p q) := by
  intro a b h
  funext t
  exact Subtype.ext (congrArg (fun f => (f t).val) h)

private theorem forgetCover_vertical (p q : ℕ) (a : C F₂ P U p q) :
    forgetCover (P := P) (U := U) p (q+1) (vertical F₂ U p q a) =
      vertical F₂ (P := AbsolutePair P.space) U p q (forgetCover p q a) := by
  funext t
  apply Subtype.ext
  funext s
  rw [show (forgetCover p (q+1) (vertical F₂ U p q a) t).val s =
    (vertical F₂ U p q a t).val s from rfl, vertical_apply, vertical_apply]
  rfl

private theorem forgetCover_horizontal (p q : ℕ) (a : C F₂ P U p q) :
    forgetCover (P := P) (U := U) (p+1) q (horizontal F₂ U p q a) =
      horizontal F₂ (P := AbsolutePair P.space) U p q (forgetCover p q a) := by
  funext t
  apply Subtype.ext
  funext s
  rw [show (forgetCover (p+1) q (horizontal F₂ U p q a) t).val s =
    (horizontal F₂ U p q a t).val s from rfl, horizontal_apply, horizontal_apply]
  rfl

private def relativeCoverCup (U : OpenCover P.space ι) (p q j n : ℕ) (h : q+j = n)
    (b : Cochain F₂ P.space j) (hb : b ∈ vanishingCochains F₂ F₂ P j) :
    C F₂ (AbsolutePair P.space) U p q →ₗ[F₂] C F₂ P U p n where
  toFun a t := ⟨(coverCup U p q j n h b a t).val, fun s hs => by
    change (a t).val ⟨interval s.val 0 q (by omega), intervalSupported s.2 0 q _⟩ *
      b (Finsupp.single (interval s.val q j (by omega)) 1) = 0
    have hv := (P202.CohomologyPairs.vanishing_on_simplices F₂ F₂ P j b).mp hb
      (interval s.val q j (by omega)) (fun x => intervalSupported hs q j _ ⟨x, rfl⟩)
    rw [hv, mul_zero]⟩
  map_add' a c := by
    apply forgetCover_injective (P := P) (U := U) p n
    exact map_add (coverCup U p q j n h b) a c
  map_smul' r a := by
    apply forgetCover_injective (P := P) (U := U) p n
    exact map_smul (coverCup U p q j n h b) r a

private theorem relativeCoverCup_vertical (p q j : ℕ)
    (b : Cochain F₂ P.space j) (hb : b ∈ vanishingCochains F₂ F₂ P j)
    (hc : delta F₂ P.space j b = 0) (a : C F₂ (AbsolutePair P.space) U p q) :
    vertical F₂ U p (q+j) (relativeCoverCup U p q j (q+j) rfl b hb a) =
      relativeCoverCup U p (q+1) j (q+j+1) (by omega) b hb
        (vertical (P := AbsolutePair P.space) F₂ U p q a) := by
  apply forgetCover_injective (P := P) (U := U) p (q+j+1)
  rw [forgetCover_vertical]
  exact Geo0702.Spin.ProjectiveGridOperator.coverCup_vertical U p q j b hc a

private theorem relativeCoverCup_horizontal (p q j : ℕ)
    (b : Cochain F₂ P.space j) (hb : b ∈ vanishingCochains F₂ F₂ P j)
    (a : C F₂ (AbsolutePair P.space) U p q) :
    horizontal F₂ U p (q+j) (relativeCoverCup U p q j (q+j) rfl b hb a) =
      relativeCoverCup U (p+1) q j (q+j) rfl b hb
        (horizontal (P := AbsolutePair P.space) F₂ U p q a) := by
  apply forgetCover_injective (P := P) (U := U) (p+1) (q+j)
  rw [forgetCover_horizontal]
  exact Geo0702.Spin.ProjectiveGridOperator.coverCup_horizontal U p q j (q+j) rfl b a

/-- A global relative cocycle defines a degree-raising map of the chart cover
grids. It raises only the singular cochain degree and respects Čech restrictions. -/
def relativeCoverCupGrid (U : OpenCover P.space ι) (j : ℕ)
    (b : Cochain F₂ P.space j) (hb : b ∈ vanishingCochains F₂ F₂ P j)
    (hc : delta F₂ P.space j b = 0) :
    Geo0702.TotalComparison.shiftedGrid j (coverBicomplex F₂ (P := AbsolutePair P.space) U) ⟶
      coverBicomplex F₂ U :=
  gridMapOfShiftedComponents j
    (fun p q => ModuleCat.ofHom (relativeCoverCup U p q j (q+j) rfl b hb))
    (by
      intro p q
      change ModuleCat.ofHom (relativeCoverCup U p q j (q+j) rfl b hb) ≫
        (column F₂ (P := P) U p).d (q+j) (q+1+j) =
        (column F₂ (P := AbsolutePair P.space) U p).d q (q+1) ≫
          ModuleCat.ofHom (relativeCoverCup U p (q+1) j (q+1+j) rfl b hb)
      have h : q+j+1 = q+1+j := by omega
      simp only [column, CochainComplex.of_d]
      rw [CochainComplex.of.d, dite_eq_left h, ← Category.assoc]
      have hv : ModuleCat.ofHom (relativeCoverCup U p q j (q+j) rfl b hb) ≫
          ModuleCat.ofHom (vertical F₂ U p (q+j)) =
          ModuleCat.ofHom (vertical (P := AbsolutePair P.space) F₂ U p q) ≫
            ModuleCat.ofHom (relativeCoverCup U p (q+1) j (q+j+1) h.symm b hb) := by
        apply ModuleCat.hom_ext
        ext a : 1
        exact relativeCoverCup_vertical p q j b hb hc a
      rw [hv, Category.assoc]
      congr 1
      have transport (n : ℕ) (e : q+1+j = n) :
          ModuleCat.ofHom (relativeCoverCup U p (q+1) j n e b hb) ≫
            eqToHom (congrArg (fun k => ModuleCat.of F₂ (C F₂ P U p k)) e.symm) =
              ModuleCat.ofHom (relativeCoverCup U p (q+1) j (q+1+j) rfl b hb) := by
        subst n
        simp
      exact transport _ h.symm)
    (by
      intro p q
      simp only [coverBicomplex, CochainComplex.of_d]
      apply ModuleCat.hom_ext
      ext a : 1
      exact relativeCoverCup_horizontal p q j b hb a)

/-- Compose the projection pullback on cover grids with the degree-raising
relative cup. The covers have the same index set and the total-space cover
consists of the preimages of the base opens. -/
def bundleCupGrid (B : RealBundleAtlas d ι E)
    (b : (relativeCochains F₂ F₂ (bundlePair B)).cycles (d : ℤ)) :
    Geo0702.TotalComparison.shiftedGrid d
      (coverBicomplex F₂ (P := AbsolutePair (TopCat.of M)) (chartCover B)) ⟶
      coverBicomplex F₂ (P := bundlePair B) (coverOverBase B (chartCover B)) := by
  let V := chartCover B
  let U := coverOverBase B V
  let g : Geo0702.CoverComplex.Spec.Subordinate
      (P := AbsolutePair (bundlePair B).space) (Q := AbsolutePair (TopCat.of M)) U V :=
    ⟨⟨Specs.projection B, fun _ h => h⟩, id, fun _ _ h => h⟩
  let b₀ := P202Specs.RelativeCupProduct.relativeCocycleValue F₂ (bundlePair B) d b
  have hb : b₀ ∈ vanishingCochains F₂ F₂ (bundlePair B) d :=
    P202.RelativeCupProduct.relativeValue_vanishes F₂ (bundlePair B) d _
  have hc : delta F₂ (bundlePair B).space d b₀ = 0 :=
    P202.RelativeCupProduct.relativeCocycleValue_delta F₂ (bundlePair B) d b
  exact (((embeddingUp'Add (1 : ℕ) d).extendFunctor _).mapHomologicalComplex (up ℕ)).map
    (Geo0702.CoverComplex.bicomplexPullback (R := F₂) g) ≫ relativeCoverCupGrid U d b₀ hb hc

def bundleCupGrid_type :=
  ∀ {M : Type u} [TopologicalSpace M] {d : ℕ} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean d) E)]
    [LinearOrder ι] (B : RealBundleAtlas d ι E)
    (_ : (relativeCochains F₂ F₂ (bundlePair B)).cycles (d : ℤ)),
    Geo0702.TotalComparison.shiftedGrid d
      (coverBicomplex F₂ (P := AbsolutePair (TopCat.of M)) (chartCover B)) ⟶
      coverBicomplex F₂ (P := bundlePair B) (coverOverBase B (chartCover B))

def bundleCupGrid_below_type : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {d : ℕ} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean d) E)] [LinearOrder ι]
    (B : RealBundleAtlas d ι E)
    (b : (relativeCochains F₂ F₂ (bundlePair B)).cycles (d : ℤ))
    (p q : ℕ) (_hq : q < d),
    IsIso (homologyMap ((bundleCupGrid B b).f p) q)

end CoverCup

section RelativeCupRepresentatives

open HomologicalComplex
open P202Specs.SingularChains
open P202Specs.CupProduct (cup delta Cochain)
open P202Specs.RelativeCupProduct (TwoSubspaces relativeCocycleValue sumCocycleValue
  sumCochains unionComparison sumToAbsolute)
open P202.RelativeCupProduct (relativeValueLinear cycleOfElement relativeValueLinear_d
  iCycles_cycleOfElement)
open scoped TensorProduct

def relativeValue_injective_type : Prop :=
  ∀ (P : Pair.{u}) (k : ℕ),
    Function.Injective (relativeValueLinear F₂ P k)

set_option maxHeartbeats 800000 in
def projectedCup_representative_type : Prop :=
  ∀ (P : Pair.{u}) (hP : IsOpen P.subspace)
    {X : TopCat.{u}} (f : P.space ⟶ X) (q d : ℕ)
    (a : (relativeCochains F₂ F₂ (P202Specs.GoodPairQuotient.emptyPair X)).cycles (q : ℤ))
    (b : (relativeCochains F₂ F₂ P).cycles (d : ℤ)),
    ∃ z : (relativeCochains F₂ F₂ P).cycles ((q+d : ℕ) : ℤ),
      relativeCocycleValue F₂ P (q+d) z =
        cup F₂ P.space q d (P202Specs.CupProduct.pullback F₂ f q
          (relativeCocycleValue F₂ (P202Specs.GoodPairQuotient.emptyPair X) q a))
          (relativeCocycleValue F₂ P d b) ∧
      (relativeCochains F₂ F₂ P).homologyπ ((q+d : ℕ) : ℤ) z =
        projectedCup P hP f q d
          ((relativeCochains F₂ F₂ (P202Specs.GoodPairQuotient.emptyPair X)).homologyπ (q : ℤ) a)
          ((relativeCochains F₂ F₂ P).homologyπ (d : ℤ) b)

end RelativeCupRepresentatives


open scoped TensorProduct

/-- The Thom cup operation with its canonical linear structure. -/
def multiplyLinear (B : RealBundleAtlas d ι E) (q : ℕ)
    (t : Relative F₂ (bundlePair B) d) :
    Absolute F₂ (TopCat.of M) q →ₗ[F₂] Relative F₂ (bundlePair B) ((q+d : ℕ) : ℤ) where
  toFun := multiply B q t
  map_add' a b := by simp only [multiply, map_add, TensorProduct.add_tmul]
  map_smul' r a := by
    have h : ∀ r : F₂, r = 0 ∨ r = 1 := by decide
    rcases h r with h' | h'
    · rw [h']
      simp only [multiply, zero_smul, map_zero, TensorProduct.zero_tmul]
    · rw [h']
      simp

def multiplyLinear_type :=
  ∀ {M : Type u} [TopologicalSpace M] {d : ℕ} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean d) E)]
    (B : RealBundleAtlas d ι E) (q : ℕ), Relative F₂ (bundlePair B) d →
    Absolute F₂ (TopCat.of M) q →ₗ[F₂] Relative F₂ (bundlePair B) ((q+d : ℕ) : ℤ)

section TotalCupComparison

open HomologicalComplex HomologicalComplex₂ ComplexShape
open Geo0702.CoverComplex.Spec (C AbsolutePair LocalSimplex Tuple mapSimplex map_supported)
open Geo0702.CoverComparison.Spec (Relative relativeClassIso Tot)
open Geo0702.CoverComplex (coverBicomplex column)
open Geo0702.Spin.ProjectiveGridOperator (inverseImageCover inverseImageSubordinate
  inverseImagePullback_apply gridMapOfShiftedComponents_f)
open P202Specs.RelativeCupProduct (relativeCocycleValue)
open P202Specs.AlexanderWhitney (interval)
open private reindexTotal
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.ProjectiveTotalFormula
open private intervalSupported from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.ProjectiveGridOperator

variable (B : RealBundleAtlas d ι E) [LinearOrder ι]

abbrev baseGrid := coverGrid F₂ (P := AbsolutePair (TopCat.of M)) (chartCover B)
abbrev bundleGrid := coverGrid F₂ (P := bundlePair B) (coverOverBase B (chartCover B))

def baseGrid_type :=
  ∀ {M : Type u} [TopologicalSpace M] {d : ℕ} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean d) E)]
    (B : RealBundleAtlas d ι E) [LinearOrder ι],
    Geo0702.Augmentation.Spec.CoverGrid (P := AbsolutePair (TopCat.of M)) (chartCover B) F₂

def bundleGrid_type :=
  ∀ {M : Type u} [TopologicalSpace M] {d : ℕ} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean d) E)]
    (B : RealBundleAtlas d ι E) [LinearOrder ι],
    Geo0702.Augmentation.Spec.CoverGrid (P := bundlePair B) (coverOverBase B (chartCover B)) F₂

def bundleCupGrid_cell_type : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {d : ℕ} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean d) E)] (B : RealBundleAtlas d ι E) [LinearOrder ι]
    (b : (relativeCochains F₂ F₂ (bundlePair B)).cycles (d : ℤ)) (p q : ℕ)
    (a : C F₂ (AbsolutePair (TopCat.of M)) (chartCover B) p q)
    (t : Tuple ι p)
    (s : LocalSimplex (bundlePair B) (intersection (coverOverBase B (chartCover B)) t) (q+d)),
    let e := ((baseGrid B).grid.X p).extendXIso (embeddingUp'Add (1 : ℕ) d) (i := q) rfl
    let z := ((bundleCupGrid B b).f p).f (q+d) (e.inv a)
    (z t).val s =
      (a t).val ⟨mapSimplex (Specs.projection B) (interval s.val 0 q (by omega)),
        map_supported (Specs.projection B) (by
          intro x hx
          exact Set.mem_iInter.mpr fun k => Set.mem_iInter.mp hx k)
          (intervalSupported s.property 0 q _)⟩ *
      relativeCocycleValue F₂ (bundlePair B) d b
        (Finsupp.single (interval s.val q d (by omega)) 1)

set_option maxHeartbeats 1000000 in
def bundleCupGrid_total_class_type : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {d : ℕ} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean d) E)] (B : RealBundleAtlas d ι E) [LinearOrder ι]
    (b : (relativeCochains F₂ F₂ (bundlePair B)).cycles (d : ℤ))
    (Y : Geo0702.CoverComparison.Spec.Relative (baseGrid B))
    (Z : Geo0702.CoverComparison.Spec.Relative (bundleGrid B))
    (q : ℕ) (a : (relativeCochains F₂ F₂ (AbsolutePair (TopCat.of M))).cycles (q : ℤ)),
    let K := (baseGrid B).grid
    let F := bundleCupGrid B b
    let r := embeddingUp'Add (1 : ℕ) d
    (((Tot (baseGrid B)).extendHomologyIso r (j := q) (j' := q+d) rfl).inv ≫
      homologyMap (reindexTotal K d) (q+d) ≫
      homologyMap (HomologicalComplex₂.total.map F (up ℕ)) (q+d))
      ((relativeClassIso Y q).hom (ULift.up
        ((relativeCochains F₂ F₂ (AbsolutePair (TopCat.of M))).homologyπ (q : ℤ) a))) =
      (relativeClassIso Z (q+d)).hom (ULift.up
        (projectedCup (bundlePair B) (punctured_open B) (Specs.projection B) q d
          ((relativeCochains F₂ F₂ (AbsolutePair (TopCat.of M))).homologyπ (q : ℤ) a)
          ((relativeCochains F₂ F₂ (bundlePair B)).homologyπ (d : ℤ) b)))

def cupIsomorphism_of_columns_type : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {d : ℕ} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean d) E)] (B : RealBundleAtlas d ι E) [LinearOrder ι]
    (b : (relativeCochains F₂ F₂ (bundlePair B)).cycles (d : ℤ))
    (_hcol : ∀ p, QuasiIso ((bundleCupGrid B b).f p)) (q : ℕ),
    Function.Bijective (multiply B q ((relativeCochains F₂ F₂ (bundlePair B)).homologyπ (d : ℤ) b))

end TotalCupComparison

end JointGeometry.ThomIso.FoundationSpecs
