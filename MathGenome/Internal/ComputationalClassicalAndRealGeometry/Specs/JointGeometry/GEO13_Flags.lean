import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_EulerBundle
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.StiefelWhitney

noncomputable section

open CategoryTheory Bundle Set
open SmoothManifolds.ModelData (Euclidean)
open Geo0702.ThomData.Spec (RealBundleAtlas bundlePair eulerClass)
open Geo0702.Cohomology.Spec (Relative)
open JointGeometry.ThomIso.Specs (Normalized)
open JointGeometry.EulerBundle.Specs (lineAtlas lineEuler)
open P202Specs.CupProduct (H hPullback)
open P202Specs.RealProjectiveRing (cupPower)
open _root_.Specs.Geo0702.Spin.Projectivization (MetricBundle)
open _root_.Specs.Geo0702.Spin.Lines
  (RealMetricLine dual liftTransitions FramePrincipalType FramePrincipalFormula)
open _root_.Specs.Geo0702.Spin.OrientationClass (w1)
open _root_.Specs.Geo0702.Spin.ProjectiveFormula (F₂ projection formula)
open _root_.Specs.Geo0702.Spin.StiefelWhitney (SatisfiesRelation MetricBundleMap)

namespace JointGeometry.Flags.Specs

universe u v w

abbrev cupRing := JointGeometry.CohomologyRing.Specs.naturalRing.{u}

def cohomologyUnit (X : TopCat.{u}) : H F₂ X 0 :=
  letI := (cupRing.ring X).gradedRing
  GradedMonoid.GOne.one

section PositiveRank

variable {X : Type u} [TopologicalSpace X] {I : Type v} {E : X → Type u}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] {m : ℕ}
  [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]

/-- The graded module isomorphism via powers of the Euler class of the
dual unit-frame presentation of the actual tautological line. -/
def projectiveBundle_type : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {I : Type v} {E : X → Type u}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] {m : ℕ}
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)],
  ∀ (B : MetricBundle m I E) {J : Type (max u v)} (T : B.TautologicalPresentation J)
    (t : Relative F₂ (bundlePair (lineAtlas (dual T.transitions))) 1),
    Normalized (lineAtlas (dual T.transitions)) t →
    ∀ k : ℕ, Function.Bijective (formula (projection B) cupRing
      (lineEuler (dual T.transitions) t) (m + 1) k)

/-- The relation coefficients are indexed by the exponent of the projective
class. The coefficient of its j-th power is in degree rank minus j. -/
abbrev RelationCoefficients (_B : MetricBundle m I E) :=
  _root_.Specs.Geo0702.Spin.StiefelWhitney.Coefficients (TopCat.of X) (m + 1)

/-- Definition by the unique monic relation, represented using the frame
cover class. Euler normalization identifies this with the Euler relation. -/
abbrev coefficients (B : MetricBundle m I E) : RelationCoefficients B :=
  _root_.Specs.Geo0702.Spin.StiefelWhitney.coefficients B

def relation_type : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {I : Type v} {E : X → Type u}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] {m : ℕ}
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)],
  ∀ (B : MetricBundle m I E),
    SatisfiesRelation B (coefficients B) ∧ ∀ a, SatisfiesRelation B a → a = coefficients B

def eulerRelation_type : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {I : Type v} {E : X → Type u}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] {m : ℕ}
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)],
  ∀ (B : MetricBundle m I E) {J : Type (max u v)} (T : B.TautologicalPresentation J)
    (t : Relative F₂ (bundlePair (lineAtlas (dual T.transitions))) 1),
    Normalized (lineAtlas (dual T.transitions)) t →
    let x := lineEuler (dual T.transitions) t
    ∀ a : RelationCoefficients B,
      (cupPower (cupRing.ring (TopCat.of B.Space)) x (m + 1) +
        formula (projection B) cupRing x (m + 1) (m + 1) a = 0) ↔ a = coefficients B

/-- All indices of the Stiefel--Whitney family of a positive-rank bundle. -/
def whitneyValue (B : MetricBundle m I E) (i : ℕ) : H F₂ (TopCat.of X) i :=
  if hz : i = 0 then
    hz.symm ▸ (cohomologyUnit (TopCat.of X))
  else if hr : i ≤ m + 1 then
    _root_.Specs.Geo0702.Spin.StiefelWhitney.w B i (Nat.pos_of_ne_zero hz) hr
  else 0

abbrev whitney_type := type_of% (@whitneyValue.{u,v})

def whitneyNatural_type : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {I : Type v} {E : X → Type u}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] {m : ℕ}
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)],
  ∀ {Y : Type u} [TopologicalSpace Y] {J : Type w} {F : Y → Type u}
    [∀ y, AddCommGroup (F y)] [∀ y, Module ℝ (F y)]
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) F)]
    (A : MetricBundle m I E) (B : MetricBundle m J F) (f : C(X, Y)),
    MetricBundleMap A B f →
    ∀ i : ℕ, whitneyValue A i = hPullback F₂ (TopCat.ofHom f) i (whitneyValue B i)

/-- An ordered list of mutually orthogonal lines in one fiber.
Cumulative sums give the corresponding full flag. -/
abbrev FlagSpace (B : MetricBundle m I E) :=
  {p : X × (Fin (m + 1) → B.Space) //
    ∃ h : ∀ i, B.projection (p.2 i) = p.1,
      ∀ i j, i ≠ j →
        B.metric p.1 (cast (congrArg E (h i)) (B.unitGenerator (p.2 i)))
          (cast (congrArg E (h j)) (B.unitGenerator (p.2 j))) = 0}

def flagProjection (B : MetricBundle m I E) : TopCat.of (FlagSpace B) ⟶ TopCat.of X :=
  TopCat.ofHom ⟨fun p => p.val.1, continuous_fst.comp continuous_subtype_val⟩

/-- The i-th orthogonal successive line, inside the actual pullback fiber. -/
def flagLine (B : MetricBundle m I E) (i : Fin (m + 1)) (p : FlagSpace B) :
    Submodule ℝ (E p.val.1) :=
  (Classical.choose p.property i) ▸ B.tautological (p.val.2 i)

def flagInjective_type : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {I : Type v} {E : X → Type u}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] {m : ℕ}
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)],
  ∀ (B : MetricBundle m I E) (k : ℕ), Function.Injective (hPullback F₂ (flagProjection B) k)

/-- The orthogonal successive lines are topological line subbundles and
their fiberwise sum is the whole pullback bundle. The topology in the
frame clause is the subspace topology from flag and original bundle vector. -/
def flagSplitting_type : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {I : Type v} {E : X → Type u}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] {m : ℕ}
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)],
  ∀ (B : MetricBundle m I E),
    (∀ i (p : FlagSpace B), ∃ (U : Set (FlagSpace B)) (_ : IsOpen U) (_ : p ∈ U)
      (s : ∀ q : U, flagLine B i q.val),
      (∀ q : U, (s q).val ≠ 0) ∧
        Continuous (fun q : U =>
          (⟨q.val.val.1, (s q).val⟩ : TotalSpace (Euclidean (m + 1)) E))) ∧
    ∀ p : FlagSpace B, (∀ i, Module.finrank ℝ (flagLine B i p) = 1) ∧
      (∀ i j, i ≠ j → ∀ (a : flagLine B i p) (b : flagLine B j p),
        B.metric p.val.1 a.val b.val = 0) ∧
      (⨆ i, flagLine B i p) = ⊤

end PositiveRank

section RankOne

variable {X : Type u} [TopologicalSpace X] {I : Type v} {E : X → Type u}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (Euclidean 1) E)]

def lineAtlasOfMetric (B : MetricBundle 0 I E) : RealBundleAtlas 1 I E where
  trivialization := B.chart
  covers := B.covers
  linear := B.linear
  zero_continuous := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨i, hi⟩ := B.covers x
    have h := (B.chart i).open_baseSet.mem_nhds hi
    let := B.linear i
    apply ContinuousWithinAt.continuousAt _ h
    have hc : ContinuousOn (fun q : X => (q, (0 : Euclidean 1))) (B.chart i).baseSet :=
      (continuous_id.prodMk continuous_const).continuousOn
    apply ContinuousOn.continuousWithinAt _ hi
    exact ((B.chart i).continuousOn_symm.comp hc
      (fun _ hy => ⟨hy, Set.mem_univ _⟩)).congr (fun y hy => by
        change (⟨y, 0⟩ : TotalSpace (Euclidean 1) E) = ⟨y, (B.chart i).symm y 0⟩
        rw [← (B.chart i).linearEquivAt_symm_apply (R := ℝ) y hy, map_zero])

def whitneyLine_type : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {I : Type v} {E : X → Type u}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Euclidean 1) E)],
  ∀ (B : MetricBundle 0 I E) (t : Relative F₂ (bundlePair (lineAtlasOfMetric B)) 1),
    Normalized (lineAtlasOfMetric B) t →
    whitneyValue B 1 = eulerClass F₂ (lineAtlasOfMetric B) t

end RankOne

/-- The classes of the zero bundle on an arbitrary base. -/
def whitneyZeroValue (X : TopCat.{u}) (i : ℕ) : H F₂ X i :=
  if h : i = 0 then h.symm ▸ (cohomologyUnit X) else 0

abbrev whitneyZero_type := type_of% (@whitneyZeroValue.{u})

end JointGeometry.Flags.Specs
