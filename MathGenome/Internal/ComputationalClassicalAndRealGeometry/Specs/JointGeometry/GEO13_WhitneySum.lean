import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Flags

/-! Real mod-two Whitney formulas in the singular cohomology ring. -/

noncomputable section

open Bundle Topology
open SmoothManifolds.ModelData (Euclidean)
open P202Specs.CupProduct (H HStar)
open _root_.Specs.Geo0702.Spin.ProjectiveFormula (F₂)
open _root_.Specs.Geo0702.Spin.Projectivization (MetricBundle)
open Geo0702.ThomData.Spec (bundlePair eulerClass)
open Geo0702.Cohomology.Spec (Relative)
open JointGeometry.ThomIso.Specs (Normalized)
open JointGeometry.Flags.Specs
  (cupRing whitneyValue whitneyZeroValue lineAtlasOfMetric)

namespace JointGeometry.WhitneySum.Specs

universe u v w z

abbrev Cohomology (X : TopCat.{u}) := HStar F₂ X

/-- The ring of finite sums of homogeneous classes, with the given singular cup product. -/
scoped instance cupCohomologyRing (X : TopCat.{u}) : Ring (Cohomology X) :=
  letI := (cupRing.ring X).gradedRing
  inferInstanceAs (Ring (HStar F₂ X))

abbrev homogeneous {X : TopCat.{u}} (i : ℕ) : H F₂ X i →+ Cohomology X :=
  DirectSum.of (H F₂ X) i

/-- The total class of a positive-rank bundle. -/
def totalClass {X : Type u} [TopologicalSpace X] {I : Type v} {E : X → Type u}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] {m : ℕ}
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
    (B : MetricBundle m I E) : Cohomology (TopCat.of X) :=
  ∑ i ∈ Finset.range (m + 2), homogeneous i (whitneyValue B i)

section Split

variable {X : Type u} [TopologicalSpace X] {m : ℕ}
  {E : X → Type u} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
  {L : Fin (m + 1) → X → Type u}
  [∀ j x, AddCommGroup (L j x)] [∀ j x, Module ℝ (L j x)]
  [∀ j, TopologicalSpace (TotalSpace (Euclidean 1) (L j))]
  {I : Type v} {J : Fin (m + 1) → Type w}

variable (B : MetricBundle m I E) (A : ∀ j, MetricBundle 0 (J j) (L j))

/-- A splitting as actual topological vector bundles. The coordinate map lands
in the equal-basepoint locus of the product of the line total spaces. -/
structure LineDecomposition where
  fiber : ∀ x, E x ≃ₗ[ℝ] (∀ j, L j x)
  inducing : IsInducing (fun p : TotalSpace (Euclidean (m + 1)) E =>
    fun j => (⟨p.proj, fiber p.proj p.2 j⟩ : TotalSpace (Euclidean 1) (L j)))

/-- The degree pieces of the ordered product are the elementary symmetric
expressions in the first classes of the lines. -/
def splitFormula_type : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {m : ℕ}
    {E : X → Type u} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
    {L : Fin (m + 1) → X → Type u}
    [∀ j x, AddCommGroup (L j x)] [∀ j x, Module ℝ (L j x)]
    [∀ j, TopologicalSpace (TotalSpace (Euclidean 1) (L j))]
    {I : Type v} {J : Fin (m + 1) → Type w}
    (B : MetricBundle m I E) (A : ∀ j, MetricBundle 0 (J j) (L j)),
    Nonempty (LineDecomposition (X := X) (E := E) (L := L)) →
    totalClass B =
      (List.ofFn fun j => 1 + homogeneous 1 (whitneyValue (A j) 1)).prod

/-- The same formula expressed in the normalized mod-two Euler classes. -/
def splitEulerFormula_type : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {m : ℕ}
    {E : X → Type u} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
    {L : Fin (m + 1) → X → Type u}
    [∀ j x, AddCommGroup (L j x)] [∀ j x, Module ℝ (L j x)]
    [∀ j, TopologicalSpace (TotalSpace (Euclidean 1) (L j))]
    {I : Type v} {J : Fin (m + 1) → Type w}
    (B : MetricBundle m I E) (A : ∀ j, MetricBundle 0 (J j) (L j)),
    Nonempty (LineDecomposition (X := X) (E := E) (L := L)) →
    ∀ (t : ∀ j, Relative F₂ (bundlePair (lineAtlasOfMetric (A j))) 1),
      (∀ j, Normalized (lineAtlasOfMetric (A j)) (t j)) →
      totalClass B =
        (List.ofFn fun j => 1 + homogeneous 1
          (eulerClass F₂ (lineAtlasOfMetric (A j)) (t j))).prod

end Split

section Sum

variable {X : Type u} [TopologicalSpace X] {m n : ℕ} {E F : X → Type u}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)]
  [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
  [TopologicalSpace (TotalSpace (Euclidean (n + 1)) F)]
  [TopologicalSpace (TotalSpace (Euclidean ((m + n + 1) + 1)) (fun x => E x × F x))]

/-- The total-space topology on the fiber product defining the Whitney sum. -/
def IsSumTopology : Prop :=
  IsInducing (fun p : TotalSpace (Euclidean ((m + n + 1) + 1)) (fun x => E x × F x) =>
    ((⟨p.proj, p.2.1⟩ : TotalSpace (Euclidean (m + 1)) E),
     (⟨p.proj, p.2.2⟩ : TotalSpace (Euclidean (n + 1)) F)))

def directSum_type : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {m n : ℕ} {E F : X → Type u}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)]
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
    [TopologicalSpace (TotalSpace (Euclidean (n + 1)) F)]
    [TopologicalSpace (TotalSpace (Euclidean ((m + n + 1) + 1)) (fun x => E x × F x))]
    {I : Type v} {J : Type w} {K : Type z}
    (B : MetricBundle m I E) (C : MetricBundle n J F)
    (D : MetricBundle (m + n + 1) K (fun x => E x × F x)),
    IsSumTopology (X := X) (m := m) (n := n) (E := E) (F := F) →
    totalClass D = totalClass B * totalClass C

end Sum

/-- A single global linear bundle chart expresses triviality in the actual
bundle topology, with no condition on the metric in those coordinates. -/
def IsTrivial {X : Type u} [TopologicalSpace X] {E : X → Type u}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] (n : ℕ)
    [TopologicalSpace (TotalSpace (Euclidean (n + 1)) E)] : Prop :=
  ∃ e : Trivialization (Euclidean (n + 1))
      (TotalSpace.proj (F := Euclidean (n + 1)) (E := E)),
    e.IsLinear ℝ ∧ e.baseSet = Set.univ

def trivial_type : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {I : Type v} {E : X → Type u}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] {n : ℕ}
    [TopologicalSpace (TotalSpace (Euclidean (n + 1)) E)]
    (B : MetricBundle n I E), IsTrivial (E := E) n → totalClass B = 1

def stabilization_type : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {m n : ℕ} {E F : X → Type u}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)]
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
    [TopologicalSpace (TotalSpace (Euclidean (n + 1)) F)]
    [TopologicalSpace (TotalSpace (Euclidean ((m + n + 1) + 1)) (fun x => E x × F x))]
    {I : Type v} {J : Type w} {K : Type z}
    (B : MetricBundle m I E) (_C : MetricBundle n J F)
    (D : MetricBundle (m + n + 1) K (fun x => E x × F x)),
    IsSumTopology (X := X) (m := m) (n := n) (E := E) (F := F) →
      IsTrivial (E := F) n → totalClass D = totalClass B

/-- The total class of the rank-zero bundle is its degree-zero class. -/
def zeroTotal (X : TopCat.{u}) : Cohomology X := homogeneous 0 (whitneyZeroValue X 0)

def zero_type : Prop :=
  ∀ (X : TopCat.{u}), zeroTotal X = 1 ∧
    (∀ i : ℕ, 0 < i → whitneyZeroValue X i = 0) ∧
    ∀ a : Cohomology X, zeroTotal X * a = a ∧ a * zeroTotal X = a

end JointGeometry.WhitneySum.Specs
