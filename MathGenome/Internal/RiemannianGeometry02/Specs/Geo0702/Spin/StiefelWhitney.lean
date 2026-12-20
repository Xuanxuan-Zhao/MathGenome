import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.ProjectiveFormula

set_option autoImplicit false

noncomputable section

namespace Specs.Geo0702.Spin.StiefelWhitney

open CategoryTheory Bundle TopologicalSpace
open SmoothManifolds.ModelData (Euclidean)
open Specs.Geo0702.Spin.Projectivization (MetricBundle)
open Specs.Geo0702.Spin.ProjectiveFormula
open Specs.Geo0702.Spin.Lines (dual liftTransitions FramePrincipalType FramePrincipalFormula)
open Specs.Geo0702.Spin.OrientationClass (w1)
open P202Specs.CupProduct (H hPullback NaturalCohomologyRing)
open P202Specs.RealProjectiveRing (cupPower)
open P202Specs.SmallChainHomology (OpenCover)
open Geo0702.Augmentation.Spec (GoodCover)

universe u v v' z z'

variable {Y : Type u} [TopologicalSpace Y] {ι : Type v} {E : Y → Type u}
  [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)] {m : ℕ}
  [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]

/-- Indexed by the power of the tautological class, starting at power zero. -/
abbrev Coefficients (Y : TopCat.{u}) (r : ℕ) :=
  ∀ j : Fin r, Coefficient Y r j.val

/-- The monic projective relation in ordinary singular cohomology.
The frame presentation and realization can be chosen arbitrarily. -/
def SatisfiesRelation (B : MetricBundle m ι E)
    (a : Coefficients (TopCat.of Y) (m+1)) : Prop :=
  ∀ {κ : Type (max u v)} (T : B.TautologicalPresentation κ)
    (D : FramePrincipalType (liftTransitions (dual T.transitions))),
    FramePrincipalFormula (liftTransitions (dual T.transitions)) D →
    ∀ μ : NaturalCohomologyRing.{0,u} F₂,
      cupPower (μ.ring (TopCat.of B.Space)) (w1 D) (m+1) +
        formula (projection B) μ (w1 D) (m+1) (m+1) a = 0

/-- The polynomial coefficients. The unique-existence theorem guarantees that the
choice branch applies on every base under consideration. -/
def coefficients (B : MetricBundle m ι E) : Coefficients (TopCat.of Y) (m+1) := by
  classical
  exact
  if h : ∃ a, SatisfiesRelation B a then Classical.choose h else 0

/-- The degree-`i` Stiefel–Whitney class for `1 ≤ i ≤ rank E`. -/
def w (B : MetricBundle m ι E) (i : ℕ) (hi : 0 < i) (hir : i ≤ m+1) :
    H F₂ (TopCat.of Y) i :=
  let j : Fin (m+1) := ⟨m+1-i, by omega⟩
  cast (congrArg (fun d : ℤ => (Geo0702.Cohomology.Spec.Absolute F₂ (TopCat.of Y) d : Type u))
    (show ((m+1 : ℕ) : ℤ) - (j.val : ℤ) = (i : ℤ) by dsimp [j]; omega))
    (coefficients B j)

abbrev coefficientsType := type_of% @coefficients
abbrev wType := type_of% @w

def UniqueRelation : Prop :=
  ∀ {Y : Type u} [TopologicalSpace Y] [MetrizableSpace Y] [LocallyPathConnectedSpace Y]
    {ι : Type v} {E : Y → Type u} [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)] {m : ℕ}
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)] (B : MetricBundle m ι E)
    {α : Type z} [LinearOrder α] (U : OpenCover (TopCat.of Y) α), GoodCover U →
    SatisfiesRelation B (coefficients B) ∧ ∀ a, SatisfiesRelation B a → a = coefficients B

section Maps

variable {X : Type u} [TopologicalSpace X] {κ : Type v'} {F : X → Type u}
  [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)]
  [TopologicalSpace (TotalSpace (Euclidean (m + 1)) F)]

/-- A fiberwise linear isometry over a continuous base map. In particular the
canonical map from a pullback has this form, with identity maps on its fibers. -/
structure MetricBundleMap (A : MetricBundle m κ F) (B : MetricBundle m ι E) (f : C(X, Y)) where
  fiber : ∀ x, F x ≃ₗ[ℝ] E (f x)
  isometry : ∀ x a b, B.metric (f x) (fiber x a) (fiber x b) = A.metric x a b
  continuous : Continuous (fun p : TotalSpace (Euclidean (m + 1)) F =>
      (TotalSpace.mk (f p.proj) (fiber p.proj p.2) : TotalSpace (Euclidean (m + 1)) E))

end Maps

def PullbackNatural : Prop :=
  ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [MetrizableSpace X] [LocallyPathConnectedSpace X]
    [MetrizableSpace Y] [LocallyPathConnectedSpace Y]
    {m : ℕ} {κ : Type v'} {ι : Type v} {F : X → Type u} {E : Y → Type u}
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)]
    [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)]
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) F)]
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
    (A : MetricBundle m κ F) (B : MetricBundle m ι E) (f : C(X, Y))
    {α : Type z} [LinearOrder α] {β : Type z'} [LinearOrder β]
    (U : OpenCover (TopCat.of X) α) (V : OpenCover (TopCat.of Y) β),
    MetricBundleMap A B f → GoodCover U → GoodCover V →
      ∀ (i : ℕ) (hi : 0 < i) (hir : i ≤ m+1),
        w A i hi hir = hPullback F₂ (TopCat.ofHom f) i (w B i hi hir)

def IsomorphismInvariant : Prop :=
  ∀ {Y : Type u} [TopologicalSpace Y] [MetrizableSpace Y] [LocallyPathConnectedSpace Y]
    {m : ℕ} {κ : Type v'} {ι : Type v} {F E : Y → Type u}
    [∀ y, AddCommGroup (F y)] [∀ y, Module ℝ (F y)]
    [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)]
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) F)]
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
    (A : MetricBundle m κ F) (B : MetricBundle m ι E)
    {α : Type z} [LinearOrder α] (U : OpenCover (TopCat.of Y) α),
    MetricBundleMap A B (ContinuousMap.id Y) → GoodCover U →
      ∀ (i : ℕ) (hi : 0 < i) (hir : i ≤ m+1), w A i hi hir = w B i hi hir

end Specs.Geo0702.Spin.StiefelWhitney
