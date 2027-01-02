import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D02.Full

noncomputable section
namespace IndexGeometry.AN10.IdealProduct.Spec
open Covariance.Spec MeasureTheory
universe u v w z t
local instance {G : Type*} [TopologicalSpace G] : MeasurableSpace G := borel G

variable {A : Type u} [NonUnitalCStarAlgebra A]
    {G : Type v} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (α : System A G)

def realize (I : Star.Spec.ClosedTwoSidedIdeal A) : Prop :=
  (∀ s (a : A), a ∈ I → α.val s a ∈ I) →
  ∃ (S : NonUnitalStarSubalgebra ℂ A) (_ : IsClosed (S : Set A))
    (β : System S G), (S : Set A) = I ∧ ∀ s (i : S), (β.val s i : A) = α.val s i

variable (S : NonUnitalStarSubalgebra ℂ A) [IsClosed (S : Set A)] (β : System S G)

def extend : Prop :=
  (∀ a : A, ∀ i : S, a * (i : A) ∈ S) →
  (∀ s (i : S), (β.val s i : A) = α.val s i) →
  ∀ {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (p : CovariantPair β H), ∃ q : CovariantPair α H,
    q.val.2 = p.val.2 ∧ (∀ i : S, q.val.1 i = p.val.1 i) ∧
    (∀ a : A, ‖q.val.1 a‖ ≤ ‖a‖) ∧
    ∀ (a : A) (i j : S), (j : A) = a * i → ∀ x, q.val.1 a (p.val.1 i x) = p.val.1 j x

def restrict : Prop :=
  (∀ s (i : S), (β.val s i : A) = α.val s i) →
  ∀ {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (p : CovariantPair α H),
    let K := (Submodule.span ℂ {y : H | ∃ (i : S) (x : H), p.val.1 i x = y}).topologicalClosure
    letI : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    ∃ q : CovariantPair β K, (∀ (i : S) (x : K), (q.val.1 i x : H) = p.val.1 i x) ∧
      ∀ s (x : K), (q.val.2.val s x : H) = p.val.2.val s x

def inclusion : Prop :=
  (∀ a : A, ∀ i : S, a * (i : A) ∈ S) →
  (∀ s (i : S), (β.val s i : A) = α.val s i) →
  ∀ (μ : Measure G) (hμ : Haar.Spec.LeftHaar μ)
    {B : Type z} [NonUnitalCStarAlgebra B] {C : Type t} [NonUnitalCStarAlgebra C]
    (j : CompactlySupportedContinuousMap G A →ₗ[ℂ] B)
    (k : CompactlySupportedContinuousMap G S →ₗ[ℂ] C),
    FullNorm.Spec.IsFull α μ hμ j → FullNorm.Spec.IsFull β μ hμ k →
    ∃ φ : C →⋆ₙₐ[ℂ] B, Isometry φ ∧
      (∀ (f : CompactlySupportedContinuousMap G S) (g : CompactlySupportedContinuousMap G A),
        (∀ s, g s = (f s : A)) → φ (k f) = j g) ∧
      ∃ J : Star.Spec.ClosedTwoSidedIdeal B, (J : Set B) = Set.range φ

def realizeType : Prop := ∀ {A : Type u} [NonUnitalCStarAlgebra A]
    {G : Type v} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (α : System A G) (I : Star.Spec.ClosedTwoSidedIdeal A),
  realize α I

def extendType : Prop := ∀ {A : Type u} [NonUnitalCStarAlgebra A]
    {G : Type v} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (α : System A G)
    (S : NonUnitalStarSubalgebra ℂ A) [IsClosed (S : Set A)] (β : System S G),
  extend.{u,v,w} α S β

def restrictType : Prop := ∀ {A : Type u} [NonUnitalCStarAlgebra A]
    {G : Type v} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (α : System A G)
    (S : NonUnitalStarSubalgebra ℂ A) [IsClosed (S : Set A)] (β : System S G),
  restrict.{u,v,w} α S β

def inclusionType : Prop := ∀ {A : Type u} [NonUnitalCStarAlgebra A]
    {G : Type v} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (α : System A G)
    (S : NonUnitalStarSubalgebra ℂ A) [IsClosed (S : Set A)] (β : System S G),
  inclusion.{u,v,z,t} α S β

end IndexGeometry.AN10.IdealProduct.Spec
