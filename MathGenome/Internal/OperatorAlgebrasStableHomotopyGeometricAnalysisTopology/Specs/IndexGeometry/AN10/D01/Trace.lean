import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D01.Basics
import Mathlib.Analysis.Complex.Order

noncomputable section
namespace IndexGeometry.AN10.D01.Trace.Spec
open StableData.Spec Star.Spec StableOperations.Spec Groups.Spec Algebra
open scoped ComplexOrder
universe u

abbrev cls {C : Type u} [CStarAlgebra C] {n} {x : Mat C n} (hx : Projection C x) : V C :=
  Quot.mk (StableEquivalent C) ⟨n,x,hx⟩

def pairing : Prop :=
  ∃ (p : projectionMonoid.{u}) (r : scalarRank.{u}),
  ∀ (C : Type u) [CStarAlgebra C],
    letI := vMonoidWith p C
    letI := vMonoidWith p (ForcedUnitization C)
    ∃ j : V C →+ K0With p r C,
    (∀ {n} {x : Mat C n} (hx : Projection C x),
      ∃ h : Projection (ForcedUnitization C) (amplify (inclusion C) x),
        (j (cls hx)).val = Basics.Spec.gen p h) ∧
    (let cone := Set.range j
     let le := fun a b : K0With p r C => b - a ∈ cone
     let e := j (cls (x := (1 : Mat C 1)) ⟨star_one _, one_mul _⟩)
     0 ∈ cone ∧
     (∀ a ∈ cone, ∀ b ∈ cone, a + b ∈ cone) ∧
     (∀ a, le a a) ∧
     (∀ a b c, le a b → le b c → le a c) ∧
     (∀ a b c, le (a + c) (b + c) ↔ le a b) ∧
     le 0 e ∧
     (∀ a, ∃ n : ℕ, le (-(n • e)) a ∧ le a (n • e)) ∧
     (∀ τ : C →ₗ[ℂ] ℂ, (∀ a, 0 ≤ τ (star a * a)) → (∀ a b, τ (a*b) = τ (b*a)) →
       ∃ f : K0With p r C →+ ℝ, (∀ a ∈ cone, 0 ≤ f a) ∧
         ∀ {m n} {x : Mat C m} {y : Mat C n} (hx : Projection C x) (hy : Projection C y),
           (f (j (cls hx) - j (cls hy)) : ℂ) =
             (∑ i, τ (x i i)) - ∑ i, τ (y i i)))
end IndexGeometry.AN10.D01.Trace.Spec
