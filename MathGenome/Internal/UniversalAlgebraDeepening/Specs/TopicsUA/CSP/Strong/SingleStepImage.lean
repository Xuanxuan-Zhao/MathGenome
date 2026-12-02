import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Kernels
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.Steps

/-! The individual-step assertion of SA03. -/

namespace TopicsUA.CSP.Strong.SingleStepImageSpec

open UniversalAlgebra StepsSpec
open OperationIdentitiesSpec (signature)

universe u v

/-- BA, C, and S retain their label. D, L, and PC retain their flavor
and use a congruence of the new ambient algebra. -/
def stepOfImageType {n : ℕ} {A : Type u} {A' : Type v} [Finite A']
    {M : Algebra (signature n) A} {N : Algebra (signature n) A'}
    (T : StepType M) (C' B' : Set A') : Prop :=
  match T with
  | .BA => isStep (M := N) () .BA C' B'
  | .C => isStep (M := N) () .C C' B'
  | .S => isStep (M := N) () .S C' B'
  | .D _ => ∃ τ : Congruence N, isStep () (.D τ) C' B'
  | .L _ => ∃ τ : Congruence N, isStep () (.L τ) C' B'
  | .PC _ => ∃ τ : Congruence N, isStep () (.PC τ) C' B'
  | .multiple _ => False

/-- A single strong step maps to equality, an S-step, or a step of its
original type. In the last alternative the original dividing congruence,
when present, contains the restricted kernel. -/
def singleStepImage : Prop :=
  ∀ {n : ℕ} {A : Type u} {A' : Type v} [Finite A] [Finite A']
    {M : Algebra (signature n) A} {N : Algebra (signature n) A'}
    (f : Hom M N), Function.Surjective f →
    ∀ {B C : Set A} {T : StepType M},
      (∀ t, T ≠ .multiple t) → isStrong M () B → isStep () T C B →
      f '' C = f '' B ∨ isStep (M := N) () .S (f '' C) (f '' B) ∨
        (stepOfImageType (N := N) T (f '' C) (f '' B) ∧
          ∀ σ : Congruence M, dividingCongruence T = some σ →
            ∀ a b : B, f.ker a.val b.val → σ a.val b.val)

end TopicsUA.CSP.Strong.SingleStepImageSpec
