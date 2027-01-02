import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.TraceIdeals.TraceClassFactorization
import Mathlib.Analysis.InnerProductSpace.Positive

noncomputable section
namespace IndexGeometry.AN10.TraceClass
open ExpandedFA.TraceIdeals TraceClassDefinitions TraceNormIdeal
universe u
variable (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def traceSubmodule : Submodule ℂ (H →L[ℂ] H) where
  carrier := {T | IsTraceClass T}
  zero_mem' := traceClass_zero
  add_mem' := fun h k => (traceClass_add _ _ h k).1
  smul_mem' := fun c _ h => (traceClass_smul c _ h).1

/-- Separate type to keep the trace norm distinct from the ambient operator norm. -/
def S₁ := ↥(traceSubmodule H)

instance : AddCommGroup (S₁ H) := inferInstanceAs (AddCommGroup ↥(traceSubmodule H))
instance : Module ℂ (S₁ H) := inferInstanceAs (Module ℂ ↥(traceSubmodule H))

variable {H}
def op (s : S₁ H) : H →L[ℂ] H := s.val
theorem mem (s : S₁ H) : IsTraceClass (op s) := s.property

@[ext] theorem ext {s t : S₁ H} (h : op s = op t) : s = t := Subtype.ext h

instance : NormedAddCommGroup (S₁ H) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun s => traceNorm (op s)
      map_zero' := traceNorm_zero
      neg' := fun s => (traceClass_neg _ (mem s)).2
      add_le' := fun s t => (traceClass_add _ _ (mem s) (mem t)).2
      eq_zero_of_map_eq_zero' := fun s h => ext ((traceNorm_eq_zero_iff _ (mem s)).mp h) }

instance : NormedSpace ℂ (S₁ H) where
  norm_smul_le c s := (traceClass_smul c _ (mem s)).2.le

def theta (x y : H) : S₁ H :=
  ⟨rankOne (𝕜 := ℂ) x y, by
    apply finite_rank_trace_class ℂ H H
    apply FiniteDimensional.of_injective
      (Submodule.inclusion (show (rankOne (𝕜 := ℂ) x y).range ≤ Submodule.span ℂ {x} from by
        rintro _ ⟨z, rfl⟩
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton x))))
    exact Submodule.inclusion_injective _⟩

def Square (x : ℕ → H) := Summable fun i => ‖x i‖ ^ 2

namespace Spec
variable (H)
def banach : Prop := ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H], CompleteSpace (S₁ H) ∧
  (∀ s : S₁ H, ‖s‖ = traceNorm (op s) ∧ ‖op s‖ ≤ ‖s‖) ∧
  Dense {s : S₁ H | FiniteDimensional ℂ (op s).range}

def estimates : Prop := ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (s : S₁ H) (A B : H →L[ℂ] H),
  IsTraceClass (A * (op s * B)) ∧ traceNorm (A * (op s * B)) ≤ ‖A‖ * ‖s‖ * ‖B‖ ∧
  IsTraceClass (A * op s) ∧ IsTraceClass (op s * A) ∧
  trace (A * op s) = trace (op s * A) ∧ ‖trace (op s)‖ ≤ ‖s‖ ∧
  ‖trace (A * op s)‖ ≤ ‖A‖ * ‖s‖

def rankFormula : Prop := ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (x y : H) (A : H →L[ℂ] H),
  ‖theta x y‖ = ‖x‖ * ‖y‖ ∧ trace (A * op (theta x y)) = inner ℂ y (A x)

def expansion : Prop := ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (s : S₁ H), ∃ x y : ℕ → H, Square x ∧ Square y ∧
  HasSum (fun i => theta (x i) (y i)) s

def convergence : Prop := ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (x y : ℕ → H), Square x → Square y →
  ∃ s : S₁ H, HasSum (fun i => theta (x i) (y i)) s ∧
    ∀ A : H →L[ℂ] H, HasSum (fun i => inner ℂ (y i) (A (x i))) (trace (A * op s))

def diagonal : Prop := ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (x : ℕ → H), Square x →
  ∃ s : S₁ H, HasSum (fun i => theta (x i) (x i)) s ∧ (op s).IsPositive
end Spec
end IndexGeometry.AN10.TraceClass
