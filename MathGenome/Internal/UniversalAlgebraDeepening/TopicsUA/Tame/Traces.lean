import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.MinimalImages
import Mathlib.Order.SetNotation

/-! Traces, body, and tail of a minimal set. -/

universe s u

namespace TopicsUA.Tame

open UniversalAlgebra

variable {S : Signature.{s}} {A : Type u} {M : Algebra S A}

/-- A trace in `U` is a restricted `β`-class meeting two distinct `α`-classes. -/
def IsTrace (α β : Congruence M) (U N : Set A) : Prop :=
  (∃ a ∈ U, N = {x ∈ U | β a x}) ∧
    ∃ x ∈ N, ∃ y ∈ N, ¬ α x y

/-- The family of traces in `U`. -/
def traces (α β : Congruence M) (U : Set A) : Set (Set A) :=
  {N | IsTrace α β U N}

/-- The union of the traces in `U`. -/
def body (α β : Congruence M) (U : Set A) : Set A :=
  ⋃₀ traces α β U

/-- The complement of the body relative to `U`. -/
def tail (α β : Congruence M) (U : Set A) : Set A :=
  U \ body α β U

variable {α β : Congruence M} {U N : Set A} {a b : A}

/-- Any member of a trace represents its restricted `β`-class. -/
theorem IsTrace.eq_class (hN : IsTrace α β U N) (ha : a ∈ N) :
    N = {x ∈ U | β a x} := by
  obtain ⟨c, _, hc⟩ := hN.1
  rw [hc] at ha ⊢
  have hca : β c a := ha.2
  apply Set.ext
  intro x
  change (x ∈ U ∧ β c x) ↔ (x ∈ U ∧ β a x)
  exact ⟨fun ⟨hx, hcx⟩ => ⟨hx, β.toSetoid.trans' (β.toSetoid.symm' hca) hcx⟩,
    fun ⟨hx, hax⟩ => ⟨hx, β.toSetoid.trans' hca hax⟩⟩

/-- Each trace contains a `β`-pair outside `α`. -/
theorem IsTrace.exists_pair (hN : IsTrace α β U N) :
    ∃ a ∈ N, ∃ b ∈ N, β a b ∧ ¬ α a b := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hN.2
  refine ⟨x, hx, y, hy, ?_, hxy⟩
  rw [hN.eq_class hx] at hy
  exact hy.2

/-- A `β`-pair outside `α` in `U` supplies a trace in `U`. -/
theorem isTrace_class (ha : a ∈ U) (hb : b ∈ U) (hab : β a b) (hsep : ¬ α a b) :
    IsTrace α β U {x ∈ U | β a x} :=
  ⟨⟨a, ha, rfl⟩, a, ⟨ha, β.toSetoid.refl' a⟩, b, ⟨hb, hab⟩, hsep⟩

/-- Every minimal set contains a trace. -/
theorem IsMinimalSet.exists_trace (hU : IsMinimalSet α β U) :
    ∃ N : Set A, IsTrace α β U N := by
  obtain ⟨a, ha, b, hb, hab, hsep⟩ := hU.exists_pair
  exact ⟨_, isTrace_class ha hb hab hsep⟩

end TopicsUA.Tame
