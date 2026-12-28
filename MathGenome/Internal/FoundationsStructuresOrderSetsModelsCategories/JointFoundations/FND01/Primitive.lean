import Mathlib.Basic.ExistsUnique

namespace JointFoundations.FND01

universe u

/-- Indexed primitive recursion with a prescribed starting value. -/
theorem indexedPrimitiveRecursion (B : Nat → Type u) (b : B 0)
    (h : ∀ n, B n → B (n + 1)) :
    ∃! f : (n : Nat) → B n, f 0 = b ∧ ∀ n, f (n + 1) = h n (f n) := by
  refine ⟨Nat.rec (motive := B) b h, ⟨rfl, fun _ => rfl⟩, ?_⟩
  intro g hg
  funext n
  induction n with
  | zero => exact hg.1
  | succ n ih => exact (hg.2 n).trans (congrArg (h n) ih)

/-- For a fixed carrier the step can still use the current index. -/
theorem fixedPrimitiveRecursion (A : Type u) (b : A) (h : Nat → A → A) :
    ∃! f : Nat → A, f 0 = b ∧ ∀ n, f (n + 1) = h n (f n) :=
  indexedPrimitiveRecursion (fun _ => A) b h

end JointFoundations.FND01
