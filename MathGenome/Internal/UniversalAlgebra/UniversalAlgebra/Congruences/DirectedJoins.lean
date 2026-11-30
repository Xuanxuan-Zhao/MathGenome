import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.CompleteLattice
import Mathlib.Order.Directed

universe s u

namespace UniversalAlgebra.Congruence

variable {S : Signature.{s}} {A : Type u} {M : Algebra S A}

/-- The join of a nonempty directed set of congruences is their union as relations. -/
theorem sSup_rel_iff_of_directedOn {C : Set (Congruence M)}
    (hne : C.Nonempty) (hdir : DirectedOn (· ≤ ·) C) (a b : A) :
    sSup C a b ↔ ∃ θ ∈ C, θ a b := by
  constructor
  · intro hab
    have chain := (sSup_rel_iff C a b).1 hab
    clear hab
    induction chain with
    | refl =>
        obtain ⟨θ, hθ⟩ := hne
        exact ⟨θ, hθ, θ.toSetoid.refl' a⟩
    | tail _ hedge ih =>
        obtain ⟨θ, hθ, hstart⟩ := ih
        obtain ⟨φ, hφ, hlast⟩ := hedge
        obtain ⟨ψ, hψ, hθψ, hφψ⟩ := hdir θ hθ φ hφ
        exact ⟨ψ, hψ, ψ.toSetoid.trans' (le_iff.mp hθψ hstart) (le_iff.mp hφψ hlast)⟩
  · rintro ⟨θ, hθ, hab⟩
    exact le_iff.mp (le_sSup hθ) hab

end UniversalAlgebra.Congruence
