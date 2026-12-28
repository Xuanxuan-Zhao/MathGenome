import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.ImaginaryTransfer

open FirstOrder Cardinal JointFoundations.FND03 JointFoundations.FND03.Imaginary
open JointFoundations.FND03.Imaginary.Transfer
universe u v w t

namespace JointFoundations.FND03.Imaginary.Transfer

/-- The code describes the entire inverse image on representatives, in
the coordinate order given by e. The definition uses just the code. -/
def CodedOver {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    (A : Set (Point L M)) {n : ℕ} {σ : Fin n → Kind L} (P : Tuple M σ → Prop) :=
  ∃ (p : Template L) (e : Slots σ ≃ Fin p.objects) (c : Code p M),
    (⟨.classes p,c⟩ : Point L M) ∈ closure A ∧
    (∀ x : Fin p.objects → M, x ∈ decode p c ↔ P (assemble σ (x ∘ e))) ∧
    (∃ ψ : Over ({⟨.classes p,c⟩} : Set (Point L M)) σ, ∀ b, b ∈ region ψ ↔ P b) ∧
    ∃ ψ : Over (closure A) σ, ∀ b, b ∈ region ψ ↔ P b

def realBase (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M]
    (A : Set M) : Set (Point L M) := Set.range fun a : A => ⟨.real,a.val⟩
end JointFoundations.FND03.Imaginary.Transfer

namespace Specs.JointFoundations.FND03.Imaginary.Transfer

def definitionCodes_type : Prop :=
  ∀ {L : Language.{u,v}} {T : L.Theory} {M : Type w} [L.Structure M] [Nonempty M]
    {κ : Cardinal.{w}}, IsAmbient_value T M κ → Stable_value T →
    lift.{w} (tau_value L) < lift.{max u v} κ →
    ∀ {A : Set (Point L M)}, HasCardinalLT A κ →
    ∀ {α : Type t} {τ : α → Kind L} {q : Global M τ},
    complete Set.univ τ q → Nonforking κ A q →
    ∀ {n : ℕ} {σ : Fin n → Kind L} (φ : Test τ σ),
      CodedOver A (fun b => Accepts q (locus φ b))

def realDefinitionCodes_type : Prop :=
  ∀ {L : Language.{u,v}} {T : L.Theory} {M : Type w} [L.Structure M] [Nonempty M]
    {κ : Cardinal.{w}}, IsAmbient_value T M κ → Stable_value T →
    lift.{w} (tau_value L) < lift.{max u v} κ →
    ∀ {A : Set M}, #A < κ →
    ∀ {α : Type t} (q : (namedTheory L (Set.univ : Set M)).CompleteType α),
    ¬ TypeForksOver_value L κ A q →
    ∀ {n : ℕ} (φ : L.Formula (α ⊕ Fin n)),
      CodedOver (realBase L A) (σ := RealComparison.reals L (Fin n))
        (fun b => instanceSentence_value φ (fun i => (⟨b i,Set.mem_univ _⟩ : (Set.univ : Set M))) ∈ q)
end Specs.JointFoundations.FND03.Imaginary.Transfer
