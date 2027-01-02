import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Presentation

namespace PC2D1.FND05.C04_04
open FND04.PairData FirstOrder
universe u v

/-- A list of paired coordinates, newest first. -/
def agrees {L : Language.{u,v}} (B A : L.Structure ℕ) (p : List ℕ) : Prop :=
  ∀ φ : L.Formula (Fin p.length), φ.IsAtomic →
    (@Language.Formula.Realize L ℕ B _ φ (fun i => fstT (p.get i)) ↔
     @Language.Formula.Realize L ℕ A _ φ (fun i => sndT (p.get i)))

def system {L : Language.{u,v}} (B A : L.Structure ℕ) (D : Set (List ℕ)) : Prop :=
  ∀ p ∈ D, agrees B A p ∧
    (∀ x, ∃ y, pairT x y :: p ∈ D) ∧ (∀ y, ∃ x, pairT x y :: p ∈ D)

def Expected.search : Prop :=
  ∃ program : ℕ, ∀ {L : Language.{u,v}} (B A : L.Structure ℕ)
    (D : Set (List ℕ)) (e : ℕ) (X : Set ℕ) (p : List ℕ),
    Oracle.enumerates e X (StringCodes.code '' D) → system B A D → p ∈ D →
    ∃ f : Presentation.Iso B A,
      let g := @Language.Equiv.toEquiv L ℕ ℕ B A f
      (∀ z ∈ p, g (fstT z) = sndT z) ∧
      ∀ i, g i ∈ Oracle.phi program X (pairT (pairT e (StringCodes.code p)) i)

end PC2D1.FND05.C04_04
