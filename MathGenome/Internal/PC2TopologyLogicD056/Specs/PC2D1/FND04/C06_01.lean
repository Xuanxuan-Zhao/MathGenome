import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Intuitionistic

namespace PC2D1.FND04.Intuitionistic.C06_01.Expected
universe u v

def persistent : Prop :=
  ∀ {P : Type u} {W : Type v} [Preorder W] [Nonempty W]
    (V : Valuation P W) (A : Formula P), Upward (forcing V A)

def interUpward : Prop :=
  ∀ {W : Type v} [Preorder W] {H U : Set W}, Upward H → Upward U → Upward (H ∩ U)

def implicationUpward : Prop :=
  ∀ {W : Type v} [Preorder W] (U V : Set W), Upward (implication U V)

def adjunction : Prop :=
  ∀ {W : Type v} [Preorder W] {H U V : Set W}, Upward H → Upward U → Upward V →
    (H ∩ U ⊆ V ↔ H ⊆ implication U V)

def checksSound : Prop :=
  ∀ {P : Type u} {W : Type v} [Preorder W] [Nonempty W]
    (V : Valuation P W) {Γ : Context P} {p : Tree P} {A : Formula P},
    Checks Γ p A → ∀ w : W, (∀ h ∈ Γ, w ∈ forcing V h.2) → w ∈ forcing V A

def sound : Prop :=
  ∀ {P : Type u} {W : Type v} [Preorder W] [Nonempty W]
    (V : Valuation P W) {S : Set (Formula P)} {A : Formula P},
    Derives S A → LocalConsequence V S A

end PC2D1.FND04.Intuitionistic.C06_01.Expected
