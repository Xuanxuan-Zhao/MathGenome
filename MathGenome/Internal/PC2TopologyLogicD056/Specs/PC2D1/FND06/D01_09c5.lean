import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_09c2

open JointFoundations.FND02
open PC2D1.FND06.PreExtender PC2D1.FND06.TypeRecords
universe u
namespace PC2D1.FND06.D01_09c5

def keep (n : ℕ) : Fin n ↪ Fin (n+1) :=
  ⟨Fin.castSucc, fun _ _ h => Fin.ext (congrArg (@Fin.val (n+1)) h)⟩

/-- The same pair also works for the internally finite lists of the model.
The injection fixes each index below n, leaving index n for the ordinal. -/
def InternalTops {M : Type u} (W : World M) (A : {A // Hierarchy W A})
    (δ β L H L₁ L₃ H₁ : M) : Prop :=
  ∀ n x, Internal.Tuple W β n x → ∀ κ, Domain W κ → W.r κ δ →
    ∃ m p z w b d, Internal.Succ W n m ∧ Internal.Inj W n m p ∧
      (∀ i, W.r i n → Internal.Get W p i i) ∧
      Internal.Match W n p x z ∧ Internal.Match W n p x w ∧
      Internal.Get W z n L ∧ Internal.Get W w n H ∧
      Internal.Realizes W A.val L₁ δ m z κ b ∧
      Internal.Realizes W A.val H₁ δ m w κ b ∧
      {c | W.r c d} = Internal.slots W n m p κ b ∧
      Internal.Realizes W A.val L₁ δ n x κ d ∧
      Internal.Realizes W A.val H₁ δ n x κ d ∧
      ∀ τ, Domain W τ → W.r κ τ → W.r τ δ →
        ∃ e, Internal.Realizes W A.val L₃ δ m z τ e ∧
          Internal.Exceeds W A δ n m p τ e κ d

/-- An intervening limit witnesses L + ω < H. -/
def Tops {M : Type u} (W : World M) (A : {A // Hierarchy W A}) (δ β : M) : Prop :=
  ∃ L H gap L₁ L₂ L₃ H₁,
    Domain W L ∧ Domain W H ∧ W.r β L ∧ W.r L H ∧
    Domain W gap ∧ W.r L gap ∧ W.r gap H ∧
    Internal.Succ W L L₁ ∧ Internal.Succ W L₁ L₂ ∧ Internal.Succ W L₂ L₃ ∧
    Internal.Succ W H H₁ ∧
    InternalTops W A δ β L H L₁ L₃ H₁ ∧
    ∀ {n : ℕ} (y : Fin n → M), (∀ i, inV W (y i) β) →
    ∀ κ, Domain W κ → W.r κ δ →
    ∃ b d,
      Realizes W A.val L₁ δ (Fin.snoc y L) ⟨κ,b⟩ ∧
      Realizes W A.val H₁ δ (Fin.snoc y H) ⟨κ,b⟩ ∧
      {c | W.r c d} = slots W (keep n) ⟨κ,b⟩ ∧
      Realizes W A.val L₁ δ y ⟨κ,d⟩ ∧ Realizes W A.val H₁ δ y ⟨κ,d⟩ ∧
      ∀ τ, Domain W τ → W.r κ τ → W.r τ δ →
        ∃ e, Realizes W A.val L₃ δ (Fin.snoc y L) ⟨τ,e⟩ ∧
          Exceeds W A δ (keep n) ⟨τ,e⟩ ⟨κ,d⟩

/-- A single uniform definition of the hierarchy works for all bounds. -/
def Expected.interchangeable : Prop :=
  ∃ φ : TupleForm 3, ∀ {M : Type u} [Nonempty M] (W : World M),
    SetTheory.models W.r Core.ZFC →
    ∃ A : {A // Hierarchy W A},
      (∀ η, IsOrdinal W.r η → ∀ l d,
        Core.satisfies W.r φ ![η,l,d] ↔ l = (A.val η).lower ∧ d = (A.val η).elastic) ∧
      ∀ δ β, IsOrdinal W.r β → W.r δ β → Tops W A δ β

end PC2D1.FND06.D01_09c5
