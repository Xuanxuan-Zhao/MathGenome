import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_09c1
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_09c2
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Homogeneity

namespace PC2D1.FND06.LiftData
open JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
open PreExtender TypeRecords
universe u

/-- Coordinates in the current universe. Y codes the synchronized alphabet,
γ the witness ordinal and δPlus the successor cardinal of δ. -/
structure Data (M : Type u) where
  ω : M
  δ : M
  X : M
  Y : M
  γ : M
  δPlus : M
  S : M
  μ : M
  χ : M
  θ : M

variable {M : Type u} (W : World M) (P : Data M)

/-- The length may be ω or an internal natural number. -/
def sync (n s t q : M) : Prop :=
  finiteSeq W.r P.X n s ∧ finiteSeq W.r P.ω n t ∧ finiteSeq W.r P.Y n q ∧
  ∀ i, W.r i n → ∃ a b, graphValue W.r s i a ∧ graphValue W.r t i b ∧
    graphValue W.r q i (W.pair a b)

def projected (x y : M) : Prop :=
  ∃ q, sync W P P.ω x y q ∧ Homogeneity.projects W.r P.ω P.Y P.γ P.S q

def presents (A : M) : Prop :=
  ∀ z, W.r z A ↔ ∃ x y, z = W.pair x y ∧ projected W P x y

def inB (A x : M) : Prop :=
  finiteSeq W.r P.X P.ω x ∧
    ∀ y, finiteSeq W.r P.ω P.ω y → ¬ W.r (W.pair x y) A

def universal (A B : M) : Prop := ∀ x, W.r x B ↔ inB W P A x

/-- The least limit strictly above rank(X) is rank(X) + ω. -/
def bounds [Nonempty M] : Prop :=
  uncountableInitialOrdinal W.r P.χ ∧ W.r P.χ P.δ ∧
  IsOrdinal W.r P.θ ∧ W.r P.θ P.δ ∧ W.r P.χ P.θ ∧ sizeBelow W.r P.X P.θ ∧
  ∃ l, W.r l P.θ ∧ inV W P.X l ∧ ∀ i, W.r i l → ∃ j, W.r i j ∧ W.r j l

def assumptions [Nonempty M] (A : M) : Prop :=
  Woodin.IsWoodin W.r P.δ ∧ inV W P.X P.δ ∧ (∃ a, W.r a P.X) ∧
  (sizeBelow W.r P.X P.ω ∨ measureCardinality W.r P.X P.ω) ∧
  (∀ z, W.r z P.Y ↔ ∃ a b, W.r a P.X ∧ W.r b P.ω ∧ z = W.pair a b) ∧
  W.r P.δ P.δPlus ∧ (∀ c, W.r P.δ c → W.r c P.δPlus → ¬ isInitial W.r c) ∧
  Homogeneity.filterSystem W.r P.ω P.Y P.γ P.S P.δPlus P.μ ∧
  presents W P A ∧ bounds W P

def admissible (n κ b : M) : Prop :=
  Internal.Record W n κ b ∧ Inacc W κ ∧ W.r P.θ κ ∧ W.r κ P.δ

def sectionMem (k s t f : M) : Prop :=
  W.r k P.ω ∧ finiteSeq W.r P.γ k f ∧
    ∃ q, sync W P k s t q ∧ Homogeneity.node W.r P.S k q f

/-- A large set of witnesses entirely inside the indicated section. -/
def almost (k s t : M) (F : M → Prop) : Prop :=
  W.r k P.ω ∧ ∃ q U Z, sync W P k s t q ∧ graphValue W.r P.μ q U ∧
    W.r Z U ∧ ∀ f, W.r f Z → sectionMem W P k s t f ∧ F f

/-- d has length l = k+1. The graph entries are separate labelled slots. -/
def dataSlots (S k f l d : M) : Prop :=
  Internal.NatCode W k ∧ graphOn W.r f k ∧ Internal.Succ W k l ∧
  Internal.Vec W l d ∧ Internal.Get W d (W.num 0) S ∧
  ∀ i, W.r i k → ∃ j a, Internal.Succ W i j ∧ graphValue W.r f i a ∧
    Internal.Get W d j (W.pair i a)

def initialSlots (l n p : M) : Prop :=
  Internal.Inj W l n p ∧ ∀ i, W.r i l → Internal.Get W p i i

/-- Domain κ is unchanged. d is the body after deleting the last slot.
The restriction acts on syntax and does not minimize the realizing height. -/
def flat (n κ b l d : M) : Prop :=
  Internal.Succ W l n ∧ ∃ p, initialSlots W l n p ∧
    {c | W.r c d} = Internal.slots W l n p κ b

/-- The first record (m,τ,d) is below (n,κ,b). -/
def bareLower (m τ d n κ b : M) : Prop :=
  ∃ p, initialSlots W n m p ∧ Internal.Lower W n m p τ d κ b

variable (H : {A // Hierarchy W A})

def witness (k f κ b η : M) : Prop :=
  ∃ l n d p x α, dataSlots W P.S k f l d ∧ Internal.Succ W l n ∧
    initialSlots W l n p ∧ Internal.Match W l p d x ∧ Internal.Get W x l α ∧
    W.r P.δ α ∧ inV W P.S α ∧ Internal.Realizes W H.val η P.δ n x κ b

/-- Graph relation of the partial height at (s,t). -/
def height (k s t κ b f η : M) : Prop :=
  sectionMem W P k s t f ∧ witness W P H k f κ b η ∧
    ∀ ν, W.r ν η → ¬ witness W P H k f κ b ν

def supported (k s t κ b : M) : Prop :=
  (∃ l n, Internal.Succ W k l ∧ Internal.Succ W l n ∧ admissible W P n κ b) ∧
    almost W P k s t (fun f => ∃ η, height W P H k s t κ b f η)

/-- Longer node first. Equal lengths and identical nodes are allowed. -/
def prec (k' s' t' κ' b' k s t κ b : M) : Prop :=
  supported W P H k' s' t' κ' b' ∧ supported W P H k s t κ b ∧
  (k = k' ∨ W.r k k') ∧ Homogeneity.cut W.r s' k s ∧ Homogeneity.cut W.r t' k t ∧
  almost W P k' s' t' (fun f' => ∃ f η' η, Homogeneity.cut W.r f' k f ∧
    height W P H k' s' t' κ' b' f' η' ∧ height W P H k s t κ b f η ∧ W.r η' η)

namespace Expected
def syncType :=
  ∀ {M : Type u} (_W : World M), Data M → M → M → M → M → Prop
def projectedType :=
  ∀ {M : Type u} (_W : World M), Data M → M → M → Prop
def presentsType :=
  ∀ {M : Type u} (_W : World M), Data M → M → Prop
def inBType :=
  ∀ {M : Type u} (_W : World M), Data M → M → M → Prop
def universalType :=
  ∀ {M : Type u} (_W : World M), Data M → M → M → Prop
def boundsType :=
  ∀ {M : Type u} (_W : World M), Data M → [Nonempty M] → Prop
def assumptionsType :=
  ∀ {M : Type u} (_W : World M), Data M → [Nonempty M] → M → Prop
def admissibleType :=
  ∀ {M : Type u} (_W : World M), Data M → M → M → M → Prop
def sectionMemType :=
  ∀ {M : Type u} (_W : World M), Data M → M → M → M → M → Prop
def almostType :=
  ∀ {M : Type u} (_W : World M), Data M → M → M → M → (M → Prop) → Prop
def dataSlotsType :=
  ∀ {M : Type u} (_W : World M), M → M → M → M → M → Prop
def initialSlotsType :=
  ∀ {M : Type u} (_W : World M), M → M → M → Prop
def flatType :=
  ∀ {M : Type u} (_W : World M), M → M → M → M → M → Prop
def bareLowerType :=
  ∀ {M : Type u} (_W : World M), M → M → M → M → M → M → Prop
def witnessType :=
  ∀ {M : Type u} (W : World M), Data M → {A // Hierarchy W A} → M → M → M → M → M → Prop
def heightType :=
  ∀ {M : Type u} (W : World M), Data M → {A // Hierarchy W A} → M → M → M → M → M → M → M → Prop
def supportedType :=
  ∀ {M : Type u} (W : World M), Data M → {A // Hierarchy W A} → M → M → M → M → M → Prop
def precType :=
  ∀ {M : Type u} (W : World M), Data M → {A // Hierarchy W A} → M → M → M → M → M → M → M → M → M → M → Prop
end Expected
end PC2D1.FND06.LiftData
