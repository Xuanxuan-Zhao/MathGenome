import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.BoundedRun
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.PartBridge
import Mathlib.Data.Set.Finite.Basic

namespace PC2D1.FND05.Enumeration
open Register FND04.PairData
noncomputable section

def W : ℕ → Set ℕ :=
  fun e => {x | (phi e x).Dom}

def WStage : ℕ → ℕ → Set ℕ :=
  fun e s => {x | x ≤ s ∧ BoundedRun.H e x s = 1}

def Semidecides : (ℕ → Part ℕ) → Set ℕ → Prop :=
  fun f A => Partrec f ∧ ∀ x, (f x).Dom ↔ x ∈ A

def CE : Set ℕ → Prop :=
  fun A => ∃ e, W e = A

def DecidableSet : Set ℕ → Prop :=
  fun A => ∃ b : ℕ → ℕ, Computable b ∧ ∀ x, (x ∈ A → b x = 1) ∧ (x ∉ A → b x = 0)

def relationCode : ∀ {n : ℕ}, ((Fin n → ℕ) → Prop) → Set ℕ :=
  fun R => {u | ∃ x, R x ∧ tupleT (List.ofFn x) = u}

def CERelation : ∀ {n : ℕ}, ((Fin n → ℕ) → Prop) → Prop :=
  fun R => CE (relationCode R)

def DecidableRelation : ∀ {n : ℕ}, ((Fin n → ℕ) → Prop) → Prop :=
  fun R => DecidableSet (relationCode R)

def OutputStream : (ℕ → ℕ) → Prop :=
  fun f => Computable f

def Silent : (ℕ → ℕ) → ℕ → Prop :=
  fun f s => f s = 0

def entries : (ℕ → ℕ) → Set ℕ :=
  fun f => {x | ∃ s, f s = x + 1}

def Enumerates : (ℕ → ℕ) → Set ℕ → Prop :=
  fun f A => OutputStream f ∧ entries f = A

def ManyOneMap : (ℕ → ℕ) → Set ℕ → Set ℕ → Prop :=
  fun f A B => Computable f ∧ ∀ x, x ∈ A ↔ f x ∈ B

def OneOneMap : (ℕ → ℕ) → Set ℕ → Set ℕ → Prop :=
  fun f A B => ManyOneMap f A B ∧ Function.Injective f

def ManyOne : Set ℕ → Set ℕ → Prop :=
  fun A B => ∃ f, ManyOneMap f A B

def OneOne : Set ℕ → Set ℕ → Prop :=
  fun A B => ∃ f, OneOneMap f A B

def ManyOneComplete : Set ℕ → Prop :=
  fun B => CE B ∧ ∀ A, CE A → ManyOne A B

def OneOneComplete : Set ℕ → Prop :=
  fun B => CE B ∧ ∀ A, CE A → OneOne A B

def K : Set ℕ :=
  {e | (phi e e).Dom}

def K₀ : Set ℕ :=
  {e | (phi e 0).Dom}

def H : Set ℕ :=
  {u | ∃ e x, pairT e x = u ∧ (phi e x).Dom}

def indexSet : Set (ℕ → Part ℕ) → Set ℕ :=
  fun P => {e | phi e ∈ P}

def Extensional : Set ℕ → Prop :=
  fun I => ∀ e d, phi e = phi d → (e ∈ I ↔ d ∈ I)

def Separator : Set ℕ → Set ℕ → Set ℕ → Prop :=
  fun A B C => A ⊆ C ∧ Disjoint C B

def A₀ : Set ℕ :=
  {e | 0 ∈ phi e e}

def A₁ : Set ℕ :=
  {e | 1 ∈ phi e e}

def ProductiveWitness : (ℕ → Part ℕ) → Set ℕ → Prop :=
  fun p P => Partrec p ∧ ∀ e, W e ⊆ P → ∃ x, x ∈ p e ∧ x ∈ P ∧ x ∉ W e

def Productive : Set ℕ → Prop :=
  fun P => ∃ p, ProductiveWitness p P

def Creative : Set ℕ → Prop :=
  fun A => CE A ∧ Productive Aᶜ

def Simple : Set ℕ → Prop :=
  fun S => CE S ∧ Sᶜ.Infinite ∧ ∀ e, (W e).Infinite → (S ∩ W e).Nonempty

namespace Spec
def WType : Type := ℕ → Set ℕ
def WStageType : Type := ℕ → ℕ → Set ℕ
def SemidecidesType : Type := (ℕ → Part ℕ) → Set ℕ → Prop
def CEType : Type := Set ℕ → Prop
def DecidableSetType : Type := Set ℕ → Prop
def relationCodeType : Type := ∀ {n : ℕ}, ((Fin n → ℕ) → Prop) → Set ℕ
def CERelationType : Type := ∀ {n : ℕ}, ((Fin n → ℕ) → Prop) → Prop
def DecidableRelationType : Type := ∀ {n : ℕ}, ((Fin n → ℕ) → Prop) → Prop
def OutputStreamType : Type := (ℕ → ℕ) → Prop
def SilentType : Type := (ℕ → ℕ) → ℕ → Prop
def entriesType : Type := (ℕ → ℕ) → Set ℕ
def EnumeratesType : Type := (ℕ → ℕ) → Set ℕ → Prop
def ManyOneMapType : Type := (ℕ → ℕ) → Set ℕ → Set ℕ → Prop
def OneOneMapType : Type := (ℕ → ℕ) → Set ℕ → Set ℕ → Prop
def ManyOneType : Type := Set ℕ → Set ℕ → Prop
def OneOneType : Type := Set ℕ → Set ℕ → Prop
def ManyOneCompleteType : Type := Set ℕ → Prop
def OneOneCompleteType : Type := Set ℕ → Prop
def KType : Type := Set ℕ
def K₀Type : Type := Set ℕ
def HType : Type := Set ℕ
def indexSetType : Type := Set (ℕ → Part ℕ) → Set ℕ
def ExtensionalType : Type := Set ℕ → Prop
def SeparatorType : Type := Set ℕ → Set ℕ → Set ℕ → Prop
def A₀Type : Type := Set ℕ
def A₁Type : Type := Set ℕ
def ProductiveWitnessType : Type := (ℕ → Part ℕ) → Set ℕ → Prop
def ProductiveType : Type := Set ℕ → Prop
def CreativeType : Type := Set ℕ → Prop
def SimpleType : Type := Set ℕ → Prop

def nullary : Prop := ∀ (R : (Fin 0 → ℕ) → Prop) (u : ℕ),
  u ∈ relationCode R ↔ u = 0 ∧ R Fin.elim0

def manyOneComp : Prop := ∀ {f g A B C},
  ManyOneMap f A B → ManyOneMap g B C → ManyOneMap (g ∘ f) A C

def oneOneComp : Prop := ∀ {f g A B C},
  OneOneMap f A B → OneOneMap g B C → OneOneMap (g ∘ f) A C

def extensionalIndex : Prop := ∀ P, Extensional (indexSet P)
end Spec
end
end PC2D1.FND05.Enumeration
