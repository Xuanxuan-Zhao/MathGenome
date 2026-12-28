import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Machines
import Mathlib.Order.FixedPoints

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
universe u v w
namespace JointFoundations.FND03

/-- The i-th existential quantifier names one fresh relation of arity a i. -/
def prefixLanguage {r : ℕ} (a : Fin r → ℕ) : Language.{0,0} :=
  ⟨fun _ => Empty, fun k => {i // a i = k}⟩

instance {r : ℕ} (a : Fin r → ℕ) : (prefixLanguage a).IsRelational :=
  fun _ => inferInstanceAs (IsEmpty Empty)

structure EsoSentence (L : Language.{u,v}) where
  count : ℕ
  arity : Fin count → ℕ
  matrix : (L.sum (prefixLanguage arity)).Sentence

abbrev Tables (M : Type w) {r : ℕ} (a : Fin r → ℕ) :=
  (i : Fin r) → Set (Fin (a i) → M)

variable {M : Type w} {r : ℕ} {a : Fin r → ℕ}

@[instance_reducible]
def tableStructure (T : Tables M a) : (prefixLanguage a).Structure M where
  RelMap := fun {k} (i : {j // a j = k}) t => t ∈ (i.property ▸ T i.val : Set (Fin k → M))

def pushTable {k : ℕ} (S : Set (Fin k → M)) (T : Tables M a) :
    Tables M (Fin.cons k a) :=
  Fin.cons (α := fun i : Fin (r+1) => Set (Fin ((Fin.cons k a : Fin (r+1) → ℕ) i) → M)) S T

/-- Object variables are indexed by Fin n. The sign vector records the parity
of negations since each relation binder (true for even). A recursive atom
can only read an even entry. A new binder retains every outer parameter. -/
inductive LfpFormula (L : Language.{u,v}) :
    {r : ℕ} → (Fin r → ℕ) → (Fin r → Bool) → ℕ → Type v where
  | bot {r : ℕ} {a : Fin r → ℕ} {p : Fin r → Bool} {n : ℕ} : @LfpFormula L r a p n
  | equal {r : ℕ} {a : Fin r → ℕ} {p : Fin r → Bool} {n : ℕ} (x y : Fin n) : @LfpFormula L r a p n
  | input {r : ℕ} {a : Fin r → ℕ} {p : Fin r → Bool} {n k : ℕ} (R : L.Relations k) (t : Fin k → Fin n) : @LfpFormula L r a p n
  | read {r : ℕ} {a : Fin r → ℕ} {p : Fin r → Bool} {n : ℕ}
      (i : Fin r) (h : p i = true) (t : Fin (a i) → Fin n) : LfpFormula L a p n
  | neg {r : ℕ} {a : Fin r → ℕ} {p : Fin r → Bool} {n : ℕ} (φ : @LfpFormula L r a (fun i => !(p i)) n) :
      @LfpFormula L r a p n
  | conj {r : ℕ} {a : Fin r → ℕ} {p : Fin r → Bool} {n : ℕ} (φ ψ : @LfpFormula L r a p n) : @LfpFormula L r a p n
  | all {r : ℕ} {a : Fin r → ℕ} {p : Fin r → Bool} {n : ℕ} (φ : @LfpFormula L r a p (n+1)) : @LfpFormula L r a p n
  | fix {r : ℕ} {a : Fin r → ℕ} {p : Fin r → Bool} {n k : ℕ} (φ : LfpFormula L (Fin.cons k a) (Fin.cons true p) (k+n))
      (t : Fin k → Fin n) : @LfpFormula L r a p n

abbrev LfpSentence (L : Language.{u,v}) :=
  LfpFormula L (r := 0) Fin.elim0 Fin.elim0 0

/-- Simultaneously compare outer tables in their respective polarities. -/
def SignedLE (p : Fin r → Bool) (T U : Tables M a) : Prop :=
  ∀ i, if p i then T i ⊆ U i else U i ⊆ T i

end JointFoundations.FND03
open JointFoundations.FND03
namespace Specs.JointFoundations.FND03

variable {L : Language.{u,v}} {M : Type w} [L.Structure M]

def esoHolds_value (M : Type w) [L.Structure M] (s : EsoSentence L) : Prop :=
  ∃ T : Tables M s.arity,
    letI := tableStructure T
    M ⊨ s.matrix

/-- A designated symbol of the original input, interpreted as strict order. -/
def orderedInput_value (M : Type w) [L.Structure M] (lt : L.Relations 2) : Prop :=
  IsStrictTotalOrder M (fun x y => RelMap lt ![x, y])

/-- Intersection of the pre-fixed tables is the Tarski construction. -/
def lfpSat_value : ∀ {r} {a : Fin r → ℕ} {p : Fin r → Bool} {n},
    LfpFormula L a p n → Tables M a → (Fin n → M) → Prop
  | _, _, _, _, .bot, _, _ => False
  | _, _, _, _, .equal x y, _, e => e x = e y
  | _, _, _, _, .input R t, _, e => RelMap R (e ∘ t)
  | _, _, _, _, .read i _ t, T, e => e ∘ t ∈ T i
  | _, _, _, _, .neg φ, T, e => ¬ lfpSat_value φ T e
  | _, _, _, _, .conj φ ψ, T, e => lfpSat_value φ T e ∧ lfpSat_value ψ T e
  | _, _, _, _, .all φ, T, e => ∀ x : M, lfpSat_value φ T (Fin.cons x e)
  | _, _, _, _, .fix (k := k) φ t, T, e =>
    e ∘ t ∈ sInf { S : Set (Fin k → M) |
      {x | lfpSat_value φ (pushTable S T) (Fin.append x e)} ⊆ S }

def lfpHolds_value (M : Type w) [L.Structure M] (s : LfpSentence L) : Prop :=
  lfpSat_value (M := M) s (fun i => Fin.elim0 i) Fin.elim0

variable {r n k : ℕ} {a : Fin r → ℕ} {p : Fin r → Bool}

def lfpUpdate_value (φ : LfpFormula L (Fin.cons k a) (Fin.cons true p) (k+n))
    (T : Tables M a) (e : Fin n → M) (S : Set (Fin k → M)) : Set (Fin k → M) :=
  {x | lfpSat_value φ (pushTable S T) (Fin.append x e)}

def esoHolds_type := ∀ {L : Language.{u,v}} (M : Type w) [L.Structure M], EsoSentence L → Prop
def orderedInput_type := ∀ {L : Language.{u,v}} (M : Type w) [L.Structure M], L.Relations 2 → Prop
def lfpHolds_type := ∀ {L : Language.{u,v}} (M : Type w) [L.Structure M], LfpSentence L → Prop
def lfpSat_type := ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M]
    {r} {a : Fin r → ℕ} {p : Fin r → Bool} {n},
    LfpFormula L a p n → Tables M a → (Fin n → M) → Prop
def lfpUpdate_type := ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M]
    {r n k} {a : Fin r → ℕ} {p : Fin r → Bool},
    LfpFormula L (Fin.cons k a) (Fin.cons true p) (k+n) →
    Tables M a → (Fin n → M) → Set (Fin k → M) → Set (Fin k → M)

def lfpUpdate_mono_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M]
    {r n k} {a : Fin r → ℕ} {p : Fin r → Bool}
    (φ : LfpFormula L (Fin.cons k a) (Fin.cons true p) (k+n))
    (T : Tables M a) (e : Fin n → M), Monotone (lfpUpdate_value φ T e)

def lfpSat_fix_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M]
    {r n k} {a : Fin r → ℕ} {p : Fin r → Bool}
    (φ : LfpFormula L (Fin.cons k a) (Fin.cons true p) (k+n))
    (T : Tables M a) (e : Fin n → M),
    ∃ S, IsLeast (Function.fixedPoints (lfpUpdate_value φ T e)) S ∧
      ∀ t : Fin k → Fin n, lfpSat_value (.fix φ t) T e ↔ e ∘ t ∈ S

end Specs.JointFoundations.FND03
