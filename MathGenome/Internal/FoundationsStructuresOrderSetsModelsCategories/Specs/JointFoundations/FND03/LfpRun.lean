import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Extensions
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.PolyInput

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open JointFoundations.FND03
universe u v w
namespace Specs.JointFoundations.FND03.LfpRun
open PolyInput

abbrev width (k : ℕ) := k + k + 1
variable {k n : ℕ}
def tag (x : Fin (width k) → Fin n) := (x 0).val
def time (x : Fin (width k) → Fin n) := addr (Fin.tail x ∘ Fin.castAdd k)
def pos (x : Fin (width k) → Fin n) := addr (Fin.tail x ∘ Fin.natAdd k)

def row {U : Machine} (c : Config U) (j i : ℕ) : Prop :=
  (j = 0 ∧ i = c.pos) ∨ (j = c.state.val + 1 ∧ i = 0) ∨
    j = (c.tape i).val + (U.q + 3)

def facts {U : Machine} (p : ℕ → Config U) {M : Type w} (e : Fin n ≃ M) (k : ℕ) :
    Set (Fin (width k) → M) :=
  {y | let x := e.symm ∘ y
       row (p (time x)) (tag x) (pos x)}

abbrev body (L : Language.{u,v}) (k : ℕ) :=
  LfpFormula L (Fin.cons (width k) (Fin.elim0 : Fin 0 → ℕ))
    (Fin.cons true Fin.elim0) (width k + width k)

def run_type : Prop :=
  ∀ {L : Language.{u,v}} [L.IsRelational] {d} (s : Listing L d)
    (O : L.Relations 2) (T : Machine), deterministic_value T → polyTime_value T →
  ∃ (N r k : ℕ) (U : Machine) (read : Option Cell → Letter U.a)
    (φ : body L k) (σ : LfpSentence L),
    Ample s r ∧ r+1 < k ∧ d+3 ≤ N ∧ deterministic_value U ∧
    ∀ {M : Type w} [L.Structure M] {n : ℕ} (hn : 0 < n), N ≤ n →
    ∀ e : Fin n ≃ M, Ordered O e → ∀ b : Data s n,
    (∀ i t, b i t = true ↔ RelMap (s i).2 (e ∘ t)) →
    (lfpHolds_value M σ ↔ accepts_value T (structureCode_value s n hn b)) ∧
    (∃ p, loaded U read (padded s r n b) p) ∧
    ∀ p, loaded U read (padded s r n b) p →
      (lfpHolds_value M σ ↔ (p (n^k-1)).state = 0) ∧
      ∀ a : Fin (width k) → M,
        let F := lfpUpdate_value φ (fun i => Fin.elim0 i) a
        (∀ m : ℕ, F^[m] ∅ ⊆ facts p e k) ∧
        sInf {S | F S ⊆ S} = facts p e k
end Specs.JointFoundations.FND03.LfpRun
