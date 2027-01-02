import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.KnightCoding

open FirstOrder
namespace PC2D1.FND05.C04_10
open EffectiveSyntax Presentation Oracle C04_01
noncomputable section
universe u v w

def mobile {L : Language.{u,v}} {M : Type w} (A : L.Structure M) : Prop :=
  ∀ p : List M, ∃ e : Equiv.Perm M, (∀ x ∈ p, e x = x) ∧
    ¬ ∃ f : @Language.Equiv L M M A A, @Language.Equiv.toEquiv L M M A A f = e

def Expected.knight : Prop :=
  ∀ {L : Language.{u,v}} (S : Signature L) {M : Type w} (_ : Nonempty (ℕ ≃ M)) (A : L.Structure M),
    (mobile A → ∀ X, (∃ g : ℕ ≃ M, turingLE (fullAtomic S (pullback A g)) X) →
      degree X ∈ spectrum S A) ∧
    (¬ mobile A →
      (∀ g h : ℕ ≃ M, ∃ f : Iso (pullback A g) (pullback A h), Computable (isoFn f)) ∧
      ∃ d, spectrum S A = {d})

def alphabet : Alphabet (fun _ => Empty) where
  num := Empty.elim
  inj := fun _ a => nomatch a
  test := fun _ => 0
  comp := Computable.const _
  exactArity := by simp

def sig : Signature Language.empty := ⟨alphabet, alphabet⟩

def dom (X : Set ℕ) := {k : ℕ | k % 2 = 0 ∨ k / 2 ∈ X}

def pureModel (X : Set ℕ) : Model Language.empty where
  test := bit (dom X)
  inhabited := ⟨0, by simp [bit,dom]⟩
  interp := Language.emptyStructure

def diag (X : Set ℕ) := atomic sig (pureModel X)
def query (k : ℕ) := node 5 (free k) (free k)

def Expected.variableDomains : Prop :=
  (∀ X : Set ℕ,
    (∀ n, 2*n ∈ dom X ∧ (2*n+1 ∈ dom X ↔ n ∈ X)) ∧
    Nonempty ((pureModel X).domain ≃ ℕ) ∧
    Nonempty (@Language.Equiv Language.empty (pureModel X).domain ℕ
      (pureModel X).interp Language.emptyStructure) ∧
    (∀ k, query k ∈ diag X ↔ k ∈ dom X) ∧
    turingEquiv (diag X) X) ∧
  (∀ e : Equiv.Perm ℕ, ∃ f : Iso (L := Language.empty) Language.emptyStructure
    Language.emptyStructure, isoFn f = ⇑e) ∧
  U id (fun X => bit (dom X)) ∧ U dom (fun X => bit (diag X)) ∧
  U diag (fun X => bit (dom X)) ∧ U dom (fun X => bit X) ∧
  U id (fun X => bit (diag X)) ∧ U diag (fun X => bit X)
end
end PC2D1.FND05.C04_10
