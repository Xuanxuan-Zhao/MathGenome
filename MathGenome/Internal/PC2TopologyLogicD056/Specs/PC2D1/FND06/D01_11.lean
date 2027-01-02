import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.SolovayDecisions
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InnerDC

open JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega Core.Absolute
open PC2D1.FND06.CollapseOrder PC2D1.FND06.ForceData PC2D1.FND06.ForceAtomic
open PC2D1.FND06.GroundCodes
universe u
namespace PC2D1.FND06.D01_11

/-- Equality on Cantor space outside a model-internal exceptional cover. -/
def Regular {A : Type u} (E : A → A → Prop) (o a : A) (S : A → Prop) : Prop :=
  ∀ I : Ideal, ∃ c : Code A, Valid E o c ∧ ∃ f, Cover E o a I f ∧
    ∀ x, finiteSeq E a o x → ¬ Covered E o I f x → (S x ↔ Holds E o c x)

def Conclusions (V : Set ZFSet.{u}) : Prop :=
  ∃ o a : V, leastInductive (rel V) o ∧ Two (rel V) a ∧
    letI : Nonempty V := ⟨o⟩
    ∀ (r : V), r.val ⊆ ZFSet.omega →
    ∀ (n : ℕ) (φ : Form (Option (Fin n))) (v : Fin n → V),
      (∀ i, isOrdSet Vmem (v i).val ∨ v i = r) →
      Regular (rel V) o a (fun x => Core.satisfies (rel V) φ (fun j => j.elim x v))

def Inner (V : Set ZFSet.{u}) : Prop :=
  ∃ o : V, leastInductive (rel V) o ∧ ∃ W : Set V,
    Core.innerModel (rel V) SetTheory.ZFDC W ∧
    (∀ r, setIncl (rel V) r o → r ∈ W) ∧
    ∃ w b : W, w.val = o ∧ leastInductive (sub (rel V) W) w ∧ Two (sub (rel V) W) b ∧
      ∀ A : W, (∀ x, sub (rel V) W x A → finiteSeq (sub (rel V) W) b w x) →
        Regular (sub (rel V) W) w b (fun x => sub (rel V) W x A)

def Expected.regularity : Prop :=
  ∀ (M : Set ZFSet.{u}) (κ G : ZFSet.{u}), context M κ →
    generic M (full κ) (order (full κ)) G →
    Conclusions (extension M (full κ) G)

def Expected.inner : Prop :=
  ∀ (M : Set ZFSet.{u}) (κ G : ZFSet.{u}), context M κ →
    generic M (full κ) (order (full κ)) G →
    Inner (extension M (full κ) G)

/-- A countable table of rectangles on finite products. An entry
((row,column),(index,digit)) requires that digit at the given index.
Each open set is a union of basic rectangles of this form. Empty rows
can be disabled by conflicting requirements. We allow even infinitely
many tests in a row, which gives a stronger regularity statement. -/
def Test {A : Type u} (E : A → A → Prop) (R n k i j : A) :=
  ∃ p q, kuratowski E n k p ∧ kuratowski E i j q ∧ graphValue E R p q

def Column {A : Type u} [Nonempty A] (E : A → A → Prop) (o R n : A) (k : ℕ) (x : A) :=
  ∀ l, E l o → Core.satisfies E (Core.numeral k ()) (fun _ => l) →
    ∀ i, E i o → ∀ j, E j o → Test E R n l i j → graphValue E x i j

/-- Internal version of C02-01 and D01-01, allowing any finite string
of projections and complements starting from a closed matrix. The last
free coordinate is the Cantor input. Earlier coordinates range over
the model's Baire space. -/
inductive Scheme : ℕ → Type
  | matrix {n} : Scheme n
  | neg {n} : Scheme n → Scheme n
  | proj {n} : Scheme (n+1) → Scheme n

def Eval {A : Type u} [Nonempty A] (E : A → A → Prop) (o R : A) :
    {n : ℕ} → Scheme n → (Fin n → A) → Prop
  | _, .matrix, v => ¬ ∃ m, E m o ∧ ∀ k, Column E o R m k.val (v k)
  | _, .neg p, v => ¬ Eval E o R p v
  | _, .proj p, v => ∃ y, finiteSeq E o o y ∧ Eval E o R p (Fin.cons y v)

def Expected.projective : Prop :=
  ∀ (M : Set ZFSet.{u}) (κ G : ZFSet.{u}), context M κ →
    generic M (full κ) (order (full κ)) G →
    let V := extension M (full κ) G
    ∃ o a : V, leastInductive (rel V) o ∧ Two (rel V) a ∧
      letI : Nonempty V := ⟨o⟩
      ∀ (R : V) (p : Scheme 1), Regular (rel V) o a (fun x => Eval (rel V) o R p ![x])
end PC2D1.FND06.D01_11
