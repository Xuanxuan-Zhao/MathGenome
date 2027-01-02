import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalDescentHull

open JointFoundations.FND02 JointFoundations.FND02.Core Core.Truth Core.Omega
universe u
namespace PC2D1.FND06.DescentHullSizes
open InternalIteration InternalCuts InternalDescentDiagram
variable {V : Type u} (E : V → V → Prop)

def Tower (D : V → Prop) : ℕ → V → V → Prop
  | 0, A, B => B = A
  | n+1, A, B => ∃ C, D C ∧ Tower D n A C ∧ ∀ x, E x B ↔ D x ∧ setIncl E x C

def Local (D : V → Prop) (n : ℕ) (θ : TupleForm 1) :=
  ∀ A B, D A → D B → Tower E D n A B → ∀ h : E A B,
    Core.truth (fun x y : {x // E x B} => E x.val y.val) θ (fun _ => ⟨A,h⟩)

def LocalTheory (S : V) :=
  ((∀ x y, E x S → E y S → ∃ z, E z S ∧ twoSet E x y z) ∧
   (∀ x, E x S → ∃ y, E y S ∧ ∀ z, E z y ↔ E z S ∧ setIncl E z x)) ∧
  ∀ n θ, Local E (fun _ => True) n θ → Local E (fun x => E x S) n θ

def Indexed (S φ Y : V) :=
  ∃ a, E a S ∧ graphOn E a φ ∧ isRange E a Y ∧
    ∀ x y z, graphValue E a x z → graphValue E a y z → x = y

def Operation (o S R F : V) :=
  E F S ∧ ∀ i f, E i o → Into E f o R →
    ∃ y, Pair E F i f y ∧ E y R ∧ ∀ z, Pair E F i f z → z = y

def Stable (o F H : V) :=
  ∀ i f y, E i o → Into E f o H → Pair E F i f y → E y H

namespace Expected
def sizes : Prop :=
  ∀ {M : Type u} [Nonempty M] (e : M → M → Prop), SetTheory.models e Core.ZFC →
  ∀ o, leastInductive e o → ∀ S φ X δ R,
    Core.transSet e S → Closed e o S → LocalTheory e S →
    Inaccessible e (fun x => e x S) o φ → Level e (fun x => e x S) φ X →
    e φ δ → Regular e (fun x => e x S) o δ → Level e (fun x => e x S) δ R →
    Fragment e (fun x => e x S) R φ → Core.transSet e R → Closed e o R →
    setIncl e X R → e φ R → (∃ q, e q S ∧ Coding e q φ) →
    Indexed e S φ X ∧ ∃ Y, e Y S ∧ (∀ f, e f Y ↔ Into e f o φ) ∧ Indexed e S φ Y
end Expected
end PC2D1.FND06.DescentHullSizes
