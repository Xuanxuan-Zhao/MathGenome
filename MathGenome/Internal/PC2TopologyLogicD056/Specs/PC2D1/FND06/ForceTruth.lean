import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ForceAtomic

open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.ForcingSyntax PC2D1.FND06.ForceData PC2D1.FND06.ForceAtomic
open Specs.JointFoundations.FND02 (Params inputs)
universe u
namespace PC2D1.FND06.ForceTruth

variable {A : Type (u+1)} (E : A → A → Prop) (P R : A)

/-- The action outside the carrier is immaterial. -/
def Automorphism (π : A → A) :=
  Set.BijOn π {p | E p P} {p | E p P} ∧
  (∀ p q, E p P → E q P → (Core.Forcing.stronger E R (π p) (π q) ↔ Core.Forcing.stronger E R p q)) ∧
  ∃ f, ∀ p, E p P → ∀ q, graphValue E f p q ↔ q = π p

def Action (π T : A → A) :=
  ∀ x, Names.isName E P x → ∀ z, E z (T x) ↔
    ∃ t s, graphValue E x t s ∧ kuratowski E (T t) (π s) z

namespace Expected
def setCase : Prop := Specs.JointFoundations.FND02.forcingTheorem_type.{u}

def definability : Prop :=
  ∀ C {α : Type} (φ : Form α), ∃ f : Form (Params α),
    ∀ {B : Type (u+1)} [Nonempty B] (e : B → B → Prop) (a r p : B) (v : α → B),
    Core.satisfies e f (inputs a r p v) ↔ FormulaTruth.F C e a r v (parse φ) Fin.elim0 p

def laws : Prop :=
  ∀ {B : Type (u+1)} [Nonempty B] (e : B → B → Prop), modelsZF e →
    ∀ C, Programs.{u} C → ∀ a r, Core.Forcing.isPreorder e a r →
    ∀ {α : Type} {n : ℕ} (v : α → B) (t : Tree α n) (b : Fin n → B),
    let F := FormulaTruth.F C e a r v t b
    good e a r F ∧ represented e a F ∧ FormulaTruth.Decided e a r F ∧
      ∀ s : Tree α (n+1), let D := FormulaTruth.W C e a r v s b
        represented e a D ∧ FormulaTruth.Decided e a r D ∧
        ∀ p, FormulaTruth.F C e a r v (.ex s) b p ↔ Atomic.denseAt e a r D p

def truth : Prop :=
  ∀ (W : Set ZFSet.{u}) [Nonempty W] (P R : W) (o G : ZFSet.{u}),
    forcing W P.val R.val o → generic W P.val R.val G →
    ∀ C, Programs.{u} C → ∀ {α : Type} (φ : Form α) (v : α → W)
    (w : α → extension W P.val G),
    (∀ i, name P.val (v i).val ∧ valuation G (v i).val (w i).val) →
    (@FirstOrder.Language.Formula.Realize L _ (Core.interpret (rel (extension W P.val G))) α φ w ↔
      ∃ p : W, p.val ∈ G ∧ FormulaTruth.F C (rel W) P R v (parse φ) Fin.elim0 p)

def cones : Prop :=
  ∀ (W : Set ZFSet.{u}) (P R o p : ZFSet.{u}), forcing W P R o → p ∈ P →
    forcing W (cone P R p) (restrictOrder R (cone P R p)) p

def coneGeneric : Prop :=
  ∀ (W : Set ZFSet.{u}) (P R o G p : ZFSet.{u}), forcing W P R o →
    generic W P R G → p ∈ G →
    let Q := cone P R p
    generic W Q (restrictOrder R Q) (restrictFilter G Q) ∧
      extension W Q (restrictFilter G Q) = extension W P G

def symmetry : Prop :=
  ∀ (W : Set ZFSet.{u}) [Nonempty W] (P R o : W), forcing W P.val R.val o.val →
    ∀ π, Automorphism (rel W) P R π → ∃ T, Action (rel W) P π T ∧
      Set.BijOn T {x | Names.isName (rel W) P x} {x | Names.isName (rel W) P x} ∧
      (∀ x y : W, checkName o.val x.val y.val → T y = y) ∧
      ∀ C, Programs.{u} C → ∀ {α : Type} (φ : Form α) (v : α → W),
        (∀ i, Names.isName (rel W) P (v i)) → ∀ p : W, rel W p P →
        (FormulaTruth.F C (rel W) P R (T ∘ v) (parse φ) Fin.elim0 (π p) ↔
          FormulaTruth.F C (rel W) P R v (parse φ) Fin.elim0 p)

end Expected
end PC2D1.FND06.ForceTruth
