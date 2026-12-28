import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ForcingSyntax
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.AtomicTruth

universe u
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Names JointFoundations.FND02.Core.Forcing
open JointFoundations.FND02.Core.ForcingSyntax
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
namespace Specs.JointFoundations.FND02

variable {α : Type}
abbrev Params (α : Type) := Option (Option (Option α))

def inputs {A : Type (u+1)} (P R p : A) (v : α → A) : Params α → A :=
  fun i => i.elim p (fun j => j.elim P (fun k => k.elim R v))

def inExtension (N : Names.Codes) (M P G : ZFSet.{u}) (v : α → ↥M) (φ : Form α) :=
  ∃ W : ZFSet.{u}, (∀ y, y ∈ W ↔ ∃ x ∈ M, name Vmem N P x ∧ val Vmem N G x y) ∧
    ∃ w : α → ↥W, (∀ i, val Vmem N G (v i).val (w i).val) ∧
      @FirstOrder.Language.Formula.Realize L ↥W (interpret (inner Vmem W)) α φ w

def forcingConclusion (C : Atomic.Codes) (N : Names.Codes) (φ : Form α)
    (f : Form (Params α)) (M : ZFSet.{u}) [Nonempty ↥M] :=
  let E := inner Vmem M
  ∀ (P R : ↥M) (o : ZFSet.{u}), isForcing Vmem P.val R.val o →
    ∀ v : α → ↥M, (∀ i, name Vmem N P.val (v i).val) →
    let F := forces E C P R Set.univ v (parse φ) Fin.elim0
    (∀ p, satisfies E f (inputs P R p v) ↔ F p) ∧
    good E P R F ∧
    (∀ G, isGeneric Vmem M P.val R.val G →
      (inExtension N M P.val G v φ ↔ ∃ p : ↥M, p.val ∈ G ∧ F p)) ∧
    (Countable ↥M → ∀ p, E p P →
      (F p ↔ ∀ G, isGeneric Vmem M P.val R.val G → p.val ∈ G →
        inExtension N M P.val G v φ))

def forcingTheorem_type : Prop :=
  ∃ (C : Atomic.Codes) (N : Names.Codes), laws (M := ZFSet.{u}) Vmem N ∧
    ∀ {α : Type} (φ : Form α), ∃ (f : Form (Params α)) (S : Finset L.Sentence),
      (S : L.Theory) ⊆ ZF ∧
      ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M →
        let E := inner Vmem M
        let result := (∀ P R, Atomic.clauses E C P R) ∧
          (∀ P x : ↥M, isName E P x ↔ name Vmem N P.val x.val) ∧
          extensionFacts N M ∧ forcingConclusion C N φ f M
        (modelsZF E → result) ∧ ((∀ σ ∈ S, satisfies E σ default) → result)

end Specs.JointFoundations.FND02
