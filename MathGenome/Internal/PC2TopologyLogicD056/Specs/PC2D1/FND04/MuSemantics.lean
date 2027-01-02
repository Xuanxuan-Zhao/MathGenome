import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Mu
import Mathlib.Data.Set.Lattice.Order
import Mathlib.Order.FixedPoints

namespace PC2D1.FND04.Mu

universe u

/-- Truth sets. The binder clauses use the powerset formulas for the
extremal fixed points, so recursion needs no monotonicity certificate. -/
def den (M : Modal.Model.{u}) : Formula → Env M → Set M.W
  | .atom p, _ => M.val p
  | .negAtom p, _ => (M.val p)ᶜ
  | .bot, _ => ∅
  | .top, _ => Set.univ
  | .var x, ρ => ρ x
  | .conj A B, ρ => den M A ρ ∩ den M B ρ
  | .disj A B, ρ => den M A ρ ∪ den M B ρ
  | .box A, ρ => box M (den M A ρ)
  | .dia A, ρ => dia M (den M A ρ)
  | .mu x A, ρ => sInf {S : Set M.W | den M A (update M ρ x S) ⊆ S}
  | .nu x A, ρ => sSup {S : Set M.W | S ⊆ den M A (update M ρ x S)}

namespace Expected

def denType := (M : Modal.Model.{u}) → Formula → Env M → Set M.W
def denValue : denType := den

def den_mono : Prop :=
  ∀ (M : Modal.Model.{u}) (A : Formula) (ρ τ : Env M),
    (∀ x ∈ A.fv, ρ x ⊆ τ x) → den M A ρ ⊆ den M A τ

def den_local : Prop :=
  ∀ (M : Modal.Model.{u}) (A : Formula) (ρ τ : Env M),
    (∀ x ∈ A.fv, ρ x = τ x) → den M A ρ = den M A τ

def body_mono : Prop :=
  ∀ (M : Modal.Model.{u}) (A : Formula) (ρ : Env M) (x : Var),
    Monotone (fun S => den M A (update M ρ x S))

def mu_fixed : Prop :=
  ∀ (M : Modal.Model.{u}) (A : Formula) (ρ : Env M) (x : Var),
    den M A (update M ρ x (den M (.mu x A) ρ)) = den M (.mu x A) ρ

def nu_fixed : Prop :=
  ∀ (M : Modal.Model.{u}) (A : Formula) (ρ : Env M) (x : Var),
    den M A (update M ρ x (den M (.nu x A) ρ)) = den M (.nu x A) ρ

def mu_le : Prop :=
  ∀ (M : Modal.Model.{u}) (A : Formula) (ρ : Env M) (x : Var) (S : Set M.W),
    den M A (update M ρ x S) ⊆ S → den M (.mu x A) ρ ⊆ S

def le_nu : Prop :=
  ∀ (M : Modal.Model.{u}) (A : Formula) (ρ : Env M) (x : Var) (S : Set M.W),
    S ⊆ den M A (update M ρ x S) → S ⊆ den M (.nu x A) ρ

end Expected
end PC2D1.FND04.Mu
