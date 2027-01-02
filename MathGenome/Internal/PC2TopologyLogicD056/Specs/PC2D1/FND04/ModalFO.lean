import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Modal
import Mathlib.ModelTheory.Semantics

namespace PC2D1.FND04.ModalFO
open FirstOrder FirstOrder.Language Modal
universe u v

inductive Symbol (S : Set Atom) : ℕ → Type
  | edge : Symbol S 2
  | pred (p : S) : Symbol S 1

def lang (S : Set Atom) : Language := ⟨fun _ => Empty, Symbol S⟩

variable {S T : Set Atom}

def edge (S : Set Atom) : (lang S).Relations 2 := Symbol.edge
def predSym (p : S) : (lang S).Relations 1 := Symbol.pred p

@[instance_reducible]
def interpret (S : Set Atom) (M : Model.{u}) : (lang S).Structure M.W where
  funMap f := nomatch f
  RelMap := fun {n} (r : Symbol S n) => match r with
    | .edge => fun t => M.R (t 0) (t 1)
    | .pred p => fun t => t 0 ∈ M.val p

def readModel (S : Set Atom) (X : Type u) [Nonempty X] [I : (lang S).Structure X] :
    Model.{u} where
  W := X
  inhabitedWorlds := inferInstance
  R a b := I.RelMap (edge S) ![a,b]
  val p := {a | ∃ h : p ∈ S, I.RelMap (predSym (S := S) ⟨p,h⟩) ![a]}

def inclusion (h : S ⊆ T) : lang S →ᴸ lang T where
  onFunction := fun {_} (f : Empty) => f.elim
  onRelation := fun {n} (r : Symbol S n) => match r with
    | .edge => Symbol.edge
    | .pred p => Symbol.pred ⟨p.val,h p.property⟩

/-- Old indices embed by castSucc. Only the new box uses the last index.
The default for atoms outside the vocabulary is unused on formulas over S. -/
noncomputable def translateAux (S : Set Atom) {α : Type v} :
    Formula → {n : ℕ} → α ⊕ Fin n → (lang S).BoundedFormula α n
  | .atom p, _, x => by
      classical
      exact if hp : p ∈ S then
        (predSym (S := S) ⟨p,hp⟩).boundedFormula₁ (.var x) else ⊥
  | .bot, _, _ => ⊥
  | .top, _, _ => BoundedFormula.not ⊥
  | .neg A, _, x => (translateAux S A x).not
  | .conj A B, _, x => translateAux S A x ⊓ translateAux S B x
  | .disj A B, _, x => translateAux S A x ⊔ translateAux S B x
  | .imp A B, _, x => (translateAux S A x).imp (translateAux S B x)
  | .iff A B, _, x => (translateAux S A x).iff (translateAux S B x)
  | .box A, n, x =>
    .all (((edge S).boundedFormula₂ (.var (Sum.map id Fin.castSucc x))
      (.var (.inr (Fin.last n)))).imp (translateAux S A (.inr (Fin.last n))))

noncomputable def st (S : Set Atom) {α : Type v} (x : α) (A : Formula) :
    (lang S).Formula α := translateAux S A (.inl x)

@[instance_reducible]
def named (S : Set Atom) (X : Type u) [I : (lang S).Structure X] (a : X) :
    (lang S)[[Unit]].Structure X :=
  @Language.withConstantsStructure (lang S) X I Unit (constantsOn.structure fun _ => a)

namespace Expected

def truth : Prop :=
  ∀ (S : Set Atom) (M : Model.{u}) (α : Type v) (x : α) (v : α → M.W)
    (A : Formula), A.over S →
    letI := interpret S M
    ((st S x A).Realize v ↔ M.Sat (v x) A)

def truthStructure : Prop :=
  ∀ (S : Set Atom) (X : Type u) [Nonempty X] [_I : (lang S).Structure X]
    (α : Type v) (x : α) (v : α → X) (A : Formula), A.over S →
    ((st S x A).Realize v ↔ (readModel S X).Sat (v x) A)

def reductTruth : Prop :=
  ∀ (S T : Set Atom) (h : S ⊆ T) (X : Type u) [Nonempty X] [_I : (lang T).Structure X]
    (x : X) (A : Formula), A.over S →
    letI := (inclusion h).reduct X
    ((readModel S X).Sat x A ↔ (readModel T X).Sat x A)

def naming : Prop :=
  ∀ (S : Set Atom) (X : Type u) [_I : (lang S).Structure X] (x : X)
    (φ : (lang S).Formula Unit),
    letI := named S X x
    ((Language.Formula.equivSentence φ).Realize X ↔ φ.Realize (fun _ => x))

-- Interfaces
def signatureType := Set Atom → Language.{0,0}
noncomputable def signatureValue : signatureType := @lang

def ofModalType := (S : Set Atom) → (M : Model.{u}) → (lang S).Structure M.W
noncomputable def ofModalValue : ofModalType := @interpret

def toModalType := (S : Set Atom) → (X : Type u) → [Nonempty X] → [(lang S).Structure X] → Model.{u}
noncomputable def toModalValue : toModalType := @readModel

def languageMapType := {S T : Set Atom} → S ⊆ T → (lang S →ᴸ lang T)
noncomputable def languageMapValue : languageMapType := @inclusion

def standardTranslationType := (S : Set Atom) → {α : Type v} → α → Formula → (lang S).Formula α
noncomputable def standardTranslationValue : standardTranslationType := @st

def namePointType := (S : Set Atom) → (X : Type u) → [(lang S).Structure X] → X → (lang S)[[Unit]].Structure X
noncomputable def namePointValue : namePointType := @named

end Expected
end PC2D1.FND04.ModalFO
