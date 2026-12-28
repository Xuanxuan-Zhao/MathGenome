import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SmallNames
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MasterCriteria

universe u w
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Names JointFoundations.FND02.Core.Forcing
open JointFoundations.FND02.Core.ForcingSyntax
namespace Specs.JointFoundations.FND02.LiftMaster
open SmallNames
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)

variable {α : Type}
def memGraph (a g : α) : Form α :=
  univ ((mem none (some g)).iff
    (bex (some a) (bex (some (some a))
      (mem (some none) none ⊓ pair (some none) none (some (some none))))))

def elementaryIn (K : Truth.Programs) (a h : α) : Form α :=
  exist (memGraph (some a) none ⊓
    exist (memGraph (some (some h)) none ⊓
      Truth.elementary K (some (some a)) (some none) (some (some h)) none))

def countableSet (a : α) : Form α :=
  exist (omegaSet none ⊓ exist (subset none (some none) ⊓ equipotent (some (some a)) none))

/-- Arguments are the lifted model and the checked cardinal. -/
def assertion (K : Truth.Programs) : TupleForm 2 :=
  countableSet 0 ⊓ exist (hLevel (some 1) none ⊓ elementaryIn K (some 0) none)

def intersection : TupleForm 3 :=
  univ (((mem none (some 0)) ⊓ mem none (some 1)).iff (mem none (some 2)))

variable {A : Type w} [Nonempty A] (E : A → A → Prop)

def setup (K : SyntaxPrograms.{w}) (P R o k θ N q : A) :=
  isForcing E P R o ∧ satisfies E (regularUncountable 0) ![k] ∧
  satisfies E (memHLevel 0 1) ![P,k] ∧ satisfies E (regularUncountable 0) ![θ] ∧
  (∃ H, satisfies E (hLevel 0 1) ![k,H] ∧ satisfies E (memHLevel 0 1) ![H,θ]) ∧
  properModel E K P R θ N ∧ E k N ∧ master E P R N q

def liftName (P o k N d : A) :=
  ∀ z, E z d ↔ ∃ x, E x N ∧ smallName E P k x ∧ kuratowski E x o z

/-- The graph labels the affirmative pieces of a maximal antichain.
The unlabelled pieces admit no refinement forcing a witness. -/
def labelled (P R θ N : A) (W : A → A → Prop) :=
  ∃ D B f, E D N ∧ E f N ∧ satisfies E (memHLevel 0 1) ![D,θ] ∧
    satisfies E (memHLevel 0 1) ![f,θ] ∧ maximalTest E P R D ∧
    Omega.incl E B D ∧ graphOn E f B ∧
    (∀ p x, graphValue E f p x → W p x ∧ (E p N → E x N)) ∧
    ∀ p, E p D → ¬ E p B → negative E P R (fun r => ∃ x, W r x) p

def witnesses (C : Atomic.Codes) (L : Names.Codes) (P R o k θ N : A) :=
  (∀ {n} (φ : Form (Option (Fin n))) (v : Fin n → A),
    (∀ i, E (v i) N ∧ smallName E P k (v i)) →
    labelled E P R θ N (fun p x => smallName E P k x ∧
      forces E C P R {y | smallName E P k y} (fun i => i.elim x v)
        (parse φ) Fin.elim0 p)) ∧
  ∀ t S, E t N → smallName E P k t → E S N → satisfies E (memHLevel 0 1) ![S,k] →
    labelled E P R θ N (fun p x => E x S ∧
      ∃ c, check E L o x c ∧ Atomic.test E C.equal P R t c p)

def groundLift (C : Atomic.Codes) (L : Names.Codes) :=
  ∀ K P R o k θ N q, setup E K P R o k θ N q →
    witnesses E C L P R o k θ N ∧
    ∃ d c, liftName E P o k N d ∧ isName E P d ∧ check E L o k c ∧
      forces E C P R Set.univ ![d,c] (parse (assertion K.val)) Fin.elim0 q ∧
      ∀ S, E S N → satisfies E (memHLevel 0 1) ![S,k] →
        ∃ I s i, (∀ x, E x I ↔ E x N ∧ E x S) ∧ check E L o S s ∧ check E L o I i ∧
          forces E C P R Set.univ ![d,s,i] (parse intersection) Fin.elim0 q

def genericLift (L : Names.Codes) (M : ZFSet.{u}) [Nonempty ↥M] :=
  let B := inner Vmem M
  ∀ K P R o k θ N q, setup B K P R o k θ N q →
    ∀ G, isGeneric Vmem M P.val R.val G → q.val ∈ G →
      ∃ W : ZFSet.{u}, (∀ y, y ∈ W ↔ ∃ x ∈ M, name Vmem L P.val x ∧ val Vmem L G x y) ∧
        ∃ hk : k.val ∈ W, letI : Nonempty ↥W := ⟨⟨k.val,hk⟩⟩
          let D := inner Vmem W
          ∃ a H f g : ↥W,
            (∀ y, y ∈ a.val ↔ ∃ t : ↥M, B t N ∧ smallName B P k t ∧ val Vmem L G t.val y) ∧
            satisfies D (hLevel 0 1) ![⟨k.val,hk⟩,H] ∧
            Forcing.membershipGraph D a f ∧ Forcing.membershipGraph D H g ∧
            satisfies D (Truth.elementary K.val (0 : Fin 4) 1 2 3) ![a,f,H,g] ∧
            atMostCountable D a ∧
            ∀ S, B S N → satisfies B (memHLevel 0 1) ![S,k] →
              ∀ y ∈ S.val, y ∈ a.val ↔ y ∈ N.val

def liftMaster_type : Prop :=
  ∃ (C : Atomic.Codes) (L : Names.Codes),
    Decisions.result (A := ZFSet.{u}) Vmem C L ∧ SmallNames.ground (A := ZFSet.{u}) Vmem C L ∧
    (∀ {α : Type} (φ : Form α), ∃ f : Form (Params α),
      Decisions.supported.{u} (fun M _ => extensionFacts L M ∧ forcingConclusion C L φ f M)) ∧
    groundLift (A := ZFSet.{u}) Vmem C L ∧
    ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M →
      let B := inner Vmem M
      modelsZF B → satisfies B choiceAx default →
      Decisions.result B C L ∧ absolute Vmem L M ∧ SmallNames.ground B C L ∧
      SmallNames.actual L M ∧ groundLift B C L ∧ genericLift L M

def setupPreorder (K : SyntaxPrograms.{w}) (P R o k θ N q : A) :=
  (isPreorder E P R ∧ greatest E P R o) ∧ satisfies E (regularUncountable 0) ![k] ∧
  satisfies E (memHLevel 0 1) ![P,k] ∧ satisfies E (regularUncountable 0) ![θ] ∧
  (∃ H, satisfies E (hLevel 0 1) ![k,H] ∧ satisfies E (memHLevel 0 1) ![H,θ]) ∧
  properModel E K P R θ N ∧ E k N ∧ master E P R N q

def groundLiftPreorder (C : Atomic.Codes) (L : Names.Codes) :=
  ∀ K P R o k θ N q, setupPreorder E K P R o k θ N q →
    witnesses E C L P R o k θ N ∧
    ∃ d c, liftName E P o k N d ∧ isName E P d ∧ check E L o k c ∧
      forces E C P R Set.univ ![d,c] (parse (assertion K.val)) Fin.elim0 q ∧
      ∀ S, E S N → satisfies E (memHLevel 0 1) ![S,k] →
        ∃ I s i, (∀ x, E x I ↔ E x N ∧ E x S) ∧ check E L o S s ∧ check E L o I i ∧
          forces E C P R Set.univ ![d,s,i] (parse intersection) Fin.elim0 q

def genericLiftPreorder (L : Names.Codes) (M : ZFSet.{u}) [Nonempty ↥M] :=
  let B := inner Vmem M
  ∀ K P R o k θ N q, setupPreorder B K P R o k θ N q →
    ∀ G, isGeneric Vmem M P.val R.val G → q.val ∈ G →
      ∃ W : ZFSet.{u}, (∀ y, y ∈ W ↔ ∃ x ∈ M, name Vmem L P.val x ∧ val Vmem L G x y) ∧
        ∃ hk : k.val ∈ W, letI : Nonempty ↥W := ⟨⟨k.val,hk⟩⟩
          let D := inner Vmem W
          ∃ a H f g : ↥W,
            (∀ y, y ∈ a.val ↔ ∃ t : ↥M, B t N ∧ smallName B P k t ∧ val Vmem L G t.val y) ∧
            satisfies D (hLevel 0 1) ![⟨k.val,hk⟩,H] ∧
            Forcing.membershipGraph D a f ∧ Forcing.membershipGraph D H g ∧
            satisfies D (Truth.elementary K.val (0 : Fin 4) 1 2 3) ![a,f,H,g] ∧
            atMostCountable D a ∧
            ∀ S, B S N → satisfies B (memHLevel 0 1) ![S,k] →
              ∀ y ∈ S.val, y ∈ a.val ↔ y ∈ N.val

def liftMasterPreorder_type : Prop :=
  ∃ (C : Atomic.Codes) (L : Names.Codes),
    Decisions.result (A := ZFSet.{u}) Vmem C L ∧ SmallNames.groundPre (A := ZFSet.{u}) Vmem C L ∧
    (∀ {α : Type} (φ : Form α), ∃ f : Form (Params α),
      Decisions.supported.{u} (fun M _ => extensionFacts L M ∧ forcingConclusion C L φ f M)) ∧
    groundLiftPreorder (A := ZFSet.{u}) Vmem C L ∧
    ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M →
      let B := inner Vmem M
      modelsZF B → satisfies B choiceAx default →
      Decisions.result B C L ∧ absolute Vmem L M ∧ SmallNames.groundPre B C L ∧
      SmallNames.actualPre L M ∧ groundLiftPreorder B C L ∧ genericLiftPreorder L M

end Specs.JointFoundations.FND02.LiftMaster
