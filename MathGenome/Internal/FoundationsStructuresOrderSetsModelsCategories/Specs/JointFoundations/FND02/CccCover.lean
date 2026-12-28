import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.OrdinalDecisions
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C03_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Mixing

universe u w
open FirstOrder.Language
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Names JointFoundations.FND02.Core.Forcing
open JointFoundations.FND02.Core.ForcingSyntax
namespace Specs.JointFoundations.FND02.Cover
open Decisions
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)

def point : TupleForm 3 :=
  univ ((Core.eval (some 0) (some 1) none).imp (mem none (some 2)))

def contained : TupleForm 3 := subset 0 2

/-- Slots are the subset, omega, the bounding ordinal and the injection. -/
def injection : TupleForm 4 :=
  subset 0 2 ⊓ functionGraph 3 0 ⊓
  (univ (univ ((Core.eval (some (some 3)) (some none) none).imp
    (mem none (some (some 1))))) ⊓
  univ (univ (univ ((Core.eval (some (some (some 3))) (some (some none)) none).imp
    ((Core.eval (some (some (some 3))) (some none) none).imp
      (Core.eq (some (some none)) (some none)))))))

def body : Tree (Fin 3) 1 :=
  parse (BoundedFormula.relabel
    (![Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0] : Fin 4 → Fin 3 ⊕ Fin 1) injection)

variable {A : Type w} [Nonempty A] (E : A → A → Prop) (C : Atomic.Codes) (N : Names.Codes)

def possible (ψ : TupleForm 3) (P R o p f x y q : A) :=
  E q P ∧ stronger E R q p ∧ ∃ cx cy, check E N o x cx ∧ check E N o y cy ∧
    forced E C ψ P R f cx cy q

/-- Universal property of the bound max(aleph_0, |a|). -/
def bound (a u : A) :=
  (atMostCountable E a → atMostCountable E u) ∧
  ∀ k w, isInitial E k → Omega.leastInductive E w → setIncl E w k →
    injectsInto E a k → injectsInto E u k

def family (ψ : TupleForm 3) (P R o p f a b d u : A) :=
  graphOn E d a ∧
  (∀ x s, graphValue E d x s → atMostCountable E s ∧
    ∀ y, E y s ↔ E y b ∧ ∃ q, possible E C N ψ P R o p f x y q) ∧
  (∀ y, E y u ↔ ∃ x s, graphValue E d x s ∧ E y s) ∧ bound E a u

def maps :=
  ∀ P R o p f a b ca cb, isForcing E P R o → ccc E P R → E p P → isName E P f →
    check E N o a ca → check E N o b cb → forced E C mapping P R f ca cb p →
    ∃ d u, family E C N valueAt P R o p f a b d u ∧
      ∀ x s cx cs, graphValue E d x s → check E N o x cx → check E N o s cs →
        forced E C point P R f cx cs p

def small :=
  ∀ P R o p t a b ca cb, isForcing E P R o → ccc E P R → E p P → isName E P t →
    Omega.leastInductive E a → check E N o a ca → check E N o b cb →
    forces E C P R Set.univ ![t,ca,cb] (.ex body) Fin.elim0 p →
    ∃ u, atMostCountable E u ∧ setIncl E u b ∧
      ∀ cu, check E N o u cu → forced E C contained P R t ca cu p

def conclusions := satisfies E choiceAx default → maps E C N ∧ small E C N

def cccCover_type : Prop :=
  ∃ (C : Atomic.Codes) (N : Names.Codes),
    laws (M := ZFSet.{u}) Vmem N ∧ evaluations (M := ZFSet.{u}) Vmem N ∧
    (∀ P R, Atomic.clauses (M := ZFSet.{u}) Vmem C P R) ∧
    conclusions (A := ZFSet.{u}) Vmem C N ∧
    supported.{u} (fun M _ => laws (inner Vmem M) N ∧ absolute Vmem N M ∧
      extensionFacts N M ∧ conclusions (inner Vmem M) C N) ∧
    (∀ {α : Type} {n} (t : Tree α n), supported.{u} fun M _ =>
      ∀ (P R : ↥M) (o G U : ZFSet.{u}), isForcing Vmem P.val R.val o →
        isGeneric Vmem M P.val R.val G →
        (∀ y, y ∈ U ↔ ∃ x ∈ M, name Vmem N P.val x ∧ val Vmem N G x y) →
        ∀ (v : α → ↥M) (w : α → ↥U) (b : Fin n → ↥M) (c : Fin n → ↥U),
          (∀ i, name Vmem N P.val (v i).val ∧ val Vmem N G (v i).val (w i).val) →
          (∀ i, name Vmem N P.val (b i).val ∧ val Vmem N G (b i).val (c i).val) →
          (ForcingSyntax.truth (inner Vmem U) w t c ↔ ∃ p : ↥M, p.val ∈ G ∧
            forces (inner Vmem M) C P R Set.univ v t b p)) ∧
    ∀ {α : Type} (φ : Form α), ∃ f : Form (Params α),
      supported.{u} (fun M _ => forcingConclusion C N φ f M)

def withTop (P R o : A) := isPreorder E P R ∧ greatest E P R o

/-- Cover on the original cone of the iteration preorder. -/
def preorderSmall :=
  ∀ P R o p t a b ca cb, withTop E P R o → ccc E P R → E p P → isName E P t →
    Omega.leastInductive E a → check E N o a ca → check E N o b cb →
    forces E C P R Set.univ ![t,ca,cb] (.ex body) Fin.elim0 p →
    ∃ u, atMostCountable E u ∧ setIncl E u b ∧
      ∀ cu, check E N o u cu → forced E C contained P R t ca cu p


/-- The very same forced inclusion gives containment in every actual generic
extension through the condition, with the original valuation and check names. -/
def preorderCover_type : Prop :=
  ∃ (C : Atomic.Codes) (N : Names.Codes),
    laws (M := ZFSet.{u}) Vmem N ∧ evaluations (M := ZFSet.{u}) Vmem N ∧
    (∀ P R, Atomic.clauses (M := ZFSet.{u}) Vmem C P R) ∧
    (satisfies (M := ZFSet.{u}) Vmem choiceAx default → preorderSmall (A := ZFSet.{u}) Vmem C N) ∧
    supported.{u} (fun M _ =>
      let E := inner Vmem M
      laws E N ∧ absolute Vmem N M ∧ (∀ P R, Atomic.clauses E C P R) ∧
      (satisfies E choiceAx default → preorderSmall E C N) ∧
      ∀ P R o p t a u ca cu : ↥M, withTop E P R o → isName E P t →
        check E N o a ca → check E N o u cu → forced E C contained P R t ca cu p →
        ∀ G y, isGeneric Vmem M P.val R.val G → p.val ∈ G →
          val Vmem N G t.val y → y ⊆ u.val)
end Specs.JointFoundations.FND02.Cover
