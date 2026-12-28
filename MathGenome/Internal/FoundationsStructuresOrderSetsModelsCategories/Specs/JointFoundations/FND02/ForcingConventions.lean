import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.TopConvention
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.LocalTest

universe w u
namespace JointFoundations.FND02.Core.Reduction
open Forcing Names ForcingSyntax ClassRec
variable {A : Type w} (E : A → A → Prop)

structure Projection (P R Q S f : A) : Prop where
  fn : graphOn E f P
  onto : isRange E f Q
  classes : ∀ x a, graphValue E f x a → ∀ y, E y a ↔
    E y P ∧ stronger E R y x ∧ stronger E R x y
  pos : isPoset E Q S
  order : ∀ {x a y b}, graphValue E f x a → graphValue E f y b →
    (stronger E R x y ↔ stronger E S a b)

def direct (f : A) (G : Set A) : Set A := {a | ∃ x ∈ G, graphValue E f x a}
def back (f : A) (K : Set A) : Set A := {x | ∃ a ∈ K, graphValue E f x a}
def elts (a : A) : Set A := {x | E x a}
def representedSet (G : Set A) := ∃ d, elts E d = G

def correspondence (P R Q S f : A) :=
  (∀ D, representedSet E (direct E f (elts E D)) ∧ representedSet E (back E f (elts E D))) ∧
  (∀ D B, Omega.incl E D P → elts E B = direct E f (elts E D) →
    (dense E P R D ↔ dense E Q S B) ∧
    (∀ p a, graphValue E f p a → (denseBelow E P R D p ↔ denseBelow E Q S B a)) ∧
    (isOpen E P R D → isOpen E Q S B ∧ back E f (elts E B) = elts E D)) ∧
  (∀ B D, Omega.incl E B Q → elts E D = back E f (elts E B) →
    direct E f (elts E D) = elts E B ∧ (isOpen E Q S B → isOpen E P R D)) ∧
  (∀ G, filterOn E P R G → filterOn E Q S (direct E f G) ∧ back E f (direct E f G) = G ∧
    (genericOver E P R G ↔ genericOver E Q S (direct E f G))) ∧
  (∀ K, filterOn E Q S K → filterOn E P R (back E f K) ∧ direct E f (back E f K) = K ∧
    (genericOver E Q S K ↔ genericOver E P R (back E f K))) ∧
  (∀ X T, isPreorder E X T → ∀ G, filterOn E X T G →
    (genericOver E X T G ↔ ∀ D, dense E X T D → isOpen E X T D → ∃ p ∈ G, E p D))

variable [Nonempty A]
def trName (c : Rel 1) (f : A) := instanceRel E c (fun _ => f)
def translates (P Q : A) (L F : A → A → Prop) :=
  total F ∧ ∀ x y, isName E P x → F x y → isName E Q y ∧
    ∀ t b, graphValue E y t b ↔ ∃ s p, graphValue E x s p ∧ F s t ∧ L p b

def maps (P Q f : A) (c d : Rel 1) :=
  translates E P Q (graphValue E f) (trName E c f) ∧
  translates E Q P (fun b p => graphValue E f p b) (trName E d f) ∧
  ∀ y x, isName E Q y → trName E d f y x → trName E c f x y

def invariantForcing (P R Q S f : A) (c : Rel 1) :=
  ∀ C, Atomic.clauses E C P R → Atomic.clauses E C Q S →
  ∀ {α : Type} (φ : Form α) (v w : α → A),
    (∀ i, isName E P (v i) ∧ trName E c f (v i) (w i)) →
    ∀ p a, graphValue E f p a →
    (forces E C P R Set.univ v (parse φ) Fin.elim0 p ↔
     forces E C Q S Set.univ w (parse φ) Fin.elim0 a)

end JointFoundations.FND02.Core.Reduction

open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Forcing JointFoundations.FND02.Core.Names
open JointFoundations.FND02.Core.Reduction JointFoundations.FND02.Core.ForcingSyntax
namespace Specs.JointFoundations.FND02.Reduction

def quotient_type : Prop :=
  ∀ {A : Type w} [Nonempty A] (E : A → A → Prop), modelsZF E →
  ∀ P R o, isPreorder E P R → greatest E P R o →
  ∃ Q S f, Projection E P R Q S f ∧
    (∀ a, graphValue E f o a → isForcing E Q S a) ∧ correspondence E P R Q S f

def transport_type : Prop :=
  ∃ c d : ClassRec.Rel 1, ∀ {A : Type w} [Nonempty A] (E : A → A → Prop),
    modelsZF E → ∀ P R Q S f, isPreorder E P R → Projection E P R Q S f →
    maps E P Q f c d ∧ invariantForcing E P R Q S f c

local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "B" M:max => inner Vmem M

def actual_type : Prop :=
  ∃ (C : Atomic.Codes) (N : Names.Codes), laws (M := ZFSet.{u}) Vmem N ∧
  ∀ {α : Type} (φ : Form α), ∃ (code : Form (Params α)) (T : Finset L.Sentence),
    (T : L.Theory) ⊆ ZF ∧
    (∀ M : ZFSet.{u}, LocalTest.Ground T M → ∀ [Nonempty ↥M],
      forcingConclusion C N φ code M) ∧
    ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M → modelsZF (B M) →
    ∀ P R o Q S f : ↥M, isPreorder (B M) P R → greatest (B M) P R o →
    Projection (B M) P R Q S f →
    ∀ c d, maps (B M) P Q f c d → invariantForcing (B M) P R Q S f c →
    ∀ G : ZFSet.{u}, isGeneric Vmem M P.val R.val G →
    ∃ K : ZFSet.{u}, isGeneric Vmem M Q.val S.val K ∧
      {a : ↥M | a.val ∈ K} = direct (B M) f {p | p.val ∈ G} ∧
      (∀ x y : ↥M, isName (B M) P x → trName (B M) c f x y →
        ∀ z, val Vmem N G x.val z ↔ val Vmem N K y.val z) ∧
      (∀ y x : ↥M, isName (B M) Q y → trName (B M) d f y x →
        ∀ z, val Vmem N K y.val z ↔ val Vmem N G x.val z) ∧
      (∀ z, (∃ x ∈ M, name Vmem N P.val x ∧ val Vmem N G x z) ↔
        ∃ y ∈ M, name Vmem N Q.val y ∧ val Vmem N K y z) ∧
      ∀ v : α → ↥M, (∀ i, isName (B M) P (v i)) →
        (inExtension N M P.val G v φ ↔ ∃ p : ↥M, p.val ∈ G ∧
          forces (B M) C P R Set.univ v (parse φ) Fin.elim0 p)

def local_type : Prop :=
  LocalTest.setTransfer_type.{u} ∧ LocalTest.classTransfer_type.{u} ∧ LocalTest.liftTest_type.{u}

end Specs.JointFoundations.FND02.Reduction
