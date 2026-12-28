import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.TwoStep
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C02_02

universe w u
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Forcing JointFoundations.FND02.Core.Names
open JointFoundations.FND02.Core.Atomic JointFoundations.FND02.Core.TwoStep
open JointFoundations.FND02.Core.Reduction
namespace JointFoundations.FND02.Core.Iterations
variable {A : Type w} (E : A → A → Prop)
local notation "G" => graphValue E

/-- F(i) = ((Pᵢ,Rᵢ),Bᵢ), where Bᵢ is the set of representatives for coordinate i. -/
def stage (F i P R B : A) :=
  ∃ z d, G F i z ∧ kuratowski E P R d ∧ kuratowski E d B z

def inputs (a Q S T : A) := graphOn E Q a ∧ graphOn E S a ∧ graphOn E T a

def small (countable : Bool) (T p : A) :=
  ∃ D o n f, (∀ i, E i D ↔ ∃ x, G p i x ∧ ¬ G T i x) ∧
    Omega.leastInductive E o ∧ (if countable then n = o else E n o) ∧ graphOn E f D ∧
    (∀ i k, G f i k → E k n) ∧ ∀ i j k, G f i k → G f j k → i = j

def pad (T i j p q : A) :=
  isRestriction E q i p ∧ ∀ k, E k j → ¬ E k i → ∀ x, G q k x ↔ G T k x

def splice (i p v q : A) :=
  isRestriction E q i v ∧ ∀ k, ¬ E k i → ∀ x, G q k x ↔ G p k x

/-- Both maps are ground sets. The adjunction uses the stronger-is-smaller convention. -/
structure Projection (P R U V f r : A) : Prop where
  emb : graphOn E f P
  res : graphOn E r U
  into : ∀ p a, G f p a → E a U
  onto : isRange E r P
  retract : ∀ p a, G f p a → G r a p
  order : ∀ p q a b, G f p a → G f q b → (stronger E R p q ↔ stronger E V a b)
  mono : ∀ a b p q, G r a p → G r b q → stronger E V a b → stronger E R p q
  adj : ∀ a p b q, G r a p → G f q b → (stronger E R p q ↔ stronger E V a b)
  lift : ∀ a p v, G r a p → E v P → stronger E R v p →
    ∃ b, G r b v ∧ stronger E V b a

def preserves (P R U V f r : A) :=
  (∀ D, predense E P R D → ∃ L, elts E L = direct E f (elts E D) ∧ predense E U V L) ∧
  (∀ D, antichain E P R D →
    (∀ p, E p P → ¬ E p D → ∃ q, E q D ∧ compatible E P R p q) →
      ∃ L, elts E L = direct E f (elts E D) ∧ predense E U V L) ∧
  ∀ K, genericOver E U V K → genericOver E P R (direct E r K) ∧ direct E r K = back E f K

variable [Nonempty A] (C : Atomic.Codes)
def legal (F Q i p : A) :=
  ∃ P R B q x v, stage E F i P R B ∧ G Q i q ∧ G p i x ∧ E x B ∧
    isRestriction E p i v ∧ E v P ∧ test E C.member P R x q v

def compares (F Q S i p q : A) :=
  ∃ P R B u s x y v, stage E F i P R B ∧ G Q i u ∧ G S i s ∧
    G p i x ∧ G q i y ∧ isRestriction E p i v ∧ below E C P R u s x y v

structure System (countable : Bool) (a Q S T F : A) : Prop where
  dom : ∃ b, Omega.nextSet E a b ∧ graphOn E F b
  full : ∀ i, E i a ∨ i = a → ∃ P R B, stage E F i P R B
  carrier : ∀ i P R B, stage E F i P R B → ∀ p, E p P ↔
    graphOn E p i ∧ small E countable T p ∧ ∀ k, E k i → legal E C F Q k p
  order : ∀ i P R B, stage E F i P R B → ∀ z, E z R ↔
    ∃ p q, kuratowski E p q z ∧ E p P ∧ E q P ∧ ∀ k, E k i → compares E C F Q S k p q
  reps : ∀ i P R B q s t, stage E F i P R B → G Q i q → G S i s → G T i t →
    isPreorder E P R → Factor E C P R q s t →
    E t B ∧ (∀ x, E x B → isName E P x) ∧
    ∀ p x, E p P → isName E P x → test E C.member P R x q p →
      ∃ y, E y B ∧ test E C.equal P R x y p

def factors (F Q S T : A) :=
  ∀ i P R B q s t, stage E F i P R B → G Q i q → G S i s → G T i t →
    isPreorder E P R → (∃ o, greatest E P R o) → Factor E C P R q s t

def successor (P R B q s i U V : A) :=
  ∃ I J, Iteration E C P R q s B I J ∧
    let L := fun a b => ∃ p x, kuratowski E p x a ∧ Omega.appended E p i x b
    (∀ a, E a I → ∃! b, E b U ∧ L a b) ∧
    (∀ b, E b U → ∃! a, E a I ∧ L a b) ∧
    ∀ a b c d, E a I → E b U → E c I → E d U → L a b → L c d →
      (stronger E J a c ↔ stronger E V b d)

structure Results (F Q S T : A) : Prop where
  pre : ∀ i P R B, stage E F i P R B → isPreorder E P R ∧
    ∃ o, greatest E P R o ∧ isRestriction E T i o
  start : ∀ i P R B, stage E F i P R B → Omega.voidSet E i → ∀ p, E p P ↔ p = i
  step : ∀ i j P R B U V D q s, stage E F i P R B → stage E F j U V D →
    Omega.nextSet E i j → G Q i q → G S i s → successor E C P R B q s i U V
  project : ∀ i j P R B U V D, stage E F i P R B → stage E F j U V D →
    E i j ∨ i = j → ∃ f r, Projection E P R U V f r ∧
      (∀ p b, G f p b ↔ E p P ∧ E b U ∧ pad E T i j p b) ∧
      (∀ b p, G r b p ↔ E b U ∧ isRestriction E b i p) ∧
      (∀ b p v, G r b p → E v P → stronger E R v p →
        ∃ c, G r c v ∧ stronger E V c b ∧ splice E i b v c) ∧ preserves E P R U V f r
end JointFoundations.FND02.Core.Iterations

namespace Specs.JointFoundations.FND02.Iterations
open JointFoundations.FND02.Core.Iterations
def construction_type : Prop :=
  ∀ {A : Type w} [Nonempty A] (E : A → A → Prop), modelsZF E → satisfies E choiceAx default →
    ∀ C, (∀ P R, isPreorder E P R → Core.Mixing.valid E C P R) →
    ∀ countable a Q S T X, isOrdSet E a → Core.Iterations.inputs E a Q S T →
    ∃ F, System E C countable a Q S T F ∧ ∀ i P R B, stage E F i P R B →
      ∀ x, E x X → isName E P x → E x B

def verification_type : Prop :=
  ∀ {A : Type w} [Nonempty A] (E : A → A → Prop), modelsZF E → satisfies E choiceAx default →
    ∀ C, (∀ P R, isPreorder E P R → Core.Mixing.valid E C P R) →
    ∀ countable a Q S T F, isOrdSet E a → Core.Iterations.inputs E a Q S T →
    System E C countable a Q S T F → factors E C F Q S T → Results E C F Q S T

def projection_type : Prop :=
  ∃ c : ClassRec.Rel 1, ∀ {A : Type w} [Nonempty A] (E : A → A → Prop), modelsZF E →
    ∀ P R U V f r, isPreorder E P R → isPreorder E U V →
    Core.Iterations.Projection E P R U V f r →
    Core.Iterations.preserves E P R U V f r ∧ translates E P U (graphValue E f) (trName E c f)

local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
def actual_type : Prop :=
  ∃ (N : Names.Codes) (c : ClassRec.Rel 1), laws (M := ZFSet.{u}) Vmem N ∧
    ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M →
    let E := inner Vmem M
    modelsZF E → ∀ P R U V f r : ↥M, isPreorder E P R → isPreorder E U V →
    Core.Iterations.Projection E P R U V f r →
    translates E P U (graphValue E f) (trName E c f) ∧
    ∀ K, isGeneric Vmem M U.val V.val K → ∃ G, isGeneric Vmem M P.val R.val G ∧
      {p : ↥M | p.val ∈ G} = direct E r {b | b.val ∈ K} ∧
      ∀ x y : ↥M, isName E P x → trName E c f x y →
        ∀ z, val Vmem N G x.val z ↔ val Vmem N K y.val z

def local_type := Reduction.local_type.{u}
end Specs.JointFoundations.FND02.Iterations
