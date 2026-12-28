import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MACodes
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.D03_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Cohen

universe w u
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Forcing JointFoundations.FND02.Core.Names
open JointFoundations.FND02.Core.Iterations JointFoundations.FND02.Core.ForcingSyntax
open JointFoundations.FND02.Core.MACodes
namespace JointFoundations.FND02.Core.MAIteration
variable {A : Type w} (E : A → A → Prop)
local notation "G" => graphValue E

def injection (D k f : A) :=
  graphOn E f D ∧ (∀ x y, G f x y → E y k) ∧ ∀ x y b, G f x b → G f y b → x = y

def assigned (f a i b : A) := ∃ x, kuratowski E a i x ∧ G f x b

def schedule (k f r : A) :=
  (∃ D, isProduct E k k D ∧ injection E D k f) ∧ injection E k k r ∧
  (∀ a i b, assigned E f a i b → E a b) ∧
  ∀ x y b, G f x b → G r y b → False

def trivial (z q s : A) :=
  (∀ x, E x q ↔ x = z) ∧ ∀ x, E x s ↔ kuratowski E z z x

def decodes (n l z u q s : A) :=
  ∃ d, Reduction.indexed E l z q s d ∧ ∀ x, E x n ↔ Reduction.encoded E z u q s d x

/-- Slots are the translated code, omega-one, zero, one and the two iterand names. -/
def branch (v : Fin 6 → A) :=
  decodes E (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) ∨
    ((¬ ∃ q s, decodes E (v 0) (v 1) (v 2) (v 3) q s) ∧ trivial E (v 2) (v 4) (v 5))

def cohenCopy (o l z u q s : A) :=
  ∃ b X B P R h, Cohen.data E u o z b X B P R ∧ injection E P l h ∧
    isRange E h q ∧ G h z z ∧ isForcing E q s z ∧
    ∀ x y i j, G h x i → G h y j → (stronger E R x y ↔ stronger E s i j)

variable [Nonempty A] (C : Atomic.Codes) (N : Names.Codes)
def cccFactors (o k Q S F : A) :=
  ∀ i P R B q s, E i k → stage E F i P R B → G Q i q → G S i s →
    ∃ t cw, greatest E P R t ∧ check E N t o cw ∧ Successor.forcedCcc E C P R q s cw

structure Construction (φ : Form (Fin 6)) (o l k f r z u X L Q S T F : A) : Prop where
  plan : schedule E k f r
  zero : Omega.voidSet E z
  one : Omega.nextSet E z u
  codes : ∃ B, isProduct E l l B ∧ isProduct E B B X ∧ isCardOf E X l
  system : iteration E C N l k Q S T F
  lists : graphOn E L k
  enumerates : ∀ a P R D h, stage E F a P R D → G L a h → listing E N T l k a P R X h
  forced : cccFactors E C N o k Q S F
  reserved : ∀ i b P R D t q s, G r i b → stage E F b P R D → isRestriction E T b t →
    G Q b q → G S b s → ∃ y d, cohenCopy E o l z u y d ∧ check E N t y q ∧ check E N t d s
  unused : ∀ b P R D t q s, (¬ ∃ i, G r i b) → (¬ ∃ x, G f x b) →
    stage E F b P R D → isRestriction E T b t → G Q b q → G S b s →
    ∃ y d, trivial E z y d ∧ check E N t y q ∧ check E N t d s
  scheduled : ∀ a i b h n U V B P R D t q s, assigned E f a i b → G L a h → G h i n →
    stage E F a U V B → stage E F b P R D → isRestriction E T b t → G Q b q → G S b s →
    ∃ e c m cl cz cu, (∀ x y, G e x y ↔ E x U ∧ E y P ∧ pad E T a b x y) ∧
      Reduction.translates E U P (G e) (Reduction.trName E c e) ∧ Reduction.trName E c e n m ∧
      check E N t l cl ∧ check E N t z cz ∧ check E N t u cu ∧
      forces E C P R Set.univ ![m,cl,cz,cu,q,s] (parse φ) Fin.elim0 t

def allCcc (F : A) := ∀ i P R D, stage E F i P R D → ccc E P R
end JointFoundations.FND02.Core.MAIteration

namespace Specs.JointFoundations.FND02.MAIteration
open JointFoundations.FND02.Core.MAIteration
def schedule_type : Prop :=
  ∀ {A : Type w} [Nonempty A] (E : A → A → Prop) C N o l k, Ground E C N o l k →
    ∃ f r, schedule E k f r

def preservation_type : Prop :=
  ∀ {A : Type w} [Nonempty A] (E : A → A → Prop) C N o l k, Ground E C N o l k →
    ∀ Q S T F, iteration E C N l k Q S T F → cccFactors E C N o k Q S F → allCcc E F

def correct (φ : Form (Fin 6)) :=
  ∀ {A : Type w} [Nonempty A] (E : A → A → Prop) v, satisfies E φ v ↔ branch E v

def construction_type : Prop :=
  ∃ φ, correct.{w} φ ∧
  ∀ {A : Type w} [Nonempty A] (E : A → A → Prop) C N o l k, Ground E C N o l k →
    ∃ f r z u X L Q S T F, Construction E C N φ o l k f r z u X L Q S T F ∧ allCcc E F

local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
def actual_type : Prop :=
  ∀ N, laws (M := ZFSet.{u}) Vmem N →
  ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M →
  let E := inner Vmem M
  ∀ C o l k, Ground E C N o l k →
  ∀ φ, correct.{u+1} φ →
  ∀ f r z u X L Q S T F, Construction E C N φ o l k f r z u X L Q S T F →
  ∀ b P R D q s, stage E F b P R D → graphValue E Q b q → graphValue E S b s →
  ∀ G, isGeneric Vmem M P.val R.val G →
    ∃ W, TwoStep.extension N M P G W ∧
    ∃ y d l' z' u' : ↥W, val Vmem N G q.val y.val ∧ val Vmem N G s.val d.val ∧
      l'.val = l.val ∧ z'.val = z.val ∧ u'.val = u.val ∧
      let J := inner Vmem W
      isForcing J y d z' ∧ ccc J y d ∧ setIncl J y l' ∧
      ((∃ i, graphValue E r i b) → ∃ o' : ↥W, o'.val = o.val ∧ cohenCopy J o' l' z' u' y d) ∧
      ((¬ ∃ i, graphValue E r i b) → (¬ ∃ x, graphValue E f x b) → trivial J z' y d) ∧
      ∀ a i h n U V B, assigned E f a i b → graphValue E L a h → graphValue E h i n →
        stage E F a U V B → ∃ H, isGeneric Vmem M U.val V.val H ∧
          (∀ x : ↥M, x.val ∈ H ↔ ∃ p : ↥M, p.val ∈ G ∧ isRestriction E p a x) ∧
          ∃ m : ↥W, val Vmem N H n.val m.val ∧ branch J ![m,l',z',u',y,d]

def local_type := Reduction.local_type.{u}
end Specs.JointFoundations.FND02.MAIteration
