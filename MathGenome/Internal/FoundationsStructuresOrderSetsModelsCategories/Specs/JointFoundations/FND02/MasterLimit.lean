import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MasterCriteria
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.IterationMembership

universe w u
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Forcing JointFoundations.FND02.Core.Names
open JointFoundations.FND02.Core.Iterations JointFoundations.FND02.Core.Atomic

namespace JointFoundations.FND02.Core.MasterLimit
variable {A : Type w} (E : A → A → Prop) [Nonempty A]
  (C : Atomic.Codes) (L : Names.Codes)

/-- The limit step only needs the enclosing elementary model and the iteration
parameters. The local properness tests at χ are used at successor stages. -/
structure Context (a Q S T F N δ : A) : Prop where
  ord : isOrdSet E a
  data : Iterations.inputs E a Q S T
  sys : System E C true a Q S T F
  fac : factors E C F Q S T
  params : E a N ∧ E Q N ∧ E S N ∧ E T N ∧ E F N
  ending : (E δ a ∨ δ = a) ∧ E δ N ∧ OrdinalRec.limitAt E δ
  model : ∃ K : SyntaxPrograms.{w}, ∃ ω θ, Omega.leastInductive E ω ∧ E ω θ ∧
    satisfies E (regularCardinal (0 : Fin 1)) ![θ] ∧ properModel E K Q S θ N

def decides (P R o x p v : A) :=
  ∃ y, check E L o p y ∧ test E C.equal P R x y v

/-- Densely decide x to a ground condition whose prefix is above the decision. -/
def start (N i P R o U q x : A) :=
  master E P R N q ∧ isName E P x ∧
  denseAt E P R (fun v => ∃ p b, E p N ∧ E p U ∧ decides E C L P R o x p v ∧
    isRestriction E p i b ∧ stronger E R v b) q

/-- Decide the prefix name in the projected filter and put its value in
the full filter, witnessed simultaneously on a dense set below r. -/
def finish (N i P R o U V q x r : A) :=
  master E U V N r ∧ isRestriction E r i q ∧
  denseAt E U V (fun s => ∃ p v, E p N ∧ E p U ∧ isRestriction E s i v ∧
    decides E C L P R o x p v ∧ stronger E V s p) r

def assertion (F N δ : A) :=
  ∀ i, E i N → E i δ ∨ i = δ →
    ∀ P R B o U V D, stage E F i P R B → greatest E P R o → stage E F δ U V D →
    ∀ q x, start E C L N i P R o U q x → ∃ r, finish E C L N i P R o U V q x r

def earlier (F N δ : A) :=
  ∀ j, E j N → E j δ → assertion E C L F N j
end JointFoundations.FND02.Core.MasterLimit

namespace Specs.JointFoundations.FND02.MasterLimit
open JointFoundations.FND02.Core.MasterLimit

def ground_type : Prop :=
  ∀ {A : Type w} [Nonempty A] (E : A → A → Prop), modelsZF E →
    satisfies E choiceAx default →
    ∀ C, (∀ P R, isPreorder E P R → Core.Mixing.valid E C P R) →
    ∀ L, laws E L → ∀ a Q S T F N δ, Context E C a Q S T F N δ →
    earlier E C L F N δ → assertion E C L F N δ

local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
def actual_type : Prop :=
  ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M →
    let E := inner Vmem M
    modelsZF E → satisfies E choiceAx default →
    ∀ C, (∀ P R, isPreorder E P R → Core.Mixing.valid E C P R) →
    ∀ L, laws E L → ∀ a Q S T F N δ, Context E C a Q S T F N δ →
    earlier E C L F N δ →
    ∀ i, E i N → E i δ ∨ i = δ →
    ∀ P R B o U V D : ↥M, stage E F i P R B → greatest E P R o → stage E F δ U V D →
    ∀ q x : ↥M, start E C L N i P R o U q x →
    ∃ r : ↥M, finish E C L N i P R o U V q x r ∧
      ∀ K, isGeneric Vmem M U.val V.val K → r.val ∈ K →
        ∃ G, isGeneric Vmem M P.val R.val G ∧
          (∀ b : ↥M, b.val ∈ G ↔ ∃ s : ↥M, s.val ∈ K ∧ isRestriction E s i b) ∧
          ∀ J, laws (M := ZFSet.{u}) Vmem J → ∃ p ∈ K, p ∈ N.val ∧ val Vmem J G x.val p

def local_type := Reduction.local_type.{u}
end Specs.JointFoundations.FND02.MasterLimit
