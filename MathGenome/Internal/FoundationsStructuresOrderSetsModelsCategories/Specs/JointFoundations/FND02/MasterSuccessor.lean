import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.LiftMaster
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Iterations
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.D03_03

universe u w
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Forcing JointFoundations.FND02.Core.Names
open JointFoundations.FND02.Core.ForcingSyntax JointFoundations.FND02.Core.Iterations
namespace Specs.JointFoundations.FND02.MasterSuccessor
open SmallNames LiftMaster

variable {α : Type}
local notation "s" x:max => some x
local notation "ss" x:max => some (some x)
local notation "sss" x:max => some (some (some x))
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)

def denseOpenF (P R D : α) : Form α :=
  subset D P ⊓ ball P (bex (s D) (Core.eval (ss R) v0 v1)) ⊓
    ball D (ball (s P) ((Core.eval (ss R) v0 v1).imp (mem v0 (ss D))))

def predenseF (P R D N q : α) : Form α :=
  ball P ((Core.eval (s R) v0 (s q)).imp
    (bex (s D) (mem v0 (ss N) ⊓ bex (ss P)
      (Core.eval (sss R) v0 v2 ⊓ Core.eval (sss R) v0 v1))))

def masterF (P R N q : α) : Form α :=
  mem q P ⊓ ball N ((denseOpenF (s P) (s R) v0).imp
    (predenseF (s P) (s R) v0 (s N) (s q)))

def lowerMaster (P R N p : α) : Form α :=
  bex P (masterF (s P) (s R) (s N) v0 ⊓ Core.eval (s R) v0 (s p))

def levelTest (K : Truth.Programs) (P R H : α) : Form α :=
  univ ((countableSet v0 ⊓ elementaryIn K v0 (s H) ⊓ mem (s P) v0 ⊓ mem (s R) v0).imp
    (ball (s P) ((mem v0 v1).imp (lowerMaster (ss P) (ss R) v1 v0))))

def localProper (K : Truth.Programs) : TupleForm 3 :=
  exist (hLevel (s 2) v0 ⊓ levelTest K (s 0) (s 1) v0)

variable {A : Type w} [Nonempty A] (E : A → A → Prop)
  (C : Atomic.Codes) (L : Names.Codes)

/-- The local properness test at χ suffices at every stage. -/
structure Setup (K : SyntaxPrograms.{w}) (a Q S T F k θ N : A) : Prop where
  ord : isOrdSet E a
  data : Core.Iterations.inputs E a Q S T
  sys : System E C true a Q S T F
  fac : factors E C F Q S T
  reg : satisfies E (regularUncountable 0) ![k]
  high : satisfies E (regularUncountable 0) ![θ]
  level : ∃ H, satisfies E (hLevel 0 1) ![k,H] ∧ satisfies E (memHLevel 0 1) ![H,θ]
  model : properModel E K F Q θ N
  params : E k N ∧ E a N ∧ E S N ∧ E T N
  size : ∀ x, x = a ∨ x = F ∨ x = Q ∨ x = S ∨ x = T → satisfies E (memHLevel 0 1) ![x,k]
  tests : ∀ i P R B o X Y c, stage E F i P R B → greatest E P R o →
    isRestriction E T i o → graphValue E Q i X → graphValue E S i Y → check E L o k c →
    forces E C P R Set.univ ![X,Y,c] (parse (localProper K.val)) Fin.elim0 o

def decides (P R o t p x : A) :=
  ∃ c, check E L o x c ∧ Atomic.test E C.equal P R t c p

/-- Dense expansion of forcing a ground value in N ∩ U with prefix in the filter. -/
def request (N i P R o U q t : A) :=
  master E P R N q ∧ isName E P t ∧
  Atomic.denseAt E P R (fun p => ∃ x y, E x N ∧ E x U ∧ isRestriction E x i y ∧
    stronger E R p y ∧ decides E C L P R o t p x) q

/-- A dense set below r forces a particular value by restriction and extends it. -/
def solution (N i P R o U V q t r : A) :=
  master E U V N r ∧ isRestriction E r i q ∧
  Atomic.denseAt E U V (fun b => ∃ p x, isRestriction E b i p ∧ E x N ∧ E x U ∧
    stronger E V b x ∧ decides E C L P R o t p x) r

def assertion (F T N j : A) :=
  ∀ i P R B o U V D q t, E i N → E i j ∨ i = j → stage E F i P R B →
    stage E F j U V D → greatest E P R o → isRestriction E T i o →
    request E C L N i P R o U q t → ∃ r, solution E C L N i P R o U V q t r

def step :=
  ∀ K a Q S T F k θ N i j, Setup E C L K a Q S T F k θ N →
    E j N → (E j a ∨ j = a) → Omega.nextSet E i j →
    assertion E C L F T N i → assertion E C L F T N j

local notation "Vmem" => (fun x y : ZFSet => x ∈ y)

/-- Actual generic interpretation of the dense forcing conclusion. -/
def realization (M : ZFSet.{u}) [Nonempty ↥M] :=
  let B := inner Vmem M
  ∀ K a Q S T F k θ N, Setup B C L K a Q S T F k θ N →
    ∀ i j P R X o U V D q t r, (B i j ∨ i = j) → stage B F i P R X →
    stage B F j U V D → greatest B P R o → request B C L N i P R o U q t →
    solution B C L N i P R o U V q t r →
    ∀ G, isGeneric Vmem M U.val V.val G → r.val ∈ G →
      ∃ H, isGeneric Vmem M P.val R.val H ∧ q.val ∈ H ∧
        (∀ p : ↥M, p.val ∈ H ↔ ∃ b : ↥M, b.val ∈ G ∧ isRestriction B b i p) ∧
        ∃ x ∈ G, x ∈ N.val ∧ val Vmem L H t.val x

def masterSuccessor_type : Prop :=
  ∃ (C : Atomic.Codes) (L : Names.Codes),
    Decisions.result (A := ZFSet.{u}) Vmem C L ∧ step (A := ZFSet.{u}) Vmem C L ∧
    ∀ (M : ZFSet.{u}) [Nonempty ↥M], Core.transSet Vmem M →
      let B := inner Vmem M
      modelsZF B → satisfies B choiceAx default →
      Decisions.result B C L ∧ absolute Vmem L M ∧ step B C L ∧ realization C L M

end Specs.JointFoundations.FND02.MasterSuccessor
