import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SmallNames
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Iterations
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Proper
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SuccessorRegularity

universe u w
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Forcing JointFoundations.FND02.Core.Names
open JointFoundations.FND02.Core.ForcingSyntax JointFoundations.FND02.Core.Iterations
namespace Specs.JointFoundations.FND02.ProperLevels
open SmallNames

variable {α : Type}
local notation "u1" x:max => some (x)
local notation "u2" x:max => some (some (x))
local notation "u3" x:max => some (some (some (x)))
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))

def countF (a : α) : Form α :=
  exist (omegaSet v0 ⊓ exist (functionGraph v0 (u2 a) ⊓
    (univ (univ ((Core.eval v2 v1 v0).imp (mem v0 v3))) ⊓
    univ (univ (univ ((Core.eval v3 v2 v0).imp
      ((Core.eval v3 v1 v0).imp (Core.eq v2 v1))))))))

def edgesF (a g : α) : Form α :=
  univ ((mem v0 (u1 g)).iff (exist (exist (mem v1 (u3 a) ⊓
    (mem v0 (u3 a) ⊓ (mem v1 v0 ⊓ pair v1 v0 v2))))))

def modelF (K : Truth.Programs) (P R k N : α) : Form α :=
  mem P N ⊓ (mem R N ⊓ (countF N ⊓ exist (exist (exist (
    (hLevel (0 : Fin 2) 1).relabel ![u3 k,v2] ⊓
    (edgesF (u3 N) v1 ⊓ (edgesF v2 v0 ⊓
      (Truth.elementary K (0 : Fin 4) 1 2 3).relabel ![u3 N,v1,v2,v0])))))))

def denseF (P R D : α) : Form α :=
  subset D P ⊓ ball P (bex (u1 D) (Core.eval (u2 R) v0 v1))

def openF (P R D : α) : Form α :=
  subset D P ⊓ univ (univ ((mem v1 (u2 D)).imp
    ((mem v0 (u2 P)).imp ((Core.eval (u2 R) v0 v1).imp (mem v0 (u2 D))))))

def compatibleF (P R p q : α) : Form α :=
  bex P (Core.eval (u1 R) v0 (u1 p) ⊓ Core.eval (u1 R) v0 (u1 q))

def predenseF (P R I q : α) : Form α :=
  subset I P ⊓ (mem q P ⊓ ball P ((Core.eval (u1 R) v0 (u1 q)).imp
    (bex (u1 I) (compatibleF (u2 P) (u2 R) v1 v0))))

def masterF (P R N q : α) : Form α :=
  mem q P ⊓ ball N ((denseF (u1 P) (u1 R) v0).imp
    ((openF (u1 P) (u1 R) v0).imp (exist (
      univ ((mem v0 v1).iff (mem v0 v2 ⊓ mem v0 (u3 N))) ⊓
      predenseF (u2 P) (u2 R) v0 (u2 q)))))

def localF (K : Truth.Programs) (P R k : α) : Form α :=
  univ ((modelF K (u1 P) (u1 R) (u1 k) v0).imp
    (ball (u1 P) ((mem v0 v1).imp (exist (
      masterF (u3 P) (u3 R) v2 v0 ⊓ Core.eval (u3 R) v0 v1)))))

def properF (K : Truth.Programs) (P R : α) : Form α :=
  exist ((ordinal (0 : Fin 1)).relabel ![v0] ⊓ univ ((mem v1 v0).imp
    (((regularCardinal (0 : Fin 1)).relabel ![v0]).imp (localF K (u2 P) (u2 R) v0))))

def testF (K : Truth.Programs) : TupleForm 3 :=
  (regularUncountable (0 : Fin 1)).relabel ![2] ⊓
    (memHLevel 0 2 ⊓ (memHLevel 1 2 ⊓ localF K 0 1 2))

variable {A : Type w} [Nonempty A] (E : A → A → Prop) (K : SyntaxPrograms.{w})

def atLevel (P R k : A) :=
  ∀ N, properModel E K P R k N → ∀ p, E p P → E p N →
    ∃ q, master E P R N q ∧ stronger E R q p

def formulas_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (e : M → M → Prop) (J : SyntaxPrograms.{w}),
    (∀ {β : Type} (v : β → M) (P R : β),
      satisfies e (properF J.val P R) v ↔ proper e J (v P) (v R)) ∧
    ∀ s : Fin 3 → M, satisfies e (testF J.val) s ↔
      satisfies e (regularUncountable 0) ![s 2] ∧
      satisfies e (memHLevel 0 2) s ∧ satisfies e (memHLevel 1 2) s ∧
      atLevel e J (s 0) (s 1) (s 2)

variable (C : Atomic.Codes) (L : Names.Codes)

def presentation (U V a Q S T F : A) :=
  isOrdSet E a ∧ Core.Iterations.inputs E a Q S T ∧
  System E C true a Q S T F ∧ factors E C F Q S T ∧ ∃ B, stage E F a U V B

def eachFactor (a Q S F : A) (D : A → A → A → A → Prop) :=
  ∀ i, E i a → ∀ P R B q s, stage E F i P R B →
    graphValue E Q i q → graphValue E S i s → D P R q s

def forcedProper (a Q S F : A) :=
  eachFactor E a Q S F fun P R q s => ∀ p, E p P →
    forces E C P R Set.univ ![q,s] (parse (properF K.val (0 : Fin 2) 1)) Fin.elim0 p

def stageTest (k P R q s : A) :=
  ∀ o, greatest E P R o → ∃ c, check E L o k c ∧ isName E P c ∧
    ∀ p, E p P → forces E C P R Set.univ ![q,s,c] (parse (testF K.val)) Fin.elim0 p

def suitable (a Q S T F k : A) :=
  satisfies E (regularUncountable 0) ![k] ∧
  (∀ x, x = a ∨ x = Q ∨ x = S ∨ x = T ∨ x = F → satisfies E (memHLevel 0 1) ![x,k]) ∧
  eachFactor E a Q S F (stageTest E K C L k)

def ground :=
  ∀ U V a Q S T F, presentation E C U V a Q S T F → forcedProper E K C a Q S F →
    (∃ k, suitable E K C L a Q S T F k) ∧
    ∃ b, satisfies E (ordinal 0) ![b] ∧ ∀ θ, E b θ →
      satisfies E (regularCardinal 0) ![θ] → ∀ N, properModel E K U V θ N →
      ∃ a' Q' S' T' F' k H, E a' N ∧ E Q' N ∧ E S' N ∧ E T' N ∧ E F' N ∧ E k N ∧
        satisfies E (hLevel 0 1) ![k,H] ∧ satisfies E (memHLevel 0 1) ![H,θ] ∧
        presentation E C U V a' Q' S' T' F' ∧ suitable E K C L a' Q' S' T' F' k

local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "B" M:max => inner Vmem M

def actual (J : SyntaxPrograms.{u+1}) (M : ZFSet.{u}) [Nonempty ↥M] :=
  ∀ k P R q s : ↥M, isPreorder (B M) P R → (∃ o, greatest (B M) P R o) →
    isName (B M) P q → isName (B M) P s → stageTest (B M) J C L k P R q s →
    ∀ G, isGeneric Vmem M P.val R.val G →
    ∃ W : ZFSet.{u}, TwoStep.extension L M P G W ∧
      ∃ (x y l : ↥W), val Vmem L G q.val x.val ∧ val Vmem L G s.val y.val ∧
        l.val = k.val ∧ letI : Nonempty ↥W := ⟨l⟩
        satisfies (B W) (regularUncountable 0) ![l] ∧
        satisfies (B W) (memHLevel 0 2) ![x,y,l] ∧ satisfies (B W) (memHLevel 1 2) ![x,y,l] ∧
        atLevel (B W) J x y l

def levels_type : Prop :=
  ∃ (D : Atomic.Codes) (N : Names.Codes), laws (M := ZFSet.{u}) Vmem N ∧
    (∀ P R : ZFSet.{u}, isPreorder Vmem P R → Core.Mixing.valid Vmem D P R) ∧
    (∀ J : SyntaxPrograms.{u+1}, ground (A := ZFSet.{u}) Vmem J D N) ∧
    ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M →
      modelsZF (B M) → satisfies (B M) choiceAx default →
      laws (B M) N ∧ (∀ P R, isPreorder (B M) P R → Core.Mixing.valid (B M) D P R) ∧
      ∀ J : SyntaxPrograms.{u+1}, ground (B M) J D N ∧ actual D N J M

end Specs.JointFoundations.FND02.ProperLevels
