import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.TInterpret
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C04_03
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.TCodes

universe u
namespace PC2D1.FND04.C04_07
open TheoryT TInterpret SetFamilies

variable (m : Model.{u})

inductive Fits : Ctx → Values.{u} → Prop where
  | nil : Fits [] []
  | cons {Γ ρ A X} (x : ↥(X : ZFSet.{u})) :
      Fits Γ ρ → denote m ρ A = some X → Fits (A :: Γ) (x.val :: ρ)

def Context (Γ : Ctx) := ∃ G ρ, Telescope m Γ G ρ ∧
  ∀ δ, Fits m Γ δ ↔ ∃ g, ρ g = δ

def Both (ρ : Values.{u}) (t s : Expr) (x : ZFSet.{u}) :=
  denote m ρ t = some x ∧ denote m ρ s = some x

def Holds (Γ : Ctx) (t s : Expr) (C : Option Expr) :=
  ∀ ρ, Fits m Γ ρ → ∃ x, Both m ρ t s x ∧
    ∀ A, C = some A → ∃ X, denote m ρ A = some X ∧ x ∈ X

def Sound : Judgment → Prop
  | .valid Γ => Context m Γ
  | .has Γ t C => Context m Γ ∧ Holds m Γ t t C
  | .equal Γ t s C => Context m Γ ∧ Holds m Γ t s C

namespace Expected
def soundness : Prop := ∀ m : Model.{u}, ∀ j, T j → Sound m j

def consistency : Prop := ∀ κ : Cardinal.{u}, κ.IsInaccessible →
  (∀ t, ¬ T (tm [] t Syntax.void)) ∧
  ∀ B, C04_03.Ordered B → ∀ t, ¬ Provable (C04_03.rules B) (tm [] t Syntax.void)

open SetOperations JointFoundations.FND02.Core

/-- Realize pointwise interpretation by actual graphs over the telescope. -/
def graphs : Prop := ∀ (m : Model.{u}) Γ t s C, T (.equal Γ t s C) →
  ∃ G ρ, Telescope m Γ G ρ ∧
    ∃ f : Family G, IsFamily V G (graph G f) ∧
      (∀ g, Both m (ρ g) t s (f g)) ∧
      ∀ A, C = some A → ∃ B : Family G,
        (∀ g, denote m (ρ g) A = some (B g)) ∧ IsTerm V G (graph G B) (graph G f)

/-- Standard derivations after expansion have internal proof codes in
each ZF model. This direction alone does not decode nonstandard proofs. -/
def expanded : Prop := ∀ (m : Model.{u}) B, C04_03.Ordered B →
  ∀ j, Provable (C04_03.rules B) j →
  let k := C04_03.translate (C04_03.expand (C04_03.compile B)) j
  Sound m k ∧ ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), modelsZF E →
    ∀ c : TCodes.Alphabet M, TCodes.Realizes E c →
      c.Accepted E (c.run c.full c.nil (c.jud k))
end Expected
end PC2D1.FND04.C04_07

namespace PC2D1.FND04.C04_07.Internal
open TCodes TInterpret.Internal SetFamilies JointFoundations.FND02 JointFoundations.FND02.Core
variable {M : Type u} (c : Alphabet M) (E : M → M → Prop) (R : Eval M)

def Pointwise (G t v a : M) :=
  ∀ r, E r G → ∃ z, At c R t r z ∧ At c R v r z ∧
    ∀ A, a = c.someC A → ∃ X, At c R A r X ∧ E z X

def Realized (G t v a : M) :=
  ∃ f, IsFamily E G f ∧
    (∀ r z, graphValue E f r z → At c R t r z ∧ At c R v r z) ∧
    ∀ A, a = c.someC A → ∃ B, IsTerm E G B f ∧
      ∀ r X, graphValue E B r X → At c R A r X

def Judgments (one : M) (P : M → M → M → M → Prop) :=
  (∀ g, c.Accepted E (c.run c.full c.nil (c.valid g)) → ∃ G, ContextSet c R E one g G) ∧
  (∀ g t a, c.Accepted E (c.run c.full c.nil (c.has g t a)) →
    ∃ G, ContextSet c R E one g G ∧ P G t t a) ∧
  ∀ g t v a, c.Accepted E (c.run c.full c.nil (c.eqJ g t v a)) →
    ∃ G, ContextSet c R E one g G ∧ P G t v a

def Consistent (e : M) := ∀ t, ¬ c.Accepted E
  (c.run c.full e (c.has c.nil t (c.someC (c.atom (c.encHead .void)))))

def expected : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), modelsZF E →
  Core.satisfies E Core.choiceAx default → ∀ {α : Type} (s : α → M) (i : α),
  Core.satisfies E (Core.stronglyInaccessible i) s → ∀ c : Alphabet M, Realizes E c →
  ∃ U one o, rankStage E (s i) U ∧ Core.transSet E U ∧
    (∀ x, E x one ↔ x = c.nil) ∧ Omega.leastInductive E o ∧
    (let R := evalT c E U one o
     Judgments c E R one (Pointwise c E R) ∧ Judgments c E R one (Realized c E R)) ∧
    Consistent c E c.nil ∧ ∀ e, c.Accepted E (c.ok e) → Consistent c E e

def baseExpected : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), modelsZF E →
  Core.satisfies E Core.choiceAx default → ∀ {α : Type} (s : α → M) (i : α),
  Core.satisfies E (Core.stronglyInaccessible i) s → ∀ c : Alphabet M, Realizes E c →
  ∃ U one o, rankStage E (s i) U ∧ Core.transSet E U ∧
    (∀ x, E x one ↔ x = c.nil) ∧ Omega.leastInductive E o ∧
    (let R := evalT c E U one o
     Judgments c E R one (Pointwise c E R) ∧ Judgments c E R one (Realized c E R)) ∧
    Consistent c E c.nil
end PC2D1.FND04.C04_07.Internal
