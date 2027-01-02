import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ForceData
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_02

open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.Atomic PC2D1.FND06.ForceData
universe u
namespace PC2D1.FND06.ForceAtomic

abbrev rel (W : Set ZFSet.{u}) (a b : W) := Vmem a.val b.val

def Programs (C : Atomic.Codes) : Prop :=
  ∃ (D : ClassRec.Rel 2) (B : Core.Recursion.Rule 2),
    ∀ {A : Type (u+1)} [Nonempty A] (E : A → A → Prop), modelsZF E →
    ∀ P R, recursion E C D B P R ∧ clauses E C P R ∧
      (Core.Forcing.isPreorder E P R →
        regular E P R (test E C.member P R) ∧ regular E P R (test E C.inclusion P R) ∧
        regular E P R (test E C.equal P R))

namespace Expected

def groundZF : Prop :=
  ∀ (W : Set ZFSet.{u}) [Nonempty W], ground W →
    Core.transitiveClass Vmem W ∧ modelsZF (rel W)

def programs : Prop := ∃ C, Programs.{u} C

def evaluations : Prop := Names.evaluations Vmem.{u} codes.{u}

def recognition : Prop :=
  ∃ N, ∀ {A : Type (u+1)} [Nonempty A] (E : A → A → Prop), modelsZF E →
    Names.laws E N ∧ Names.evaluations E N

/-- Includes comparisons with other ambient programs by taking the identity. -/
def namesAgree : Prop :=
  ∀ {A : Type (u+1)} [Nonempty A] (E : A → A → Prop) (j : A → ZFSet.{u}),
    Function.Injective j → (∀ x y, E x y ↔ j x ∈ j y) →
    (∀ y z, z ∈ j y → ∃ x, j x = z) →
    modelsZF E → ∀ N, Names.laws E N →
    (∀ P x, Names.name E N P x ↔ name (j P) (j x)) ∧
    (∀ o x y, Names.check E N o x y ↔ checkName (j o) (j x) (j y)) ∧
    (∀ o P y, Names.generic E N o P y ↔ genericName (j o) (j P) (j y)) ∧
    (∀ G x y, Names.val E N G x y ↔ valuation (j G) (j x) (j y)) ∧
    ∀ x r, Names.nameRank E N x r ↔ Names.nameRank Vmem codes.{u} (j x) (j r)

def atomsAgree : Prop :=
  ∀ {A : Type (u+1)} [Nonempty A] (E : A → A → Prop) (j : A → ZFSet.{u}),
    Function.Injective j → (∀ x y, E x y ↔ j x ∈ j y) →
    (∀ y z, z ∈ j y → ∃ x, j x = z) →
    ∀ C D P R, clauses E C P R → clauses Vmem D (j P) (j R) →
    ∀ x y p, E p P →
      (test E C.member P R x y p ↔ test Vmem D.member (j P) (j R) (j x) (j y) (j p)) ∧
      (test E C.inclusion P R x y p ↔ test Vmem D.inclusion (j P) (j R) (j x) (j y) (j p)) ∧
      (test E C.equal P R x y p ↔ test Vmem D.equal (j P) (j R) (j x) (j y) (j p))

def truth : Prop :=
  ∀ (W : Set ZFSet.{u}) [Nonempty W] (P R : W) (o G : ZFSet.{u}),
    forcing W P.val R.val o → generic W P.val R.val G →
    ∀ C, clauses (rel W) C P R →
    ∀ (x y : W) (a b : ZFSet.{u}), name P.val x.val → name P.val y.val →
    valuation G x.val a → valuation G y.val b →
      (a ∈ b ↔ ∃ p : W, p.val ∈ G ∧ test (rel W) C.member P R x y p) ∧
      (a = b ↔ ∃ p : W, p.val ∈ G ∧ test (rel W) C.equal P R x y p)

def preorder : Prop :=
  ∀ (W : Set ZFSet.{u}) (P R : W) (o : ZFSet.{u}),
    forcing W P.val R.val o → Core.Forcing.isPreorder (rel W) P R

end Expected
end PC2D1.FND06.ForceAtomic
