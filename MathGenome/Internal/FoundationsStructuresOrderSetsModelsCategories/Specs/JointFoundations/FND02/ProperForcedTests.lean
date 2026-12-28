import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ProperLevels

universe u w
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Forcing JointFoundations.FND02.Core.Names
open JointFoundations.FND02.Core.ForcingSyntax
namespace Specs.JointFoundations.FND02.ProperForcedTests
open ProperLevels SmallNames

variable {A : Type w} [Nonempty A] (E : A → A → Prop)
  (C : Atomic.Codes) (N : Names.Codes) (D : Atomic.Codes)

def agreement :=
  ∀ θ Y, satisfies E (regularUncountable 0) ![θ] →
    satisfies E (hLevel 0 1) ![θ,Y] → ∀ [Nonempty (Elem E Y)],
    (∀ P x : Elem E Y, isName (inner E Y) P x ↔ isName E P.val x.val) ∧
    ∀ P R : Elem E Y, isPreorder E P.val R.val →
      ∀ S₀ : Set A, (∀ x ∈ S₀, E x Y) →
      ∀ {α : Type} (v : α → Elem E Y) {n : ℕ} (t : Tree α n)
        (b : Fin n → Elem E Y) (p : Elem E Y), inner E Y p P →
        (forces (inner E Y) D P R {x | x.val ∈ S₀} v t b p ↔
          forces E C P.val R.val S₀ (Subtype.val ∘ v) t (Subtype.val ∘ b) p.val)

def recognition (J : SyntaxPrograms.{w}) :=
  ∃ f : TupleForm 5,
    (∀ θ Y, satisfies E (regularUncountable 0) ![θ] →
      satisfies E (hLevel 0 1) ![θ,Y] →
      ∀ U V a Q S T F k H : Elem E Y,
      presentation E C U.val V.val a.val Q.val S.val T.val F.val →
      satisfies E (regularUncountable 0) ![k.val] →
      satisfies E (hLevel 0 1) ![k.val,H.val] →
      inner E Y a H → inner E Y Q H → inner E Y S H → inner E Y T H → inner E Y F H →
      Core.truth (inner E Y) f ![a,Q,S,F,k] →
      eachFactor E a.val Q.val S.val F.val (stageTest E J C N k.val)) ∧
    ∀ U V a Q S T F k, presentation E C U V a Q S T F →
      suitable E J C N a Q S T F k →
      ∃ b, isOrdSet E b ∧ ∀ θ Y, E b θ → satisfies E (regularUncountable 0) ![θ] →
        satisfies E (hLevel 0 1) ![θ,Y] →
        ∀ u v x q s t g l H : Elem E Y,
        u.val = U → v.val = V → x.val = a → q.val = Q → s.val = S → t.val = T →
        g.val = F → l.val = k → satisfies E (hLevel 0 1) ![k,H.val] →
        Core.truth (inner E Y) f ![x,q,s,g,l]

local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "B" M:max => inner Vmem M

def forcedTestCode_type : Prop :=
  ∀ (C : Atomic.Codes) (N : Names.Codes),
    Decisions.result (A := ZFSet.{u}) Vmem C N →
    Decisions.supported.{u} (fun M _ => Decisions.result (B M) C N ∧ absolute Vmem N M) →
    (∀ {α : Type} (φ : Form α), ∃ f : Form (Params α),
      Decisions.supported.{u} (fun M _ => extensionFacts N M ∧ forcingConclusion C N φ f M)) →
    formulas_type.{u+1} →
    ∀ D : Atomic.Codes,
      (agreement (A := ZFSet.{u}) Vmem C D →
        ∀ J : SyntaxPrograms.{u+1}, recognition (A := ZFSet.{u}) Vmem C N J) ∧
      ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M →
        modelsZF (B M) → satisfies (B M) choiceAx default → agreement (B M) C D →
        ∀ J : SyntaxPrograms.{u+1}, recognition (B M) C N J

end Specs.JointFoundations.FND02.ProperForcedTests
