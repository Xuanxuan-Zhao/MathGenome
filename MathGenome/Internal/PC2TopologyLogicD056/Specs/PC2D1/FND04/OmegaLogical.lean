import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.OmegaBasic

namespace PC2D1.FND04.OmegaLogical.Expected
open OmegaCalc Arithmetic HilbertSyntax
universe u

def taut : Prop := ∀ {k : Nat} (p : Pattern k) (f : Fin k → Fm [1]),
    (∀ v, p.eval v = true) → ∃ h r : Nat, ∀ ρ : Nat → Nat,
      Deriv.{u} none r (h : Ordinal) {normalize ρ (p.fill f)}

def instantiate : Prop := ∀ (x : Nat) (a : Fm [1]) (t : Tm [1]) (b : Fm [1]),
    (a.inst x t).Alpha b → ∃ h r : Nat, ∀ ρ : Nat → Nat,
      Deriv.{u} none r (h : Ordinal) {normalize ρ ((a.all x).imp b)}

def dist : Prop := ∀ (x : Nat) (a b : Fm [1]), x ∉ a.fv →
    ∃ h r : Nat, ∀ ρ : Nat → Nat,
      Deriv.{u} none r (h : Ordinal) {normalize ρ (((a.imp b).all x).imp (a.imp (b.all x)))}

def refl : Prop := ∀ (t : Tm [1]), ∃ h r : Nat, ∀ ρ : Nat → Nat,
    Deriv.{u} none r (h : Ordinal) {normalize ρ (.equal t t)}

def replace : Prop := ∀ (x : Nat) (a : Fm [1]) (s t : Tm [1]) (b c : Fm [1]),
    (a.inst x s).Alpha b → (a.inst x t).Alpha c →
    ∃ h r : Nat, ∀ ρ : Nat → Nat,
      Deriv.{u} none r (h : Ordinal) {normalize ρ (.imp (.equal s t) (.imp b c))}
end PC2D1.FND04.OmegaLogical.Expected
