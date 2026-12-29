import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.LineFormula

noncomputable section
open Set
namespace FourVolumes.EQ01.C03_07
open LineFormula

/-- Continuous partials through the time faces, with the chain rule on interior lines. -/
structure First (T : ℝ) (u X Y : LineFormula.Field) : Prop where
  cont : StripContinuous T u
  lines : Jet T u X Y
  space : ∀ x t, t ∈ Icc 0 T → HasDerivAt (fun y => u y t) (X x t) x
  time : ∀ x t, t ∈ Icc 0 T → HasDerivWithinAt (u x) (Y x t) (Icc 0 T) t

def Classical (c T : ℝ) (φ ψ : ℝ → ℝ) (f u : LineFormula.Field) : Prop :=
  ∃ X Y A B D : LineFormula.Field,
    First T u X Y ∧ First T X A B ∧ First T Y B D ∧
    StripContinuous T A ∧ StripContinuous T B ∧ StripContinuous T D ∧
    (∀ x t, t ∈ Icc 0 T → D x t - c^2*A x t = f x t) ∧
    (∀ x, u x 0 = φ x) ∧ (∀ x, Y x 0 = ψ x)

def corner (c : ℝ) : LineFormula.Field := fun y s => min 1 |y-c*s|

namespace Spec
def wellPosed : Prop :=
  ∀ {c T : ℝ} {φ ψ : ℝ → ℝ} {f fx : LineFormula.Field}, 0 < c → 0 ≤ T →
    ContDiff ℝ 2 φ → ContDiff ℝ 1 ψ → StripContinuous T f → StripContinuous T fx →
    (∀ x t, t ∈ Icc 0 T → HasDerivAt (fun y => f y t) (fx x t) x) →
    Classical c T φ ψ f (formula c φ ψ f) ∧
    ∀ u, Classical c T φ ψ f u → ∀ x t, t ∈ Icc 0 T → u x t = formula c φ ψ f x t

def stability : Prop :=
  ∀ {c T A B D : ℝ} {φ ψ φ' ψ' : ℝ → ℝ} {f g u v : LineFormula.Field}, 0 < c → 0 ≤ T →
    ContDiff ℝ 2 φ → Continuous ψ → StripContinuous T f →
    ContDiff ℝ 2 φ' → Continuous ψ' → StripContinuous T g →
    Classical c T φ ψ f u → Classical c T φ' ψ' g v →
    (∀ x, |φ x - φ' x| ≤ A) → (∀ x, |ψ x - ψ' x| ≤ B) →
    (∀ y s, s ∈ Icc 0 T → |f y s - g y s| ≤ D) →
    ∀ x t, t ∈ Icc 0 T → |u x t - v x t| ≤ A + T*B + T^2/2*D

def continuousEstimate : Prop := LineFormula.Spec.estimate

def failure : Prop :=
  ∀ {c T : ℝ}, 0 < c → 0 < T → StripContinuous T (corner c) ∧
    (∀ y s, |corner c y s| ≤ 1) ∧ ¬ ∃ u, Classical c T 0 0 (corner c) u
end Spec
end FourVolumes.EQ01.C03_07
