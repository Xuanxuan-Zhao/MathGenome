import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

open MeasureTheory Filter Set
noncomputable section
namespace JointExpansions.AN16.ExteriorAbel

def Profile (h : ℝ → ℂ) : Prop :=
  ContinuousOn h (Ioi 0) ∧ ∀ n : ℕ, ∃ C : ℝ, ∀ᶠ u in atTop, u ^ n * ‖h u‖ ≤ C

def abel (a : ℝ) (h : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ u in Ioi t, (u - t) ^ (a - 1) • h u

def beta (b a : ℝ) : ℝ :=
  ∫ v in Ioo (0 : ℝ) 1, v ^ (b - 1) * (1 - v) ^ (a - 1)

namespace Specs

def convergence : Prop :=
  ∀ {h : ℝ → ℂ}, Profile h → ∀ {a t : ℝ}, 0 < a → 0 < t →
    IntegrableOn (fun u => (u - t) ^ (a - 1) • h u) (Ioi t)

def beta_pos : Prop :=
  ∀ {b a : ℝ}, 0 < b → 0 < a →
    IntegrableOn (fun v : ℝ => v ^ (b - 1) * (1 - v) ^ (a - 1)) (Ioo 0 1) ∧
    0 < beta b a

def composition : Prop :=
  ∀ {h : ℝ → ℂ}, Profile h → ∀ {a b t : ℝ}, 0 < a → 0 < b → 0 < t →
    abel b (abel a h) t = beta b a • abel (a + b) h t

def differentiation : Prop :=
  ∀ {h : ℝ → ℂ}, Profile h → ∀ {M : ℕ}, 0 < M → ∀ {t : ℝ}, 0 < t →
    iteratedDeriv M (abel M h) t = ((-1 : ℝ) ^ M * (M - 1).factorial) • h t

end Specs
end JointExpansions.AN16.ExteriorAbel
