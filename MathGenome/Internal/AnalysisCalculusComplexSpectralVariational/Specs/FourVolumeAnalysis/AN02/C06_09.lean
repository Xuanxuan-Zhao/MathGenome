import MathGenome.Internal.MultivariableAnalysis.Specs.D04.C05.CriticalCone
import Mathlib.Analysis.Calculus.ContDiff.Defs

noncomputable section
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C05.ActiveConstraintCoordinates
open Specs.D04.C05.ActiveConstraints
open Specs.D04.C05.ExtremaInterfaces.Model
open Specs.D04.C05.CriticalConeNecessity

namespace Specs.FourVolumeAnalysis.AN02

def active_minimum : Prop :=
  ∀ {n q s : ℕ} (U : Set (E n)) (f : E n → ℝ) (g : E n → E q)
    (h : E n → E s) (c : E q) (a : E n),
    IsOpen U → ContDiffOn ℝ 1 f U → ContDiffOn ℝ 1 g U → ContDiffOn ℝ 1 h U →
    LinearIndependent ℝ (constraintRows g h a) →
    LocalMinimumOn (Feasible U g h c) f a →
    ∃! p : (E q →L[ℝ] ℝ) × (Active h a → ℝ),
      (∀ i, 0 ≤ p.2 i) ∧
      (∀ v, fderiv ℝ f a v = p.1 (fderiv ℝ g a v) +
        ∑ i : Active h a, p.2 i * fderiv ℝ (fun x => h x i.val) a v) ∧
      (∀ i, h a i ≠ 0 → extendMultiplier h a p.2 i = 0)

def critical_tests : Prop :=
  ∀ {n q s : ℕ} (U : Set (E n)) (f : E n → ℝ) (g : E n → E q)
    (h : E n → E s) (c : E q) (a : E n) (ℓ : E q →L[ℝ] ℝ) (μ : Active h a → ℝ),
    IsOpen U → ContDiffOn ℝ 2 f U → ContDiffOn ℝ 2 g U → ContDiffOn ℝ 2 h U →
    a ∈ Feasible U g h c → LinearIndependent ℝ (constraintRows g h a) →
    (∀ i, 0 ≤ μ i) →
    (∀ v, fderiv ℝ f a v = ℓ (fderiv ℝ g a v) +
      ∑ i : Active h a, μ i * fderiv ℝ (fun x => h x i.val) a v) →
    let L := fun x => f x - ℓ (g x) - ∑ i : Active h a, μ i * h x i.val
    let Q := fun v => iteratedFDeriv ℝ 2 L a (fun _ => v)
    (LocalMinimumOn (Feasible U g h c) f a → ∀ v ∈ criticalCone f g h a, 0 ≤ Q v) ∧
    ((∀ v ∈ criticalCone f g h a, v ≠ 0 → 0 < Q v) →
      StrictLocalMinimumOn (Feasible U g h c) f a ∧
      ∃ b > 0, ∃ r > 0, ∀ x ∈ Feasible U g h c,
        ‖x - a‖ < r → f a + b * ‖x - a‖ ^ 2 ≤ f x)

end Specs.FourVolumeAnalysis.AN02
