import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.HessianWeakEndpoint
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff
namespace A056.SmallPotential
open LaplacianKernel
variable {m : ℕ}

def newton (f : E m → ℝ) (x : E m) := ∫ y, Γ m y * f (x - y)

def u (g : Fin m → E m → ℝ) (e : Fin m → Fin m → E m → ℝ) (x : E m) :=
  (∑ j, D j (newton (g j)) x) - ∑ j, ∑ k, D j (D k (newton (e k j))) x

def small (S : Set (E m)) (f : ℕ → E m → ℝ) : Prop :=
  (∀ n, ContDiff ℝ ∞ (f n) ∧ tsupport (f n) ⊆ S) ∧
  Tendsto (fun n => eLpNorm (f n) 1 volume) atTop (𝓝 0)

def result : Prop := ∀ {m : ℕ} (S : Set (E m)), IsCompact S →
  ∀ (g : ℕ → Fin m → E m → ℝ) (e : ℕ → Fin m → Fin m → E m → ℝ),
  (∀ j, small S (fun n => g n j)) → (∀ k j, small S (fun n => e n k j)) →
  (∀ n, ContDiff ℝ ∞ (u (g n) (e n)) ∧ ∀ x,
    (∑ i, D i (D i (u (g n) (e n))) x) =
      (∑ j, D j (g n j) x) - ∑ j, ∑ k, D j (D k (e n k j)) x) ∧
  (∀ K : Set (E m), IsCompact K →
    TendstoInMeasure (volume.restrict K) (fun n => u (g n) (e n)) atTop 0) ∧
  ∀ φ : E m → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∀ K : Set (E m), IsCompact K →
      TendstoUniformlyOn (fun n a => ∫ x, u (g n) (e n) x * φ (x - a)) 0 atTop K

end A056.SmallPotential
