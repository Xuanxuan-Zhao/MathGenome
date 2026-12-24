import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Base
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Exp

noncomputable section

open Set Function
open scoped ENNReal

namespace Specs.YeChenExp.LyapunovDisks

open Base (disk UnivalentOn)
open Exp (a b D f)

abbrev IsLyapunovDiskChain_type := ℂ → ℕ → (ℕ → ℝ) → (ℕ → ℂ → ℂ) → Prop

/-- The successive pullbacks about the terminal orbit point. Only indices through
the terminal time and the restrictions to the indicated open disks are used. -/
structure DiskChainData (c : ℂ) (n : ℕ) (r : ℕ → ℝ) (h : ℕ → ℂ → ℂ) : Prop where
  terminal_radius : r n = min 1 (‖a c n‖ / 2)
  terminal_map : EqOn (h n) id (disk (a c n) (r n))
  radius_pos : ∀ j ≤ n, 0 < r j
  univalent : ∀ j ≤ n, UnivalentOn (disk (a c n) (r j)) (h j)
  center : ∀ j ≤ n, h j (a c n) = a c j
  unchanged : ∀ j < n, 0 ∉ h (j + 1) '' disk (a c n) (r (j + 1)) →
    r j = r (j + 1)
  cut_at_zero : ∀ j < n, 0 ∈ h (j + 1) '' disk (a c n) (r (j + 1)) →
    ∃ z ∈ disk (a c n) (r (j + 1)), h (j + 1) z = 0 ∧ r j = dist z (a c n)
  lift : ∀ j < n, EqOn (f c ∘ h j) (h (j + 1)) (disk (a c n) (r j))

abbrev IsLyapunovDiskChain : IsLyapunovDiskChain_type := DiskChainData

def exists_lyapunovDiskChain_type : Prop :=
  ∀ {c : ℂ}, c ≠ 0 → ∀ {n : ℕ}, 1 ≤ n →
    ∃ r h, IsLyapunovDiskChain c n r h

def lyapunovDiskChain_radius_mono_type : Prop :=
  ∀ {c n r h}, IsLyapunovDiskChain c n r h →
    MonotoneOn r (Iic n)

def lyapunovDiskChain_terminal_step_type : Prop :=
  ∀ {c n r h}, IsLyapunovDiskChain c (n + 1) r h → r n = r (n + 1)

def lyapunovDiskChain_iterate_type : Prop :=
  ∀ {c n r h}, IsLyapunovDiskChain c n r h → ∀ j k : ℕ, j ≤ k → k ≤ n →
    EqOn ((f c)^[k - j] ∘ h j) (h k) (disk (a c n) (r j))

def lyapunovDiskChain_radius_bound_type : Prop :=
  ∀ {c n r h}, c ≠ 0 → IsLyapunovDiskChain c n r h → ∀ j < n,
    r j * ‖deriv (h j) (a c n)‖ ≤ 4 * Real.pi

def lyapunovDiskChain_counted_step_type : Prop :=
  ∀ {c n r h}, c ≠ 0 → IsLyapunovDiskChain c n r h → ∀ j < n,
    ∀ q : ℝ, 0 < q → q < 1 →
    let t := r j / r (j + 1)
    let R := r (j + 1) * ‖deriv (h (j + 1)) (a c n)‖
    t ≤ q →
      b c n ≤ ENNReal.ofReal ‖a c (j + 1)‖ ∧
      (1 - q)^2 * ‖a c (j + 1)‖ ≤ R * t ∧
      R * t ≤ 4 * ‖a c (j + 1)‖ ∧
      disk (a c (j + 1)) (((1 - q)^2 / 4) * ‖a c (j + 1)‖) ⊆
        h (j + 1) '' disk (a c n) (r j)

def lyapunovDiskChain_initial_derivative_type : Prop :=
  ∀ {c n r h}, IsLyapunovDiskChain c n r h →
    D c n * deriv (h 0) (a c n) = 1

end Specs.YeChenExp.LyapunovDisks
