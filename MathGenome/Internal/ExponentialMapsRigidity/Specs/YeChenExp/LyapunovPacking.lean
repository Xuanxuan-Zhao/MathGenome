import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LyapunovDisks
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.NoTrapping

open Function Set Metric

namespace Specs.YeChenExp.LyapunovPacking

open Exp (Parameter Hyperbolic a f)
open LyapunovDisks (IsLyapunovDiskChain)

/-- Index (i) encodes the decrease from (r_{i+1}) to (r_i), whose
orbit center is (a_{i+1}). -/
abbrev lyapunovCountedIndices_type := (ℕ → ℝ) → ℝ → ℕ → ℕ → Finset ℕ

noncomputable def lyapunovCountedIndices (r : ℕ → ℝ) (q : ℝ) (lo hi : ℕ) : Finset ℕ :=
  open Classical in
  (Finset.Ico lo hi).filter fun i => r i / r (i + 1) ≤ q

/-- The counted decreases through time (n) with centers in the shell
([s,2s)) in modulus. -/
abbrev lyapunovShellIndices_type := ℂ → ℕ → (ℕ → ℝ) → ℝ → ℝ → Finset ℕ

noncomputable def lyapunovShellIndices (c : ℂ) (n : ℕ) (r : ℕ → ℝ)
    (q s : ℝ) : Finset ℕ :=
  open Classical in
  (lyapunovCountedIndices r q 0 n).filter fun i =>
    s ≤ ‖a c (i + 1)‖ ∧ ‖a c (i + 1)‖ < 2 * s

def lyapunovDiskChain_shell_image_type : Prop :=
  ∀ {c : Parameter} {n : ℕ} {r : ℕ → ℝ} {h : ℕ → ℂ → ℂ},
    IsLyapunovDiskChain c n r h →
    ∀ {q s : ℝ}, 0 < q → q < 1 → 0 < s →
    ∀ {j k : ℕ}, j ∈ lyapunovShellIndices c n r q s →
      k ∈ lyapunovShellIndices c n r q s → j < k →
      let m := (lyapunovCountedIndices r q j k).card
      MapsTo ((f c)^[k - j]) (h (j + 1) '' ball (a c n) (r j))
        (ball (a c (k + 1)) (8 * s * q^m / (1 - q^m)^2))

def lyapunovDiskChain_shell_separation_type : Prop :=
  ∀ {q : ℝ}, 0 < q → q < 1 → ∃ M : ℕ, 0 < M ∧
    ∀ {c : Parameter} {n : ℕ} {r : ℕ → ℝ} {h : ℕ → ℂ → ℂ},
      ¬ Hyperbolic c → IsLyapunovDiskChain c n r h →
      ∀ {s : ℝ}, 0 < s →
      ∀ {j k : ℕ}, j ∈ lyapunovShellIndices c n r q s →
        k ∈ lyapunovShellIndices c n r q s → j < k →
        M ≤ (lyapunovCountedIndices r q j k).card →
        ((1 - q)^2 / 4) * s / 2 ≤ dist (a c (j + 1)) (a c (k + 1))

def lyapunovDiskChain_shell_card_type : Prop :=
  ∀ {q : ℝ}, 0 < q → q < 1 → ∃ C : ℕ,
    ∀ {c : Parameter} {n : ℕ} {r : ℕ → ℝ} {h : ℕ → ℂ → ℂ},
      ¬ Hyperbolic c → IsLyapunovDiskChain c n r h →
      ∀ {s : ℝ}, 0 < s → (lyapunovShellIndices c n r q s).card ≤ C

end Specs.YeChenExp.LyapunovPacking
