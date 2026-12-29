import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.RealPrincipal
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C01_02
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

noncomputable section
open Filter Topology Set
open scoped ContDiff
namespace JointExpansions.AN19.CommutatorSymbols
open RealPrincipal.Geometry

abbrev Phase (n : ℕ) := E n × E n
abbrev Trans (n : ℕ) := E (2*n-2)
abbrev Box (n : ℕ) := ℝ × Trans n
variable {n : ℕ}

structure Cuts (n : ℕ) where
  inc : ℝ → ℝ
  dec : ℝ → ℝ
  side : Trans n → ℝ
  high : ℝ → ℝ
  left : ℝ
  stop : ℝ
  start : ℝ
  right : ℝ
  small : Set (Trans n)

def Good (k : Cuts n) (V I : Set (Box n)) (u v : ℝ) (y : Trans n) : Prop :=
  k.left < k.stop ∧ k.stop < u ∧ v < k.start ∧ k.start < k.right ∧
  IsOpen k.small ∧ y ∈ k.small ∧ (∀ w ∈ k.small, k.side w = 1) ∧
  HasCompactSupport k.side ∧ Icc k.left k.right ×ˢ tsupport k.side ⊆ V ∧
  Icc k.left k.stop ×ˢ tsupport k.side ⊆ I ∧
  ContDiff ℝ ∞ k.side ∧ ContDiff ℝ ∞ k.inc ∧ ContDiff ℝ ∞ k.dec ∧
  ContDiff ℝ ∞ k.high ∧ Monotone k.inc ∧ Antitone k.dec ∧
  (∀ t ≤ k.left, k.inc t = 0) ∧ (∀ t ≥ k.stop, k.inc t = 1) ∧
  (∀ t ≤ k.start, k.dec t = 1) ∧ (∀ t < k.right, 0 < k.dec t) ∧
  (∀ t ≥ k.right, k.dec t = 0) ∧
  (∀ᶠ t in 𝓝[<] k.right, k.dec t = Real.exp (-1 / (k.right - t))) ∧
  (∀ r ≤ 1, k.high r = 0) ∧ (∀ r ≥ 2, k.high r = 1)

def regularizer (N : ℕ) (ε r : ℝ) := ((1 + ε*r)^N)⁻¹

def radial (z : Phase n) := ‖z.2‖

def coefficient (s L : ℝ) (N : ℕ) (ε r c β : ℝ) (h : ℝ → ℝ) (t : ℝ) :=
  L + c - (2*s - 2*N*ε*r/(1+ε*r))*β - 2*deriv h t / h t

def Family (m gain : ℝ) (a : ℝ → Phase n → ℝ) : Prop :=
  (∀ ε ∈ Icc (0:ℝ) 1, ContDiff ℝ ∞ (a ε)) ∧
  (∀ α β : MI n, ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Icc (0:ℝ) 1, ∀ z : Phase n,
    ‖mixed α β (fun w => (a ε w : ℂ)) z‖ ≤ C * rho z.2 ^ (m - (∑ i, β i : ℕ))) ∧
  (∀ ε ∈ Ioc (0:ℝ) 1, UniformSymbol univ (m-gain) (fun w => (a ε w : ℂ))) ∧
  ∀ j : ℕ, TendstoLocallyUniformly (fun ε => iteratedFDeriv ℝ j (a ε))
    (iteratedFDeriv ℝ j (a 0)) (𝓝[>] 0)

def Expected.construct : Prop :=
  ∀ {n : ℕ} {U : Set (E n)} {q c : Phase n → ℝ} {W : Set (Phase n)}
    {V I : Set (Box n)} {F : Phase n → Box n} {u v : ℝ} {y : Trans n},
    HamiltonFlowBox U q W V F → IsSymbol U 0 (fun w => (c w : ℂ)) →
    u ≤ v → (∀ t ∈ Icc u v, (t,y) ∈ V) → IsOpen I → (u,y) ∈ I →
    ∀ (s : ℝ) (N : ℕ), ∃ (k : Cuts n) (L : ℝ) (a b d e : ℝ → Phase n → ℝ),
    Good k V I u v y ∧ 0 < L ∧ Family (2*s) (2*N) a ∧ Family s N b ∧
    Family s N d ∧ Family (2*s) (2*N) e ∧
    (∀ ε ∈ Icc (0:ℝ) 1, ∀ z : Phase n,
      (z ∉ W → a ε z = 0 ∧ b ε z = 0 ∧ d ε z = 0 ∧ e ε z = 0) ∧
      (z ∈ W →
        let t := (F z).1
        let r := radial z
        let w := k.high r * r^s * regularizer N ε r * Real.exp (-L*t/2) *
          k.side (F z).2 * k.dec t
        let H := coefficient s L N ε r (c z) (hamiltonAction q radial z / r) k.dec t
        ((F z ∈ Icc k.left k.right ×ˢ tsupport k.side ∧ 1 ≤ r) → 1 ≤ H) ∧
        a ε z = (w * k.inc t)^2 ∧ b ε z = w * k.inc t * Real.sqrt H ∧
        d ε z = w * k.inc t / Real.sqrt H ∧
        e ε z = -2 * w^2 * k.inc t * deriv k.inc t ∧
        (2 ≤ r → -hamiltonAction q (a ε) z + c z * a ε z = b ε z ^ 2 + e ε z)) ∧
      a ε z = d ε z * b ε z) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ W, F z ∈ Ioo k.stop k.start ×ˢ k.small →
      2 ≤ radial z → δ * rho z.2 ^ s ≤ |b 0 z|

end JointExpansions.AN19.CommutatorSymbols
