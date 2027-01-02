import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.KernelCompact
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Manifold ContDiff InnerProductSpace
namespace IndexGeometry.GEO12.TerminalEntropy
open Geometry RicciFlow KernelCompact
local instance (M : Manifold) : MeasurableSpace M := borel M
variable {M : Manifold} {g : ℝ → RiemannianMetric M}

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def NormalMap (G : RiemannianMetric M) (q : M) (X : E M.dim → M) : Prop :=
  ∃ L : E M.dim ≃ₗ[ℝ] Tangent M q,
    (∀ v w, G.g q (L v) (L w) = ⟪v, w⟫_ℝ) ∧
    ∀ᶠ v in 𝓝 0, expGraph G q (L v) (X v)

def gaussian {n : ℕ} (p : ℝ × E n) : ℝ :=
  (4 * Real.pi * p.1) ^ (-(n : ℝ)/2) * Real.exp (-‖p.2‖^2 / (4*p.1))

def scaled (b : ℝ) (u : ℝ → M → ℝ) (X : E M.dim → M) (ε : ℝ) (p : ℝ × E M.dim) :=
  ε^M.dim * u (b - ε^2*p.1) (X (ε • p.2))

def Forward (g : ℝ → RiemannianMetric M) (a b : ℝ) (h : ℝ → M → ℝ) : Prop :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
    (fun p : ℝ × M => h p.1 p.2) (Icc a b ×ˢ univ) ∧
  (∀ t ∈ Icc a b, ∀ x, HasDerivWithinAt (fun s => h s x)
    (laplacian (g t) (h t) x) (Icc a b) t) ∧
  ∀ t ∈ Icc a b, ∀ x, 0 ≤ h t x

def weighted (V : ∀ t, Volume (g t)) (b : ℝ) (q : M) (u h : ℝ → M → ℝ) (τ : ℝ) :=
  (∫ x, h (b-τ) x * u (b-τ) x * Real.log (u (b-τ) x) ∂(V (b-τ)).measure.μ) +
    (M.dim : ℝ)/2 * h b q * (Real.log (4*Real.pi*τ) + 1)

def ForKernels (P : ∀ {M : Manifold} {g : ℝ → RiemannianMetric M},
    (∀ t, Volume (g t)) → ℝ → ℝ → M → (ℝ → M → ℝ) → Prop) : Prop :=
  ∀ {M : Manifold}, Closed M → ConnectedSpace M →
  ∀ (g : ℝ → RiemannianMetric M) (a b : ℝ), a < b → IsFlow g (Icc a b) →
  ∀ (V : ∀ t, Volume (g t)) (q : M) (u), Kernel V a b q u → P V a b q u

def smoothType : Prop := ForKernels fun {M g} _ _ b q u =>
  (∃ X, NormalMap (g b) q X) ∧ ∀ X, NormalMap (g b) q X →
    ∀ K : Set (ℝ × E M.dim), IsCompact K → K ⊆ Ioi 0 ×ˢ univ →
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ K, ContDiffAt ℝ ∞ (scaled b u X ε) p) ∧
    ∀ k : ℕ, TendstoUniformlyOn (fun ε => iteratedFDeriv ℝ k (scaled b u X ε))
      (iteratedFDeriv ℝ k gaussian) (𝓝[>] 0) K

def boundsType : Prop := ForKernels fun {M g} V a b q u =>
  ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ∀ s : ℝ, 0 < s → ε^2*s ≤ δ →
    b-ε^2*s ∈ Ico a b ∧
    (∀ x, ε^M.dim * u (b-ε^2*s) x ≤ C * s^(-(M.dim : ℝ)/2)) ∧
    ∀ A : ℝ, 0 < A →
      (∫⁻ x in {x | ENNReal.ofReal (A*ε) < distance (g b) q x},
        ENNReal.ofReal (u (b-ε^2*s) x) ∂(V (b-ε^2*s)).measure.μ) ≤
          ENNReal.ofReal (C*s/A^2)

def tailsType : Prop := ForKernels fun {M g} V a b q u =>
  ∃ δ : ℝ, 0 < δ ∧ δ ≤ b-a ∧ ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 < A ∧
    ∀ ε : ℝ, 0 < ε → ε^2 ≤ δ →
      (∫⁻ x in {x | ENNReal.ofReal (A*ε) < distance (g b) q x},
        ENNReal.ofReal |u (b-ε^2) x * Real.log (ε^M.dim * u (b-ε^2) x)|
        ∂(V (b-ε^2)).measure.μ) ≤ ENNReal.ofReal η

def pairingType : Prop := ForKernels fun {M g} V a b q u =>
  ∀ h, Forward g a b h → ∀ t ∈ Ico a b, test V u (h t) t = h b q

def limitType : Prop := ForKernels fun {M g} V a b q u =>
  ∀ h, Forward g a b h → Tendsto (weighted V b q u h) (𝓝[>] 0) (𝓝 0)

end IndexGeometry.GEO12.TerminalEntropy
