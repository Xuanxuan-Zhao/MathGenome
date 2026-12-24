import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CDepthDef

noncomputable section

open Filter Set
open scoped ENNReal Topology YeChenExp

namespace Specs.YeChenExp.CLogStep

open CDepthDef

/-- The finite numerical depth at a mark of nonzero disk radius. -/
def depthScale (φ : ℕ → ℂ → ℂ) (H : ℕ → ℝ) (z : ℕ → ℂ) (n : ℕ) : ℝ :=
  H n / (2 * Real.pi) * depthDelta (φ n) (z n)

/-- The logarithmic chart read in the disk coordinate centered at the mark. -/
def logarithmicCayley (φ : ℂ → ℂ) (z V : ℂ) : ℂ :=
  let ρ : ℂ := (depthRadius φ z : ℂ)
  let e := Complex.exp (-(depthDelta φ z : ℂ) * V)
  (ρ - e) / (1 - ρ * e)

/-- The cutoff required of an available return at the prescribed limiting depth. -/
def LogRotation (l : Filter ℕ) (D : ℕ → Set ℂ) (φ : ℕ → ℂ → ℂ) (H : ℕ → ℝ)
    (f : ℂ → ℂ) (σ : ℤ) (u : ℕ → ℕ) (β : ℕ → ℝ) (κ : ℝ≥0∞) : Prop :=
  if κ = ∞ then
    ∃ b₀ > 0, DepthRotationAt l D φ H f σ u β b₀
  else ∀ b₀ > 0, DepthRotationAt l D φ H f σ u β b₀

/-- Holomorphic local lifts on compact subsets of the right half-plane. -/
def LogLift (l : Filter ℕ) (f : ℂ → ℂ) (u : ℕ → ℕ) (Λ L : ℕ → ℂ → ℂ) : Prop :=
  ∀ ⦃K : Set ℂ⦄, IsCompact K → K ⊆ depthHalfPlane →
    ∀ᶠ n in l, ∀ V ∈ K, L n V ∈ depthHalfPlane ∧
      DifferentiableAt ℂ (L n) V ∧ (f^[u n]) (Λ n V) = Λ n (L n V)

def logarithmic_normalization_type : Prop :=
  ∀ {l : Filter ℕ} {D : ℕ → Set ℂ} {φ inv : ℕ → ℂ → ℂ}
    {H : ℕ → ℝ} {z : ℕ → ℂ},
    DepthDiskFamily l D φ inv H → (∀ᶠ n in l, z n ∈ D n) →
    Tendsto (fun n => depthRadius (φ n) (z n)) l (𝓝 1) →
    (∀ᶠ n in l, 0 < depthRadius (φ n) (z n) ∧
      markedDepth D φ H z n = ENNReal.ofReal (depthScale φ H z n) ∧
      ∀ V ∈ depthHalfPlane,
        let C := logarithmicCayley (φ n) (z n) V
        C ∈ 𝔻 ∧ depthNormalizedChart (φ n) (inv n) (z n) C =
          depthLogChart (φ n) (inv n) (z n) V ∧
        depth (D n) (φ n) (H n) (depthLogChart (φ n) (inv n) (z n) V) =
          ENNReal.ofReal (depthScale φ H z n * V.re)) ∧
    ∀ ⦃K : Set ℂ⦄, IsCompact K → K ⊆ depthHalfPlane →
      TendstoUniformlyOn (fun n => logarithmicCayley (φ n) (z n)) depthCayley l K ∧
      ∀ᶠ n in l, InjOn (depthLogChart (φ n) (inv n) (z n)) K ∧
        D12Complex.HolomorphicOn depthHalfPlane (depthLogChart (φ n) (inv n) (z n))

def logarithmic_return_type : Prop :=
  ∀ {l : Filter ℕ} {D : ℕ → Set ℂ} {φ inv : ℕ → ℂ → ℂ}
    {H : ℕ → ℝ} {z : ℕ → ℂ} {f : ℂ → ℂ} {σ : ℤ} {u : ℕ → ℕ} {β : ℕ → ℝ}
    {κ : ℝ≥0∞},
    DepthDiskFamily l D φ inv H → (∀ᶠ n in l, z n ∈ D n) →
    Tendsto (fun n => depthRadius (φ n) (z n)) l (𝓝 1) →
    0 < κ → Tendsto (markedDepth D φ H z) l (𝓝 κ) →
    Differentiable ℂ f → LogRotation l D φ H f σ u β κ →
    ∃ L : ℕ → ℂ → ℂ,
      LogLift l f u (fun n => depthLogChart (φ n) (inv n) (z n)) L ∧
      ∀ ⦃K : Set ℂ⦄, IsCompact K → K ⊆ depthHalfPlane →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l, ∀ V ∈ K,
          depthScale φ H z n *
            ‖L n V - (V + Complex.I * ((σ : ℝ) * β n / depthScale φ H z n : ℝ))‖ ≤ ε

def logarithmic_iterates_type : Prop :=
  ∀ {l : Filter ℕ} {D : ℕ → Set ℂ} {φ inv : ℕ → ℂ → ℂ}
    {H : ℕ → ℝ} {z : ℕ → ℂ} {f : ℂ → ℂ} {σ : ℤ} {p q : ℕ → ℕ}
    {a b : ℕ → ℝ} {A B : ℝ} {κ : ℝ≥0∞},
    DepthDiskFamily l D φ inv H → (∀ᶠ n in l, z n ∈ D n) →
    Tendsto (fun n => depthRadius (φ n) (z n)) l (𝓝 1) →
    0 < κ → Tendsto (markedDepth D φ H z) l (𝓝 κ) →
    Differentiable ℂ f → Tendsto a l (𝓝 A) → LogRotation l D φ H f σ p a κ →
    ∀ m j : ℕ, (j ≠ 0 → Tendsto b l (𝓝 B) ∧ LogRotation l D φ H f σ q (fun n => -b n) κ) →
    ∃ L : ℕ → ℂ → ℂ,
      LogLift l f (fun n => m * p n + j * q n) (fun n => depthLogChart (φ n) (inv n) (z n)) L ∧
      ∀ ⦃K : Set ℂ⦄, IsCompact K → K ⊆ depthHalfPlane →
        TendstoUniformlyOn L
          (fun V => V + Complex.I * ((σ : ℝ) * (m * A - j * B) * (κ⁻¹).toReal : ℝ)) l K

end Specs.YeChenExp.CLogStep
