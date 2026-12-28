import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch19.LogarithmRootMonodromy

open Filter Set
open scoped Topology
namespace Specs.FourVolumeAnalysis.AN04.C03_03
open _root_.D12Complex _root_.D12Complex.LogarithmRootMonodromy

/-- The ambient set is arbitrary, in particular any disk containing a and b. -/
def pole_type : Prop :=
  ∀ (a b : ℂ), a ≠ b →
    let γ : unitInterval → ℂ := fun t => a + (t : ℝ) * (b - a)
    ∃ φ : HolomorphicGerm (γ 0),
      φ.val = ((fun z : ℂ => 1 / (z - b)) : Germ (𝓝 (γ 0)) ℂ) ∧
      ∀ Ω : Set ℂ, ¬ ∃ Φ : GermFamily γ, IsContinuation Ω γ φ Φ

def log_paths_type : Prop :=
  ∀ γ : unitInterval → ℂ, Continuous γ → (∀ t, γ t ≠ 0) →
    ∀ φ : HolomorphicGerm (γ 0), IsLogarithmGerm φ →
      ∃ Φ : GermFamily γ, IsContinuation {z : ℂ | z ≠ 0} γ φ Φ ∧
        ∀ t, IsLogarithmGerm (Φ t)

def root_paths_type : Prop :=
  ∀ n : ℕ, 0 < n → ∀ γ : unitInterval → ℂ, Continuous γ → (∀ t, γ t ≠ 0) →
    ∀ φ : HolomorphicGerm (γ 0), IsRootGerm n φ →
      ∃ Φ : GermFamily γ, IsContinuation {z : ℂ | z ≠ 0} γ φ Φ ∧
        ∀ t, IsRootGerm n (Φ t)

noncomputable def circle (t : unitInterval) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℝ))

def log_loop_type : Prop :=
  ∀ φ : HolomorphicGerm (circle 0), IsLogarithmGerm φ →
    (∃ Φ : GermFamily circle, IsContinuation {z : ℂ | z ≠ 0} circle φ Φ) ∧
    ∀ Φ : GermFamily circle, IsContinuation {z : ℂ | z ≠ 0} circle φ Φ →
      ∀ f g : ℂ → ℂ, φ.val = (f : Germ (𝓝 (circle 0)) ℂ) →
        (Φ 1).val = (g : Germ (𝓝 (circle 1)) ℂ) →
        g =ᶠ[𝓝 (circle 0)] (fun z => f z + 2 * (Real.pi : ℂ) * Complex.I)

def root_loop_type : Prop :=
  ∀ n : ℕ, 0 < n → ∀ φ : HolomorphicGerm (circle 0), IsRootGerm n φ →
    (∃ Φ : GermFamily circle, IsContinuation {z : ℂ | z ≠ 0} circle φ Φ) ∧
    ∀ Φ : GermFamily circle, IsContinuation {z : ℂ | z ≠ 0} circle φ Φ →
      ∀ f g : ℂ → ℂ, φ.val = (f : Germ (𝓝 (circle 0)) ℂ) →
        (Φ 1).val = (g : Germ (𝓝 (circle 1)) ℂ) →
        g =ᶠ[𝓝 (circle 0)] (fun z => Complex.exp (2 * (Real.pi : ℂ) * Complex.I / n) * f z)

end Specs.FourVolumeAnalysis.AN04.C03_03
