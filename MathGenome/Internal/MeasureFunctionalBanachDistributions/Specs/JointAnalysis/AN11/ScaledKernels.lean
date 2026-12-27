import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.D02_01

noncomputable section
open Filter MeasureTheory
open scoped Topology
open P102.Specs.U3 (Euclidean Test WeakTempered)
open AN06.Fourier (schwartzFourier)
open AN06.Fourier.Tempered (fourier)
namespace Specs.JointAnalysis.AN11.ScaledKernels
open Diagonal
variable {d : ℕ}

def kernel (m : Symbol d) : Test d :=
  (schwartzFourier d).symm (m.property.2.toSchwartzMap m.property.1)

def transposeFilter (m : Symbol d) (φ : Test d) : Test d :=
  schwartzFourier d (SchwartzMap.smulLeftCLM ℂ m.val ((schwartzFourier d).symm φ))

/-- Support containment via annihilation of tests vanishing near the set. -/
def Supported (u : WeakTempered d) (S : Set (Euclidean d)) : Prop :=
  ∀ φ : Test d, (∀ x ∈ S, ∀ᶠ y in 𝓝 x, φ y = 0) → fourier d u φ = 0

def product (m n : Symbol d) : Symbol d :=
  ⟨m.val * n.val, m.property.1.mul n.property.1, m.property.2.mul_right⟩

def scalingType : Prop := ∀ {d : ℕ} (a : Axis d) (j : ℕ) (m : Symbol d) (x : Euclidean d),
  kernel (rescale a j m) x = (((2 : ℝ)^j) ^ Q a : ℝ) • kernel m (dilation a (2^j) x)

def actionType : Prop := ∀ {d : ℕ} (φ : ℕ → Symbol d) (u : WeakTempered d) (j : ℕ),
  (∃ h : (blockFun φ u j).HasTemperateGrowth,
    AN06.Fourier.Tempered.regularFunction h = block φ j u) ∧
  (∀ η : Test d, block φ j u η = u (transposeFilter (φ j) η)) ∧
  ∀ x, ∃ ψ : Test d, (∀ y, ψ y = kernel (φ j) (x-y)) ∧ blockFun φ u j x = u ψ

def reproduceType : Prop := ∀ {d : ℕ} [NeZero d] {a : Axis d}, Valid a →
  ∀ (C : ℝ) (j : ℕ) (m : Symbol d),
  (∀ x, rho a x ≤ C → ∀ᶠ y in 𝓝 x, m.val y = 1) →
  ∀ u, Supported u {x | rho a x ≤ C * 2^j} →
    AN06.Fourier.Tempered.multiplier (rescale a j m).val u = u

def cutoffType : Prop := ∀ {d : ℕ} {a : Axis d}, Valid a → ∀ C : ℝ,
  ∃ m : Symbol d, ∀ x, rho a x ≤ C → ∀ᶠ y in 𝓝 x, m.val y = 1

def uniformType : Prop := ∀ {d : ℕ} (a : Axis d) (m n : Symbol d) (B : ℕ)
  (p : Seminorm ℂ (Test d)), ∃ C : ℝ, ∀ j k : ℕ, j - k + (k - j) ≤ B →
    ∃ L : Test d, p L ≤ C ∧ ∀ x,
      kernel (product (rescale a j m) (rescale a k n)) x =
        (((2 : ℝ)^j) ^ Q a : ℝ) • L (dilation a (2^j) x)

def rapidType : Prop := ∀ {d : ℕ} {a : Axis d}, Valid a →
  ∀ m : Symbol d, (∀ᶠ x in 𝓝 0, m.val x = 0) →
  ∀ (p : Seminorm ℂ (Test d)), Continuous p → ∀ N : ℕ,
  ∃ q : Seminorm ℂ (Test d), Continuous q ∧ ∀ (j : ℕ) (φ : Test d),
    p (transposeFilter (rescale a j m) φ) ≤ (((2 : ℝ)^j)^N)⁻¹ * q φ

end Specs.JointAnalysis.AN11.ScaledKernels
