import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Sobolev
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

noncomputable section
open MeasureTheory TopologicalSpace VariationalNotes.Sobolev Set Filter
open scoped Topology InnerProductSpace
namespace FourVolumeAnalysis.AN17.Laminate

abbrev Rotation (n : ℕ) := Domain n ≃ₗᵢ[ℝ] Domain n
variable {n : ℕ}

def radius (e : Rotation n) (x : Domain n) := ‖WithLp.ofLp (e x)‖

def cube (e : Rotation n) (δ : ℝ) : Opens (Domain n) :=
  ⟨{x | radius e x < 1/2 - δ}, isOpen_lt (by unfold radius; fun_prop) continuous_const⟩

def wave (θ t : ℝ) := max ((θ - 1) * Int.fract t) (θ * (Int.fract t - 1))

def cutoff (e : Rotation n) (δ : ℝ) (x : Domain n) :=
  max 0 (min 1 ((2 / δ) * (1/2 - δ/2 - radius e x)))

def phase (θ : ℝ) := {t : ℝ | Int.fract t ∈ Ioo 0 θ}

def Spec : Prop :=
  ∀ {n m : ℕ} [NeZero n] [NeZero m] (p : Exponent), 1 < p.real →
  ∀ (A B : Gradient m n) (a : VariationalNotes.Sobolev.Vector m) (ν : Domain n),
  ‖ν‖ = 1 → (∀ i j, B (i,j) - A (i,j) = a i * ν j) →
  ∀ θ : ℝ, 0 < θ → θ < 1 →
  let Z := θ • A + (1 - θ) • B
  ∃ (e : Rotation n) (C : ℝ), (∀ x, e x 0 = ⟪ν,x⟫_ℝ) ∧
    volume.real (cube e 0 : Set (Domain n)) = 1 ∧
    ∀ δ : ℝ, 0 < δ → δ < 1/4 →
    let U := cube e 0
    let V : Set (Domain n) := cube e δ
    let S := fun k : ℝ => V ∩ {x | k * ⟪ν,x⟫_ℝ ∈ phase θ}
    volume.real V = (1 - 2 * δ)^n ∧
    volume.real ((U : Set (Domain n)) \ V) ≤ 2 * n * δ ∧
    Tendsto (fun k => volume.real (S k)) atTop (𝓝 (θ * volume.real V)) ∧
    Tendsto (fun k => volume.real (V \ S k)) atTop (𝓝 ((1 - θ) * volume.real V)) ∧
    ∀ k : ℝ, 1 ≤ k * δ →
    ∃ u : W1p U m p, u ∈ zeroSubmodule U m p ∧
      ∀ᵐ x ∂domainMeasure U,
        value U m p u x = (cutoff e δ x * (k⁻¹ * wave θ (k * ⟪ν,x⟫_ℝ))) • a ∧
        ‖Z + gradient U m p u x‖ ≤ C ∧
        (x ∈ V → (x ∈ S k → Z + gradient U m p u x = A) ∧
          (x ∉ S k → Z + gradient U m p u x = B))

end FourVolumeAnalysis.AN17.Laminate
