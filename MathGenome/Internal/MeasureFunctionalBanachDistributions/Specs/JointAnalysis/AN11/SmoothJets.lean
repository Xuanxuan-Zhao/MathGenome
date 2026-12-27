import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.Collars
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C05_06
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.BoundarySpaces

noncomputable section
open Set TopologicalSpace MeasureTheory P102.U4 P102.Trace
open Specs.FourierAN06.Scales
open scoped ENNReal ContDiff
namespace JointAnalysis.AN11
open Boundary Expected
namespace SmoothJets

variable {n m : ℕ} {Ω : Opens (Space (n+1))} {p : ℝ≥0∞} [Fact (1 ≤ p)]

abbrev Data (Ω : Opens (Space (n+1))) (m : ℕ) (p : ℝ≥0∞) :=
  Fin m → SurfaceLp (Ω : Set (Space (n+1))) p

abbrev SmoothAtlas (Ω : Opens (Space (n+1))) :=
  AdmissibleAtlas (Ω : Set (Space (n+1))) 1

/-- Zero smoothness uses the surface Lp norm (the last jet for p = 1). -/
def factorNorm (R : InhomogeneousResolution n) (A : SmoothAtlas Ω)
    (j : Fin m) (g : SurfaceLp (Ω : Set (Space (n+1))) p) : ℝ≥0∞ :=
  if hs : 0 < jetSmoothnessValue p j then
    surfaceBesovNorm R ⟨A.val, hs, fun _ => A.property.2 le_rfl⟩ g
  else ‖g‖ₑ

def productNorm (R : InhomogeneousResolution n) (A : SmoothAtlas Ω)
    (g : Data Ω m p) : ℝ :=
  ∑ j, (factorNorm R A j (g j)).toReal

/-- Restrictions of the fixed normal collar to open base patches. -/
def Chart (Ω : Opens (Space (n+1))) (ν : Space (n+1) → Space (n+1)) (r : ℝ)
    (e : OpenPartialHomeomorph (Space (n+1)) (Space (n+1))) : Prop :=
  ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
  ∃ B : Set (Space n), IsOpen B ∧
    e.source = {z | horizontal z ∈ B ∧ z (Fin.last n) ∈ Ioo (-r) r} ∧
    (∀ x ∈ B, e (flatPoint x) ∈ frontier (Ω : Set (Space (n+1)))) ∧
    ∀ z ∈ e.source, e z =
      Collar.segment ν (e (flatPoint (horizontal z)), z (Fin.last n))

/-- The same surface classes realize every localized flat trace, hence
also both restrictions to each overlap. Cutoffs are stationary near t = 0. -/
def Realizes (ν : Space (n+1) → Space (n+1)) (r : ℝ) (hp : p ≠ ⊤)
    (u : Sobolev ℂ Ω m p) (g : Data Ω m p) : Prop :=
  ∀ e, Chart Ω ν r e → ∀ χ : Space (n+1) → ℝ,
    ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ e.source →
    (∃ δ : ℝ, 0 < δ ∧ ∀ z : Space (n+1), |z (Fin.last n)| < δ →
      χ z = χ (flatPoint (horizontal z))) →
    ∃ v : Sobolev ℂ (halfSpace n) m p,
      (∀ᵐ z ∂volume.restrict (halfSpace n),
        sobolevUnderlying v z = χ z • sobolevUnderlying u (e z)) ∧
      ∀ (T : HalfSobolev n ℂ p →L[ℂ] BoundaryLp n ℂ p) (hT : IsFlatTrace T)
        (j : Fin m), ∀ᵐ x ∂volume,
        jetBoundBoundaryLp (flatJetValue hp T hT j v) x =
          χ (flatPoint x) • g j (e (flatPoint x))

end SmoothJets
open SmoothJets

def Expected.smoothAtlasExists : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ Ω : Opens (Space (n+1)), IsBoundedSmoothOpen (n := n) Ω →
    Nonempty (SmoothAtlas Ω)

def Expected.smoothJets : Prop :=
  ∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m → ∀ Ω : Opens (Space (n+1)),
    IsBoundedSmoothOpen (n := n) Ω → ∀ ν r, Collar.IsCollar Ω ν r →
    ∀ (R : InhomogeneousResolution n) (A : SmoothAtlas Ω)
      (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤),
    ∃ B : Submodule ℂ (Data Ω m p),
      (∀ g, g ∈ B ↔ ∀ j, factorNorm R A j (g j) < ⊤) ∧
    ∃ J : Sobolev ℂ Ω m p →ₗ[ℂ] B,
      (∀ u, Realizes ν r hp u (J u).val) ∧
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ u, productNorm R A (J u).val ≤ C * ‖u‖) ∧
    ∃ L : B → Sobolev ℂ Ω m p,
      (∀ g, J (L g) = g ∧ ‖L g‖ ≤ C * productNorm R A g.val) ∧
      (1 < p → IsLinearMap ℂ L)

end JointAnalysis.AN11
