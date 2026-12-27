import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C05_01
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

noncomputable section
open Set TopologicalSpace MeasureTheory P102.U4
open scoped ContDiff ENNReal RealInnerProductSpace
namespace JointAnalysis.AN11
namespace Collar

variable {n : ℕ}

/-- The first coordinate of a normal segment is a boundary point. -/
def segment (ν : Space (n+1) → Space (n+1)) (z : Space (n+1) × ℝ) :=
  z.1 + z.2 • ν z.1

def tube (Ω : Opens (Space (n+1))) (r : ℝ) :=
  frontier (Ω : Set (Space (n+1))) ×ˢ Ioo (-r) r

/-- The chart, in Cartesian flat coordinates, uses the last coordinate for time.
The inverse on the entire image is smooth, including at time zero. -/
def HasChart (Ω : Opens (Space (n+1))) (ν : Space (n+1) → Space (n+1))
    (r : ℝ) (y : Space (n+1)) : Prop :=
  ∃ (B : Set (Space n)) (b : Space n → Space (n+1))
    (e : OpenPartialHomeomorph (Space (n+1)) (Space (n+1))),
    IsOpen B ∧ ContDiffOn ℝ ∞ b B ∧ y ∈ b '' B ∧ b '' B ⊆ frontier (Ω : Set (Space (n+1))) ∧
    (∃ V, IsOpen V ∧ b '' B = V ∩ frontier (Ω : Set (Space (n+1)))) ∧
    (∀ x ∈ B, ∀ v, inner ℝ (ν (b x)) (fderiv ℝ b x v) = 0) ∧
    e.source = {z | horizontal z ∈ B ∧ z (Fin.last n) ∈ Ioo (-r) r} ∧
    (∀ z ∈ e.source, e z = segment ν (b (horizontal z), z (Fin.last n))) ∧
    ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target

def IsCollar (Ω : Opens (Space (n+1))) (ν : Space (n+1) → Space (n+1))
    (r : ℝ) : Prop :=
  0 < r ∧ (∀ y ∈ frontier (Ω : Set (Space (n+1))), ‖ν y‖ = 1 ∧ HasChart Ω ν r y) ∧
  InjOn (segment ν) (tube Ω r) ∧
  (∀ z ∈ tube Ω r, (segment ν z ∈ Ω ↔ 0 < z.2) ∧
    (segment ν z ∉ closure (Ω : Set (Space (n+1))) ↔ z.2 < 0))

/-- A smooth cutoff with compact support inside the chart gives the edge
margin. Taking it equal to one near a smaller compact set gives pure
composition there. The output is zero outside the chart. -/
def Pullback {d : ℕ} (U V : Opens (Space d)) (f : Space d → Space d)
    (S : Set (Space d)) : Prop :=
  ∀ χ : Space d → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ S →
    ∀ (𝕜 : Type) [RCLike 𝕜] (m : ℕ), 1 ≤ m → ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ⊤ →
      ∃ T : Sobolev 𝕜 V m p →L[𝕜] Sobolev 𝕜 U m p,
        ∀ u, ∀ᵐ x ∂volume.restrict U,
          sobolevUnderlying (T u) x = χ x • sobolevUnderlying u (f x)

end Collar

open Collar
def Expected.normalCollar : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ Ω : Opens (Space (n+1)), IsBoundedSmoothOpen (n := n) Ω →
    ∃ ν r, IsCollar Ω ν r

/-- Includes any smooth subchart compatible with the two sides. -/
def Expected.collarTransport : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ Ω : Opens (Space (n+1)), IsBoundedSmoothOpen (n := n) Ω →
  ∀ e : OpenPartialHomeomorph (Space (n+1)) (Space (n+1)),
    ContDiffOn ℝ ∞ e e.source → ContDiffOn ℝ ∞ e.symm e.target →
    (∀ z ∈ e.source, e z ∈ Ω ↔ z ∈ P102.Trace.halfSpace n) →
    Pullback (P102.Trace.halfSpace n) Ω e e.source ∧
    Pullback Ω (P102.Trace.halfSpace n) e.symm e.target ∧
    Pullback ⊤ ⊤ e e.source ∧ Pullback ⊤ ⊤ e.symm e.target

end JointAnalysis.AN11
