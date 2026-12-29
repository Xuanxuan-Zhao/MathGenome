import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.ManifoldData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SobolevCore
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
open MeasureTheory
namespace JointExpansions.AN19.ClosedDuality
open SobolevCore
variable {n r : ℕ} {A : SmoothAtlas n} [CompactSpace A.Base] {B : FrameBundle A r}
  {s : ℝ}

abbrev Ambient (L : FiniteLocalization A) (r : ℕ) :=
  PiLp 2 (fun _ : Fin L.count × Fin r => Hilbert n)

def coords (L : FiniteLocalization A) (u : ClosedSobolev B s) : Ambient L r :=
  WithLp.toLp 2 fun i => factor n •
    (u.property (L.idx i.1) i.2 (L.cut i.1)).toLp
      (sobolevWeight s (localizedFourier (u.val.val (L.idx i.1) i.2) (L.cut i.1)))

def SmoothMember (u : ClosedSobolev B s) : Prop :=
  ∃ f, SmoothSection f ∧ RepresentsSection f u.val

def Expected.localization : Prop :=
  ∀ {n : ℕ} (A : SmoothAtlas n) [CompactSpace A.Base], Nonempty (FiniteLocalization A)

def Expected.norm : Prop :=
  ∀ {n r : ℕ} {A : SmoothAtlas n} [CompactSpace A.Base] {B : FrameBundle A r}
    {s : ℝ} (L : FiniteLocalization A) (u : ClosedSobolev B s),
    ‖coords L u‖ = closedSobolevNorm L u

def Expected.complete : Prop :=
  ∀ {n r : ℕ} {A : SmoothAtlas n} [CompactSpace A.Base] (B : FrameBundle A r)
    (s : ℝ) (L : FiniteLocalization A),
    Function.Injective (coords (B := B) (s := s) L) ∧
    ∃ V : Submodule ℂ (Ambient L r), IsClosed (V : Set (Ambient L r)) ∧
      (V : Set (Ambient L r)) = Set.range (coords (B := B) (s := s) L)

def Expected.density : Prop :=
  ∀ {n r : ℕ} {A : SmoothAtlas n} [CompactSpace A.Base] (B : FrameBundle A r)
    (s : ℝ) (L : FiniteLocalization A),
    (∀ f : BundleSection B, SmoothSection f → ∃ u : ClosedSobolev B s,
      RepresentsSection f u.val) ∧
    ∀ (u : ClosedSobolev B s) (ε : ℝ), 0 < ε → ∃ v : ClosedSobolev B s,
      SmoothMember v ∧ ‖coords L u - coords L v‖ < ε

/-- Riesz coordinates on the closed range. The inner product below sums local
weighted Fourier pairings and is complex linear in the section u. -/
def Expected.duality : Prop :=
  ∀ {n r : ℕ} {A : SmoothAtlas n} [CompactSpace A.Base] {B : FrameBundle A r}
    (G : HermitianMetric B) (μ : PositiveDensity A) (s : ℝ) (L : FiniteLocalization A),
    ∃ D : ClosedSobolev B (-s) ≃ ↥(Set.range (coords (B := B) (s := s) L)),
      (∃ C : ℝ, 0 < C ∧ ∀ v, ‖(D v).val‖ ≤ C * closedSobolevNorm L v ∧
        closedSobolevNorm L v ≤ C * ‖(D v).val‖) ∧
      (∀ (v w z : ClosedSobolev B (-s)) (a : ℂ), coords L z = coords L v + a • coords L w →
        (D z).val = (D v).val + (a : ℂ) • (D w).val) ∧
      ∀ (u : ClosedSobolev B s) (v : ClosedSobolev B (-s)) f g, SmoothSection f → SmoothSection g →
        RepresentsSection f u.val → RepresentsSection g v.val →
        inner ℂ (D v).val (coords L u) = hermitianPairing L G μ f g

end JointExpansions.AN19.ClosedDuality
