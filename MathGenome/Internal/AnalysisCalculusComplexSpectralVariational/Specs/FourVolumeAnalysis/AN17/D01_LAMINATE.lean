import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D01_TESTS

open VariationalNotes.Sobolev (Exponent)
namespace FourVolumeAnalysis.AN17.LaminateSpecs

def quasiconvex_rankOneConvex : Prop :=
  ∀ {m n : ℕ} [NeZero m] [NeZero n] {p : Exponent} {C : ℝ} {f : Gradient m n → ℝ},
    1 < p.real → UpperSemicontinuous f → (∀ A, |f A| ≤ C * (1 + ‖A‖ ^ p.real)) →
    QCSpecs.quasiconvexValue f → QCSpecs.rankOneConvexValue f

def quasiconvex_hessian : Prop :=
  ∀ {m n : ℕ} [NeZero m] [NeZero n] {p : Exponent} {C : ℝ} {f : Gradient m n → ℝ},
    1 < p.real → UpperSemicontinuous f → (∀ A, |f A| ≤ C * (1 + ‖A‖ ^ p.real)) →
    QCSpecs.quasiconvexValue f → ContDiff ℝ 2 f →
    ∀ (A : Gradient m n) (a : State m) (ν : State n),
      0 ≤ fderiv ℝ (fderiv ℝ f) A (rankOne a ν) (rankOne a ν)

def scalar_quasiconvex_iff_convex : Prop :=
  ∀ {m n : ℕ} [NeZero m] [NeZero n] {p : Exponent} {C : ℝ} {f : Gradient m n → ℝ},
    1 < p.real → UpperSemicontinuous f → (∀ A, |f A| ≤ C * (1 + ‖A‖ ^ p.real)) →
    (m = 1 ∨ n = 1) → (QCSpecs.quasiconvexValue f ↔ ConvexOn ℝ Set.univ f)

end FourVolumeAnalysis.AN17.LaminateSpecs
