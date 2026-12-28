import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D01_QC_DEF

noncomputable section
namespace FourVolumeAnalysis.AN17.PolyconvexSpecs

def convex_isPolyconvex : Prop :=
  ∀ {m n : ℕ} [NeZero m] [NeZero n] (f : Gradient m n → ℝ),
    ConvexOn ℝ Set.univ f → QCSpecs.polyconvexValue f

def polyconvex_isQuasiconvex : Prop :=
  ∀ {m n : ℕ} [NeZero m] [NeZero n] (f : Gradient m n → ℝ),
    QCSpecs.polyconvexValue f → QCSpecs.quasiconvexValue f

def exampleEnergy (A : Gradient 2 2) : ℝ :=
  ‖A‖ ^ 4 + ((Matrix.of (fun i j : Fin 2 => A (i,j))).det - 1) ^ 2

def quasiconvex_not_convex : Prop :=
  QCSpecs.quasiconvexValue exampleEnergy ∧ ¬ ConvexOn ℝ Set.univ exampleEnergy

end FourVolumeAnalysis.AN17.PolyconvexSpecs
