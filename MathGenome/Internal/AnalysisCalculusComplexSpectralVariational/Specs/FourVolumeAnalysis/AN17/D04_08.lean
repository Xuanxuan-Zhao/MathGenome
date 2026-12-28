import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.MaximumExpansion
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Order.LocalExtr

namespace FourVolumeAnalysis.AN17.Specs

def maxStationarity : Prop :=
  ∀ {n k : ℕ} {ι : Type*} [Finite ι] [Nonempty ι]
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    {x : EuclideanSpace ℝ (Fin n)},
    IsOpen U → x ∈ U → (∀ i, ContDiffOn ℝ 1 (f i) U) →
    ContDiffOn ℝ 1 G U → G x = 0 →
    IsLocalMinOn (familyMax f) {y | y ∈ U ∧ G y = 0} x →
    Function.Surjective (fderiv ℝ G x) →
    letI := Fintype.ofFinite {i // f i x = familyMax f x}
    ∃ (l : EuclideanSpace ℝ (Fin k)) (w : {i // f i x = familyMax f x} → ℝ),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i • gradient (f i.val) x) = (fderiv ℝ G x).adjoint l

end FourVolumeAnalysis.AN17.Specs
