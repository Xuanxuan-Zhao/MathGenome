import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.KernelFlux
noncomputable section
open MeasureTheory
namespace FourVolumes.AN05

/-- Top density of ∂̄f ∧ M_z, expanding ∂̄f in the d z̄ basis. -/
def bmBulk {n : ℕ} (f : Cn n → ℂ) (z x : Cn n) : ℂ :=
  topEvaluation (∑ j, partialZBar j f x •
    leftWedge (dzBar j) (fun A B => bmKernel z A B x))

def Expected.bochnerMartinelli : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ {G : Set (Cn n)} {A : BoundaryAtlas n},
    IsDomain G → Bornology.IsBounded G → IsOutwardAtlas G A →
    ∀ f : Cn n → ℂ, C1UpToClosure G f → ∀ z ∈ G,
      IntegrableOn (bmBulk f z) G (lebesgueVolume n) ∧
      (∀ i, IntegrableOn (facePullback (A.face i) (fun I J x => f x * bmKernel z I J x))
        (A.face i).source) ∧
      f z = boundaryIntegral A (fun I J x => f x * bmKernel z I J x) -
        ∫ x in G, bmBulk f z x ∂lebesgueVolume n
end FourVolumes.AN05
