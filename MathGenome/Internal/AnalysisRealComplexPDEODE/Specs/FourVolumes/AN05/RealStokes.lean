import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Boundary

noncomputable section
open MeasureTheory
namespace FourVolumes.AN05.RealStokes

/-- All degrees are allowed. Evaluation selects the degree 2n-1 component. -/
def Expected.stokes : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ {G : Set (Cn n)} {A : BoundaryAtlas n},
    IsOpen G → Bornology.IsBounded G → IsOutwardAtlas G A →
    ∀ α : FunctionForm n, FormUpToClosure 1 G α →
    let d := fun z => topEvaluation (fun I J => formD α I J z)
    IntegrableOn d G (lebesgueVolume n) ∧
    (∀ i, IntegrableOn (facePullback (A.face i) α) (A.face i).source) ∧
    (∫ z in G, d z ∂lebesgueVolume n) = boundaryIntegral A α

/-- Real trace in paired coordinates. Flux is the outward oriented
volume determinant with the field in the first slot. -/
def Expected.divergence : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ {G : Set (Cn n)} {A : BoundaryAtlas n},
    IsOpen G → Bornology.IsBounded G → IsOutwardAtlas G A →
    ∀ X : Cn n → Cn n, C1UpToClosure G X →
    let d := fun z => ∑ j : Fin n,
      ((fderiv ℝ X z (Pi.single j 1) j).re +
       (fderiv ℝ X z (Pi.single j Complex.I) j).im)
    let flux := fun (F : BoundaryFace n) (t : FaceSpace n) =>
      (evalForm (volumeForm n) (Fin.cons (X (F.param t)) (faceFrame F t))).re
    IntegrableOn d G (lebesgueVolume n) ∧
    (∀ i, IntegrableOn (flux (A.face i)) (A.face i).source) ∧
    (∫ z in G, d z ∂lebesgueVolume n) =
      ∑ i, ∫ t in (A.face i).source, flux (A.face i) t

end FourVolumes.AN05.RealStokes
