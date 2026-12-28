import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.IteratedOperators
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.D02_06
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Comp

noncomputable section

namespace FourVolumeAnalysis.AN02.IteratedOperators

variable (P Y : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem complete [CompleteSpace Y] (j : ℕ) : CompleteSpace (Operators P Y j) := by
  induction j with
  | zero => exact ‹CompleteSpace Y›
  | succ j ih =>
    let := ih
    exact D02_06.operator_complete (P := P) (Y := Operators P Y j)

private def postcompose {B C : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] (e : B ≃ₗᵢ[ℝ] C) :
    (P →L[ℝ] B) ≃ₗᵢ[ℝ] (P →L[ℝ] C) where
  toLinearEquiv := ((ContinuousLinearEquiv.refl ℝ P).arrowCongr
    e.toContinuousLinearEquiv).toLinearEquiv
  norm_map' f := e.toLinearIsometry.norm_toContinuousLinearMap_comp (g := f)

def curryAll : Identification P Y :=
  Nat.rec (motive := fun j => (P [×j]→L[ℝ] Y) ≃ₗᵢ[ℝ] Operators P Y j)
    (continuousMultilinearCurryFin0 ℝ P Y)
    (fun j e => (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => P) Y).trans
      (postcompose P e))

theorem identification.{u} [CompleteSpace Y] :
    ∃ e : Identification P Y, Compatible.{u} P Y e := by
  refine ⟨curryAll P Y, fun _ => rfl, fun _ _ _ => rfl, ?_, ?_⟩
  · intro j f x hd
    let L := (curryAll P Y j).toLinearIsometry.toContinuousLinearMap
    change HasFDerivAt (L ∘ iteratedFDeriv ℝ j f)
      (L.comp (iteratedFDeriv ℝ (j+1) f x).curryLeft) x
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    let E := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => P) Y
    have he := E.apply_symm_apply (fderiv ℝ (iteratedFDeriv ℝ j f) x)
    change HasFDerivAt (L ∘ iteratedFDeriv ℝ j f) (L.comp (E (E.symm (fderiv ℝ (iteratedFDeriv ℝ j f) x)))) x
    rw [he]
    exact L.hasFDerivAt.comp x hd.hasFDerivAt
  · intro j S _ μ g hg
    let := complete P Y j
    exact D02_06.map_integral μ g (curryAll P Y j).toLinearIsometry.toContinuousLinearMap hg

end FourVolumeAnalysis.AN02.IteratedOperators
