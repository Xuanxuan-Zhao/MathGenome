import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.Diffeomorphism

noncomputable section
open D04
namespace FourVolumeAnalysis.AN02

variable {n : ℕ} {U V : Set (E n)}

def IsC1Diffeomorphism (U V : Set (E n)) (p : OpenPartialHomeomorph (E n) (E n)) : Prop :=
  p.source = U ∧ p.target = V ∧ ContDiffOn ℝ 1 p U ∧ ContDiffOn ℝ 1 p.symm V

def absJacobian (φ : E n → E n) (x : E n) : ℝ := |(fderiv ℝ φ x).det|

theorem diffeomorphism_data (p : OpenPartialHomeomorph (E n) (E n))
    (hp : IsC1Diffeomorphism U V p) :
    IsOpen U ∧ IsOpen V ∧ ContDiffOn ℝ 1 p U ∧ ContDiffOn ℝ 1 p.symm V ∧
      ∃ e : U ≃ₜ V, (∀ x : U, p x = e x) ∧ (∀ y : V, p.symm y = e.symm y) := by
  obtain ⟨rfl, rfl, hf, hg⟩ := hp
  exact ⟨p.open_source, p.open_target, hf, hg, p.toHomeomorphSourceTarget,
    fun _ => rfl, fun _ => rfl⟩

theorem diffeomorphism_of_data (e : U ≃ₜ V) (φ ψ : E n → E n)
    (hU : IsOpen U) (hV : IsOpen V) (hf : ContDiffOn ℝ 1 φ U) (hg : ContDiffOn ℝ 1 ψ V)
    (he : ∀ x : U, φ x = e x) (hi : ∀ y : V, ψ y = e.symm y) :
    ∃ p : OpenPartialHomeomorph (E n) (E n),
      IsC1Diffeomorphism U V p ∧ ⇑p = φ ∧ ⇑p.symm = ψ := by
  let p : OpenPartialHomeomorph (E n) (E n) :=
    { toFun := φ
      invFun := ψ
      source := U
      target := V
      map_source' := by
        intro x hx
        exact (he ⟨x, hx⟩).symm ▸ (e ⟨x, hx⟩).property
      map_target' := by
        intro y hy
        exact (hi ⟨y, hy⟩).symm ▸ (e.symm ⟨y, hy⟩).property
      left_inv' := by
        intro x hx
        change ψ (φ (⟨x, hx⟩ : U)) = x
        rw [he, hi, e.symm_apply_apply]
      right_inv' := by
        intro y hy
        change φ (ψ (⟨y, hy⟩ : V)) = y
        rw [hi, he, e.apply_symm_apply]
      continuousOn_toFun := hf.continuousOn
      continuousOn_invFun := hg.continuousOn
      open_source := hU
      open_target := hV }
  exact ⟨p, ⟨rfl, rfl, hf, hg⟩, rfl, rfl⟩

theorem absJacobian_eq (φ : E n → E n) (x : E n) :
    absJacobian φ x = |(D04.jacobian φ x).det| := by
  exact congrArg (fun t : ℝ => |t|)
    (LinearMap.det_toMatrix (D04.standardBasis n) (fderiv ℝ φ x).toLinearMap).symm

end FourVolumeAnalysis.AN02
