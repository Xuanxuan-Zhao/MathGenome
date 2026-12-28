import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BDetDiagonal

namespace JointTopology.Characteristic.DetDiagonal

theorem change {n : ℕ} (T U : DiskSpec.E n ≃ₗ[ℝ] (Fin n → ℝ))
    (g : DiskSpec.E n ≃ₗ[ℝ] DiskSpec.E n)
    (b : (Fin n → ℝ) ≃ₗ[ℝ] DiskSpec.E n) (a : Fin n → ℝ)
    (h : ∀ v j, U (g v) j = a j * T v j) :
    (∏ j, a j) * (LinearEquiv.det (b.trans T)).val =
      (LinearEquiv.det (b.trans U)).val * (LinearEquiv.det g).val := by
  let f : Fin n → ℝ →ₗ[ℝ] ℝ := fun j => a j • LinearMap.id
  let D : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    LinearMap.pi fun j => (f j).comp (LinearMap.proj j)
  have hd : D.det = ∏ j, a j := by
    unfold D
    rw [LinearMap.det_pi f]
    simp [f]
  -- Express the frame change on the same coordinate space as D.
  let G := (b.trans g).trans b.symm
  have hg : LinearEquiv.det G = LinearEquiv.det g :=
    LinearEquiv.det_conj g b.symm
  have he : D.comp (b.trans T).toLinearMap =
      (b.trans U).toLinearMap.comp G.toLinearMap := by
    apply LinearMap.ext
    intro x
    funext j
    change a j * T (b x) j = U (b (b.symm (g (b x)))) j
    rw [b.apply_symm_apply, h]
  rw [← hd, ← hg, LinearEquiv.coe_det, LinearEquiv.coe_det, LinearEquiv.coe_det,
    ← LinearMap.det_comp, he, LinearMap.det_comp]

end JointTopology.Characteristic.DetDiagonal
