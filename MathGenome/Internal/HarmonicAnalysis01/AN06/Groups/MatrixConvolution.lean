import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.CompactConvolution
import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.MatrixFourierData
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Convolution and involution under the compact-group matrix Fourier transform. -/

namespace AN06.Groups.MatrixConvolution

open MeasureTheory MatrixFourier

universe u

variable {G : Type u} [TopologicalSpace G] [Group G]

private theorem representation_inv (π : UnitaryDual G) (x : G) :
    (π.representation x⁻¹).val = Matrix.conjTranspose (π.representation x).val := by
  rw [map_inv]
  rfl

variable [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

local notation "μ" => compactHaarMeasure G

private noncomputable def adjointEntry (π : UnitaryDual G) (i j : Fin π.dim) :
    C(G, ℂ) :=
  ⟨fun x => (Matrix.conjTranspose (π.representation x).val) i j,
    π.representation.continuous.subtype_val.matrix_conjTranspose.matrix_elem i j⟩

/-- Convolution transforms to matrix multiplication in reversed order. -/
theorem matrixFourier_convolution {f g : G → ℂ}
    (hf : Integrable f μ) (hg : Integrable g μ) (π : UnitaryDual G) :
    matrixFourier (ConvolutionData.convolution μ f g) π =
      matrixFourier g π * matrixFourier f π := by
  ext i j
  change (∫ x, ConvolutionData.convolution μ f g x * adjointEntry π i j x ∂μ) = _
  rw [CompactConvolution.integralConvolutionFinite G π.dim f g (adjointEntry π i j)
    (fun k => adjointEntry π k j) (fun k => adjointEntry π i k) hf hg]
  · rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    exact mul_comm _ _
  · intro y z
    change (Matrix.conjTranspose (π.representation (y * z)).val) i j =
      ∑ k, adjointEntry π k j y * adjointEntry π i k z
    rw [map_mul]
    change (Matrix.conjTranspose ((π.representation y).val * (π.representation z).val)) i j = _
    rw [Matrix.conjTranspose_mul, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    exact mul_comm _ _

/-- Inversion in Haar measure and unitarity give the adjoint identity. -/
theorem matrixFourier_involution {f : G → ℂ}
    (_hf : Integrable f μ) (π : UnitaryDual G) :
    matrixFourier (ConvolutionData.involution f) π =
      Matrix.conjTranspose (matrixFourier f π) := by
  ext i j
  change (∫ x, star (f x⁻¹) * (Matrix.conjTranspose (π.representation x).val) i j ∂μ) =
    star (∫ x, f x * (Matrix.conjTranspose (π.representation x).val) j i ∂μ)
  have hp : MeasurePreserving (fun x : G => x⁻¹) μ μ :=
    Haar.compactHaar_measurePreserving_inv G
  calc
    _ = ∫ x, star (f (x⁻¹)⁻¹) *
          (Matrix.conjTranspose (π.representation x⁻¹).val) i j ∂μ :=
      (hp.integral_comp (Homeomorph.inv G).measurableEmbedding
        (fun x => star (f x⁻¹) * (Matrix.conjTranspose (π.representation x).val) i j)).symm
    _ = ∫ x, star (f x * (Matrix.conjTranspose (π.representation x).val) j i) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [inv_inv, representation_inv, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_apply, star_mul, star_star, mul_comm]
    _ = _ := integral_conj

theorem matrixFourierL1_convolution (f g : CompactL1 G) :
    ∃! h : CompactL1 G,
      ((h : G → ℂ) =ᵐ[μ] ConvolutionData.convolution μ (f : G → ℂ) (g : G → ℂ)) ∧
      ∀ π : UnitaryDual G,
        matrixFourierL1 h π = matrixFourierL1 g π * matrixFourierL1 f π := by
  obtain ⟨h, ⟨hh, _⟩, _⟩ := CompactConvolution.convolutionL1 G f g
  have hf := memLp_one_iff_integrable.mp (Lp.memLp f)
  have hg := memLp_one_iff_integrable.mp (Lp.memLp g)
  refine ⟨h, ⟨hh, fun π => ?_⟩, fun k hk => Lp.ext (hk.1.trans hh.symm)⟩
  change matrixFourier (h : G → ℂ) π =
    matrixFourier (g : G → ℂ) π * matrixFourier (f : G → ℂ) π
  rw [matrixFourier_congr_ae hh]
  exact matrixFourier_convolution hf hg π

theorem matrixFourierL1_involution (f : CompactL1 G) :
    ∃! h : CompactL1 G,
      ((h : G → ℂ) =ᵐ[μ] ConvolutionData.involution (f : G → ℂ)) ∧
      ∀ π : UnitaryDual G,
        matrixFourierL1 h π = Matrix.conjTranspose (matrixFourierL1 f π) := by
  have hf := memLp_one_iff_integrable.mp (Lp.memLp f)
  have hi := (CompactConvolution.involutionIntegrable G (f : G → ℂ) hf).1
  have hm := memLp_one_iff_integrable.mpr hi
  let h : CompactL1 G := hm.toLp (ConvolutionData.involution (f : G → ℂ))
  have hh : (h : G → ℂ) =ᵐ[μ] ConvolutionData.involution (f : G → ℂ) := hm.coeFn_toLp
  refine ⟨h, ⟨hh, fun π => ?_⟩, fun k hk => Lp.ext (hk.1.trans hh.symm)⟩
  change matrixFourier (h : G → ℂ) π = Matrix.conjTranspose (matrixFourier (f : G → ℂ) π)
  rw [matrixFourier_congr_ae hh]
  exact matrixFourier_involution hf π

end AN06.Groups.MatrixConvolution
