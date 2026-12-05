import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.ProductFourierInversion
import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.TensorPlancherel
import Batteries.Tactic.OpenPrivate

/-! Uniqueness of product Plancherel and continuous Fourier inversion for
the elementary abelian products. -/

open MeasureTheory MeasureTheory.Measure Filter
open scoped ComplexConjugate ENNReal

namespace AN06.Groups

open Specs.AN06.Groups (ElementaryFactor ElementaryProductFourierExtends
  elementaryProductFourierIntegral)
open private Compatible Compatible.adjoint adjointKernel transform integrableL2
  dense_integrableL2 factorKernel productKernel
  measurable_productKernel norm_productKernel from MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.TensorPlancherel

attribute [local instance] TensorPlancherel.primalSigmaFinite TensorPlancherel.dualSigmaFinite
  TensorPlancherel.factorSecondCountable

/-- The positive-phase Fourier integral using the prescribed dual measure. -/
noncomputable abbrev elementaryProductFourierInverseIntegral :=
  @Specs.AN06.Groups.elementaryProductFourierInverseIntegral

section

variable {ι : Type*} [Fintype ι] (m : ι → ElementaryFactor)

local notation "μₚ[" m "]" => Measure.pi (fun i => ElementaryFactor.primalMeasure (m i))
local notation "νₚ[" m "]" => Measure.pi (fun i => ElementaryFactor.dualMeasure (m i))

private theorem unitary_unique
    {U V : Lp ℂ 2 μₚ[m] ≃ₗᵢ[ℂ] Lp ℂ 2 νₚ[m]}
    (hU : ElementaryProductFourierExtends m U) (hV : ElementaryProductFourierExtends m V) :
    V = U := by
  have h : (V : Lp ℂ 2 μₚ[m] → Lp ℂ 2 νₚ[m]) = U := by
    apply Continuous.ext_on (dense_integrableL2 μₚ[m]) V.continuous U.continuous
    rintro _ ⟨⟨f, hf⟩, rfl⟩
    have hmem := Lp.memLp f
    have hVf := hV _ hmem hf
    have hUf := hU _ hmem hf
    rw [Lp.toLp_coeFn] at hVf hUf
    exact Lp.ext (hVf.trans hUf.symm)
  ext f : 1
  exact congrFun h f

/-- The adjoint of the negative-phase kernel is the positive-phase kernel. -/
private theorem adjointKernel_apply (t : (∀ i, (m i).dual.Carrier)) (x : (∀ i, (m i).Carrier)) :
    adjointKernel (productKernel m) (t, x) = ∏ i, ((m i).character (t i) (x i) : ℂ) := by
  simp [adjointKernel, productKernel, factorKernel, map_prod]

private theorem inverseIntegral_continuous {g : (∀ i, (m i).dual.Carrier) → ℂ} (hg : Integrable g νₚ[m]) :
    Continuous (elementaryProductFourierInverseIntegral m g) := by
  have hmeas (x : (∀ i, (m i).Carrier)) :
      Measurable (fun t : (∀ i, (m i).dual.Carrier) => ∏ i, ((m i).character (t i) (x i) : ℂ)) := by
    simp_rw [← adjointKernel_apply m]
    exact Complex.continuous_conj.measurable.comp
      ((measurable_productKernel m).comp (measurable_const.prodMk measurable_id :
        Measurable (fun t : (∀ i, (m i).dual.Carrier) => (x, t))))
  unfold elementaryProductFourierInverseIntegral Specs.AN06.Groups.elementaryProductFourierInverseIntegral
  apply continuous_of_dominated (bound := fun t => ‖g t‖)
  · exact fun x => hg.aestronglyMeasurable.mul (hmeas x).aestronglyMeasurable
  · exact fun x => ae_of_all _ fun t => by simp [norm_prod]
  · exact hg.norm
  · refine ae_of_all _ fun t => continuous_const.mul ?_
    exact continuous_finsetProd _ fun i _ =>
      (continuous_subtype_val.comp ((m i).character (t i)).continuous).comp
        (continuous_apply i)

private theorem factor_openPos (k : ElementaryFactor) : IsOpenPosMeasure k.primalMeasure := by
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  cases k with
  | real => exact inferInstanceAs (IsOpenPosMeasure (volume : Measure ℝ))
  | circle => exact inferInstanceAs (IsOpenPosMeasure (AddCircle.haarAddCircle (T := (1 : ℝ))))
  | lattice => exact ⟨fun _ _ h => count_ne_zero h⟩
  | cyclic N h =>
    let : IsOpenPosMeasure (count : Measure (ZMod N)) := ⟨fun _ _ hs => count_ne_zero hs⟩
    exact isOpenPosMeasure_smul (count : Measure (ZMod N))
      (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top N))

/-- The elementary product Fourier transform has a unique unitary extension.
Its inverse agrees with the continuous inverse integral when the transform
is integrable. -/
theorem elementaryProductFourierInversion :
    Specs.AN06.Groups.elementaryProductFourierInversionProp := by
  intro ι _ m
  obtain ⟨U, hU⟩ := elementaryProductPlancherel m
  refine ⟨U, hU, fun V hV => unitary_unique m hU hV,
    U.symm_apply_apply, U.apply_symm_apply, ?_⟩
  intro f hf hfi hgi
  let g := elementaryProductFourierIntegral m f
  have hforward : (U (hf.toLp f) : (∀ i, (m i).dual.Carrier) → ℂ) =ᵐ[νₚ[m]] g := hU f hf hfi
  have hg : MemLp g 2 νₚ[m] := (Lp.memLp (U (hf.toLp f))).ae_eq hforward
  have hglp : hg.toLp g = U (hf.toLp f) :=
    Lp.ext (hg.coeFn_toLp.trans hforward.symm)
  have hcompat : Compatible μₚ[m] νₚ[m] (productKernel m) U := hU
  have hinv : (U.symm (hg.toLp g) : (∀ i, (m i).Carrier) → ℂ) =ᵐ[μₚ[m]]
      elementaryProductFourierInverseIntegral m g := by
    have hadjoint := Compatible.adjoint (measurable_productKernel m) (norm_productKernel m)
      hcompat g hg hgi
    change _ =ᵐ[μₚ[m]] transform νₚ[m] (adjointKernel (productKernel m)) g at hadjoint
    refine hadjoint.trans (ae_of_all _ fun x => ?_)
    unfold transform elementaryProductFourierInverseIntegral
      Specs.AN06.Groups.elementaryProductFourierInverseIntegral
    simp_rw [adjointKernel_apply m]
  rw [hglp] at hinv
  have hF := inverseIntegral_continuous m hgi
  have hrep : elementaryProductFourierInverseIntegral m g =ᵐ[μₚ[m]] f := by
    refine hinv.symm.trans ?_
    rw [U.symm_apply_apply]
    exact hf.coeFn_toLp
  refine ⟨hF, hinv, hrep, ?_⟩
  intro G hG hGrep
  let (i : ι) : IsOpenPosMeasure (m i).primalMeasure := factor_openPos (m i)
  exact eq_of_ae_eq (hGrep.trans hrep.symm) hG hF

end

end AN06.Groups
