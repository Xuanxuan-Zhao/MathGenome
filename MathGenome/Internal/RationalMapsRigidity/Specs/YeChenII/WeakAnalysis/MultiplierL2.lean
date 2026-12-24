import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Change
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.Mollify
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.Fourier.Plancherel

noncomputable section

open MeasureTheory Filter Set
open scoped ContDiff Topology

namespace YeChenII.MultiplierL2Spec

open ExpandedFA.Fourier
open DiskSpec

abbrev PlaneL2 := Lp ℂ 2 planeArea
abbrev FrequencyL2 := L2 2
abbrev Frequency := Euclidean 2

def coordinates : ℂ ≃ₗᵢ[ℝ] Frequency := Complex.orthonormalBasisOneI.repr

def toCoordinates : PlaneL2 ≃ₗᵢ[ℂ] FrequencyL2 :=
  LinearIsometryEquiv.ofLinearIsometry
    (Lp.compMeasurePreservingₗᵢ ℂ coordinates.symm
      Complex.orthonormalBasisOneI.measurePreserving_repr_symm)
    (Lp.compMeasurePreservingₗ ℂ coordinates
      Complex.orthonormalBasisOneI.measurePreserving_repr)
    (by
      ext1 f
      change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ f) = f
      erw [← Lp.compMeasurePreserving_comp_apply]
      apply Lp.ext
      apply (Lp.coeFn_compMeasurePreserving f _).trans
      exact Eventually.of_forall fun x => by simp [Function.comp_apply])
    (by
      ext1 f
      change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ f) = f
      erw [← Lp.compMeasurePreserving_comp_apply]
      apply Lp.ext
      apply (Lp.coeFn_compMeasurePreserving f _).trans
      exact Eventually.of_forall fun x => by simp [Function.comp_apply])

def fourier : PlaneL2 ≃ₗᵢ[ℂ] FrequencyL2 :=
  toCoordinates.trans (l2Fourier 2)

def planeIntegral (f : ℂ → ℂ) (ξ : Frequency) : ℂ :=
  ∫ z, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
    ((z.re * ξ 0 + z.im * ξ 1 : ℝ) : ℂ)) * f z ∂planeArea

def dzSymbol (ξ : Frequency) : ℂ :=
  (Real.pi : ℂ) * Complex.I * ((ξ 0 : ℂ) - Complex.I * (ξ 1 : ℂ))

def dbarSymbol (ξ : Frequency) : ℂ :=
  (Real.pi : ℂ) * Complex.I * ((ξ 0 : ℂ) + Complex.I * (ξ 1 : ℂ))

def symbol (ξ : Frequency) : ℂ :=
  if ξ = 0 then 1 else dzSymbol ξ / dbarSymbol ξ

theorem dbarSymbol_ne_zero {ξ : Frequency} (hξ : ξ ≠ 0) : dbarSymbol ξ ≠ 0 := by
  intro h
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hh : (ξ 0 : ℂ) + Complex.I * (ξ 1 : ℂ) = 0 :=
    (mul_eq_zero.mp h).resolve_left (mul_ne_zero hπ hI)
  apply hξ
  have h₀ := congrArg Complex.re hh
  have h₁ := congrArg Complex.im hh
  simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] at h₀ h₁
  ext i
  fin_cases i <;> assumption

theorem norm_symbol (ξ : Frequency) : ‖symbol ξ‖ = 1 := by
  by_cases hξ : ξ = 0
  · simp [symbol, hξ]
  · rw [symbol, ite_eq_right hξ, norm_div]
    have hc : (star ((ξ 0 : ℂ) + Complex.I * (ξ 1 : ℂ)) : ℂ) =
        (ξ 0 : ℂ) - Complex.I * (ξ 1 : ℂ) := by
      apply Complex.ext <;> simp [Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im]
    have hn : ‖dzSymbol ξ‖ = ‖dbarSymbol ξ‖ := by
      simp only [dzSymbol, dbarSymbol, norm_mul, ← hc, norm_star]
    rw [hn, div_self (norm_ne_zero_iff.mpr (dbarSymbol_ne_zero hξ))]

theorem measurable_symbol : Measurable symbol := by
  apply Measurable.ite (measurableSet_singleton (0 : Frequency))
  · exact measurable_const
  · unfold dzSymbol dbarSymbol
    fun_prop

theorem mulPhaseMemLp {m : Frequency → ℂ} (hm : Measurable m)
    (hn : ∀ ξ, ‖m ξ‖ = 1) (u : FrequencyL2) :
    MemLp (fun ξ => m ξ * u ξ) 2 volume :=
  (Lp.memLp u).congr_norm
    (hm.aestronglyMeasurable.mul (Lp.memLp u).aestronglyMeasurable)
    (Eventually.of_forall fun ξ => by simp [hn])

def mulPhase (m : Frequency → ℂ) (hm : Measurable m)
    (hn : ∀ ξ, ‖m ξ‖ = 1) : FrequencyL2 →ₗᵢ[ℂ] FrequencyL2 where
  toFun u := (mulPhaseMemLp hm hn u).toLp _
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(mulPhaseMemLp hm hn (u + v)).coeFn_toLp,
      (mulPhaseMemLp hm hn u).coeFn_toLp, (mulPhaseMemLp hm hn v).coeFn_toLp,
      Lp.coeFn_add u v, Lp.coeFn_add ((mulPhaseMemLp hm hn u).toLp _)
        ((mulPhaseMemLp hm hn v).toLp _)] with ξ ha hu hv huv he
    simp only [ha, he, hu, hv, huv, Pi.add_apply, mul_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(mulPhaseMemLp hm hn (c • u)).coeFn_toLp,
      (mulPhaseMemLp hm hn u).coeFn_toLp, Lp.coeFn_smul c u,
      Lp.coeFn_smul c ((mulPhaseMemLp hm hn u).toLp _)] with ξ ha hu hc he
    simp only [RingHom.id_apply, ha, he, hu, hc, Pi.smul_apply, smul_eq_mul]
    ring
  norm_map' u := by
    change ‖(mulPhaseMemLp hm hn u).toLp _‖ = ‖u‖
    rw [Lp.norm_toLp, Lp.norm_def]
    congr 1
    exact eLpNorm_congr_norm_ae (mulPhaseMemLp hm hn u).aestronglyMeasurable
      (Lp.memLp u).aestronglyMeasurable (Eventually.of_forall fun ξ => by simp [hn])

def beurling : PlaneL2 →ₗᵢ[ℂ] PlaneL2 :=
  fourier.symm.toLinearIsometry.comp ((mulPhase symbol measurable_symbol norm_symbol).comp
    fourier.toLinearIsometry)

def translate (h : ℂ) : PlaneL2 →ₗᵢ[ℂ] PlaneL2 :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun z => z + h) (measurePreserving_add_right (volume : Measure ℂ) h)

def integral_agreement_type : Prop :=
  ∀ (f : ℂ → ℂ) (_ : Integrable f planeArea) (hf : MemLp f 2 planeArea),
    (fourier (hf.toLp f) : Frequency → ℂ) =ᵐ[volume] planeIntegral f

def compact_symbols_type : Prop :=
  ∀ (v : ℂ → ℂ), ContDiff ℝ ∞ v → HasCompactSupport v → ∀ ξ,
    planeIntegral (QcSpec.planeDz v) ξ = dzSymbol ξ * planeIntegral v ξ ∧
    planeIntegral (QcSpec.planeDbar v) ξ = dbarSymbol ξ * planeIntegral v ξ

def symbol_norm_type : Prop := ∀ ξ, ‖symbol ξ‖ = 1

/-- The plane operator is characterized on all of L² as a complex linear isometry
whose Fourier conjugate is multiplication by the specified symbol. -/
def HasBeurlingSymbol (S : PlaneL2 →ₗᵢ[ℂ] PlaneL2) : Prop :=
  ∀ u, (fourier (S u) : Frequency → ℂ) =ᵐ[volume]
    fun ξ => symbol ξ * fourier u ξ

def fourier_beurling_type : Prop := HasBeurlingSymbol beurling

def commutes_translation_type : Prop :=
  ∀ S, HasBeurlingSymbol S → ∀ h u, S (translate h u) = translate h (S u)

def compact_derivatives_type : Prop :=
  ∀ S, HasBeurlingSymbol S → ∀ (v : ℂ → ℂ),
    ContDiff ℝ ∞ v → HasCompactSupport v →
    ∃ (hz : MemLp (QcSpec.planeDz v) 2 planeArea)
      (hb : MemLp (QcSpec.planeDbar v) 2 planeArea),
      hz.toLp (QcSpec.planeDz v) = S (hb.toLp (QcSpec.planeDbar v))

def decaying_derivatives_type : Prop :=
  ∀ S, HasBeurlingSymbol S → ∀ (v : ℂ → ℂ),
    ContDiff ℝ ∞ v →
    (∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ z, R ≤ ‖z‖ → ‖v z‖ ≤ C / ‖z‖) →
    ∀ (hz : MemLp (QcSpec.planeDz v) 2 planeArea)
      (hb : MemLp (QcSpec.planeDbar v) 2 planeArea),
      hz.toLp (QcSpec.planeDz v) = S (hb.toLp (QcSpec.planeDbar v))

abbrev coordinates_type := ℂ ≃ₗᵢ[ℝ] Frequency

abbrev toCoordinates_type := PlaneL2 ≃ₗᵢ[ℂ] FrequencyL2

abbrev fourier_type := PlaneL2 ≃ₗᵢ[ℂ] FrequencyL2

abbrev planeIntegral_type := (ℂ → ℂ) → Frequency → ℂ

abbrev dzSymbol_type := Frequency → ℂ

abbrev dbarSymbol_type := Frequency → ℂ

abbrev symbol_type := Frequency → ℂ

abbrev beurling_type := PlaneL2 →ₗᵢ[ℂ] PlaneL2

abbrev translate_type := ℂ → PlaneL2 →ₗᵢ[ℂ] PlaneL2

end YeChenII.MultiplierL2Spec
