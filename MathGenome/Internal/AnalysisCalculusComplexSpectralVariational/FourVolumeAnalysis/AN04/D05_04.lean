import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D05_04
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.DilatationAlgebra
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.WeakEquality

open MeasureTheory Complex
namespace FourVolumeAnalysis.AN04.D05_04
open DilatationAlgebra WeakEquality

theorem locallyL2_mul {U : Set ℂ} {A μ : ℂ → ℂ} {c : ℝ} (hA : LocallyL2On U A)
    (hm : AEStronglyMeasurable μ (volume.restrict U))
    (hb : ∀ᵐ z ∂volume.restrict U, ‖μ z‖ ≤ c) : LocallyL2On U (fun z => μ z * A z) := by
  intro C hc hs
  have h := memLp_top_of_bound hm c hb
  exact (h.mono_measure (Measure.restrict_mono hs le_rfl)).fun_mul (hA C hc hs)

private theorem fields {U : Set ℂ} {p q : ℂ → ℂ} (hp : LocallyL2On U p)
    (hq : LocallyL2On U q) :
    LocallyL2On U (weakWirtinger p q) ∧ LocallyL2On U (weakDbar p q) := by
  constructor <;> intro C hc hs
  · unfold weakWirtinger
    simp only [div_eq_mul_inv]
    exact ((hp C hc hs).sub ((hq C hc hs).const_mul I)).mul_const (2 : ℂ)⁻¹
  · unfold weakDbar
    simp only [div_eq_mul_inv]
    exact ((hp C hc hs).add ((hq C hc hs).const_mul I)).mul_const (2 : ℂ)⁻¹

private theorem pointwise (p q : ℂ → ℂ) (z : ℂ) {K : ℝ} (hk : 1 ≤ K) :
    ‖weakDifferential p q z‖ ^ 2 ≤ K * weakJacobian p q z ↔
    ‖weakDbar p q z‖ ≤ (K - 1) / (K + 1) * ‖weakWirtinger p q z‖ := by
  unfold weakJacobian
  rw [dilatation_iff _ K hk]
  simp [coeffA, coeffB, weakDifferential, weakDbar, weakWirtinger]


private theorem quotient {A B : ℂ → ℂ} {k : ℝ} (hk : 0 ≤ k)
    (ha : Measurable A) (hb : Measurable B) :
    ∃ μ : ℂ → ℂ, Measurable μ ∧ (∀ z, ‖μ z‖ ≤ k) ∧
      ∀ z, ‖B z‖ ≤ k * ‖A z‖ → B z = μ z * A z := by
  classical
  let S := {z | A z ≠ 0 ∧ ‖B z‖ ≤ k * ‖A z‖}
  have hs : MeasurableSet S :=
    (measurableSet_eq_fun ha (measurable_const (a := (0 : ℂ)))).compl.inter
      (measurableSet_le hb.norm (measurable_const.mul ha.norm))
  refine ⟨S.indicator (fun z => B z / A z), (hb.div ha).indicator hs, ?_, ?_⟩
  · intro z
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz, norm_div]
      exact (div_le_iff₀ (norm_pos_iff.mpr hz.1)).2 hz.2
    · rw [Set.indicator_of_notMem hz, norm_zero]
      exact hk
  · intro z h
    by_cases hz : A z = 0
    · rw [hz, norm_zero, mul_zero] at h
      rw [hz, mul_zero]
      exact norm_le_zero_iff.mp h
    · rw [Set.indicator_of_mem (show z ∈ S from ⟨hz, h⟩), div_mul_cancel₀ _ hz]

theorem beltrami :
  ∀ {U V : Set ℂ} {f p q : ℂ → ℂ} {K : ℝ},
    IsPlaneHomeomorph U V f → PreservesPlaneOrientation U f →
    HasWeakPartialsL2 U f p q → 1 ≤ K →
    let k := (K - 1) / (K + 1)
    let A := weakWirtinger p q
    let B := weakDbar p q
    ((∀ᵐ z ∂volume.restrict U, ‖weakDifferential p q z‖ ^ 2 ≤ K * weakJacobian p q z) ↔
      ∃ μ : ℂ → ℂ, Measurable μ ∧ (∀ᵐ z ∂volume.restrict U, ‖μ z‖ ≤ k) ∧
        B =ᵐ[volume.restrict U] (fun z => μ z * A z)) ∧
    LocallyL2On U A ∧ LocallyL2On U B ∧
    ∀ μ : ℂ → ℂ, Measurable μ → (∀ᵐ z ∂volume.restrict U, ‖μ z‖ ≤ k) →
      LocallyL2On U (fun z => μ z * A z) ∧
      (B =ᵐ[volume.restrict U] (fun z => μ z * A z) ↔
        EqOnPlaneTests U (planePairing U B) (planePairing U (fun z => μ z * A z))) := by
  intro U V f p q K _homeo _orientation hf hK k A B
  obtain ⟨ho, _, hp, hq, _⟩ := hf
  obtain ⟨hA, hB⟩ := fields hp hq
  refine ⟨⟨?_, ?_⟩, hA, hB, ?_⟩
  · intro h
    have ha := (locallyIntegrableOn_of_locallyL2 ho hA).aestronglyMeasurable
    have hb := (locallyIntegrableOn_of_locallyL2 ho hB).aestronglyMeasurable
    have hk : 0 ≤ k := div_nonneg (sub_nonneg.mpr hK) (by linarith)
    obtain ⟨μ, hm, hbound, he⟩ := quotient hk ha.measurable_mk hb.measurable_mk
    refine ⟨μ, hm, ae_of_all _ hbound, ?_⟩
    filter_upwards [h, ha.ae_eq_mk, hb.ae_eq_mk] with z hz haz hbz
    have hle := (pointwise p q z hK).mp hz
    change weakDbar p q z = μ z * weakWirtinger p q z
    rw [haz, hbz] at hle ⊢
    exact he z hle
  · rintro ⟨μ, _, hb, he⟩
    filter_upwards [hb, he] with z hz heq
    apply (pointwise p q z hK).mpr
    change ‖B z‖ ≤ k * ‖A z‖
    change B z = μ z * A z at heq
    rw [heq, norm_mul]
    exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
  · intro μ hm hb
    have hmul := locallyL2_mul hA hm.aestronglyMeasurable hb
    exact ⟨hmul, ae_eq_iff_planePairing ho hB hmul⟩

end FourVolumeAnalysis.AN04.D05_04
