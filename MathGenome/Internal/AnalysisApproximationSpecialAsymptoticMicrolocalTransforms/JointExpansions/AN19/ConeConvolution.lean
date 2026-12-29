import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.ConeConvolution
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.CompactTransform
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C04_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.ConeDecay
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory
open scoped FourierTransform
open private separated weightInt weightedBound from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.ConeDecay

namespace JointExpansions.AN19.ConeConvolution
variable {n : ℕ}

theorem cutoff : Expected.cutoff := by
  intro n v h ψ ξ
  let g := fun η => fourier ψ (ξ - η) * compactFourier v h η
  let a := 2 * Real.pi
  have ha : 0 < a := by unfold a; positivity
  have eq : (fun η => g (a • η)) = fun η =>
      (𝓕 (P102.U4.testToSchwartzCLM n ℂ ψ)) (frequencyScale n ξ - η) *
        JointAnalysis.AN11.Expected.compactFourierValue v h η := by
    funext η
    have he : frequencyScale n (a • η) = η := inv_smul_smul₀ ha.ne' η
    dsimp only [g, compactFourier]
    have hf : fourier ψ = ⇑(fourierSchwartz n (P102.U4.testToSchwartz n ℂ ψ)) :=
      (TemperedTransform.forward_apply (P102.U4.testToSchwartz n ℂ ψ)).symm
    rw [hf]
    change (𝓕 (P102.U4.testToSchwartzCLM n ℂ ψ)) (frequencyScale n (ξ - a • η)) *
      JointAnalysis.AN11.Expected.compactFourierValue v h (frequencyScale n (a • η)) = _
    rw [map_sub, he]
  obtain ⟨hi, hv⟩ := JointAnalysis.AN11.cutoffConvolution v h ψ (frequencyScale n ξ)
  constructor
  · apply (integrable_comp_smul_iff volume g ha.ne').mp
    rw [eq]
    exact hi
  · have hs := Measure.integral_comp_smul_of_nonneg volume g a (hR := ha.le)
    rw [finrank_euclideanSpace_fin, Complex.real_smul] at hs
    unfold a at hs
    push_cast at hs
    refine Eq.trans ?_ hs
    change localizedFourier v ψ ξ = ∫ η, g (a • η)
    rw [eq]
    exact hv

private lemma separation {Γ Δ : Set (E n)} (ho : JointAnalysis.AN11.IsOpenCone Γ)
    (hc : ∀ ξ ∈ Δ, ∀ t : ℝ, 0 < t → t • ξ ∈ Δ)
    (hs : closure (Δ ∩ Metric.sphere 0 1) ⊆ Γ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ξ ∈ Δ, ∀ η ∉ Γ,
      1 + ‖ξ‖ ≤ B * (1 + ‖ξ - η‖) ∧ 1 + ‖η‖ ≤ B * (1 + ‖ξ - η‖) := by
  let L := closure (Δ ∩ Metric.sphere 0 1)
  let S := Δ ∪ {x | ∃ y ∈ L, ∃ r : ℝ, 0 < r ∧ x = r • y}
  have hl : L ⊆ Metric.sphere 0 1 := closure_minimal Set.inter_subset_right Metric.isClosed_sphere
  have he : S ∩ Metric.sphere 0 1 = L := by
    ext x
    constructor
    · rintro ⟨hx | ⟨y,hy,r,hr,rfl⟩,hx'⟩
      · exact subset_closure ⟨hx,hx'⟩
      · have hy' := hl hy
        rw [Metric.mem_sphere, dist_zero_right] at hx' hy'
        rw [norm_smul, Real.norm_of_nonneg hr.le, hy', mul_one] at hx'
        rwa [hx', one_smul]
    · exact fun hx => ⟨Or.inr ⟨x,hx,1,one_pos,(one_smul ℝ x).symm⟩,hl hx⟩
  have hS : ∀ x ∈ S, ∀ t : ℝ, 0 < t → t • x ∈ S := by
    rintro x (hx | ⟨y,hy,r,hr,rfl⟩) t ht
    · exact Or.inl (hc x hx t ht)
    · exact Or.inr ⟨y,hy,t*r,mul_pos ht hr,smul_smul t r y⟩
  obtain ⟨B,hB,h⟩ := separated ho hS (he.symm ▸ (show IsClosed L from isClosed_closure))
    (by rw [he]; exact hs)
  exact ⟨B,hB,fun x hx => h x (Or.inl hx)⟩

private lemma rho_le (x : E n) : rho x ≤ 1 + ‖x‖ :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg x]⟩

theorem outside : Expected.outside := by
  intro n v h ψ Γ Δ ho hc hs N
  obtain ⟨B,hB,hsep⟩ := separation ho hc hs
  obtain ⟨_,_,_,_,_,_,m,hm⟩ := CompactTransform.compact v h
  obtain ⟨A,hA,hg⟩ := hm []
  let F := Γᶜ.indicator (compactFourier v h)
  have hr : JointAnalysis.AN11.RapidDecayOn F Γ := by
    intro k
    refine ⟨0, fun x hx => ?_⟩
    simp [F, hx]
  have hpoly (x : E n) : ‖F x‖ ≤ A * (1 + ‖x‖)^m := by
    by_cases hx : x ∈ Γᶜ
    · rw [show F x = _ from Set.indicator_of_mem hx (compactFourier v h)]
      exact (hg x).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) (rho_le x) m) hA)
    · rw [show F x = 0 from Set.indicator_of_notMem hx _, norm_zero]
      positivity
  obtain ⟨C,hC⟩ := weightedBound F hr N m A B hA hB hpoly hsep
  let f := fourierSchwartz n (P102.U4.testToSchwartz n ℂ ψ)
  have hf : fourier ψ = ⇑f := (TemperedTransform.forward_apply (P102.U4.testToSchwartz n ℂ ψ)).symm
  let g := fun x => C * ((1 + ‖x‖)^(m+N) * ‖f x‖)
  have hi : Integrable g := by
    simpa [g] using (weightInt f 0 (m+N)).const_mul C
  refine ⟨∫ x, g x, ?_⟩
  intro ξ hx
  have eq : (∫ η in Γᶜ, fourier ψ (ξ - η) * compactFourier v h η) =
      ∫ η, f (ξ - η) * F η := by
    rw [← integral_indicator ho.1.measurableSet.compl, hf]
    apply integral_congr_ae
    filter_upwards with η
    by_cases hy : η ∈ Γᶜ <;> simp [F, Set.indicator, hy]
  dsimp only
  rw [eq]
  refine le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (show 0 ≤ rho ξ from Real.sqrt_nonneg _) (rho_le ξ) N)
    (norm_nonneg _)) ?_
  rw [← le_div_iff₀ (by positivity), div_eq_mul_inv, ← integral_sub_left_eq_self g volume ξ,
    ← integral_mul_const]
  apply norm_integral_le_of_norm_le ((hi.comp_sub_left ξ).mul_const _)
  filter_upwards with η
  rw [norm_mul, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  change ‖f (ξ - η)‖ * ‖F η‖ * _ ≤ g (ξ - η)
  unfold g
  convert! mul_le_mul_of_nonneg_left (hC ξ hx η) (norm_nonneg (f (ξ - η))) using 1 <;> ring

end JointExpansions.AN19.ConeConvolution
