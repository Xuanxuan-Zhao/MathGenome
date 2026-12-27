import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.ConeDecay
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.D03_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.FourierInterchange
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C03_01

noncomputable section
namespace JointAnalysis.AN11
open MeasureTheory P102.U4 Expected
open scoped FourierTransform
variable {d : ℕ}

theorem cutoffConvolution : Expected.cutoffConvolution := by
  intro d w h a ξ
  let e := planeWaveValue (WithLp.toLp 2 (fun j => (ξ j : ℂ)))
  let b : WholeTests d ℂ := coefficientTestProduct
    ⟨e.val, e.property.1.mono (Set.subset_univ _)⟩ a
  let ψ := 𝓕⁻ (testToSchwartzCLM d ℂ b)
  have hs (η : Space d) : ψ η = (𝓕 (testToSchwartzCLM d ℂ a)) (ξ - η) := by
    change 𝓕 (b : Space d → ℂ) (-η) = 𝓕 (a : Space d → ℂ) (ξ - η)
    rw [Real.fourier_eq', Real.fourier_eq']
    apply integral_congr_ae
    filter_upwards with x
    have he : e.val x = Complex.exp (↑(-2 * Real.pi * inner ℝ x ξ : ℝ) * Complex.I) := by
      rw [real_inner_comm]
      unfold e planeWaveValue
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
        star_trivial]
      push_cast
      ring_nf
    rw [smul_eq_mul, smul_eq_mul]
    change _ * (e.val x * a x) = _
    rw [he, ← mul_assoc, ← Complex.exp_add, inner_neg_right, inner_sub_right]
    push_cast
    ring_nf
  have hf : (fun η => (𝓕 (testToSchwartzCLM d ℂ a)) (ξ - η) * compactFourierValue w h η) =
      fun η => compactFourierValue w h η * ψ η := by
    funext η
    rw [hs, mul_comm]
  obtain ⟨hi, he⟩ := JointAnalysis.AN11.fourierInterchange w h ψ
  dsimp only
  rw [hf]
  refine ⟨hi, ?_⟩
  unfold ψ at he
  rw [FourierTransform.fourier_fourierInv_eq] at he
  exact ((JointAnalysis.AN11.compactExtension_spec w h).1 b).symm.trans he

private theorem separated {Γ Γ' : Set (Space d)} (ho : IsOpenCone Γ)
    (hc : ∀ ξ ∈ Γ', ∀ t : ℝ, 0 < t → t • ξ ∈ Γ')
    (hcl : IsClosed (Γ' ∩ Metric.sphere 0 1)) (hs : Γ' ∩ Metric.sphere 0 1 ⊆ Γ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ξ ∈ Γ', ∀ η ∉ Γ,
      1 + ‖ξ‖ ≤ B * (1 + ‖ξ - η‖) ∧ 1 + ‖η‖ ≤ B * (1 + ‖ξ - η‖) := by
  have hk := (isCompact_sphere (0 : Space d) 1).of_isClosed_subset hcl Set.inter_subset_right
  obtain ⟨δ, hd, hδ⟩ := hk.exists_thickening_subset_open ho.1 hs
  refine ⟨1 + δ⁻¹, by positivity, ?_⟩
  intro ξ hx η hy
  have h : ‖ξ‖ ≤ δ⁻¹ * ‖ξ - η‖ := by
    by_cases hz : ξ = 0
    · rw [hz, norm_zero]
      positivity
    have hp := norm_pos_iff.mpr hz
    rw [le_inv_mul_iff₀ hd]
    by_contra! hlt
    have hm : ‖ξ‖⁻¹ • η ∈ Γ := by
      apply hδ
      refine Metric.mem_thickening_iff.mpr ⟨‖ξ‖⁻¹ • ξ, ⟨hc ξ hx _ (by positivity), ?_⟩, ?_⟩
      · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
        exact inv_mul_cancel₀ hp.ne'
      · rw [dist_comm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity),
          inv_mul_lt_iff₀ hp, mul_comm]
        exact hlt
    apply hy
    simpa [smul_smul, hp.ne'] using ho.2.2 _ hm _ hp
  have ht := norm_sub_le ξ (ξ - η)
  rw [sub_sub_cancel] at ht
  constructor <;> linarith [norm_nonneg (ξ - η), inv_pos.mpr hd]

private theorem weightInt (f : SchwartzMap (Space d) ℂ) (k n : ℕ) :
    Integrable (fun x => (1 + ‖x‖)^n * ‖x‖^k * ‖f x‖) := by
  induction n generalizing k with
  | zero => simpa using f.integrable_pow_mul volume k
  | succ n ih =>
    convert! (ih k).add (ih (k+1)) using 1
    funext x
    simp only [Pi.add_apply, pow_succ]
    ring

private theorem weightedBound (F : Space d → ℂ) {Γ Γ' : Set (Space d)}
    (hr : RapidDecayOn F Γ) (N m : ℕ) (A B : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hg : ∀ η, ‖F η‖ ≤ A * (1 + ‖η‖)^m)
    (hs : ∀ ξ ∈ Γ', ∀ η ∉ Γ,
      1 + ‖ξ‖ ≤ B * (1 + ‖ξ - η‖) ∧ 1 + ‖η‖ ≤ B * (1 + ‖ξ - η‖)) :
    ∃ C : ℝ, ∀ ξ ∈ Γ', ∀ η, ‖F η‖ * (1 + ‖ξ‖)^N ≤ C * (1 + ‖ξ - η‖)^(m+N) := by
  obtain ⟨D, hd⟩ := hr N
  let C := max D (A * B^(m+N))
  have hc : 0 ≤ C := le_max_of_le_right (by positivity)
  refine ⟨C, ?_⟩
  intro ξ hx η
  by_cases hy : η ∈ Γ
  · have ht := norm_add_le η (ξ - η)
    rw [add_sub_cancel] at ht
    have hu : 1 + ‖ξ‖ ≤ (1 + ‖η‖) * (1 + ‖ξ - η‖) := by
      nlinarith [mul_nonneg (norm_nonneg η) (norm_nonneg (ξ - η))]
    have hv := hd η hy
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)] at hv
    calc
      _ ≤ ‖F η‖ * ((1 + ‖η‖) * (1 + ‖ξ - η‖))^N := by gcongr
      _ = ‖F η‖ * (1 + ‖η‖)^N * (1 + ‖ξ - η‖)^N := by rw [mul_pow, mul_assoc]
      _ ≤ C * (1 + ‖ξ - η‖)^(m+N) := by
        apply mul_le_mul (hv.trans (le_max_left _ _)) _ (by positivity) hc
        exact pow_le_pow_right₀ (by simp) (Nat.le_add_left _ _)
  · obtain ⟨hx', hy'⟩ := hs ξ hx η hy
    calc
      _ ≤ (A * (1 + ‖η‖)^m) * (1 + ‖ξ‖)^N := by gcongr; exact hg η
      _ ≤ (A * (B * (1 + ‖ξ - η‖))^m) * (B * (1 + ‖ξ - η‖))^N := by gcongr
      _ = A * B^(m+N) * (1 + ‖ξ - η‖)^(m+N) := by rw [mul_assoc, ← pow_add, mul_pow, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

theorem coneDecay : Expected.coneDecay := by
  intro d w h Γ Γ' ho hr hc hcl hs a N
  obtain ⟨B, hb, hsep⟩ := separated ho hc hcl hs
  obtain ⟨m, hm⟩ := (JointAnalysis.AN11.compactFrequency w h).2.2
  obtain ⟨A, ha, hg⟩ := hm []
  obtain ⟨C, hC⟩ := weightedBound (compactFourierValue w h) hr N m A B ha hb hg hsep
  let f := 𝓕 (testToSchwartzCLM d ℂ a)
  let g := fun x => C * ((1 + ‖x‖)^(m+N) * ‖f x‖)
  have hi : Integrable g := by
    simpa [g] using (weightInt f 0 (m+N)).const_mul C
  refine ⟨∫ x, g x, ?_⟩
  intro ξ hx
  rw [← integral_sub_left_eq_self g volume ξ, ← integral_mul_const]
  apply norm_integral_le_of_norm_le ((hi.comp_sub_left ξ).mul_const _)
  filter_upwards with η
  rw [norm_mul, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  change ‖f (ξ - η)‖ * _ * _ ≤ g (ξ - η)
  unfold g
  convert! mul_le_mul_of_nonneg_left (hC ξ hx η) (norm_nonneg (f (ξ - η))) using 1 <;> ring

end JointAnalysis.AN11
