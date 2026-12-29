import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.FourierMoments
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.QuadraticData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.FourierScale
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

noncomputable section
open MeasureTheory Complex
open scoped ContDiff SchwartzMap
namespace JointExpansions.AN15.FourierMoments
open JointExpansions.AN19
variable {d : ℕ}

theorem absoluteMoment : Expected.absoluteMoment := by
  intro d b hb hc k
  obtain ⟨g, hg⟩ := (FourierScale.schwartz (hc.toSchwartzMap hb)).1
  change ⇑g = fourier b at hg
  rw [← hg]
  exact g.integrable_pow_mul volume k

private lemma decay (K : Set (E d)) (hK : IsCompact K) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : E d → ℂ), ContDiff ℝ ∞ b →
      tsupport b ⊆ K → ∀ B : ℝ, 0 ≤ B →
      (∀ i ≤ n, ∀ x ∈ K, ‖iteratedFDeriv ℝ i b x‖ ≤ B) →
      ∀ ξ, ‖ξ‖ ^ n * ‖fourier b ξ‖ ≤ C * B := by
  refine ⟨(2 * Real.pi) ^ n * 2 ^ n * (↑(n+1 : ℕ) * volume.real K), by positivity, ?_⟩
  intro b hb hs B hB hder ξ
  have hc : HasCompactSupport b := hK.of_isClosed_subset isClosed_closure hs
  let f := hc.toSchwartzMap hb
  have h := Real.pow_mul_norm_iteratedFDeriv_fourier_le (f.smooth ⊤)
    (fun k i _ _ => f.integrable_pow_mul_iteratedFDeriv volume k i)
    (k := 0) (n := n) le_top le_top ((2 * Real.pi)⁻¹ • ξ)
  simp only [norm_iteratedFDeriv_zero, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹), pow_zero, one_mul,
    Nat.cast_zero, mul_zero, zero_add, Finset.range_one, Finset.singleton_product,
    Finset.sum_map, Function.Embedding.sectR_apply] at h
  have hsum : (∑ i ∈ Finset.range (n+1), ∫ x, ‖iteratedFDeriv ℝ i b x‖) ≤
      ↑(n+1 : ℕ) * (B * volume.real K) := by
    apply le_trans (b := ∑ _i ∈ Finset.range (n+1), B * volume.real K)
    · apply Finset.sum_le_sum
      intro i hi
      have hz : ∀ x ∉ K, ‖iteratedFDeriv ℝ i b x‖ = 0 := by
        intro x hx
        exact norm_eq_zero.mpr (notMem_tsupport_iff_eventuallyEq.mp
          (fun h => hx (hs (tsupport_iteratedFDeriv_subset i h)))).eq_of_nhds
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
      apply (le_abs_self _).trans
      exact norm_setIntegral_le_of_norm_le_const (μ := volume) (f := fun x => ‖iteratedFDeriv ℝ i b x‖) hK.measure_lt_top
        (fun x hx => by simpa using hder i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) x hx)
    · simp
  rw [(FourierScale.scaling b ξ).1]
  rw [mul_pow, inv_pow, mul_assoc, inv_mul_le_iff₀ (by positivity : 0 < (2 * Real.pi) ^ n)] at h
  refine h.trans ?_
  apply le_trans (b := (2 * Real.pi) ^ n * (2 ^ n * (↑(n+1 : ℕ) * (B * volume.real K))))
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity)) (by positivity)
  · exact le_of_eq (by ring)

theorem momentBound : Expected.momentBound := by
  intro d K hK k
  let l := (volume : Measure (E d)).integrablePower
  obtain ⟨A, hA, ha⟩ := decay K hK 0
  obtain ⟨C, hC, hc⟩ := decay K hK (k+l)
  refine ⟨k+l, 2 ^ l * (∫ x : E d, (1 + ‖x‖) ^ (-(l : ℝ))) * (A+C), by positivity, ?_⟩
  intro b hb hs B hB hd
  have h0 : ∀ ξ, ‖fourier b ξ‖ ≤ A * B := by
    simpa using ha b hb hs B hB (fun i hi => hd i (hi.trans (Nat.zero_le _)))
  refine (integral_pow_mul_le_of_le_of_pow_mul_le (μ := volume) (k := k)
    h0 (hc b hb hs B hB hd)).trans ?_
  rw [← add_mul, ← mul_assoc]

private def Rep (b g : E d → ℂ) : Prop :=
  ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ ∀ ξ, fourier b ξ = g ξ

private lemma fourier_const_mul (c : ℂ) (b : E d → ℂ) (ξ : E d) :
    fourier (fun x => c * b x) ξ = c * fourier b ξ := by
  unfold AN19.fourier
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  ring

variable {b g : E d → ℂ}

private lemma Rep.mul (h : Rep b g) (c : ℂ) :
    Rep (fun x => c * b x) (fun ξ => c * g ξ) :=
  ⟨contDiff_const.mul h.1, h.2.1.mul_left (f := fun _ => c),
   fun ξ => by rw [fourier_const_mul, h.2.2]⟩

private lemma Rep.partialD (h : Rep b g) (k : Fin d) :
    Rep (coordPartial k b) (fun ξ => I * (ξ k : ℂ) * g ξ) := by
  refine ⟨(h.1.fderiv_right (by simp : ∞ + 1 ≤ ∞)).clm_apply contDiff_const,
    h.2.1.fderiv_apply ℝ _, ?_⟩
  intro ξ
  have he := (FourierScale.schwartz (h.2.1.toSchwartzMap h.1)).2.2.2.2.1 k ξ
  change fourier (fun x => -I * coordPartial k b x) ξ = (ξ k : ℂ) * fourier b ξ at he
  rw [fourier_const_mul, h.2.2] at he
  dsimp only
  rw [mul_assoc, ← he, ← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]

private lemma repSum {f G : Fin d → E d → ℂ} (h : ∀ i, Rep (f i) (G i)) :
    Rep (fun x => ∑ i, f i x) (fun ξ => ∑ i, G i ξ) := by
  refine ⟨ContDiff.sum (fun i _ => (h i).1), ?_, ?_⟩
  · rw [show (fun x => ∑ i, f i x) = ∑ i, f i by funext x; rw [Finset.sum_apply]]
    exact
      (HasCompactSupport.finset_sum (s := Finset.univ) (f := f) fun i _ => (h i).2.1)
  intro ξ
  let a := fun x => exp (-I * (dot x ξ : ℂ))
  have ha : Continuous a := by unfold a dot; fun_prop
  change (∫ x, a x * ∑ i, f i x) = _
  simp only [Finset.mul_sum]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => (h i).2.2 ξ
  · intro i _
    exact (ha.mul (h i).1.continuous).integrable_of_hasCompactSupport
      ((h i).2.1.mul_left (f := a))

private def symbol (H : Matrix (Fin d) (Fin d) ℝ) (ξ : E d) : ℂ :=
  ↑(-(∑ r, ∑ s, H⁻¹ r s * ξ r * ξ s))

private lemma Rep.quadratic (h : Rep b g) (H : Matrix (Fin d) (Fin d) ℝ) :
    Rep (quadraticOp H b) (fun ξ => symbol H ξ * g ξ) := by
  have t := repSum fun r => repSum fun s =>
    ((h.partialD s).partialD r).mul (H⁻¹ r s : ℂ)
  refine ⟨t.1, t.2.1, fun ξ => (t.2.2 ξ).trans ?_⟩
  dsimp only [symbol]
  push_cast
  simp only [← Finset.sum_neg_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  ring_nf
  simp [I_sq]

private lemma iterateRep (H : Matrix (Fin d) (Fin d) ℝ)
    (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) (j : ℕ) :
    Rep (quadraticOpIterate H j b) (fun ξ => symbol H ξ ^ j * fourier b ξ) := by
  induction j with
  | zero => exact ⟨hb, hc, fun ξ => by simp [quadraticOpIterate]⟩
  | succ j ih =>
    have t := ih.quadratic H
    unfold quadraticOpIterate
    rw [Function.iterate_succ_apply']
    refine ⟨t.1, t.2.1, fun ξ => (t.2.2 ξ).trans ?_⟩
    dsimp only
    rw [pow_succ', mul_assoc]

theorem coefficient : Expected.coefficient := by
  intro d H _ _ b hb hc j
  have t := iterateRep H hb hc j
  let f := quadraticOpIterate H j b
  have hi : inverseFourier (fourier f) = f :=
    (FourierScale.schwartz (t.2.1.toSchwartzMap t.1)).2.2.1
  have he : fourier f = fun ξ => symbol H ξ ^ j * fourier b ξ := funext t.2.2
  have h := congrFun hi.symm 0
  rw [he] at h
  simpa only [inverseFourier, dot, inner_zero_left, ofReal_zero, mul_zero,
    exp_zero, one_mul, euclideanVolume, symbol, f] using h

end JointExpansions.AN15.FourierMoments
