import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.TimeFrequency.PacketRestrictedPairing
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.TimeFrequency.LocalSize
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.TimeFrequency.MassAndSizeStopping
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.TimeFrequency.TreePairing
import MathGenome.Internal.HarmonicAnalysis01.AN06.Maximal.Comparison
import MathGenome.Internal.HarmonicAnalysis01.AN06.Maximal.HardyLittlewood
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.TimeFrequency.LocalSize
/-! The restricted estimates in the proof of AN06-C01-10. -/

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology

set_option autoImplicit false

namespace FourierAN06.TimeFrequency

noncomputable section

private def oneOn (E : Set ℝ) : ℝ → ℝ := E.indicator (fun _ => 1)

private theorem oneOn_nonneg (E : Set ℝ) (x : ℝ) : 0 ≤ oneOn E x := by
  by_cases hx : x ∈ E <;> simp [oneOn, hx]

private theorem oneOn_le_one (E : Set ℝ) (x : ℝ) : oneOn E x ≤ 1 := by
  by_cases hx : x ∈ E <;> simp [oneOn, hx]

private theorem input_memLp_and_norm {E : Set ℝ} {f : ℝ → ℂ}
    (hE : MeasurableSet E) (hEf : volume E < ∞) (hf : AEStronglyMeasurable f volume)
    (hfE : ∀ x, ‖f x‖ ≤ oneOn E x) :
    MemLp f 2 volume ∧ (eLpNorm f 2 volume).toReal ^ 2 ≤ (volume E).toReal := by
  have h₁ : MemLp (oneOn E) 2 volume := memLp_indicator_const 2 hE.nullMeasurableSet _ (Or.inr hEf.ne)
  have hmem := h₁.mono' hf (ae_of_all _ hfE)
  refine ⟨hmem, ?_⟩
  have hn := eLpNorm_mono_real (p := (2 : ℝ≥0∞)) hf hfE
  have hone : eLpNorm (oneOn E) 2 volume = volume E ^ (1 / 2 : ℝ) := by
    rw [oneOn, eLpNorm_indicator_const hE.nullMeasurableSet (by norm_num) (by simp)]
    simp
  rw [hone] at hn
  have hfin := (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : 0 < (1 / 2 : ℝ))).2 hEf
  have hreal := ENNReal.toReal_mono hfin.ne hn
  rw [← ENNReal.toReal_rpow] at hreal
  calc
    _ ≤ ((volume E).toReal ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = _ := by rw [← Real.sqrt_eq_rpow]; exact Real.sq_sqrt ENNReal.toReal_nonneg

private theorem packetOutput_integrable (P : Finset Tile) (N : ℝ → ℝ)
    (φ : SchwartzMap ℝ ℂ) (f : ℝ → ℂ) (hN : Measurable N) :
    Integrable (packetOutput P N φ f) volume := by
  change Integrable (fun x => ∑ R ∈ P, R.frequency.right.carrier.indicator
    (fun _ => coefficient φ f R * packet φ R x) (N x)) volume
  apply integrable_finsetSum
  intro R _
  have hterm : Integrable (fun x => coefficient φ f R * packet φ R x) volume := by
    simp_rw [← packetSchwartz_apply]
    exact ((packetSchwartz φ R).integrable).const_mul _
  have heq : (fun x => R.frequency.right.carrier.indicator
      (fun _ => coefficient φ f R * packet φ R x) (N x)) =
      (N ⁻¹' R.frequency.right.carrier).indicator
        (fun x => coefficient φ f R * packet φ R x) := by
    funext x
    by_cases hx : N x ∈ R.frequency.right.carrier <;> simp [hx]
  rw [heq]
  exact hterm.indicator (hN R.frequency.right.measurableSet_carrier)

private theorem packetOutput_measurable (P : Finset Tile) (N : ℝ → ℝ)
    (φ : SchwartzMap ℝ ℂ) (f : ℝ → ℂ) (hN : Measurable N) :
    Measurable (packetOutput P N φ f) := by
  change Measurable (fun x => ∑ R ∈ P, R.frequency.right.carrier.indicator
    (fun _ => coefficient φ f R * packet φ R x) (N x))
  apply Finset.measurable_sum
  intro R _
  convert (measurable_const.mul (f := fun _ : ℝ => coefficient φ f R)
    (g := packet φ R) (by
      rw [← funext (packetSchwartz_apply φ R)]
      exact (packetSchwartz φ R).continuous.measurable)).indicator
        (hN R.frequency.right.measurableSet_carrier) using 1
  funext x
  by_cases hx : N x ∈ R.frequency.right.carrier <;> simp [hx]

private def phase (z : ℂ) : ℂ := ((‖z‖⁻¹ : ℝ) : ℂ) * z

private theorem phase_measurable : Measurable phase :=
  (Complex.continuous_ofReal.measurable.comp (measurable_norm.inv)).mul measurable_id

private theorem norm_phase_le (z : ℂ) : ‖phase z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [hz, phase]
  · rw [phase, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_pos_iff.mpr hz).ne']

private theorem mul_star_phase (z : ℂ) : z * star (phase z) = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  · change z * (starRingEnd ℂ) (phase z) = _
    rw [phase, map_mul, Complex.conj_ofReal, mul_left_comm, Complex.mul_conj, ← Complex.sq_norm,
      ← Complex.ofReal_mul, pow_two, ← mul_assoc,
      inv_mul_cancel₀ (norm_pos_iff.mpr hz).ne', one_mul]

private theorem phase_test {g : ℝ → ℂ} (hg : Measurable g) (hgi : Integrable g volume)
    {A : Set ℝ} (hA : MeasurableSet A) (htop : volume A < ∞) {t : ℝ}
    (hAt : ∀ x ∈ A, t ≤ ‖g x‖) :
    ∃ h : ℝ → ℂ, Measurable h ∧ (∀ x, ‖h x‖ ≤ oneOn A x) ∧
      t * (volume A).toReal ≤ ‖∫ x, g x * star (h x)‖ := by
  let h := A.indicator (phase ∘ g)
  refine ⟨h, (phase_measurable.comp hg).indicator hA, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ A
    · simpa [h, oneOn, hx] using norm_phase_le (g x)
    · simp [h, oneOn, hx]
  have heq : (fun x => g x * star (h x)) =
      fun x => ↑(A.indicator (fun y => ‖g y‖) x) := by
    funext x
    by_cases hx : x ∈ A
    · simpa [h, hx] using mul_star_phase (g x)
    · simp [h, hx]
  have hi := hgi.norm.indicator hA
  have hc : Integrable (A.indicator (fun _ : ℝ => t)) volume :=
    integrable_indicator_iff hA |>.mpr (integrableOn_const htop.ne)
  have hl := integral_mono hc hi (fun x => by
    by_cases hx : x ∈ A
    · simpa [hx] using hAt x hx
    · simp [hx])
  rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_comm] at hl
  rw [heq, integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg fun x => by by_cases hx : x ∈ A <;> simp [hx])]
  exact hl

private theorem packet_weak_of_pairing
    (hpair : Specs.FourierAN06.TimeFrequency.PacketRestrictedPairing) :
    Specs.FourierAN06.TimeFrequency.PacketRestrictedWeak := by
  intro φ hφ r hr
  obtain ⟨C, hC, hbound⟩ := hpair φ hφ r hr
  refine ⟨2*C, by positivity, ?_⟩
  intro P N E f hN hE hEf hf hfE
  have hrp : 0 < 1 / r := by positivity
  by_cases hEzero : volume E = 0
  · have hfae : f =ᵐ[volume] 0 := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hEzero] with x hx
      exact norm_le_zero_iff.mp (by simpa [hx] using hfE x)
    have hc (R : Tile) : coefficient φ f R = 0 := by
      unfold coefficient Specs.FourierAN06.TimeFrequency.coefficient
      trans ∫ _ : ℝ, (0 : ℂ)
      · apply integral_congr_ae
        filter_upwards [hfae] with x hx
        simp [hx]
      · simp
    have hout : packetOutput P N φ f = 0 := by
      funext x
      simp [packetOutput, Specs.FourierAN06.TimeFrequency.packetOutput, hc]
    change P102.U2.weakSize volume r (packetOutput P N φ f) ≤ _
    rw [hout, hEzero, ENNReal.zero_rpow_of_pos hrp, mul_zero]
    refine iSup_le fun t => iSup_le fun ht => ?_
    change ENNReal.ofReal t * volume {x : ℝ | t < ‖(0 : ℂ)‖} ^ (1/r) ≤ 0
    have hempty : {x : ℝ | t < ‖(0 : ℂ)‖} = ∅ := by ext; simp [ht.not_gt]
    rw [hempty, measure_empty, ENNReal.zero_rpow_of_pos hrp, mul_zero]
  have hmeas := packetOutput_measurable P N φ f hN
  have hint := packetOutput_integrable P N φ f hN
  change P102.U2.weakSize volume r (packetOutput P N φ f) ≤ _
  refine iSup_le fun t => iSup_le fun ht => ?_
  let F := {x | t < ‖packetOutput P N φ f x‖}
  change ENNReal.ofReal t * volume F ^ (1 / r) ≤ _
  have hF : MeasurableSet F := measurableSet_lt measurable_const hmeas.norm
  have hFt : volume F < ∞ := by
    apply lt_of_le_of_lt (measure_mono (show F ⊆ {x | ENNReal.ofReal t ≤ ‖packetOutput P N φ f x‖ₑ} from
      fun x hx => by
        change ENNReal.ofReal t ≤ ‖packetOutput P N φ f x‖ₑ
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (le_of_lt hx)))
    refine (meas_ge_le_lintegral_div hmeas.enorm.aemeasurable
      (ENNReal.ofReal_ne_zero_iff.mpr ht) ENNReal.ofReal_ne_top).trans_lt ?_
    rw [div_eq_mul_inv]
    exact ENNReal.mul_lt_top hint.hasFiniteIntegral
      (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr ht))
  by_cases hFzero : volume F = 0
  · rw [hFzero, ENNReal.zero_rpow_of_pos hrp, mul_zero]; exact bot_le
  obtain ⟨A, hAF, hA, hhalf, htest⟩ := hbound P N E F f hN hE hF
    (bot_lt_iff_ne_bot.mpr hEzero) hEf (bot_lt_iff_ne_bot.mpr hFzero) hFt hf hfE
  have hAt := lt_of_le_of_lt (measure_mono hAF) hFt
  obtain ⟨h, hm, hh, hl⟩ := phase_test hmeas hint hA hAt fun x hx => le_of_lt (hAF hx)
  have hreal := ENNReal.toReal_mono hAt.ne hhalf
  rw [ENNReal.toReal_div, ENNReal.toReal_ofNat] at hreal
  have hpos : 0 < (volume F).toReal := ENNReal.toReal_pos hFzero hFt.ne
  have htF : t * (volume F).toReal / 2 ≤
      C * (volume E).toReal ^ (1/r) * (volume F).toReal ^ (1-1/r) :=
    (by linarith [mul_le_mul_of_nonneg_left hreal ht.le] :
      t * (volume F).toReal / 2 ≤ t * (volume A).toReal).trans (hl.trans (htest h hm hh))
  have hcomb : t * (volume F).toReal ^ (1/r) ≤ 2*C * (volume E).toReal ^ (1/r) := by
    have hm := mul_le_mul_of_nonneg_right htF ((Real.rpow_pos_of_pos hpos (1/r)).le)
    rw [show t * (volume F).toReal / 2 * (volume F).toReal ^ (1/r) =
      (t * (volume F).toReal ^ (1/r)) * (volume F).toReal / 2 by ring,
      show C * (volume E).toReal ^ (1/r) * (volume F).toReal ^ (1-1/r) *
          (volume F).toReal ^ (1/r) = C * (volume E).toReal ^ (1/r) *
          ((volume F).toReal ^ (1-1/r) * (volume F).toReal ^ (1/r)) by ring,
      ← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one] at hm
    exact (mul_le_mul_iff_left₀ hpos).mp (by nlinarith)
  have hfinal := ENNReal.ofReal_le_ofReal hcomb
  rw [ENNReal.ofReal_mul ht.le, ENNReal.ofReal_mul (by positivity : 0 ≤ 2*C),
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hrp.le,
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hrp.le,
    ENNReal.ofReal_toReal hFt.ne, ENNReal.ofReal_toReal hEf.ne] at hfinal
  exact hfinal

private theorem size_mono {A B : Finset Tile} (hAB : A ⊆ B)
    (φ : SchwartzMap ℝ ℂ) (f : ℝ → ℂ) : size A φ f ≤ size B φ f :=
  size_le A φ f (size_nonneg B φ f)
    fun _ hU _ hQ => le_size B φ f (hU.trans hAB) hQ

private theorem density_mono {A B : Finset Tile} (hAB : A ⊆ B)
    (F : Set ℝ) (N : ℝ → ℝ) : density A F N ≤ density B F N :=
  density_le A F N (density_nonneg B F N)
    fun _ hR _ hQ => le_density B F N (hAB hR) hQ

private def testPacket (N : ℝ → ℝ) (φ : SchwartzMap ℝ ℂ)
    (h : ℝ → ℂ) (R : Tile) (x : ℝ) : ℂ :=
  R.frequency.right.carrier.indicator (fun _ => packet φ R x * star (h x)) (N x)

private def testWeight (N : ℝ → ℝ) (φ : SchwartzMap ℝ ℂ)
    (f h : ℝ → ℂ) (R : Tile) : ℝ :=
  ‖coefficient φ f R‖ * ‖∫ x, testPacket N φ h R x‖

private theorem testWeight_nonneg (N : ℝ → ℝ) (φ : SchwartzMap ℝ ℂ)
    (f h : ℝ → ℂ) (R : Tile) : 0 ≤ testWeight N φ f h R :=
  mul_nonneg (norm_nonneg _) (norm_nonneg _)

private theorem testPacket_integrable {F : Set ℝ} (φ : SchwartzMap ℝ ℂ) (R : Tile)
    {N : ℝ → ℝ} {h : ℝ → ℂ} (hN : Measurable N) (hh : Measurable h)
    (hhF : ∀ x, ‖h x‖ ≤ oneOn F x) :
    Integrable (testPacket N φ h R) volume := by
  have hpacket : Measurable (packet φ R) := by
    rw [← funext (packetSchwartz_apply φ R)]
    exact (packetSchwartz φ R).continuous.measurable
  have heq : testPacket N φ h R =
      (N ⁻¹' R.frequency.right.carrier).indicator (fun x => packet φ R x * star (h x)) := by
    funext x
    by_cases hx : N x ∈ R.frequency.right.carrier <;> simp [testPacket, hx]
  rw [heq]
  apply Integrable.indicator _ (hN R.frequency.right.measurableSet_carrier)
  have hstar : Measurable (fun x => star (h x)) := continuous_star.measurable.comp hh
  apply ((packetSchwartz φ R).integrable).mono (hpacket.mul hstar).aestronglyMeasurable
  apply ae_of_all
  intro x
  change ‖packet φ R x * star (h x)‖ ≤ ‖packetSchwartz φ R x‖
  rw [packetSchwartz_apply, norm_mul, norm_star]
  exact mul_le_of_le_one_right (norm_nonneg _) ((hhF x).trans (oneOn_le_one F x))

private theorem pairing_le_sum_weights (P : Finset Tile) {F : Set ℝ} (φ : SchwartzMap ℝ ℂ)
    {N : ℝ → ℝ} {f h : ℝ → ℂ} (hN : Measurable N) (hh : Measurable h)
    (hhF : ∀ x, ‖h x‖ ≤ oneOn F x) :
    ‖∫ x, packetOutput P N φ f x * star (h x)‖ ≤ ∑ R ∈ P, testWeight N φ f h R := by
  have heq : (fun x => packetOutput P N φ f x * star (h x)) =
      fun x => ∑ R ∈ P, coefficient φ f R * testPacket N φ h R x := by
    funext x
    change (∑ R ∈ P, R.frequency.right.carrier.indicator
      (fun _ => coefficient φ f R * packet φ R x) (N x)) * star (h x) = _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro R _
    by_cases hx : N x ∈ R.frequency.right.carrier <;> simp [testPacket, hx, mul_assoc]
  rw [heq, integral_finsetSum _ (fun R _ => (testPacket_integrable φ R hN hh hhF).const_mul _)]
  simp_rw [integral_const_mul]
  exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl (fun _ _ => norm_mul _ _))

private theorem sum_weights_le_trees {ι : Type*} {w : Tile → ℝ} (hw : ∀ R, 0 ≤ w R)
    (tops : Finset ι) (trees : ι → Finset Tile) (P : Finset Tile) :
    (∑ R ∈ P, w R) ≤ (∑ R ∈ P \ tops.biUnion trees, w R) +
      ∑ Q ∈ tops, ∑ R ∈ trees Q, w R := by
  have h₁ : (∑ R ∈ P ∩ tops.biUnion trees, w R) ≤ ∑ R ∈ tops.biUnion trees, w R :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_right) (fun R _ _ => hw R)
  have h₂ : (∑ R ∈ tops.biUnion trees, w R) ≤ ∑ Q ∈ tops, ∑ R ∈ trees Q, w R :=
    by
      clear h₁
      induction tops using Finset.induction_on with
      | empty => simp
      | insert Q J hQ ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert hQ]
        have hu := Finset.sum_union_inter (s₁ := trees Q) (s₂ := J.biUnion trees) (f := w)
        have hi : 0 ≤ ∑ R ∈ trees Q ∩ J.biUnion trees, w R := Finset.sum_nonneg fun R _ => hw R
        linarith
  rw [← Finset.sum_sdiff (s₁ := P ∩ tops.biUnion trees) Finset.inter_subset_left]
  have hset : P \ (P ∩ tops.biUnion trees) = P \ tops.biUnion trees := by
    ext R; simp
  rw [hset]
  exact add_le_add_right (h₁.trans h₂) _

private theorem weight_trees_bound (φ : SchwartzMap ℝ ℂ) {C : ℝ} (hC : 0 ≤ C)
    {P : Finset Tile} {N : ℝ → ℝ} {f h : ℝ → ℂ} {F : Set ℝ} {s d : ℝ}
    (hs : 0 ≤ s) (hsize : size P φ f ≤ s) (hdens : density P F N ≤ d)
    (htree : ∀ (T : Finset Tile) (Q : Tile), IsTree T Q →
      (∑ R ∈ T, testWeight N φ f h R) ≤ C * Q.length * size T φ f * density T F N)
    {tops : Finset Tile} {trees : Tile → Finset Tile}
    (htops : ∀ Q ∈ tops, trees Q ⊆ P ∧ IsTree (trees Q) Q) :
    (∑ Q ∈ tops, ∑ R ∈ trees Q, testWeight N φ f h R) ≤
      C * (∑ Q ∈ tops, Q.length) * s * d := by
  calc
    _ ≤ ∑ Q ∈ tops, C * Q.length * s * d := by
      apply Finset.sum_le_sum
      intro Q hQ
      obtain ⟨hsub, hT⟩ := htops Q hQ
      exact (htree _ _ hT).trans <|
        mul_le_mul
          (mul_le_mul_of_nonneg_left ((size_mono hsub φ f).trans hsize)
            (mul_nonneg hC Q.length_pos.le))
          ((density_mono hsub F N).trans hdens)
          (density_nonneg _ _ _) (mul_nonneg (mul_nonneg hC Q.length_pos.le) hs)
    _ = _ := by simp only [Finset.sum_mul, Finset.mul_sum]

/-- At each step the density threshold is proportional to the square of the
size threshold, so the two packing estimates are bounded at the same scale. -/
private theorem stopping_step (φ : SchwartzMap ℝ ℂ) {Cₘ Cₛ Cₜ : ℝ}
    (hCₘ : 0 < Cₘ) (hCₛ : 0 < Cₛ) (hCₜ : 0 < Cₜ)
    {N : ℝ → ℝ} {f h : ℝ → ℂ} {F : Set ℝ}
    (hF : MeasurableSet F) (hFv : volume F < ∞) (hN : Measurable N)
    (hf : MemLp f 2 volume) {e a s σ : ℝ} (he : 0 < e) (ha : 0 < a)
    (hs : 0 ≤ s) (hσ : 0 < σ)
    (heF : (volume F).toReal ≤ e * a) (hef : (eLpNorm f 2 volume).toReal ^ 2 ≤ e)
    (hmass : ∀ (P : Finset Tile) (F : Set ℝ) (N : ℝ → ℝ),
      MeasurableSet F → volume F < ∞ → Measurable N →
      ∀ δ : ℝ, 0 < δ →
        ∃ (tops : Finset Tile) (trees : Tile → Finset Tile),
          (∀ Q ∈ tops, trees Q ⊆ P ∧ IsTree (trees Q) Q) ∧
          density (P \ tops.biUnion trees) F N ≤ δ ∧
          (∑ Q ∈ tops, Q.length) ≤ Cₘ * (volume F).toReal / δ)
    (hstop : ∀ (P : Finset Tile) (f : ℝ → ℂ), MemLp f 2 volume →
        ∀ σ : ℝ, 0 < σ → size P φ f ≤ 2 * σ →
          ∃ (tops : Finset Tile) (trees : Tile → Finset Tile),
            (∀ Q ∈ tops, trees Q ⊆ P ∧ IsTree (trees Q) Q) ∧
            size (P \ tops.biUnion trees) φ f ≤ σ ∧
            (∑ Q ∈ tops, Q.length) ≤ Cₛ * (eLpNorm f 2 volume).toReal ^ 2 / σ ^ 2)
    (htree : ∀ (T : Finset Tile) (Q : Tile), IsTree T Q →
      (∑ R ∈ T, testWeight N φ f h R) ≤ Cₜ * Q.length * size T φ f * density T F N)
    (P : Finset Tile) (hPsize : size P φ f ≤ min s σ)
    (hPdens : density P F N ≤ a * σ ^ 2) :
    ∃ R ⊆ P, size R φ f ≤ σ / 2 ∧ density R F N ≤ a * (σ / 2) ^ 2 ∧
      (∑ U ∈ P, testWeight N φ f h U) ≤ (∑ U ∈ R, testWeight N φ f h U) +
        (4 * Cₜ * (Cₘ + Cₛ)) * e * min (σ ^ 2)⁻¹ a * min s σ := by
  let d := min 1 (a * σ ^ 2)
  let σ' := σ / 2
  let w := testWeight N φ f h
  have hw := testWeight_nonneg N φ f h
  have hσ' : 0 < σ' := by dsimp [σ']; positivity
  have hd : 0 ≤ d := le_min zero_le_one (by positivity)
  have hPdens' : density P F N ≤ d :=
    le_min ((density_le_two_ninths P F N).trans (by norm_num)) hPdens
  obtain ⟨Jₘ, Tₘ, hJₘ, hleftₘ, hpackₘ⟩ :=
    hmass P F N hF hFv hN (a * σ' ^ 2) (by positivity)
  let P₁ := P \ Jₘ.biUnion Tₘ
  have hsub₁ : P₁ ⊆ P := Finset.sdiff_subset
  have hstartₛ : size P₁ φ f ≤ 2 * σ' := by
    simpa only [σ', mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), mul_comm 2 σ]
      using (size_mono hsub₁ φ f).trans (hPsize.trans (min_le_right s σ))
  obtain ⟨Jₛ, Tₛ, hJₛ, hleftₛ, hpackₛ⟩ := hstop P₁ f hf σ' hσ' hstartₛ
  let R := P₁ \ Jₛ.biUnion Tₛ
  have hsub₂ : R ⊆ P₁ := Finset.sdiff_subset
  refine ⟨R, hsub₂.trans hsub₁, hleftₛ, (density_mono hsub₂ F N).trans hleftₘ, ?_⟩
  have hmass_pack : (∑ Q ∈ Jₘ, Q.length) ≤ Cₘ * e / σ' ^ 2 := by
    calc
      _ ≤ Cₘ * (volume F).toReal / (a * σ' ^ 2) := hpackₘ
      _ ≤ Cₘ * (e * a) / (a * σ' ^ 2) := by gcongr
      _ = _ := by field_simp
  have hsize_pack : (∑ Q ∈ Jₛ, Q.length) ≤ Cₛ * e / σ' ^ 2 := by
    exact hpackₛ.trans (by gcongr)
  have htreeₛ : ∀ Q ∈ Jₛ, Tₛ Q ⊆ P ∧ IsTree (Tₛ Q) Q :=
    fun Q hQ => ⟨(hJₛ Q hQ).1.trans hsub₁, (hJₛ Q hQ).2⟩
  have hnon : 0 ≤ min s σ := le_min hs hσ.le
  have h₁ := weight_trees_bound φ hCₜ.le hnon hPsize hPdens' htree hJₘ
  have h₂ := weight_trees_bound φ hCₜ.le hnon hPsize hPdens' htree htreeₛ
  calc
    (∑ U ∈ P, w U) ≤ (∑ U ∈ P₁, w U) + ∑ Q ∈ Jₘ, ∑ U ∈ Tₘ Q, w U :=
      sum_weights_le_trees hw Jₘ Tₘ P
    _ ≤ ((∑ U ∈ R, w U) + ∑ Q ∈ Jₛ, ∑ U ∈ Tₛ Q, w U) +
        ∑ Q ∈ Jₘ, ∑ U ∈ Tₘ Q, w U :=
      add_le_add_left (sum_weights_le_trees hw Jₛ Tₛ P₁) _
    _ ≤ ((∑ U ∈ R, w U) + Cₜ * (Cₛ * e / σ' ^ 2) * min s σ * d) +
        Cₜ * (Cₘ * e / σ' ^ 2) * min s σ * d := by
      apply add_le_add
      · apply add_le_add_right
        refine h₂.trans ?_
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsize_pack hCₜ.le) hnon) hd
      · refine h₁.trans ?_
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hmass_pack hCₜ.le) hnon) hd
    _ = _ := by
      have hmin : (σ ^ 2)⁻¹ * d = min (σ ^ 2)⁻¹ a := by
        dsimp only [d]
        rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ (σ ^ 2)⁻¹), mul_one]
        congr 1
        field_simp
      rw [← hmin]
      dsimp [σ']
      field_simp
      ring

private theorem min_le_power_interpolation {x a v : ℝ} (hx : 0 < x) (ha : 0 < a)
    (hv : 0 ≤ v) (hv' : v ≤ 1) :
    min x a ≤ x ^ v * a ^ (1 - v) := by
  have hsplit (y : ℝ) (hy : 0 < y) : y ^ v * y ^ (1 - v) = y := by
    rw [← Real.rpow_add hy, show v + (1-v) = 1 by ring, Real.rpow_one]
  rcases le_total x a with h | h
  · rw [min_eq_left h]; nth_rw 1 [← hsplit x hx]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (z := 1-v) hx.le h (by linarith))
      (Real.rpow_nonneg hx.le v)
  · rw [min_eq_right h]; nth_rw 1 [← hsplit a ha]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha.le h hv)
      (Real.rpow_nonneg ha.le _)

/-- A summable majorant on both sides of the scale where the current size
threshold crosses the uniform size bound. -/
private def geometricWeight (v : ℝ) (j : ℤ) : ℝ :=
  min (((2 : ℝ) ^ (-j)) ^ (-2*v)) (((2 : ℝ) ^ (-j)) ^ (1-2*v))

private theorem geometricWeight_nonneg (v : ℝ) (j : ℤ) : 0 ≤ geometricWeight v j :=
  le_min (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)

private theorem geometricWeight_summable {v : ℝ} (hv : 0 < v) (hv' : v < 1/2) :
    Summable (geometricWeight v) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have hgeom (p : ℝ) (hp : p < 0) : Summable (fun n : ℕ => ((2 : ℝ) ^ p) ^ n) :=
    summable_geometric_of_lt_one (by positivity)
      (by simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hp)
  constructor
  · apply (hgeom (-(1-2*v)) (by linarith)).of_nonneg_of_le
      (fun n : ℕ => geometricWeight_nonneg v n)
    intro n
    calc
      geometricWeight v n ≤ ((2 : ℝ) ^ (-(n : ℤ))) ^ (1-2*v) := min_le_right _ _
      _ = _ := by
        rw [zpow_neg, zpow_natCast, Real.inv_rpow (by positivity),
          ← Real.rpow_neg (by positivity : 0 ≤ (2 : ℝ) ^ n),
          ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
  · apply (hgeom (-2*v) (by linarith)).of_nonneg_of_le
      (fun n : ℕ => geometricWeight_nonneg v (-(n : ℤ)))
    intro n
    calc
      geometricWeight v (-(n : ℤ)) ≤ ((2 : ℝ) ^ (-(-(n : ℤ)))) ^ (-2*v) := min_le_left _ _
      _ = _ := by
        rw [neg_neg, zpow_natCast, ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), mul_comm]

private theorem stopping_weight_le {a s v : ℝ} (ha : 0 < a) (hs : 0 < s)
    (hv : 0 < v) (hv' : v < 1/2) (j : ℤ) :
    let σ := s * (2 : ℝ) ^ (-j)
    min (σ ^ 2)⁻¹ a * min s σ ≤ a ^ (1-v) * s ^ (1-2*v) * geometricWeight v j := by
  let x := (2 : ℝ) ^ (-j)
  have hx : 0 < x := by dsimp [x]; positivity
  let σ := s*x
  have hσ : 0 < σ := mul_pos hs hx
  change min (σ ^ 2)⁻¹ a * min s σ ≤ _
  have hpow :
      ((σ ^ 2)⁻¹) ^ v = s ^ (-2*v) * x ^ (-2*v) := by
    rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity : 0 ≤ σ^2),
      ← Real.rpow_natCast_mul hσ.le]
    push_cast
    dsimp [σ]
    rw [show (2 : ℝ) * -v = -2*v by ring, Real.mul_rpow hs.le hx.le]
  have hpiece : x ^ (-2*v) * min 1 x = geometricWeight v j := by
    change _ = min (x ^ (-2*v)) (x ^ (1-2*v))
    rw [mul_min_of_nonneg _ _ (Real.rpow_nonneg hx.le _), mul_one]
    congr 1
    exact (Real.rpow_add_one hx.ne' (-2*v)).symm.trans (by congr 1; ring)
  calc
    _ ≤ ((σ^2)⁻¹) ^ v * a ^ (1-v) * min s σ :=
      mul_le_mul_of_nonneg_right
        (min_le_power_interpolation (by positivity) ha hv.le (by linarith)) (le_min hs.le hσ.le)
    _ = _ := by
      rw [hpow, show min s σ = s * min 1 x by
        dsimp [σ]; rw [mul_min_of_nonneg _ _ hs.le, mul_one]]
      calc
        _ = a ^ (1-v) * (s ^ (-2*v) * s) * (x ^ (-2*v) * min 1 x) := by ring
        _ = _ := by
          have hss : s ^ (-2*v) * s = s ^ (1-2*v) :=
            (Real.rpow_add_one hs.ne' (-2*v)).symm.trans (by congr 1; ring)
          rw [hpiece, hss]

private theorem sum_weights_of_stopping {φ : SchwartzMap ℝ ℂ}
    {N : ℝ → ℝ} {f h : ℝ → ℂ} {F : Set ℝ} {e a s K v : ℝ}
    (he : 0 < e) (ha : 0 < a) (hs : 0 < s) (hK : 0 < K)
    (hv : 0 < v) (hv' : v < 1/2)
    (hstep : ∀ (A : Finset Tile) {σ : ℝ}, 0 < σ → size A φ f ≤ min s σ →
      density A F N ≤ a * σ ^ 2 →
      ∃ R ⊆ A, size R φ f ≤ σ / 2 ∧ density R F N ≤ a * (σ / 2) ^ 2 ∧
        (∑ U ∈ A, testWeight N φ f h U) ≤ (∑ U ∈ R, testWeight N φ f h U) +
          K * e * min (σ ^ 2)⁻¹ a * min s σ)
    (P : Finset Tile) (hsize : size P φ f ≤ s) :
    (∑ U ∈ P, testWeight N φ f h U) ≤
      K * e * a ^ (1-v) * s ^ (1-2*v) * (∑' j : ℤ, geometricWeight v j) := by
  let σ (j : ℤ) := s * (2 : ℝ) ^ (-j)
  have hσ (j : ℤ) : 0 < σ j := by dsimp [σ]; positivity
  have hnext (j : ℤ) : σ (j+1) = σ j / 2 := by
    dsimp [σ]
    rw [show -(j+1) = -j-1 by omega, zpow_sub₀ two_ne_zero, zpow_one]
    ring
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (max 1 (1 / (a*s^2))) (by norm_num : (1 : ℝ) < 2)
  let j₀ : ℤ := -(n : ℤ)
  have hσ₀ : σ j₀ = s * (2 : ℝ)^n := by simp [σ, j₀]
  have hpow : 1 ≤ (2 : ℝ)^n := (le_max_left _ _).trans hn.le
  have hσbig : s ≤ σ j₀ := by rw [hσ₀]; nlinarith
  have hδbig : 1 ≤ a * (σ j₀)^2 := by
    have hh := (le_max_right (1 : ℝ) (1/(a*s^2))).trans hn.le
    have hmul := (div_le_iff₀ (show 0 < a*s^2 by positivity)).mp hh
    have hsq : (2 : ℝ)^n ≤ ((2 : ℝ)^n)^2 := by nlinarith
    have hb := mul_le_mul_of_nonneg_right hsq (show 0 ≤ a*s^2 by positivity)
    rw [hσ₀]
    nlinarith
  let B := K * e * a ^ (1-v) * s ^ (1-2*v)
  let w := testWeight N φ f h
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hiter (m : ℕ) : ∃ R ⊆ P,
      size R φ f ≤ min s (σ (j₀+m)) ∧ density R F N ≤ a*(σ (j₀+m))^2 ∧
      (∑ U ∈ P, w U) ≤ (∑ U ∈ R, w U) +
        B * ∑ k ∈ Finset.range m, geometricWeight v (j₀+k) := by
    induction m with
    | zero =>
      refine ⟨P, Subset.rfl, ?_, ?_, by simp⟩
      · simpa using le_min hsize (hsize.trans hσbig)
      · simpa using ((density_le_two_ninths P F N).trans (by norm_num : 2/9 ≤ (1 : ℝ))).trans hδbig
    | succ m ih =>
      obtain ⟨R, hRP, hRs, hRd, hsum⟩ := ih
      obtain ⟨A, hAR, hAs, hAd, hsum'⟩ := hstep R (hσ (j₀+m)) hRs hRd
      have hidx : σ (j₀+↑(m+1)) = σ (j₀+m)/2 := by
        rw [Nat.cast_add, Nat.cast_one, ← add_assoc, hnext]
      refine ⟨A, hAR.trans hRP, le_min ((size_mono (hAR.trans hRP) φ f).trans hsize)
        (hidx.symm ▸ hAs), hidx.symm ▸ hAd, ?_⟩
      have hcoeff := mul_le_mul_of_nonneg_left (stopping_weight_le ha hs hv hv' (j₀+m))
        (show 0 ≤ K*e by positivity)
      rw [Finset.sum_range_succ, mul_add]
      dsimp [B] at *
      dsimp [σ] at hsum' hcoeff
      linarith
  have hsm := geometricWeight_summable hv hv'
  have hsum (m : ℕ) :
      (∑ k ∈ Finset.range m, geometricWeight v (j₀+k)) ≤ ∑' j, geometricWeight v j := by
    have hinj : Function.Injective (fun k : ℕ => j₀+(k:ℤ)) :=
      fun k l hkl => by exact_mod_cast add_left_cancel hkl
    rw [← Finset.sum_image hinj.injOn]
    exact hsm.sum_le_tsum _ (fun j _ => geometricWeight_nonneg v j)
  let L := ∑ U ∈ P, Real.sqrt U.length * ‖∫ x, testPacket N φ h U x‖
  have htotal (m : ℕ) : (∑ U ∈ P, w U) ≤ σ (j₀+m) * L +
      B * ∑' j, geometricWeight v j := by
    obtain ⟨R, hRP, hRs, _, hsumR⟩ := hiter m
    have hrem : (∑ U ∈ R, w U) ≤ σ (j₀+m) * L := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum (g := fun U => σ (j₀+m) *
        (Real.sqrt U.length * ‖∫ x, testPacket N φ h U x‖)) ?_).trans ?_
      · intro U hU
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((norm_coefficient_le_size R φ f hU).trans
          (mul_le_mul_of_nonneg_right (hRs.trans (min_le_right _ _)) (Real.sqrt_nonneg _)))
          (norm_nonneg _)
      · exact Finset.sum_le_sum_of_subset_of_nonneg hRP
          (fun U _ _ => mul_nonneg (hσ _).le (by positivity))
    exact hsumR.trans (add_le_add hrem (mul_le_mul_of_nonneg_left (hsum m) hB))
  have hlim : Tendsto (fun m : ℕ => σ (j₀+m) * L) atTop (𝓝 0) := by
    have h := (((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (2 : ℝ)⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul
        (σ j₀)).mul_const L)
    have hσm (m : ℕ) : σ (j₀+m) = σ j₀ * ((2 : ℝ)⁻¹)^m := by
      dsimp [σ]
      rw [neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg (2 : ℝ) (m : ℤ), zpow_natCast, inv_pow]
      ring
    simpa only [hσm, mul_zero, zero_mul] using h
  have hlim' := hlim.add_const (B * ∑' j, geometricWeight v j)
  simpa only [zero_add, B] using le_of_tendsto_of_tendsto' tendsto_const_nhds hlim' htotal

private def exceptional (E : Set ℝ) (τ : ℝ) : Set ℝ :=
  {x | ENNReal.ofReal τ < intervalMaximal (oneOn E) x}

private theorem measurableSet_exceptional (E : Set ℝ) (τ : ℝ) :
    MeasurableSet (exceptional E τ) :=
  (isOpen_intervalMaximal_superlevel _ _).measurableSet

private theorem intervalMaximal_oneOn_le_one (E : Set ℝ) (x : ℝ) :
    intervalMaximal (oneOn E) x ≤ 1 := by
  refine iSup_le fun a => iSup_le fun b => iSup_le fun hx => ?_
  have hlen : 0 < b-a := sub_pos.mpr (hx.1.trans hx.2)
  apply (ENNReal.div_le_iff (ENNReal.ofReal_ne_zero_iff.mpr hlen) ENNReal.ofReal_ne_top).2
  rw [one_mul, ← Real.volume_Ioo, ← setLIntegral_one]
  exact lintegral_mono fun y => by
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (oneOn_nonneg E y)]
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (oneOn_le_one E y)

private theorem measure_exceptional_le {E : Set ℝ} {τ : ℝ}
    (hE : MeasurableSet E) (hEv : volume E < ∞) (hτ : 0 < τ) :
    volume (exceptional E τ) ≤ 10 * volume E / ENNReal.ofReal τ := by
  let w := oneOn E ∘ lineCoord
  have hwi : Integrable (oneOn E) volume :=
    (integrable_indicator_iff hE).mpr (integrableOn_const hEv.ne)
  have hw : Integrable w volume :=
    lineCoord_measurePreserving.integrable_comp_of_integrable hwi
  have hn : (∫ x, ‖w x‖) = (volume E).toReal := by
    change (∫ x, ‖oneOn E (lineCoord x)‖) = _
    rw [lineCoord_measurePreserving.integral_comp lineCoord.measurableEmbedding (fun y => ‖oneOn E y‖)]
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (oneOn_nonneg E _)]
    exact integral_indicator_one hE
  rw [← lineCoord_measurePreserving.measure_preimage_emb lineCoord.measurableEmbedding]
  have hsub : lineCoord ⁻¹' exceptional E τ ⊆
      {x | ENNReal.ofReal (τ / 2) < AN06.Maximal.centeredBallMaximal w x} := by
    intro x hx
    change ENNReal.ofReal τ < intervalMaximal (oneOn E) (lineCoord x) at hx
    rw [intervalMaximal_eq_uncenteredBallMaximal] at hx
    have hh := hx.trans_le (AN06.Maximal.uncenteredBallMaximal_le_centered w x)
    simp only [pow_one] at hh
    change ENNReal.ofReal (τ / 2) < AN06.Maximal.centeredBallMaximal w x
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
    apply (ENNReal.div_lt_iff (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ 0)) (Or.inl (by simp))).2
    simpa only [mul_comm] using hh
  calc
    _ ≤ volume {x | ENNReal.ofReal (τ / 2) < AN06.Maximal.centeredBallMaximal w x} :=
      measure_mono hsub
    _ ≤ (5 : ℝ≥0∞) ^ (1 : ℕ) * ENNReal.ofReal (∫ x, ‖w x‖) / ENNReal.ofReal (τ/2) :=
      AN06.Maximal.centeredBallMaximal_weak_one 1 (by decide) w hw (τ/2) (half_pos hτ)
    _ = _ := by
      rw [pow_one, hn, ENNReal.ofReal_toReal hEv.ne,
        ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
      simp only [div_eq_mul_inv]
      rw [ENNReal.mul_inv (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr hτ))
        (Or.inl ENNReal.ofReal_ne_top), inv_inv]
      calc
        _ = (5 * 2 : ℝ≥0∞) * volume E * (ENNReal.ofReal τ)⁻¹ := by ring
        _ = _ := by norm_num

private theorem interval_mass_of_maximal {E : Set ℝ} (hE : MeasurableSet E)
    {τ x a b : ℝ} (hx : x ∈ Ioo a b)
    (hmax : intervalMaximal (oneOn E) x ≤ ENNReal.ofReal τ) :
    volume (Ioo a b ∩ E) ≤ ENNReal.ofReal τ * ENNReal.ofReal (b-a) := by
  have hlen : 0 < b-a := sub_pos.mpr (hx.1.trans hx.2)
  have h := (intervalAverage_le_intervalMaximal (oneOn E) hx).trans hmax
  have heq : (fun y => ‖oneOn E y‖ₑ) = E.indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext y
    by_cases hy : y ∈ E <;> simp [oneOn, hy]
  rw [heq, lintegral_indicator_const hE, Measure.restrict_apply hE, inter_comm, one_mul] at h
  exact (ENNReal.div_le_iff (ENNReal.ofReal_ne_zero_iff.mpr hlen) ENNReal.ofReal_ne_top).mp h

open private squareDecay squareDecay_nonneg squareDecay_integrable squareDecay_integral
  from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.TimeFrequency.TreeDensityGeometry

private def radiusFactor (c l x : ℝ) : ℝ := 1 + |x-c|/l

private theorem one_le_radiusFactor (c x : ℝ) {l : ℝ} (hl : 0 < l) :
    1 ≤ radiusFactor c l x := by
  unfold radiusFactor
  exact le_add_of_nonneg_right (by positivity)

private theorem radiusFactor_pos (c x : ℝ) {l : ℝ} (hl : 0 < l) :
    0 < radiusFactor c l x := zero_lt_one.trans_le (one_le_radiusFactor c x hl)

private theorem squareDecay_eq (c l x : ℝ) :
    squareDecay c l x = ((radiusFactor c l x)^2)⁻¹ := rfl

private theorem radiusFactor_triangle (x c y : ℝ) {l : ℝ} (hl : 0 < l) :
    radiusFactor x l y ≤ radiusFactor c l y * radiusFactor c l x := by
  have hd := div_le_div_of_nonneg_right (abs_sub_le y c x) hl.le
  rw [abs_sub_comm c x, add_div] at hd
  unfold radiusFactor
  nlinarith [mul_nonneg (div_nonneg (abs_nonneg (y-c)) hl.le)
    (div_nonneg (abs_nonneg (x-c)) hl.le)]

private theorem squareDecay_shift (x c y : ℝ) {l : ℝ} (hl : 0 < l) :
    squareDecay c l y ≤ (radiusFactor c l x)^2 * squareDecay x l y := by
  have h := pow_le_pow_left₀ (radiusFactor_pos x y hl).le
    (radiusFactor_triangle x c y hl) 2
  simp only [mul_pow] at h
  simp only [squareDecay_eq, ← div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos (radiusFactor_pos x y hl) 2)).2
  rw [← div_eq_inv_mul]
  exact (div_le_iff₀ (pow_pos (radiusFactor_pos c y hl) 2)).2 (by simpa [mul_comm] using h)

/-- Dyadic dilates centered at the maximal-function test point bound the
mass of the input against an integrable power of the radial envelope. -/
private theorem squareDecay_mass {E : Set ℝ} (hE : MeasurableSet E)
    {x l τ : ℝ} (hl : 0 < l) (hτ : 0 < τ)
    (hmax : intervalMaximal (oneOn E) x ≤ ENNReal.ofReal τ) :
    (∫ y in E, squareDecay x l y) ≤ 8 * τ * l := by
  let R (n : ℕ) : ℝ := (2 : ℝ)^n * l
  let A (n : ℕ) := Ioo (x - R (n+1)) (x + R (n+1)) ∩ E
  have hR (n : ℕ) : 0 < R n := by dsimp [R]; positivity
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_Ioo.inter hE
  let c (n : ℕ) : ℝ≥0∞ := (1/4 : ℝ≥0∞)^n
  have hdom (y : ℝ) : E.indicator (fun z => ENNReal.ofReal (squareDecay x l z)) y ≤
      ∑' n, (A n).indicator (fun _ => c n) y := by
    by_cases hy : y ∈ E
    · have hex : ∃ n : ℕ, |y-x| < R (n+1) := by
        obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (|y-x|/l) (by norm_num : (1:ℝ)<2)
        refine ⟨n, ?_⟩
        dsimp [R]
        rw [pow_succ]
        exact ((div_lt_iff₀ hl).mp hn).trans_le
          (by nlinarith [show 0 ≤ (2:ℝ)^n * l by positivity])
      let n := Nat.find hex
      have hny : |y-x| < R (n+1) := Nat.find_spec hex
      have hyA : y ∈ A n := by
        constructor
        · have h := abs_lt.mp hny
          exact ⟨by linarith [h.1], by linarith [h.2]⟩
        · exact hy
      have hbase : (2 : ℝ)^n ≤ radiusFactor x l y := by
        by_cases hn : n = 0
        · simpa [hn] using one_le_radiusFactor x y hl
        · have hn' : n-1 < n := Nat.sub_lt (Nat.pos_of_ne_zero hn) (by decide)
          have h := not_lt.mp (Nat.find_min hex hn')
          rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)] at h
          change (2 : ℝ)^n * l ≤ |y-x| at h
          have hh := (le_div_iff₀ hl).mpr h
          unfold radiusFactor
          linarith
      rw [indicator_of_mem hy]
      calc
        _ ≤ c n := by
          have hreal : squareDecay x l y ≤ (1/4 : ℝ)^n := by
            rw [squareDecay_eq]
            calc
              _ ≤ (((2 : ℝ)^n)^2)⁻¹ :=
                inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hbase 2)
              _ = _ := by
                rw [← pow_mul, mul_comm, pow_mul, ← inv_pow]
                norm_num
          rw [show c n = ENNReal.ofReal ((1/4 : ℝ)^n) by
            rw [ENNReal.ofReal_pow (by norm_num : 0 ≤ (1/4:ℝ)), ENNReal.ofReal_div_of_pos
              (by norm_num : 0 < (4:ℝ)), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]]
          exact ENNReal.ofReal_le_ofReal hreal
        _ = (A n).indicator (fun _ => c n) y := (indicator_of_mem hyA (fun _ : ℝ => c n)).symm
        _ ≤ _ := ENNReal.le_tsum (f := fun n => (A n).indicator (fun _ => c n) y) n
    · rw [indicator_of_notMem hy]
      exact bot_le
  have hsum : (∫⁻ y in E, ENNReal.ofReal (squareDecay x l y)) ≤ ENNReal.ofReal (8*τ*l) := by
    rw [← lintegral_indicator hE]
    refine (lintegral_mono hdom).trans ?_
    rw [lintegral_tsum (fun n => (measurable_const.indicator (hA n)).aemeasurable)]
    simp_rw [lintegral_indicator_const (hA _)]
    have hvol (n : ℕ) : volume (A n) ≤ ENNReal.ofReal (τ * (4*l*(2:ℝ)^n)) := by
      have hx : x ∈ Ioo (x - R (n+1)) (x + R (n+1)) :=
        ⟨by linarith [hR (n+1)], by linarith [hR (n+1)]⟩
      convert interval_mass_of_maximal hE hx hmax using 1
      rw [← ENNReal.ofReal_mul hτ.le]
      dsimp [R]
      rw [pow_succ]
      congr 1
      ring
    calc
      _ ≤ ∑' n, ENNReal.ofReal (4*τ*l) * (1/2 : ℝ≥0∞)^n := by
        apply ENNReal.tsum_le_tsum
        intro n
        calc
          _ ≤ c n * ENNReal.ofReal (τ * (4*l*(2:ℝ)^n)) := mul_le_mul_right (hvol n) _
          _ = _ := by
            rw [show τ * (4*l*(2:ℝ)^n) = (4*τ*l)*(2:ℝ)^n by ring,
              ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤2),
              ENNReal.ofReal_ofNat]
            dsimp [c]
            rw [mul_left_comm, ← mul_pow, show (1/4 : ℝ≥0∞)*2 = 1/2 by
              have h := congrArg ENNReal.ofReal (show (1/4 : ℝ)*2 = 1/2 by norm_num)
              simpa only [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/4),
                ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 4),
                ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2),
                ENNReal.ofReal_ofNat, ENNReal.ofReal_one] using h]
      _ = _ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, show (1-1/2 : ℝ≥0∞)⁻¹ = 2 by norm_num,
          ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
  have hi := (squareDecay_integrable x hl).integrableOn (s := E)
  have heq : ENNReal.ofReal (∫ y in E, squareDecay x l y) =
      ∫⁻ y in E, ENNReal.ofReal (squareDecay x l y) :=
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (squareDecay_nonneg x l))
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (heq ▸ hsum)

private theorem packet_power_envelope (φ : SchwartzMap ℝ ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Tile) (x : ℝ),
      ‖packet φ P x‖ ≤ (C / Real.sqrt P.length) * ((radiusFactor P.time.center P.length x)^6)⁻¹ := by
  obtain ⟨C, hC, hbound⟩ := packet_envelope φ 6 (by norm_num)
  refine ⟨C, hC, fun P x => ?_⟩
  have h := hbound P x
  change ‖packet φ P x‖ ≤ C * P.length ^ (-(1/2:ℝ)) *
    radiusFactor P.time.center P.length x ^ (-(6:ℝ)) at h
  rw [Real.rpow_neg P.length_pos.le, ← Real.sqrt_eq_rpow,
    Real.rpow_neg (radiusFactor_pos _ _ P.length_pos).le, Real.rpow_ofNat] at h
  simpa only [div_eq_mul_inv] using h

private theorem coefficient_of_maximal {φ : SchwartzMap ℝ ℂ} {C : ℝ} (hC : 0 < C)
    (hpacket : ∀ (P : Tile) (x : ℝ),
      ‖packet φ P x‖ ≤ (C / Real.sqrt P.length) * ((radiusFactor P.time.center P.length x)^6)⁻¹)
    {E : Set ℝ} {f : ℝ → ℂ} (hE : MeasurableSet E) (hf : MemLp f 2 volume)
    (hfE : ∀ y, ‖f y‖ ≤ oneOn E y) (P : Tile) {x τ : ℝ} (hτ : 0 < τ)
    (hmax : intervalMaximal (oneOn E) x ≤ ENNReal.ofReal τ) :
    ‖coefficient φ f P‖ ≤ 8*C*τ*Real.sqrt P.length * radiusFactor P.time.center P.length x ^ 2 := by
  let l := P.length
  let c := P.time.center
  have hl : 0 < l := P.length_pos
  let b := C / Real.sqrt l * radiusFactor c l x ^ 2
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hbound (y : ℝ) : ‖f y * star (packet φ P y)‖ ≤
      b * E.indicator (squareDecay x l) y := by
    have hw := hpacket P y
    change ‖packet φ P y‖ ≤ C / Real.sqrt l * ((radiusFactor c l y)^6)⁻¹ at hw
    have hpow : (radiusFactor c l y)^2 ≤ (radiusFactor c l y)^6 :=
      pow_le_pow_right₀ (one_le_radiusFactor c y hl) (by decide)
    have hw' := hw.trans (mul_le_mul_of_nonneg_left
      (inv_anti₀ (pow_pos (radiusFactor_pos c y hl) 2) hpow)
      (div_nonneg hC.le (Real.sqrt_nonneg _)))
    rw [← squareDecay_eq] at hw'
    have hs := squareDecay_shift x c y hl
    rw [norm_mul, norm_star]
    by_cases hy : y ∈ E
    · rw [indicator_of_mem hy]
      have hfy : ‖f y‖ ≤ 1 := (hfE y).trans (oneOn_le_one E y)
      calc
        _ ≤ ‖packet φ P y‖ := mul_le_of_le_one_left (norm_nonneg _) hfy
        _ ≤ (C / Real.sqrt l) * squareDecay c l y := hw'
        _ ≤ (C / Real.sqrt l) * (radiusFactor c l x ^ 2 * squareDecay x l y) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
        _ = _ := by dsimp [b]; ring
    · have hz : f y = 0 := norm_le_zero_iff.mp (by simpa [oneOn, hy] using hfE y)
      simp [hy, hz]
  change ‖∫ y, f y * star (packet φ P y)‖ ≤ _
  calc
    _ ≤ ∫ y, ‖f y * star (packet φ P y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, b * E.indicator (squareDecay x l) y :=
      integral_mono (integrable_packet_coefficient φ P hf).norm
        (((squareDecay_integrable x hl).indicator hE).const_mul b) hbound
    _ = b * ∫ y in E, squareDecay x l y := by rw [integral_const_mul, integral_indicator hE]
    _ ≤ b * (8*τ*l) := mul_le_mul_of_nonneg_left (squareDecay_mass hE hl hτ hmax) hb
    _ = _ := by
      change b * (8*τ*l) = 8*C*τ*Real.sqrt l * radiusFactor c l x ^ 2
      dsimp [b]
      have hs : 0 < Real.sqrt l := Real.sqrt_pos.2 hl
      field_simp
      rw [Real.sq_sqrt hl.le]
      ring

private theorem same_time_active_unique {P R : Tile} {ν : ℝ} (h : P.time = R.time)
    (hP : ν ∈ P.frequency.right.carrier) (hR : ν ∈ R.frequency.right.carrier) : P = R := by
  have hf : P.frequency = R.frequency :=
    DyadicInterval.eq_of_level_of_mem
      (show -P.time.1 = -R.time.1 by rw [h])
      (DyadicInterval.right_subset P.frequency hP) (DyadicInterval.right_subset R.frequency hR)
  have hi : P.frequencyIndex = R.frequencyIndex := congrArg Prod.snd hf
  cases P
  cases R
  cases h
  cases hi
  rfl

private theorem distance_of_notMem_triple {I J : DyadicInterval} {x : ℝ}
    (hIJ : I.carrier ⊆ J.carrier) (hx : x ∉ tripleInterval J) :
    J.length ≤ |x - I.center| := by
  have hc := hIJ I.center_mem
  change J.lower ≤ I.center ∧ I.center < J.upper at hc
  change ¬ (J.lower - J.length ≤ x ∧ x < J.upper + J.length) at hx
  simp only [not_and_or, not_le, not_lt] at hx
  rcases hx with hx | hx
  · exact (show J.length ≤ -(x-I.center) by linarith [hc.1]).trans (neg_le_abs _)
  · exact (show J.length ≤ x-I.center by linarith [hc.2]).trans (le_abs_self _)

private theorem weights_at_one_time {φ : SchwartzMap ℝ ℂ} {C : ℝ} (hC : 0 < C)
    (hpacket : ∀ (P : Tile) (x : ℝ),
      ‖packet φ P x‖ ≤ (C / Real.sqrt P.length) * ((radiusFactor P.time.center P.length x)^6)⁻¹)
    {E F : Set ℝ} {f h : ℝ → ℂ} {N : ℝ → ℝ} {τ : ℝ}
    (hE : MeasurableSet E) (hf : MemLp f 2 volume) (hfE : ∀ y, ‖f y‖ ≤ oneOn E y)
    (hN : Measurable N) (hh : Measurable h) (hhF : ∀ y, ‖h y‖ ≤ oneOn F y) (hτ : 0 < τ)
    (hFmax : ∀ x ∈ F, intervalMaximal (oneOn E) x ≤ ENNReal.ofReal τ)
    (A : Finset Tile) (I J : DyadicInterval) (hI : ∀ P ∈ A, P.time = I)
    (hIJ : I.carrier ⊆ J.carrier) (hFJ : ∀ x ∈ F, x ∉ tripleInterval J) :
    (∑ P ∈ A, testWeight N φ f h P) ≤
      (16*C^2*τ) * (I.length * (I.length/J.length)^2) := by
  let l := I.length
  let c := I.center
  have hl : 0 < l := I.length_pos
  let k := 8*C^2*τ*(l/J.length)^2
  have hk : 0 ≤ k := by dsimp [k]; positivity
  let g (P : Tile) (x : ℝ) : ℝ := ‖coefficient φ f P‖ * ‖testPacket N φ h P x‖
  have hgi (P : Tile) : Integrable (g P) volume :=
    (testPacket_integrable φ P hN hh hhF).norm.const_mul _
  have hone (x : ℝ) (P : Tile) (hP : P ∈ A) :
      g P x ≤ k * squareDecay c l x := by
    by_cases hact : N x ∈ P.frequency.right.carrier
    · by_cases hFx : x ∈ F
      · have coeff := coefficient_of_maximal hC hpacket hE hf hfE P hτ (hFmax x hFx)
        have env := hpacket P x
        let u := radiusFactor c l x
        have hu : 0 < u := radiusFactor_pos c x hl
        change ‖coefficient φ f P‖ ≤
          8*C*τ*Real.sqrt P.time.length * radiusFactor P.time.center P.time.length x ^ 2 at coeff
        change ‖packet φ P x‖ ≤
          C / Real.sqrt P.time.length * (radiusFactor P.time.center P.time.length x ^ 6)⁻¹ at env
        rw [hI P hP] at coeff env
        change ‖coefficient φ f P‖ ≤ 8*C*τ*Real.sqrt l * u^2 at coeff
        change ‖packet φ P x‖ ≤ C / Real.sqrt l * (u^6)⁻¹ at env
        have hd := distance_of_notMem_triple hIJ (hFJ x hFx)
        have hdu : J.length / l ≤ u := by
          have := div_le_div_of_nonneg_right hd hl.le
          unfold u radiusFactor
          dsimp only [c]
          linarith
        have hdec : (u^2)⁻¹ ≤ (l/J.length)^2 := by
          calc
            _ ≤ ((J.length/l)^2)⁻¹ := inv_anti₀ (pow_pos (div_pos J.length_pos hl) 2)
              (pow_le_pow_left₀ (div_pos J.length_pos hl).le hdu 2)
            _ = _ := by rw [← inv_pow, inv_div]
        have hprod : (8*C*τ*Real.sqrt l*u^2)*(C/Real.sqrt l*(u^6)⁻¹) =
            (8*C^2*τ) * ((u^2)⁻¹ * (u^2)⁻¹) := by
          have hsqrt := (Real.sqrt_pos.2 hl).ne'
          field_simp
        simp only [g, testPacket, indicator_of_mem hact, norm_mul, norm_star, ← mul_assoc]
        calc
          _ ≤ ‖coefficient φ f P‖ * ‖packet φ P x‖ :=
            mul_le_of_le_one_right (by positivity) ((hhF x).trans (oneOn_le_one F x))
          _ ≤ (8*C*τ*Real.sqrt l*u^2)*(C/Real.sqrt l*(u^6)⁻¹) := by gcongr
          _ = _ := hprod
          _ ≤ k * squareDecay c l x := by
            rw [squareDecay_eq]
            change (8*C^2*τ) * ((u^2)⁻¹ * (u^2)⁻¹) ≤ k * (u^2)⁻¹
            rw [← mul_assoc]
            dsimp only [k]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hdec (by positivity)) (by positivity)
      · have hz : h x = 0 := norm_le_zero_iff.mp (by simpa [oneOn, hFx] using hhF x)
        simp [g, testPacket, hact, hz, mul_nonneg hk (squareDecay_nonneg c l x)]
    · simpa [g, testPacket, hact] using mul_nonneg hk (squareDecay_nonneg c l x)
  have hpoint (x : ℝ) : (∑ P ∈ A, g P x) ≤ k * squareDecay c l x := by
    let B := A.filter (fun P => N x ∈ P.frequency.right.carrier)
    have hsum : (∑ P ∈ A, g P x) = ∑ P ∈ B, g P x := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro P _
      by_cases hact : N x ∈ P.frequency.right.carrier <;> simp [g, testPacket, hact]
    have hcard : B.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro P hP R hR
      obtain ⟨hP, hp⟩ := Finset.mem_filter.mp hP
      obtain ⟨hR, hr⟩ := Finset.mem_filter.mp hR
      exact same_time_active_unique ((hI P hP).trans (hI R hR).symm) hp hr
    rw [hsum]
    calc
      _ ≤ ∑ _P ∈ B, k * squareDecay c l x :=
        Finset.sum_le_sum (fun P hP => hone x P (Finset.mem_filter.mp hP).1)
      _ = (B.card : ℝ) * (k * squareDecay c l x) := by simp
      _ ≤ _ := mul_le_of_le_one_left (mul_nonneg hk (squareDecay_nonneg c l x))
        (by exact_mod_cast hcard)
  calc
    _ ≤ ∑ P ∈ A, ∫ x, g P x := by
      apply Finset.sum_le_sum
      intro P _
      dsimp only [testWeight, g]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (norm_nonneg _)
    _ = ∫ x, ∑ P ∈ A, g P x := (integral_finsetSum _ (fun P _ => hgi P)).symm
    _ ≤ ∫ x, k * squareDecay c l x := integral_mono
      (integrable_finsetSum _ (fun P _ => hgi P))
      ((squareDecay_integrable c hl).const_mul _) hpoint
    _ = _ := by rw [integral_const_mul, squareDecay_integral c hl]; dsimp [k, l]; ring

private theorem dyadic_length_sum_le {A : Finset DyadicInterval} {V : Set ℝ}
    (hVv : volume V < ∞) (hA : (↑A : Set DyadicInterval).PairwiseDisjoint DyadicInterval.carrier)
    (hAV : ∀ I ∈ A, I.carrier ⊆ V) :
    (∑ I ∈ A, I.length) ≤ (volume V).toReal := by
  have hvol := measure_biUnion_finset (μ := (volume : Measure ℝ)) hA
    (fun I _ => I.measurableSet_carrier)
  simp_rw [DyadicInterval.volume_carrier] at hvol
  rw [← ENNReal.ofReal_sum_of_nonneg (fun I _ => I.length_pos.le)] at hvol
  have hsub : (⋃ I ∈ A, I.carrier) ⊆ V := by
    intro x hx
    simp only [mem_iUnion] at hx
    obtain ⟨I, hI, hx⟩ := hx
    exact hAV I hI hx
  have hb := measure_mono (μ := (volume : Measure ℝ)) hsub
  rw [hvol, ← ENNReal.ofReal_toReal hVv.ne] at hb
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hb

private theorem dyadic_maximal_cover (A : Finset DyadicInterval) :
    ∃ B ⊆ A, (↑B : Set DyadicInterval).PairwiseDisjoint DyadicInterval.carrier ∧
      ∀ I ∈ A, ∃ J ∈ B, I.carrier ⊆ J.carrier := by
  let B := A.filter fun I => ∀ J ∈ A, I.carrier ⊆ J.carrier → J = I
  have hmax {J : DyadicInterval} (hJ : J ∈ B) :
      ∀ K ∈ A, J.carrier ⊆ K.carrier → K = J := (Finset.mem_filter.mp hJ).2
  refine ⟨B, Finset.filter_subset _ _, ?_, ?_⟩
  · intro I hI J hJ hij
    rcases le_total I.1 J.1 with h | h
    · exact (DyadicInterval.subset_or_disjoint_of_level h).resolve_left
        (fun hsub => hij (hmax hI J (Finset.mem_filter.mp hJ).1 hsub).symm)
    · exact ((DyadicInterval.subset_or_disjoint_of_level h).resolve_left
        (fun hsub => hij (hmax hJ I (Finset.mem_filter.mp hI).1 hsub))).symm
  · intro I hI
    let S := A.filter fun J => I.carrier ⊆ J.carrier
    have hS : S.Nonempty := ⟨I, Finset.mem_filter.mpr ⟨hI, Subset.rfl⟩⟩
    obtain ⟨J, hJ, hbest⟩ := S.exists_max_image (fun J => J.1) hS
    obtain ⟨hJA, hIJ⟩ := Finset.mem_filter.mp hJ
    refine ⟨J, Finset.mem_filter.mpr ⟨hJA, ?_⟩, hIJ⟩
    intro K hK hJK
    have hKS : K ∈ S := Finset.mem_filter.mpr ⟨hK, hIJ.trans hJK⟩
    have hlev := DyadicInterval.length_le_iff.mp (DyadicInterval.length_le_of_subset hJK)
    exact DyadicInterval.eq_of_level_of_mem ((hbest K hKS).antisymm hlev)
      (hJK J.center_mem) J.center_mem

private theorem dyadic_descendant_weight (A : Finset DyadicInterval) (J : DyadicInterval)
    (hA : ∀ I ∈ A, I.carrier ⊆ J.carrier) :
    (∑ I ∈ A, I.length * (I.length/J.length)^2) ≤ 2*J.length := by
  let S := A.image Prod.fst
  have hSJ (j : ℤ) (hj : j ∈ S) : j ≤ J.1 := by
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hj
    exact DyadicInterval.length_le_iff.mp (DyadicInterval.length_le_of_subset (hA I hI))
  let d (j : ℤ) := (J.1-j).toNat
  have hd (j : ℤ) (hj : j ∈ S) : (d j : ℤ) = J.1-j :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hSJ j hj))
  have hd_inj : Set.InjOn d (↑S : Set ℤ) := by
    intro j hj k hk heq
    have h := congrArg (fun n : ℕ => (n : ℤ)) heq
    rw [hd j hj, hd k hk] at h
    omega
  have hknown : (∑ j ∈ S, (1/4 : ℝ)^(d j)) ≤ 2 := by
    rw [← Finset.sum_image hd_inj]
    have hg := (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/4:ℝ))
      (by norm_num : (1/4:ℝ) < 1)).sum_le_tsum (S.image d) (fun n _ => by positivity)
    rw [tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1/4:ℝ))
      (by norm_num : (1/4:ℝ) < 1)] at hg
    exact hg.trans (by norm_num)
  have hlevel (j : ℤ) (hj : j ∈ S) :
      (∑ I ∈ A.filter (fun I => I.1 = j), I.length * (I.length/J.length)^2) ≤
        J.length * (1/4 : ℝ)^(d j) := by
    let T := A.filter (fun I => I.1 = j)
    have hpair : (↑T : Set DyadicInterval).PairwiseDisjoint DyadicInterval.carrier := by
      intro I hI K hK hne
      change Disjoint I.carrier K.carrier
      rw [Set.disjoint_left]
      intro x hx hx'
      exact hne (DyadicInterval.eq_of_level_of_mem
        (((Finset.mem_filter.mp hI).2).trans ((Finset.mem_filter.mp hK).2).symm) hx hx')
    have hlen := dyadic_length_sum_le
      (V := J.carrier) (by rw [J.volume_carrier]; exact ENNReal.ofReal_lt_top) hpair
      (fun I hI => hA I (Finset.mem_filter.mp hI).1)
    rw [J.volume_carrier, ENNReal.toReal_ofReal J.length_pos.le] at hlen
    calc
      _ = ∑ I ∈ T, I.length * (1/4:ℝ)^(d j) := by
        apply Finset.sum_congr rfl
        intro I hI
        have hi := (Finset.mem_filter.mp hI).2
        congr 1
        change ((2:ℝ)^I.1 / (2:ℝ)^J.1)^2 = _
        rw [hi, ← zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0),
          show j-J.1 = -(d j : ℤ) by rw [hd j hj]; omega,
          zpow_neg, zpow_natCast, ← inv_pow, ← pow_mul, mul_comm, pow_mul]
        norm_num
      _ ≤ _ := by rw [← Finset.sum_mul]; gcongr
  calc
    _ = ∑ j ∈ S, ∑ I ∈ A.filter (fun I => I.1 = j), I.length * (I.length/J.length)^2 :=
      (Finset.sum_fiberwise_of_maps_to (fun I hI => Finset.mem_image_of_mem Prod.fst hI) _).symm
    _ ≤ ∑ j ∈ S, J.length * (1/4:ℝ)^(d j) := Finset.sum_le_sum hlevel
    _ ≤ 2*J.length := by
      rw [← Finset.mul_sum, mul_comm 2 J.length]
      exact mul_le_mul_of_nonneg_left hknown J.length_pos.le

private theorem weights_at_one_top {φ : SchwartzMap ℝ ℂ} {C : ℝ} (hC : 0 < C)
    (hpacket : ∀ (P : Tile) (x : ℝ),
      ‖packet φ P x‖ ≤ (C / Real.sqrt P.length) * ((radiusFactor P.time.center P.length x)^6)⁻¹)
    {E F : Set ℝ} {f h : ℝ → ℂ} {N : ℝ → ℝ} {τ : ℝ}
    (hE : MeasurableSet E) (hf : MemLp f 2 volume) (hfE : ∀ y, ‖f y‖ ≤ oneOn E y)
    (hN : Measurable N) (hh : Measurable h) (hhF : ∀ y, ‖h y‖ ≤ oneOn F y) (hτ : 0 < τ)
    (hFmax : ∀ x ∈ F, intervalMaximal (oneOn E) x ≤ ENNReal.ofReal τ)
    (A : Finset Tile) (J : DyadicInterval) (hI : ∀ P ∈ A, P.time.carrier ⊆ J.carrier)
    (hFJ : ∀ x ∈ F, x ∉ tripleInterval J) :
    (∑ P ∈ A, testWeight N φ f h P) ≤ 32*C^2*τ*J.length := by
  let B := A.image Tile.time
  have hBJ (I : DyadicInterval) (hI' : I ∈ B) : I.carrier ⊆ J.carrier := by
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hI'
    exact hI P hP
  have h₁ := Finset.sum_fiberwise_of_maps_to (s := A) (t := B)
    (fun P hP => Finset.mem_image_of_mem Tile.time hP) (testWeight N φ f h)
  rw [← h₁]
  calc
    _ ≤ ∑ I ∈ B, (16*C^2*τ) * (I.length*(I.length/J.length)^2) := by
      apply Finset.sum_le_sum
      intro I hI
      exact weights_at_one_time hC hpacket hE hf hfE hN hh hhF hτ hFmax _ I J
        (fun P hP => (Finset.mem_filter.mp hP).2) (hBJ I hI) hFJ
    _ = (16*C^2*τ) * ∑ I ∈ B, I.length*(I.length/J.length)^2 := (Finset.mul_sum ..).symm
    _ ≤ (16*C^2*τ) * (2*J.length) :=
      mul_le_mul_of_nonneg_left (dyadic_descendant_weight B J hBJ) (by positivity)
    _ = _ := by ring

private theorem tripleInterval_volume (J : DyadicInterval) :
    volume (tripleInterval J) = ENNReal.ofReal (3*J.length) := by
  change volume (Ico (J.lower - J.length) (J.upper + J.length)) = _
  rw [Real.volume_Ico]
  congr 1
  linarith [J.upper_sub_lower]

/-- The exceptional set is enlarged by triples of the maximal time intervals
among the exceptional tiles. Their disjointness gives the measure budget for
this enlargement and yields geometric decay for the descendant intervals. -/
private theorem exceptional_major_subset {φ : SchwartzMap ℝ ℂ} {C : ℝ} (hC : 0 < C)
    (hpacket : ∀ (P : Tile) (x : ℝ),
      ‖packet φ P x‖ ≤ (C / Real.sqrt P.length) * ((radiusFactor P.time.center P.length x)^6)⁻¹)
    {E F : Set ℝ} {f : ℝ → ℂ} {N : ℝ → ℝ}
    (hE : MeasurableSet E) (hEv : volume E < ∞) (hF : MeasurableSet F) (hFv : volume F < ∞)
    (hEp : 0 < (volume E).toReal) (hFp : 0 < (volume F).toReal)
    (hf : MemLp f 2 volume) (hfE : ∀ y, ‖f y‖ ≤ oneOn E y) (hN : Measurable N)
    (P : Finset Tile) :
    let τ := 80 / ((volume F).toReal / (volume E).toReal)
    let Ω := exceptional E τ
    ∃ A ⊆ F, MeasurableSet A ∧ volume F / 2 ≤ volume A ∧
      (∀ x ∈ A, x ∉ Ω) ∧
      ∀ (h : ℝ → ℂ), Measurable h → (∀ y, ‖h y‖ ≤ oneOn A y) →
        (∑ R ∈ P.filter (fun R => R.time.carrier ⊆ Ω), testWeight N φ f h R) ≤
          320*C^2*(volume E).toReal := by
  let τ := 80 / ((volume F).toReal / (volume E).toReal)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  let Ω := exceptional E τ
  have hΩ := measurableSet_exceptional E τ
  have hΩbound := measure_exceptional_le hE hEv hτ
  have hRhs : 10 * volume E / ENNReal.ofReal τ < ∞ := by
    rw [div_eq_mul_inv]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) hEv)
      (ENNReal.inv_lt_top.2 (ENNReal.ofReal_pos.2 hτ))
  have hΩf : volume Ω < ∞ := hΩbound.trans_lt hRhs
  have hΩr : (volume Ω).toReal ≤ 10 * (volume E).toReal / τ := by
    have h := ENNReal.toReal_mono hRhs.ne hΩbound
    simpa only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal hτ.le] using h
  let D := P.filter (fun R => R.time.carrier ⊆ Ω)
  let L := D.image Tile.time
  obtain ⟨B, hBL, hd, hcover⟩ := dyadic_maximal_cover L
  have hBΩ : ∀ J ∈ B, J.carrier ⊆ Ω := by
    intro J hJ
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp (hBL hJ)
    exact (Finset.mem_filter.mp hP).2
  have hpack := dyadic_length_sum_le hΩf hd hBΩ
  let W := Ω ∪ ⋃ J ∈ B, tripleInterval J
  have hW : MeasurableSet W :=
    hΩ.union (B.measurableSet_biUnion fun J _ => measurableSet_Ico)
  let A := F \ W
  have hAW : ∀ x ∈ A, x ∉ W := fun _ hx => hx.2
  have hAΩ : ∀ x ∈ A, x ∉ Ω := fun x hx h => hAW x hx (Or.inl h)
  have hWbound : volume W ≤ volume F / 2 := by
    have hsum : (∑ J ∈ B, 3*J.length) ≤ 3*(volume Ω).toReal := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hpack (by norm_num)
    have hu : volume (⋃ J ∈ B, tripleInterval J) ≤ ENNReal.ofReal (3*(volume Ω).toReal) := by
      refine (measure_biUnion_finset_le B _).trans ?_
      simp_rw [tripleInterval_volume]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun J _ => by positivity [J.length_pos])]
      exact ENNReal.ofReal_le_ofReal hsum
    have hr : 4*(volume Ω).toReal ≤ (volume F).toReal / 2 := by
      have hh : 4*(10*(volume E).toReal/τ) = (volume F).toReal/2 := by
        dsimp [τ]
        field_simp
        norm_num
      linarith
    calc
      _ ≤ volume Ω + volume (⋃ J ∈ B, tripleInterval J) := measure_union_le _ _
      _ ≤ volume Ω + ENNReal.ofReal (3*(volume Ω).toReal) := add_le_add_right hu _
      _ = ENNReal.ofReal (4*(volume Ω).toReal) := by
        nth_rw 1 [← ENNReal.ofReal_toReal hΩf.ne]
        rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)]
        congr 1
        ring
      _ ≤ ENNReal.ofReal ((volume F).toReal / 2) := ENNReal.ofReal_le_ofReal hr
      _ = _ := by rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2),
        ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hFv.ne]
  refine ⟨A, sdiff_subset, hF.diff hW, ?_, hAΩ, ?_⟩
  · refine (le_measure_sdiff (μ := (volume : Measure ℝ)) (s₁ := F) (s₂ := W)).trans' ?_
    apply ENNReal.le_sub_of_add_le_left (hWbound.trans_lt (by
      rw [div_eq_mul_inv]
      exact ENNReal.mul_lt_top hFv (by simp))).ne
    exact (add_le_add_left hWbound _).trans_eq (ENNReal.add_halves _)
  intro h hh hhA
  let g := testWeight N φ f h
  let T (J : DyadicInterval) := D.filter (fun P => P.time.carrier ⊆ J.carrier)
  have hall : D ⊆ B.biUnion T := by
    intro R hR
    obtain ⟨J, hJB, hRJ⟩ := hcover R.time (Finset.mem_image_of_mem Tile.time hR)
    exact Finset.mem_biUnion.mpr ⟨J, hJB, Finset.mem_filter.mpr ⟨hR, hRJ⟩⟩
  change (∑ R ∈ D, g R) ≤ _
  have hsplit := sum_weights_le_trees (testWeight_nonneg N φ f h) B T D
  rw [Finset.sdiff_eq_empty_iff_subset.mpr hall, Finset.sum_empty, zero_add] at hsplit
  calc
    _ ≤ ∑ J ∈ B, ∑ R ∈ T J, g R := hsplit
    _ ≤ ∑ J ∈ B, 32*C^2*τ*J.length := by
      apply Finset.sum_le_sum
      intro J hJB
      exact weights_at_one_top hC hpacket hE hf hfE hN hh hhA hτ
        (fun x hx => le_of_not_gt (hAΩ x hx)) _ J
        (fun R hR => (Finset.mem_filter.mp hR).2)
        (fun x hx hxJ => hAW x hx (Or.inr (mem_iUnion₂.mpr ⟨J, hJB, hxJ⟩)))
    _ ≤ (32*C^2*τ)*(volume Ω).toReal := by rw [← Finset.mul_sum]; gcongr
    _ ≤ (32*C^2*τ)*(10*(volume E).toReal/τ) :=
      mul_le_mul_of_nonneg_left hΩr (by positivity)
    _ = _ := by field_simp; ring

private theorem ratio_power {e b r : ℝ} (he : 0 < e) (hb : 0 < b) :
    e * (b/e) ^ (1-1/r) = e ^ (1/r) * b ^ (1-1/r) := by
  rw [Real.div_rpow hb.le he.le]
  calc
    _ = (e / e ^ (1-1/r)) * b ^ (1-1/r) := by ring
    _ = _ := by
      have h : e / e^(1-1/r) = e^(1/r) := by
        calc
          _ = e^(1:ℝ) / e^(1-1/r) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_sub he, sub_sub_cancel]
      rw [h]

/-- Conditional major-subset estimate with the local size theorem as the sole premise. -/
theorem packet_restricted_pairing_conditional
    (hlocal : Specs.FourierAN06.TimeFrequency.LocalSizeEstimate) :
    Specs.FourierAN06.TimeFrequency.PacketRestrictedPairing := by
  intro φ hφ r hr
  obtain ⟨Csize, hCsize, hsize⟩ := hlocal φ hφ
  obtain ⟨Cenv, hCenv, henv⟩ := packet_power_envelope φ
  obtain ⟨hm, hs⟩ := massAndSizeStopping
  obtain ⟨Cm, hCm, hmass⟩ := hm
  obtain ⟨Cs, hCs, hstop⟩ := hs φ hφ 2
  obtain ⟨Ct, hCt, htree⟩ := tree_pairing φ hφ
  let q := 1-1/r
  have hrp : 0 < 1/r := by positivity
  have hq : 0 < q := by dsimp [q]; exact sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < r)).2 (by linarith))
  let v := min (1/r) q / 2
  have hv : 0 < v := half_pos (lt_min hrp hq)
  have hvr : v ≤ 1/r := by dsimp [v]; linarith [min_le_left (1/r) q]
  have hvq : v ≤ q := by dsimp [v]; linarith [min_le_right (1/r) q]
  have hv' : v < 1/2 := by
    dsimp [v]
    have h := min_le_right (1/r) q
    dsimp [q] at h
    linarith
  let L := 80*Csize
  have hL : 0 < L := by dsimp [L]; positivity
  let K := 4*Ct*(Cm+Cs)
  have hK : 0 < K := by dsimp [K]; positivity
  let D := K * ∑' j : ℤ, geometricWeight v j
  have hD : 0 ≤ D := mul_nonneg hK.le (tsum_nonneg (geometricWeight_nonneg v))
  let Cgood := D * L ^ (1-2*v)
  have hCgood : 0 ≤ Cgood := mul_nonneg hD (Real.rpow_nonneg hL.le _)
  let Cbad := 320 * Cenv^2
  have hCbad : 0 ≤ Cbad := by dsimp [Cbad]; positivity
  refine ⟨1+Cgood+Cbad, by linarith, ?_⟩
  intro P N E F f hN hE hF hEp hEv hFp hFv hf hfE
  let e := (volume E).toReal
  let b := (volume F).toReal
  have he : 0 < e := ENNReal.toReal_pos hEp.ne' hEv.ne
  have hb : 0 < b := ENNReal.toReal_pos hFp.ne' hFv.ne
  let a := b/e
  have ha : 0 < a := div_pos hb he
  have hea : e*a = b := by dsimp [a]; field_simp
  have hScale : e * a ^ q = (volume E).toReal ^ (1/r) * (volume F).toReal ^ (1-1/r) :=
    ratio_power he hb
  have hScaleNonneg : 0 ≤ e*a^q := mul_nonneg he.le (Real.rpow_nonneg ha.le _)
  obtain ⟨hfp, hfe⟩ := input_memLp_and_norm hE hEv hf hfE
  have hgood (A : Set ℝ) (hAF : A ⊆ F) (hA : MeasurableSet A)
      (h : ℝ → ℂ) (hh : Measurable h) (hhA : ∀ y, ‖h y‖ ≤ oneOn A y)
      (T : Finset Tile) {s : ℝ} (hs : 0 < s) (hT : size T φ f ≤ s) :
      (∑ R ∈ T, testWeight N φ f h R) ≤ D*e*a^(1-v)*s^(1-2*v) := by
    have hAv := (measure_mono hAF).trans_lt hFv
    have hAe : (volume A).toReal ≤ e*a := by
      rw [hea]
      exact ENNReal.toReal_mono hFv.ne (measure_mono hAF)
    have htree' (B : Finset Tile) (Q : Tile) (hB : IsTree B Q) :
        (∑ R ∈ B, testWeight N φ f h R) ≤ Ct * Q.length * size B φ f * density B A N :=
      htree B Q f h A N hB (fun R _ => integrable_packet_coefficient φ R hfp)
        hA hAv hN hh hhA
    have h := sum_weights_of_stopping (F := A) (K := K) he ha hs hK hv hv'
      (by
        intro B σ hσ hBs hBd
        exact stopping_step φ hCm hCs hCt hA hAv hN hfp he ha hs.le hσ
          hAe hfe hmass hstop htree' B hBs hBd) T hT
    refine h.trans_eq ?_
    dsimp [D]
    ring
  by_cases hasmall : a ≤ 1
  · have hP₁ : size P φ f ≤ Csize * 1 := by
      apply hsize E f 1 hE hEv hf hfE zero_lt_one
      intro R _
      let I : DyadicInterval := R.time
      refine ⟨I.center, I.center_mem, ?_⟩
      change intervalMaximal (oneOn E) I.center ≤ ENNReal.ofReal 1
      rw [ENNReal.ofReal_one]
      exact intervalMaximal_oneOn_le_one E I.center
    have hP : size P φ f ≤ L := hP₁.trans (by dsimp [L]; linarith)
    refine ⟨F, Subset.rfl, hF, ?_, ?_⟩
    · calc
        _ ≤ volume F / 2 + volume F / 2 := le_self_add
        _ = _ := ENNReal.add_halves _
    intro h hh hhF
    have hpowa : a^(1-v) ≤ a^q :=
      Real.rpow_le_rpow_of_exponent_ge ha hasmall (by dsimp [q]; linarith)
    calc
      _ ≤ ∑ R ∈ P, testWeight N φ f h R := pairing_le_sum_weights P φ hN hh hhF
      _ ≤ D*e*a^(1-v)*L^(1-2*v) := hgood F Subset.rfl hF h hh hhF P hL hP
      _ ≤ Cgood * (e*a^q) := by
        dsimp [Cgood]
        calc
          _ = (D*L^(1-2*v)*e) * a^(1-v) := by ring
          _ ≤ (D*L^(1-2*v)*e) * a^q :=
            mul_le_mul_of_nonneg_left hpowa (by positivity)
          _ = _ := by ring
      _ ≤ (1+Cgood+Cbad) * (e*a^q) :=
        mul_le_mul_of_nonneg_right (by linarith) hScaleNonneg
      _ = _ := by rw [hScale]; ring
  · have haone : 1 < a := lt_of_not_ge hasmall
    let τ := 80/a
    have hτ : 0 < τ := by dsimp [τ]; positivity
    let Ω := exceptional E τ
    let Bad := P.filter (fun R => R.time.carrier ⊆ Ω)
    let Good := P.filter (fun R => ¬ R.time.carrier ⊆ Ω)
    obtain ⟨A, hAF, hA, hhalf, _, hbad⟩ :=
      exceptional_major_subset hCenv henv hE hEv hF hFv he hb hfp hfE hN P
    have hGood : size Good φ f ≤ L / a := by
      have hh : size Good φ f ≤ Csize * τ := by
        apply hsize E f τ hE hEv hf hfE hτ Good
        intro R hR
        have hR' : ¬ R.time.carrier ⊆ Ω := (Finset.mem_filter.mp hR).2
        rw [Set.not_subset] at hR'
        obtain ⟨x, hx, hxΩ⟩ := hR'
        exact ⟨x, hx, le_of_not_gt hxΩ⟩
      exact hh.trans_eq (by dsimp [τ, L]; ring)
    refine ⟨A, hAF, hA, hhalf, ?_⟩
    intro h hh hhA
    have hG := hgood A hAF hA h hh hhA Good (div_pos hL ha) hGood
    have hB := hbad h hh hhA
    change (∑ R ∈ Bad, testWeight N φ f h R) ≤ Cbad * e at hB
    have hsum : (∑ R ∈ Bad, testWeight N φ f h R) +
        (∑ R ∈ Good, testWeight N φ f h R) = ∑ R ∈ P, testWeight N φ f h R :=
      Finset.sum_filter_add_sum_filter_not P (fun R => R.time.carrier ⊆ Ω) (testWeight N φ f h)
    have hpow : a^(1-v) * (L/a)^(1-2*v) = L^(1-2*v) * a^v := by
      rw [Real.div_rpow hL.le ha.le]
      calc
        _ = L^(1-2*v) * (a^(1-v) / a^(1-2*v)) := by ring
        _ = _ := by rw [← Real.rpow_sub ha]; congr 2; ring
    have hG' : (∑ R ∈ Good, testWeight N φ f h R) ≤ Cgood * (e*a^q) := by
      apply hG.trans
      calc
        _ = D*e*(a^(1-v) * (L/a)^(1-2*v)) := by ring
        _ = (D*L^(1-2*v)*e)*a^v := by rw [hpow]; ring
        _ ≤ (D*L^(1-2*v)*e)*a^q := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le haone.le hvq) (by positivity)
        _ = _ := by dsimp [Cgood]; ring
    have hB' : (∑ R ∈ Bad, testWeight N φ f h R) ≤ Cbad * (e*a^q) := by
      have h₁ : 1 ≤ a^q := Real.one_le_rpow haone.le hq.le
      exact hB.trans (by nlinarith [mul_nonneg (mul_nonneg hCbad he.le) (sub_nonneg.mpr h₁)])
    calc
      _ ≤ ∑ R ∈ P, testWeight N φ f h R := pairing_le_sum_weights P φ hN hh hhA
      _ ≤ (Cgood+Cbad) * (e*a^q) := by rw [← hsum]; linarith
      _ ≤ (1+Cgood+Cbad) * (e*a^q) := mul_le_mul_of_nonneg_right (by linarith) hScaleNonneg
      _ = _ := by rw [hScale]; ring

/-- Conditional weak size bound by the major-subset pairing and measurable phase testing. -/
theorem packet_restricted_weak_conditional
    (hlocal : Specs.FourierAN06.TimeFrequency.LocalSizeEstimate) :
    Specs.FourierAN06.TimeFrequency.PacketRestrictedWeak :=
  packet_weak_of_pairing (packet_restricted_pairing_conditional hlocal)

end

end FourierAN06.TimeFrequency

theorem _root_.«FourierAN06».«TimeFrequency».«packet_restricted_pairing» : _root_.«Specs».«FourierAN06».«TimeFrequency».«PacketRestrictedPairing» :=
  @_root_.«FourierAN06».«TimeFrequency».«packet_restricted_pairing_conditional» (@_root_.«FourierAN06».«TimeFrequency».«local_size»)
theorem _root_.«FourierAN06».«TimeFrequency».«packet_restricted_weak» : _root_.«Specs».«FourierAN06».«TimeFrequency».«PacketRestrictedWeak» :=
  @_root_.«FourierAN06».«TimeFrequency».«packet_restricted_weak_conditional» (@_root_.«FourierAN06».«TimeFrequency».«local_size»)
