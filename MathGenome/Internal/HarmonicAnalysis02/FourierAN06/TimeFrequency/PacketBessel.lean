import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.TimeFrequency.Tiles
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.TimeFrequency.PacketBessel
import Mathlib.Analysis.PSeries

/-! Fourier localization and uniform (L^2) bounds for wave packets. -/

open MeasureTheory Set
open scoped ComplexConjugate FourierTransform InnerProductSpace

set_option autoImplicit false

namespace FourierAN06.TimeFrequency

noncomputable section

private def phase (s x : ℝ) : ℂ :=
  Complex.exp ((↑(2 * Real.pi * s * x) : ℂ) * Complex.I)

private theorem phase_mul_phase (s x t y : ℝ) :
    phase s x * phase t y =
      Complex.exp ((↑(2 * Real.pi * (s * x + t * y)) : ℂ) * Complex.I) := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  ring_nf

private theorem fourier_real_phase (f : ℝ → ℂ) (ξ : ℝ) :
    𝓕 f ξ = ∫ x, phase (-ξ) x * f x := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  congr 1
  funext x
  simp only [phase, smul_eq_mul]
  congr 2
  push_cast
  ring

/-- Fourier transform of the translated, dilated and modulated profile. -/
private theorem fourier_packet (φ : SchwartzMap ℝ ℂ) (P : Tile) (ξ : ℝ) :
    𝓕 (packet φ P) ξ =
      ↑(P.length ^ (-(1 / 2 : ℝ))) * phase (P.frequency.left.center - ξ) P.time.center *
        ↑P.length * 𝓕 (φ : ℝ → ℂ) ((ξ - P.frequency.left.center) * P.length) := by
  let l := P.length
  let c := P.time.center
  let w := P.frequency.left.center
  let A : ℂ := ↑(l ^ (-(1 / 2 : ℝ)))
  have hl : 0 < l := P.length_pos
  rw [fourier_real_phase, fourier_real_phase]
  change (∫ x, phase (-ξ) x * (A * phase w x * φ ((x - c) / l))) =
    A * phase (w - ξ) c * ↑l * ∫ x, phase (-((ξ - w) * l)) x * φ x
  calc
    _ = ∫ x, (A * phase (w - ξ) c) *
        (phase (-((ξ - w) * l)) ((x - c) / l) * φ ((x - c) / l)) := by
      congr 1
      funext x
      have he : phase (-ξ) x * phase w x =
          phase (w - ξ) c * phase (-((ξ - w) * l)) ((x - c) / l) := by
        rw [phase_mul_phase, phase_mul_phase]
        congr 3
        field_simp
        ring
      calc
        _ = A * (phase (-ξ) x * phase w x) * φ ((x - c) / l) := by ring
        _ = _ := by rw [he]; ring
    _ = _ := by
      rw [integral_const_mul,
        integral_sub_right_eq_self (fun x => phase (-((ξ - w) * l)) (x / l) * φ (x / l)),
        Measure.integral_comp_div (fun x => phase (-((ξ - w) * l)) x * φ x) l,
        abs_of_pos hl, Complex.real_smul]
      ring

private theorem left_endpoints (I : DyadicInterval) :
    I.left.lower = I.left.center - I.length / 4 ∧
      I.left.upper = I.left.center + I.length / 4 := by
  have h₁ : I.left.lower = I.left.center - I.left.length / 2 := by
    change _ * I.left.length = (_ + 1 / 2) * I.left.length - I.left.length / 2
    ring
  have h₂ : I.left.upper = I.left.center + I.left.length / 2 := by
    change (_ + 1) * I.left.length = (_ + 1 / 2) * I.left.length + I.left.length / 2
    ring
  rw [I.left_length] at h₁ h₂
  constructor <;> linarith

theorem packet_fourier_support : Specs.FourierAN06.TimeFrequency.PacketFourierSupport := by
  intro φ hφ P
  let g : ℝ → ℝ := fun ξ => (ξ - P.frequency.left.center) * P.length
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hs : tsupport (𝓕 (packet φ P)) ⊆ g ⁻¹' tsupport (𝓕 (φ : ℝ → ℂ)) := by
    apply closure_minimal _ (isClosed_closure.preimage hg)
    intro ξ hξ
    apply subset_tsupport
    contrapose! hξ
    simp only [Function.mem_support, not_not] at hξ ⊢
    rw [fourier_packet]
    change _ * 𝓕 (φ : ℝ → ℂ) (g ξ) = 0
    rw [hξ, mul_zero]
  intro ξ hξ
  have hm := hφ.2 (hs hξ)
  change -(1 / 8 : ℝ) < (ξ - P.frequency.left.center) * P.length ∧
    (ξ - P.frequency.left.center) * P.length < 1 / 8 at hm
  have hp := Tile.length_pos P
  have hInv : P.frequency.length = P.length⁻¹ :=
    eq_inv_of_mul_eq_one_right (Tile.length_mul_frequency_length P)
  have hDiv : (1 / 8 : ℝ) / P.length = P.frequency.length / 8 := by
    rw [hInv]
    ring
  have h₁ := (div_lt_iff₀ hp).2 hm.1
  have h₂ := (lt_div_iff₀ hp).2 hm.2
  rw [neg_div, hDiv] at h₁
  rw [hDiv] at h₂
  obtain ⟨hl, hu⟩ := left_endpoints P.frequency
  exact ⟨by linarith, by linarith⟩

private theorem profile_decay (φ : SchwartzMap ℝ ℂ) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, ‖φ x‖ ≤ C * (1 + |x|) ^ (-M) := by
  let k := ⌈max M 0⌉₊
  let D := 2 ^ k * (Finset.Iic (k, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) φ
  refine ⟨max D 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x => ?_⟩
  have hk : M ≤ (k : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
  have hx : 0 < 1 + |x| := by positivity
  have h := SchwartzMap.one_add_le_sup_seminorm_apply
    (𝕜 := ℝ) (m := (k, 0)) le_rfl le_rfl φ x
  simp only [Real.norm_eq_abs, norm_iteratedFDeriv_zero] at h
  have hh : ‖φ x‖ ≤ max D 1 / (1 + |x|) ^ k := by
    apply (le_div_iff₀ (pow_pos hx _)).2
    rw [mul_comm]
    exact h.trans (le_max_left _ _)
  rw [div_eq_mul_inv, ← Real.rpow_natCast, ← Real.rpow_neg hx.le] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (abs_nonneg x)) (neg_le_neg hk))
    (by positivity))

theorem packet_envelope : Specs.FourierAN06.TimeFrequency.PacketEnvelope := by
  intro φ M _
  obtain ⟨C, hC, hφ⟩ := profile_decay φ M
  refine ⟨C, hC, fun P x => ?_⟩
  have hp : 0 < P.length := Tile.length_pos P
  change ‖(↑(P.length ^ (-(1 / 2 : ℝ))) : ℂ) * phase P.frequency.left.center x *
    φ ((x - P.time.center) / P.length)‖ ≤ _
  have hphase : ‖phase P.frequency.left.center x‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I _
  simp only [norm_mul, hphase, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hp _)]
  specialize hφ ((x - P.time.center) / P.length)
  rw [abs_div, abs_of_pos hp] at hφ
  rw [mul_comm C, mul_assoc]
  exact mul_le_mul_of_nonneg_left hφ (by positivity)

/-- A packet as an element of Lebesgue (L^2). -/
def packetL2 (φ : SchwartzMap ℝ ℂ) (P : Tile) : Lp ℂ 2 (volume : Measure ℝ) :=
  (packetSchwartz φ P).toLp 2

theorem packetL2_ae_eq (φ : SchwartzMap ℝ ℂ) (P : Tile) :
    (packetL2 φ P : ℝ → ℂ) =ᵐ[volume] packet φ P := by
  filter_upwards [(packetSchwartz φ P).coeFn_toLp 2] with x hx
  exact hx.trans (packetSchwartz_apply φ P x)

theorem inner_packetL2_toLp (φ : SchwartzMap ℝ ℂ) (P : Tile) {f : ℝ → ℂ}
    (hf : MemLp f 2 volume) :
    ⟪packetL2 φ P, hf.toLp f⟫_ℂ = coefficient φ f P := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [packetL2_ae_eq φ P, hf.coeFn_toLp] with x hP hf'
  rw [hP, hf', RCLike.inner_apply]

theorem inner_packetL2 (φ : SchwartzMap ℝ ℂ) (P R : Tile) :
    ⟪packetL2 φ R, packetL2 φ P⟫_ℂ = coefficient φ (packet φ P) R := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [packetL2_ae_eq φ R, packetL2_ae_eq φ P] with x hR hP
  rw [hR, hP, RCLike.inner_apply]

private def decayWeight (x : ℝ) : ℝ := (1 + |x|) ^ (-2 : ℝ)

private theorem decayWeight_integrable : Integrable decayWeight volume := by
  unfold decayWeight
  simpa only [Real.norm_eq_abs] using
    (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp))

private theorem norm_packet_pair_integrable (φ : SchwartzMap ℝ ℂ) (P R : Tile) :
    Integrable (fun x => ‖packet φ P x * conj (packet φ R x)‖) volume := by
  apply Integrable.norm
  refine (L2.integrable_inner (𝕜 := ℂ) (packetL2 φ R) (packetL2 φ P)).congr ?_
  filter_upwards [packetL2_ae_eq φ R, packetL2_ae_eq φ P] with x hR hP
  rw [RCLike.inner_apply, hR, hP]

private theorem decay_mul_le (M a b d : ℝ) (hM : 0 ≤ M) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 ≤ d) (h : d ≤ a + b) :
    (1 + a) ^ (-M) * (1 + b) ^ (-(M + 2)) ≤
      (1 + d) ^ (-M) * (1 + b) ^ (-2 : ℝ) := by
  have hA : 0 ≤ 1 + a := by positivity
  have hB : 0 < 1 + b := by positivity
  have hD : 0 < 1 + d := by positivity
  have hab : 1 + d ≤ (1 + a) * (1 + b) := by nlinarith [mul_nonneg ha hb]
  rw [neg_add, Real.rpow_add hB, ← mul_assoc, ← Real.mul_rpow hA hB.le]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos hD hab (neg_nonpos.mpr hM)) (by positivity)

private theorem packet_scale_factor {l s : ℝ} (hl : 0 < l) (hs : 0 < s) :
    l ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) * s = Real.sqrt (s / l) := by
  have h : s ^ (-(1 / 2 : ℝ)) * s = s ^ (1 / 2 : ℝ) := calc
    _ = s ^ (-(1 / 2 : ℝ)) * s ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hs]; norm_num
  rw [mul_assoc, h, Real.rpow_neg hl.le, Real.sqrt_eq_rpow, Real.div_rpow hs.le hl.le]
  ring

theorem packet_gram : Specs.FourierAN06.TimeFrequency.PacketGram := by
  intro φ M hM
  obtain ⟨A, hA, hLong⟩ := packet_envelope φ M hM
  obtain ⟨B, hB, hShort⟩ := packet_envelope φ (M + 2) (by positivity)
  let K := ∫ x, decayWeight x
  have hK : 0 ≤ K := integral_nonneg (fun _ => by unfold decayWeight; positivity)
  refine ⟨A * B * (K + 1), by positivity, ?_⟩
  intro P R hPR
  change R.length ≤ P.length at hPR
  have hP := Tile.length_pos P
  have hR := Tile.length_pos R
  let d := |P.time.center - R.time.center| / P.length
  let D := (A * P.length ^ (-(1 / 2 : ℝ))) *
    (B * R.length ^ (-(1 / 2 : ℝ))) * (1 + d) ^ (-M)
  have hBound (x : ℝ) :
      ‖packet φ P x * conj (packet φ R x)‖ ≤ D * decayWeight ((x - R.time.center) / R.length) := by
    let a := |x - P.time.center| / P.length
    let b := |x - R.time.center| / R.length
    have hTriangle : d ≤ a + b := calc
      d = |(x - R.time.center) - (x - P.time.center)| / P.length := by
        unfold d
        congr 2
        ring
      _ ≤ (|x - R.time.center| + |x - P.time.center|) / P.length :=
        div_le_div_of_nonneg_right (abs_sub _ _) hP.le
      _ ≤ a + b := by
        rw [add_div, add_comm (|x - R.time.center| / P.length)]
        apply add_le_add_right
        exact div_le_div_of_nonneg_left (abs_nonneg _) hR hPR
    have hw := decay_mul_le M a b d hM.le
      (div_nonneg (abs_nonneg _) hP.le) (div_nonneg (abs_nonneg _) hR.le)
      (div_nonneg (abs_nonneg _) hP.le) hTriangle
    rw [norm_mul, Complex.norm_conj]
    calc
      _ ≤ ((A * P.length ^ (-(1 / 2 : ℝ))) * (1 + a) ^ (-M)) *
          ((B * R.length ^ (-(1 / 2 : ℝ))) * (1 + b) ^ (-(M + 2))) :=
        mul_le_mul (hLong P x) (hShort R x) (norm_nonneg _) (by positivity)
      _ = ((A * P.length ^ (-(1 / 2 : ℝ))) * (B * R.length ^ (-(1 / 2 : ℝ)))) *
            ((1 + a) ^ (-M) * (1 + b) ^ (-(M + 2))) := by ring
      _ ≤ _ := by
        simpa only [D, decayWeight, abs_div, abs_of_pos hR, ← mul_assoc, b] using
          mul_le_mul_of_nonneg_left hw
            (show 0 ≤ (A * P.length ^ (-(1 / 2 : ℝ))) *
              (B * R.length ^ (-(1 / 2 : ℝ))) by positivity)
  have hInt : Integrable (fun x => D * decayWeight ((x - R.time.center) / R.length)) volume :=
    ((decayWeight_integrable.comp_div hR.ne').comp_sub_right R.time.center).const_mul D
  change ‖∫ x, packet φ P x * conj (packet φ R x)‖ ≤ _
  calc
    _ ≤ ∫ x, ‖packet φ P x * conj (packet φ R x)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, D * decayWeight ((x - R.time.center) / R.length) :=
      integral_mono (norm_packet_pair_integrable φ P R) hInt hBound
    _ = D * (R.length * K) := by
      rw [integral_const_mul, integral_sub_right_eq_self (fun x => decayWeight (x / R.length)),
        Measure.integral_comp_div, abs_of_pos hR, smul_eq_mul]
    _ = A * B * K * Real.sqrt (R.length / P.length) * (1 + d) ^ (-M) := by
      unfold D
      rw [← packet_scale_factor hP hR]
      ring
    _ ≤ _ := by
      change _ ≤ A * B * (K + 1) * Real.sqrt (R.length / P.length) * (1 + d) ^ (-M)
      gcongr
      linarith

private theorem time_scale_eq_of_frequency_eq {P R : Tile} (h : R.frequency = P.frequency) :
    R.time.1 = P.time.1 := by
  exact neg_injective (congrArg Prod.fst h)

private theorem packet_length_eq_of_frequency_eq {P R : Tile}
    (h : R.frequency = P.frequency) : R.length = P.length := by
  change (2 : ℝ) ^ R.time.1 = (2 : ℝ) ^ P.time.1
  rw [time_scale_eq_of_frequency_eq h]

private theorem center_dist_div_eq {P R : Tile} (h : R.frequency = P.frequency) :
    |P.time.center - R.time.center| / P.length = |((R.time.2 - P.time.2 : ℤ) : ℝ)| := by
  change |((P.time.2 : ℝ) + 1 / 2) * P.length - ((R.time.2 : ℝ) + 1 / 2) * R.length| /
    P.length = _
  rw [packet_length_eq_of_frequency_eq h, ← sub_mul, abs_mul,
    abs_of_pos (Tile.length_pos P), mul_div_cancel_right₀ _ (Tile.length_pos P).ne']
  push_cast
  rw [abs_sub_comm]
  congr 1
  ring

theorem packet_gram_row : Specs.FourierAN06.TimeFrequency.PacketGramRow := by
  classical
  intro φ
  obtain ⟨A, hA, hGram⟩ := packet_gram φ 2 (by norm_num)
  let f : ℤ → ℝ := fun k => A * (1 + |(k : ℝ)|) ^ (-2 : ℝ)
  have hf₀ (k : ℤ) : 0 ≤ f k := by unfold f; positivity
  have hNat : Summable (fun n : ℕ => 1 / |(n : ℝ) + 1| ^ (2 : ℝ)) :=
    (Real.summable_one_div_nat_add_rpow 1 2).2 (by norm_num)
  have hNat' : Summable (fun n : ℕ => A * (1 + (n : ℝ)) ^ (-2 : ℝ)) := by
    apply (hNat.mul_left A).congr
    intro n
    rw [Real.rpow_neg (by positivity), one_div, add_comm (1 : ℝ),
      abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]
  have hf : Summable f := by
    apply Summable.of_nat_of_neg
    · simpa [f, abs_of_nonneg (Nat.cast_nonneg _ : 0 ≤ (_ : ℝ))] using hNat'
    · simpa [f, abs_of_nonneg (Nat.cast_nonneg _ : 0 ≤ (_ : ℝ))] using hNat'
  have hSum : 0 ≤ ∑' k, f k := tsum_nonneg hf₀
  refine ⟨(∑' k, f k) + 1, add_pos_of_nonneg_of_pos hSum zero_lt_one, ?_⟩
  intro T P
  let S := T.filter (fun R => R.frequency = P.frequency)
  let index := fun R : Tile => R.time.2 - P.time.2
  have hinj : Set.InjOn index S := by
    intro R hR U hU hInd
    have hRF : R.frequency = P.frequency := (Finset.mem_filter.mp hR).2
    have hUF : U.frequency = P.frequency := (Finset.mem_filter.mp hU).2
    have hF := hRF.trans hUF.symm
    have h₁ := time_scale_eq_of_frequency_eq hF
    have h₂ : R.time.2 = U.time.2 := sub_left_injective hInd
    have h₃ : R.frequencyIndex = U.frequencyIndex := congrArg Prod.snd hF
    have hTime := Prod.ext h₁ h₂
    cases R
    cases U
    congr
  change (∑ R ∈ S, ‖coefficient φ (packet φ P) R‖) ≤ _
  calc
    _ ≤ ∑ R ∈ S, f (index R) := by
      apply Finset.sum_le_sum
      intro R hR
      have hF : R.frequency = P.frequency := (Finset.mem_filter.mp hR).2
      have hL := packet_length_eq_of_frequency_eq hF
      have h := hGram P R hL.le
      change ‖coefficient φ (packet φ P) R‖ ≤ A * Real.sqrt (Tile.length R / Tile.length P) *
        (1 + |P.time.center - R.time.center| / P.length) ^ (-2 : ℝ) at h
      rw [center_dist_div_eq hF, hL, div_self (Tile.length_pos P).ne', Real.sqrt_one, mul_one] at h
      exact h
    _ = ∑ k ∈ S.image index, f k := (Finset.sum_image hinj).symm
    _ ≤ ∑' k, f k := hf.sum_le_tsum (S.image index) (fun k _ => hf₀ k)
    _ ≤ _ := le_add_of_nonneg_right zero_le_one

namespace DyadicInterval

theorem left_subset (I : DyadicInterval) : I.left.carrier ⊆ I.carrier := by
  rw [I.left_carrier]
  intro x hx
  have h := I.center_mem_right
  rw [I.right_carrier] at h
  exact ⟨hx.1, hx.2.trans h.2⟩

theorem right_subset (I : DyadicInterval) : I.right.carrier ⊆ I.carrier := by
  rw [I.right_carrier]
  intro x hx
  have h : I.lower ≤ I.center := by
    change (I.2 : ℝ) * I.length ≤ ((I.2 : ℝ) + 1 / 2) * I.length
    exact mul_le_mul_of_nonneg_right (by linarith) I.length_pos.le
  exact ⟨h.trans hx.1, hx.2⟩

theorem disjoint_left_right (I : DyadicInterval) : Disjoint I.left.carrier I.right.carrier := by
  rw [I.left_carrier, I.right_carrier, Set.disjoint_left]
  exact fun _ hl hr => (not_lt_of_ge hr.1) hl.2

theorem subset_of_length_le_of_mem {I J : DyadicInterval} {x : ℝ}
    (h : I.length ≤ J.length) (hx : x ∈ I.carrier) (hy : x ∈ J.carrier) :
    I.carrier ⊆ J.carrier := by
  have hs := AN06.Geometry.dyadic_nested_or_disjoint (AN06.Geometry.standardDyadicGrid 1)
    (AN06.Geometry.standard_isDyadicGrid 1) (dyadicIndexEquiv I) (dyadicIndexEquiv J)
  rw [← carrier_preimage I, ← carrier_preimage J] at hs
  rcases hs with hs | hs | hd
  · exact lineCoord.surjective.preimage_subset_preimage_iff.mp hs
  · have hJI := lineCoord.surjective.preimage_subset_preimage_iff.mp hs
    have he := (Ico_subset_Ico_iff J.lower_lt_upper).mp hJI
    have hL := I.upper_sub_lower
    have hR := J.upper_sub_lower
    exact (Ico_subset_Ico_iff I.lower_lt_upper).mpr ⟨by linarith [he.1], by linarith [he.2]⟩
  · exact False.elim (Set.disjoint_left.mp hd (by simpa only [mem_preimage, lineCoord.apply_symm_apply] using hx)
      (by simpa only [mem_preimage, lineCoord.apply_symm_apply] using hy :
        lineCoord.symm x ∈ lineCoord ⁻¹' J.carrier))

private theorem length_le_right_of_length_lt {I J : DyadicInterval} (h : I.length < J.length) :
    I.length ≤ J.right.length := by
  have hScale : I.1 < J.1 := by
    contrapose! h
    exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h
  change (2 : ℝ) ^ I.1 ≤ (2 : ℝ) ^ (J.1 - 1)
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

end DyadicInterval

/-- Lower frequency children of distinct frequency intervals in one upper tree are disjoint. -/
theorem upperTree_disjoint_left {T : Finset Tile} {Q P R : Tile}
    (hT : IsUpperTree T Q) (hP : P ∈ T) (hR : R ∈ T) (hne : P.frequency ≠ R.frequency) :
    Disjoint P.frequency.left.carrier R.frequency.left.carrier := by
  have hRP := hT.2 R hR
  have hPP := hT.2 P hP
  have hDifferent : P.frequency.length ≠ R.frequency.length := by
    intro he
    apply hne
    have hx := P.frequency.right_subset hPP
    have hy := R.frequency.right_subset hRP
    exact DyadicInterval.carrier_injective
      ((DyadicInterval.subset_of_length_le_of_mem he.le hx hy).antisymm
        (DyadicInterval.subset_of_length_le_of_mem he.ge hy hx))
  have hDisj {I J : DyadicInterval} (hlt : I.length < J.length)
      (hx : Q.frequency.center ∈ I.right.carrier) (hy : Q.frequency.center ∈ J.right.carrier) :
      Disjoint I.left.carrier J.left.carrier := by
    have hSub : I.carrier ⊆ J.right.carrier :=
      DyadicInterval.subset_of_length_le_of_mem
        (DyadicInterval.length_le_right_of_length_lt hlt) (I.right_subset hx) hy
    exact J.disjoint_left_right.symm.mono_left (I.left_subset.trans hSub)
  rcases lt_or_gt_of_ne hDifferent with h | h
  · exact hDisj h hPP hRP
  · exact (hDisj h hRP hPP).symm

theorem packet_fourier_support_subset_left (φ : SchwartzMap ℝ ℂ)
    (hφ : AdmissibleProfile φ) (P : Tile) :
    tsupport (𝓕 (packet φ P)) ⊆ P.frequency.left.carrier := by
  intro ξ hξ
  obtain ⟨hl, hr⟩ := packet_fourier_support φ hφ P hξ
  exact ⟨by linarith [P.frequency.length_pos], by linarith [P.frequency.length_pos]⟩

/-- Frequency-disjoint packets are orthogonal in (L^2). -/
theorem inner_packetL2_eq_zero_of_disjoint (φ : SchwartzMap ℝ ℂ) (hφ : AdmissibleProfile φ)
    {P R : Tile} (hd : Disjoint P.frequency.left.carrier R.frequency.left.carrier) :
    ⟪packetL2 φ P, packetL2 φ R⟫_ℂ = 0 := by
  rw [packetL2, packetL2, ← SchwartzMap.inner_fourier_toL2_eq (packetSchwartz φ P)
    (packetSchwartz φ R), SchwartzMap.inner_toL2_toL2_eq
      (𝓕 (packetSchwartz φ P)) (𝓕 (packetSchwartz φ R)) volume]
  apply integral_eq_zero_of_ae
  apply Filter.Eventually.of_forall
  intro x
  have hZero (S : Tile) (hx : x ∉ S.frequency.left.carrier) :
      (𝓕 (packetSchwartz φ S)) x = 0 := by
    rw [SchwartzMap.fourier_coe]
    have he : (packetSchwartz φ S : ℝ → ℂ) = packet φ S :=
      funext (packetSchwartz_apply φ S)
    rw [he]
    by_contra hn
    exact hx (packet_fourier_support_subset_left φ hφ S (subset_tsupport _ hn))
  change ⟪(𝓕 (packetSchwartz φ P)) x, (𝓕 (packetSchwartz φ R)) x⟫_ℂ = 0
  by_cases hx : x ∈ P.frequency.left.carrier
  · rw [hZero R (Set.disjoint_left.mp hd hx), inner_zero_right]
  · rw [hZero P hx, inner_zero_left]

private theorem upperTree_inner_row (φ : SchwartzMap ℝ ℂ) (hφ : AdmissibleProfile φ)
    {C : ℝ}
    (hRow : ∀ (T : Finset Tile) (P : Tile),
      (∑ R ∈ T.filter (fun R => R.frequency = P.frequency),
        ‖coefficient φ (packet φ P) R‖) ≤ C)
    {T : Finset Tile} {Q P : Tile} (hT : IsUpperTree T Q) (hP : P ∈ T) :
    (∑ R ∈ T, ‖⟪packetL2 φ P, packetL2 φ R⟫_ℂ‖) ≤ C := by
  let S := T.filter (fun R => R.frequency = P.frequency)
  calc
    _ = ∑ R ∈ S, ‖⟪packetL2 φ P, packetL2 φ R⟫_ℂ‖ := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro R hR hRS
      have hne : R.frequency ≠ P.frequency := fun he => hRS (Finset.mem_filter.mpr ⟨hR, he⟩)
      rw [inner_packetL2_eq_zero_of_disjoint φ hφ (upperTree_disjoint_left hT hR hP hne).symm,
        norm_zero]
    _ = ∑ R ∈ S, ‖coefficient φ (packet φ P) R‖ := by
      apply Finset.sum_congr rfl
      intro R _
      rw [norm_inner_symm, inner_packetL2]
    _ ≤ C := hRow T P

private theorem norm_sum_smul_sq_le_of_gram_rows {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (T : Finset ι) (v : ι → E) (b : ι → ℂ) {C : ℝ}
    (h : ∀ i ∈ T, (∑ j ∈ T, ‖⟪v i, v j⟫_ℂ‖) ≤ C) :
    ‖∑ i ∈ T, b i • v i‖ ^ 2 ≤ C * ∑ i ∈ T, ‖b i‖ ^ 2 := by
  let W := ∑ i ∈ T, b i • v i
  let K := fun i j => ‖⟪v i, v j⟫_ℂ‖
  let a := fun i => ‖b i‖ ^ 2
  have hPair (i j : ι) :
      ‖⟪b i • v i, b j • v j⟫_ℂ‖ ≤ (a i * K i j + a j * K i j) / 2 := by
    simp only [inner_smul_left, inner_smul_right, norm_mul, RCLike.norm_conj]
    have ht : ‖b i‖ * ‖b j‖ ≤ (a i + a j) / 2 := by
      dsimp [a]
      nlinarith [sq_nonneg (‖b i‖ - ‖b j‖)]
    calc
      _ = (‖b i‖ * ‖b j‖) * K i j := by unfold K; ring
      _ ≤ ((a i + a j) / 2) * K i j :=
        mul_le_mul_of_nonneg_right ht (norm_nonneg _)
      _ = _ := by ring
  have hSymm : (∑ i ∈ T, ∑ j ∈ T, a j * K i j) = ∑ i ∈ T, ∑ j ∈ T, a i * K i j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [show K j i = K i j from norm_inner_symm _ _]
  change ‖W‖ ^ 2 ≤ C * ∑ i ∈ T, a i
  calc
    _ = (⟪W, W⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) W).symm
    _ ≤ ‖⟪W, W⟫_ℂ‖ := Complex.re_le_norm _
    _ = ‖∑ i ∈ T, ∑ j ∈ T, ⟪b i • v i, b j • v j⟫_ℂ‖ := by
      simp only [W, sum_inner, inner_sum]
      congr 1
      exact Finset.sum_comm
    _ ≤ ∑ i ∈ T, ∑ j ∈ T, ‖⟪b i • v i, b j • v j⟫_ℂ‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _))
    _ ≤ ∑ i ∈ T, ∑ j ∈ T, (a i * K i j + a j * K i j) / 2 :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hPair i j))
    _ = ∑ i ∈ T, ∑ j ∈ T, a i * K i j := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib, hSymm]
      ring
    _ ≤ ∑ i ∈ T, a i * C := by
      simp only [← Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (h i hi) (sq_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, mul_comm]

/-- The synthesis estimate in the Hilbert-space representation. -/
theorem upperTree_synthesis_L2 (φ : SchwartzMap ℝ ℂ) (hφ : AdmissibleProfile φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : Finset Tile) (Q : Tile), IsUpperTree T Q → ∀ b : Tile → ℂ,
      ‖∑ P ∈ T, b P • packetL2 φ P‖ ^ 2 ≤ C * ∑ P ∈ T, ‖b P‖ ^ 2 := by
  obtain ⟨C, hC, hRow⟩ := packet_gram_row φ
  exact ⟨C, hC, fun T Q hT b => norm_sum_smul_sq_le_of_gram_rows T (packetL2 φ) b
    (fun P hP => upperTree_inner_row φ hφ hRow hT hP)⟩

theorem upperTree_synthesis : Specs.FourierAN06.TimeFrequency.UpperTreeSynthesis := by
  intro φ hφ
  obtain ⟨C, hC, hSyn⟩ := upperTree_synthesis_L2 φ hφ
  refine ⟨C, hC, fun T Q hT b => ?_⟩
  let F : SchwartzMap ℝ ℂ := ∑ P ∈ T, b P • packetSchwartz φ P
  have hF : (F : ℝ → ℂ) = fun x => ∑ P ∈ T, b P * packet φ P x := by
    funext x
    simp [F, smul_eq_mul]
  have hL2 : F.toLp 2 volume = ∑ P ∈ T, b P • packetL2 φ P := by
    change SchwartzMap.toLpCLM ℂ ℂ 2 volume F = _
    simp [F, map_sum, packetL2]
  rw [← hF, ← SchwartzMap.norm_toLp, hL2]
  exact hSyn T Q hT b

theorem upperTree_bessel : Specs.FourierAN06.TimeFrequency.UpperTreeBessel := by
  intro φ hφ
  obtain ⟨C, hC, hSyn⟩ := upperTree_synthesis_L2 φ hφ
  refine ⟨C, hC, ?_⟩
  intro T Q hT g hg
  let b := coefficient φ g
  let S := ∑ P ∈ T, ‖b P‖ ^ 2
  let W := ∑ P ∈ T, b P • packetL2 φ P
  change S ≤ C * (eLpNorm g 2 volume).toReal ^ 2
  rw [← Lp.norm_toLp g hg]
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hInner : ⟪W, hg.toLp g⟫_ℂ = (S : ℂ) := by
    simp only [W, sum_inner, inner_smul_left, inner_packetL2_toLp]
    change (∑ P ∈ T, conj (b P) * b P) = (S : ℂ)
    unfold S
    push_cast
    simp only [Complex.conj_mul']
  have hCS : S ≤ ‖W‖ * ‖hg.toLp g‖ := by
    simpa only [hInner, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS] using
      (norm_inner_le_norm (𝕜 := ℂ) W (hg.toLp g))
  have hSq : S ^ 2 ≤ (C * S) * ‖hg.toLp g‖ ^ 2 := calc
    _ ≤ (‖W‖ * ‖hg.toLp g‖) ^ 2 := pow_le_pow_left₀ hS hCS _
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (hSyn T Q hT b) (sq_nonneg _)
  rcases hS.eq_or_lt with hZero | hPos
  · rw [← hZero]
    positivity
  · apply le_of_mul_le_mul_left _ hPos
    calc
      S * S = S ^ 2 := by ring
      _ ≤ (C * S) * ‖hg.toLp g‖ ^ 2 := hSq
      _ = S * (C * ‖hg.toLp g‖ ^ 2) := by ring

end

end FourierAN06.TimeFrequency
