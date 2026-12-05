import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.TimeFrequency.PacketBessel
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.TimeFrequency.LocalVectorWeak
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.SingularIntegrals.CalderonZygmundDecomposition

open MeasureTheory Set
open scoped ENNReal

/-! The upper-tree square function and the estimates for the local size argument.

The accepted Bessel estimate handles the square-integrable input. For the weak
endpoint, cancellation controls each Calderón–Zygmund bad piece off its dilated
interval, and continuity of the finitely many kernel coordinates passes the
estimate through the (L^1) series.
-/

set_option autoImplicit false

namespace FourierAN06.TimeFrequency

noncomputable section

abbrev demodulatedPacket := Specs.FourierAN06.TimeFrequency.demodulatedPacket
abbrev demodulatedCoefficient := Specs.FourierAN06.TimeFrequency.demodulatedCoefficient
abbrev localVector := Specs.FourierAN06.TimeFrequency.localVector
abbrev localVectorKernel := Specs.FourierAN06.TimeFrequency.localVectorKernel

private def modulation (a x : ℝ) : ℂ :=
  Complex.exp ((↑(a * x) : ℂ) * Complex.I)

private theorem modulation_norm (a x : ℝ) : ‖modulation a x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem modulation_conj_neg (a x : ℝ) :
    (starRingEnd ℂ) (modulation (-a) x) = modulation a x := by
  rw [modulation, modulation, ← Complex.exp_conj]
  congr 1
  simp [neg_mul, Complex.conj_I]

private theorem demodulatedCoefficient_eq (φ : SchwartzMap ℝ ℂ) (Q : Tile)
    (g : ℝ → ℂ) (P : Tile) :
    demodulatedCoefficient φ Q g P =
      coefficient φ (fun x => modulation (2 * Real.pi * Q.frequency.center) x * g x) P := by
  apply integral_congr_ae
  filter_upwards with x
  unfold Specs.FourierAN06.TimeFrequency.demodulatedPacket
  rw [show -(2 * Real.pi * Q.frequency.center * x) = -(2 * Real.pi * Q.frequency.center) * x by ring]
  change _ * (starRingEnd ℂ) (modulation (-(2 * Real.pi * Q.frequency.center)) x * _) = _
  rw [map_mul, modulation_conj_neg]
  ring

/-- Demodulating both the input and the packet preserves the coefficient. -/
theorem demodulatedCoefficient_demodulate (φ : SchwartzMap ℝ ℂ) (Q P : Tile)
    (g : ℝ → ℂ) :
    demodulatedCoefficient φ Q
      (fun x => Complex.exp ((↑(-(2 * Real.pi * Q.frequency.center * x)) : ℂ) * Complex.I) * g x)
      P = coefficient φ g P := by
  rw [demodulatedCoefficient_eq]
  apply integral_congr_ae
  filter_upwards with x
  have hphase :
      modulation (2 * Real.pi * Q.frequency.center) x *
        Complex.exp ((↑(-(2 * Real.pi * Q.frequency.center * x)) : ℂ) * Complex.I) = 1 := by
    unfold modulation
    rw [← Complex.exp_add]
    push_cast
    rw [show (2 * ↑Real.pi * ↑Q.frequency.center * ↑x : ℂ) * Complex.I +
      -(2 * ↑Real.pi * ↑Q.frequency.center * ↑x) * Complex.I = 0 by ring]
    exact Complex.exp_zero
  change (modulation (2 * Real.pi * Q.frequency.center) x *
    (Complex.exp ((↑(-(2 * Real.pi * Q.frequency.center * x)) : ℂ) * Complex.I) * g x)) *
      (starRingEnd ℂ) (packet φ P x) = g x * (starRingEnd ℂ) (packet φ P x)
  rw [← mul_assoc, hphase, one_mul]

theorem measurable_localVector (φ : SchwartzMap ℝ ℂ) (T : Finset Tile) (Q : Tile)
    (g : ℝ → ℂ) : Measurable (localVector φ T Q g) := by
  apply (PiLp.continuous_toLp 2 (fun _ : T => ℂ)).measurable.comp
  exact Measurable.of_eval fun P : T => measurable_const.indicator P.val.time.measurableSet_carrier

/-- The pointwise square norm is a sum of the contributions of the active tiles. -/
theorem localVector_norm_sq (φ : SchwartzMap ℝ ℂ) (T : Finset Tile)
    (Q : Tile) (g : ℝ → ℂ) (x : ℝ) :
    ‖localVector φ T Q g x‖ ^ 2 =
      ∑ P ∈ T, P.time.carrier.indicator (fun _ =>
        P.length⁻¹ * ‖demodulatedCoefficient φ Q g P‖ ^ 2) x := by
  classical
  rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_attach T]
  refine Finset.sum_congr rfl fun P _ => ?_
  have hp := Tile.length_pos P.val
  by_cases hx : x ∈ P.val.time.carrier
  · change ‖P.val.time.carrier.indicator (fun _ =>
      ((P.val.length ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * demodulatedCoefficient φ Q g P.val) x‖ ^ 2 = _
    rw [indicator_of_mem hx, indicator_of_mem hx, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hp _), mul_pow,
      ← Real.rpow_mul_natCast hp.le]
    norm_num [Real.rpow_neg_one]
  · simp [localVector, Specs.FourierAN06.TimeFrequency.localVector, hx]

theorem localVector_memLp_two (φ : SchwartzMap ℝ ℂ) (T : Finset Tile)
    (Q : Tile) (g : ℝ → ℂ) : MemLp (localVector φ T Q g) 2 volume := by
  classical
  apply (memLp_two_iff_integrable_sq_norm
    (measurable_localVector φ T Q g).aestronglyMeasurable).mpr
  simp_rw [localVector_norm_sq]
  apply integrable_finsetSum
  intro P _
  apply (memLp_one_iff_integrable).mp
  exact memLp_indicator_const 1 P.time.measurableSet_carrier.nullMeasurableSet _
    (Or.inr (by simp))

private theorem eLpNorm_two_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : ℝ → E} (hf : MemLp f 2 volume) :
    (eLpNorm f 2 volume).toReal ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [← Lp.norm_toLp f hf, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

theorem localVector_integral_sq (φ : SchwartzMap ℝ ℂ) (T : Finset Tile)
    (Q : Tile) (g : ℝ → ℂ) :
    (eLpNorm (localVector φ T Q g) 2 volume).toReal ^ 2 =
      ∑ P ∈ T, ‖demodulatedCoefficient φ Q g P‖ ^ 2 := by
  classical
  rw [eLpNorm_two_sq (localVector_memLp_two φ T Q g)]
  simp_rw [localVector_norm_sq]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun P _ => ?_
    rw [integral_indicator P.time.measurableSet_carrier, setIntegral_const, measureReal_def,
      DyadicInterval.volume_carrier, ENNReal.toReal_ofReal P.time.length_pos.le, smul_eq_mul]
    change P.length * (P.length⁻¹ * _) = _
    rw [← mul_assoc, mul_inv_cancel₀ (Tile.length_pos P).ne', one_mul]
  · intro P _
    apply (memLp_one_iff_integrable).mp
    exact memLp_indicator_const 1 P.time.measurableSet_carrier.nullMeasurableSet _
      (Or.inr (by simp))

theorem localVector_L2 : Specs.FourierAN06.TimeFrequency.LocalVectorL2 := by
  intro φ hφ
  obtain ⟨C, hC, hB⟩ := upperTree_bessel φ hφ
  refine ⟨C, hC, fun T Q hT g hg =>
    ⟨localVector_memLp_two φ T Q g, localVector_integral_sq φ T Q g, ?_⟩⟩
  let F : ℝ → ℂ := fun x => modulation (2 * Real.pi * Q.frequency.center) x * g x
  have hm : Continuous (modulation (2 * Real.pi * Q.frequency.center)) := by
    unfold modulation
    fun_prop
  have hmeas : AEStronglyMeasurable F volume := hm.aestronglyMeasurable.mul hg.aestronglyMeasurable
  have he : eLpNorm F 2 volume = eLpNorm g 2 volume :=
    eLpNorm_congr_norm_ae hmeas hg.aestronglyMeasurable
      (ae_of_all _ fun x => by simp [F, modulation_norm])
  have hF : MemLp F 2 volume := hg.of_le hmeas (ae_of_all _ fun x => by
    simp [F, modulation_norm])
  rw [localVector_integral_sq]
  simp_rw [demodulatedCoefficient_eq]
  simpa only [he] using hB T Q hT F hF

open private profile_decay from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.TimeFrequency.PacketBessel

private theorem abs_sub_center_le {I : DyadicInterval} {x : ℝ} (hx : x ∈ I.carrier) :
    |x - I.center| ≤ I.length / 2 := by
  change I.lower ≤ x ∧ x < I.upper at hx
  have hlo : I.center - I.lower = I.length / 2 := by
    change ((I.2 : ℝ) + 1 / 2) * I.length - (I.2 : ℝ) * I.length = _
    ring
  have hhi : I.upper - I.center = I.length / 2 := by
    change ((I.2 : ℝ) + 1) * I.length - ((I.2 : ℝ) + 1 / 2) * I.length = _
    ring
  exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩

private theorem frequency_distance_le {T : Finset Tile} {Q P : Tile}
    (hT : IsUpperTree T Q) (hP : P ∈ T) :
    |P.frequency.left.center - Q.frequency.center| ≤ P.length⁻¹ := by
  have h1 := abs_sub_center_le (P.frequency.right_subset (hT.2 P hP))
  have h2 := abs_sub_center_le (P.frequency.left_subset
    (P.frequency.left.right_subset P.frequency.left.center_mem_right))
  have h := abs_sub_le P.frequency.left.center P.frequency.center Q.frequency.center
  rw [abs_sub_comm P.frequency.center Q.frequency.center] at h
  have hlen := Tile.length_mul_frequency_length P
  change P.length * P.frequency.length = 1 at hlen
  have hl : P.frequency.length = P.length⁻¹ := by
    rw [← one_div, eq_div_iff (Tile.length_pos P).ne']
    simpa only [mul_comm] using hlen
  linarith

private def normalizedPacket (φ : SchwartzMap ℝ ℂ) (Q P : Tile) (x : ℝ) : ℂ :=
  (↑P.length⁻¹ : ℂ) *
    modulation (2 * Real.pi * (P.frequency.left.center - Q.frequency.center)) x *
      φ ((x - P.time.center) / P.length)

private theorem normalizedPacket_eq (φ : SchwartzMap ℝ ℂ) (Q P : Tile) (x : ℝ) :
    normalizedPacket φ Q P x =
      ((P.length ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * demodulatedPacket φ Q P x := by
  have hscale : P.length ^ (-(1 / 2 : ℝ)) * P.length ^ (-(1 / 2 : ℝ)) = P.length⁻¹ := by
    rw [← Real.rpow_add (Tile.length_pos P)]
    norm_num [Real.rpow_neg_one]
  have hphase :
      modulation (2 * Real.pi * (P.frequency.left.center - Q.frequency.center)) x =
        Complex.exp ((↑(-(2 * Real.pi * Q.frequency.center * x)) : ℂ) * Complex.I) *
          modulation (2 * Real.pi * P.frequency.left.center) x := by
    unfold modulation
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold normalizedPacket
  rw [hphase, ← hscale, Complex.ofReal_mul]
  simp only [demodulatedPacket, Specs.FourierAN06.TimeFrequency.demodulatedPacket,
    Specs.FourierAN06.TimeFrequency.packet, modulation]
  ring

private theorem modulation_hasDerivAt (a x : ℝ) :
    HasDerivAt (modulation a) (modulation a x * ((a : ℂ) * Complex.I)) x := by
  have h := (((hasDerivAt_id x).const_mul a).ofReal_comp.mul_const Complex.I).cexp
  change HasDerivAt (fun y : ℝ => Complex.exp ((↑(a * y) : ℂ) * Complex.I)) _ x
  simpa [modulation] using h

private theorem normalizedPacket_deriv (φ : SchwartzMap ℝ ℂ) (Q P : Tile) (x : ℝ) :
    let a := 2 * Real.pi * (P.frequency.left.center - Q.frequency.center)
    let r := (x - P.time.center) / P.length
    HasDerivAt (normalizedPacket φ Q P)
      (↑P.length⁻¹ * (modulation a x * (↑a * Complex.I) * φ r +
        modulation a x * (P.length⁻¹ • deriv φ r))) x := by
  dsimp only
  have hr := ((hasDerivAt_id x).sub_const P.time.center).div_const P.length
  have hf := (φ.hasDerivAt ((x - P.time.center) / P.length)).scomp x hr
  have hm := modulation_hasDerivAt (2 * Real.pi * (P.frequency.left.center - Q.frequency.center)) x
  convert (hm.mul hf).const_mul (↑P.length⁻¹ : ℂ) using 1
  · funext y
    unfold normalizedPacket
    simp only [Function.comp_apply, Pi.mul_apply, id_eq]
    ring
  · simp [mul_comm, div_eq_mul_inv]

private theorem normalizedPacket_deriv_decay (φ : SchwartzMap ℝ ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q P : Tile),
      |P.frequency.left.center - Q.frequency.center| ≤ P.length⁻¹ →
      ∀ x : ℝ, ‖deriv (normalizedPacket φ Q P) x‖ ≤
        C * P.length ^ 2 / (P.length + |x - P.time.center|) ^ 4 := by
  obtain ⟨C₀, hC₀, h₀⟩ := profile_decay φ 4
  obtain ⟨C₁, hC₁, h₁⟩ := profile_decay (SchwartzMap.derivCLM ℝ ℂ φ) 4
  refine ⟨2 * Real.pi * C₀ + C₁, by positivity, fun Q P hfreq x => ?_⟩
  let a := 2 * Real.pi * (P.frequency.left.center - Q.frequency.center)
  let r := (x - P.time.center) / P.length
  let w := (1 + |r|) ^ (-4 : ℝ)
  have hp := Tile.length_pos P
  have hw : 0 ≤ w := by positivity
  have ha : |a| ≤ 2 * Real.pi * P.length⁻¹ := by
    dsimp [a]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    exact mul_le_mul_of_nonneg_left hfreq (by positivity)
  have h₀r : ‖φ r‖ ≤ C₀ * w := by simpa [w] using h₀ r
  have h₁r : ‖deriv φ r‖ ≤ C₁ * w := by
    simpa only [SchwartzMap.derivCLM_apply, neg_neg, w] using h₁ r
  have hd := (normalizedPacket_deriv φ Q P x).deriv
  change deriv (normalizedPacket φ Q P) x =
    ↑P.length⁻¹ * (modulation a x * (↑a * Complex.I) * φ r +
      modulation a x * (P.length⁻¹ • deriv φ r)) at hd
  rw [hd, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hp]
  calc
    _ ≤ P.length⁻¹ * (|a| * ‖φ r‖ + P.length⁻¹ * ‖deriv φ r‖) := by
      gcongr
      simpa [norm_mul, modulation_norm, Complex.norm_real, Real.norm_eq_abs,
        norm_smul, abs_inv, abs_of_pos hp] using
        norm_add_le (modulation a x * (↑a * Complex.I) * φ r)
          (modulation a x * (P.length⁻¹ • deriv φ r))
    _ ≤ P.length⁻¹ * ((2 * Real.pi * P.length⁻¹) * (C₀ * w) +
        P.length⁻¹ * (C₁ * w)) := by gcongr
    _ = _ := by
      have hbase : 1 + |r| = (P.length + |x - P.time.center|) / P.length := by
        dsimp [r]
        rw [abs_div, abs_of_pos hp, add_div, div_self hp.ne']
      have hs : 0 < P.length + |x - P.time.center| := by positivity
      have h₄ : (1 + |r|) ^ (-4 : ℝ) =
          ((P.length + |x - P.time.center|) / P.length)⁻¹ ^ 4 := by
        rw [hbase, Real.rpow_neg (by positivity), ← Real.rpow_natCast, Nat.cast_ofNat,
          Real.inv_rpow (by positivity)]
      rw [show w = _ from h₄]
      field_simp

private theorem abs_sub_le_of_mem_uIcc {y z w : ℝ} (hw : w ∈ uIcc z y) :
    |w - z| ≤ |y - z| := by
  rcases le_total z y with h | h
  · rw [uIcc_of_le h] at hw
    rw [abs_of_nonneg (sub_nonneg.mpr hw.1), abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [hw.2]
  · rw [uIcc_comm, uIcc_of_le h] at hw
    rw [abs_of_nonpos (sub_nonpos.mpr hw.2), abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [hw.1]

private theorem normalizedPacket_diff_bound (φ : SchwartzMap ℝ ℂ) (Q P : Tile)
    {C x y z : ℝ} (hC : 0 < C)
    (hd : ∀ u : ℝ, ‖deriv (normalizedPacket φ Q P) u‖ ≤
      C * P.length ^ 2 / (P.length + |u - P.time.center|) ^ 4)
    (hx : x ∈ P.time.carrier) (hyz : 2 * |y - z| ≤ |x - z|) :
    ‖normalizedPacket φ Q P y - normalizedPacket φ Q P z‖ ≤
      (16 * C * P.length ^ 2 / (P.length + |x - z|) ^ 4) * |y - z| := by
  have hp := Tile.length_pos P
  rw [← Real.norm_eq_abs (y - z)]
  apply Convex.norm_image_sub_le_of_norm_deriv_le
    (fun w _ => (normalizedPacket_deriv φ Q P w).differentiableAt) _
    (convex_uIcc z y) left_mem_uIcc right_mem_uIcc
  intro w hw
  have hcenter : |x - P.time.center| ≤ P.length / 2 := abs_sub_center_le hx
  have hb : P.length + |x - z| ≤ 2 * (P.length + |w - P.time.center|) := by
    linarith [abs_sub_le x w z, abs_sub_le x P.time.center w,
      abs_sub_comm P.time.center w, abs_sub_le_of_mem_uIcc hw]
  calc
    _ ≤ C * P.length ^ 2 / (P.length + |w - P.time.center|) ^ 4 := hd w
    _ = 16 * C * P.length ^ 2 / (2 * (P.length + |w - P.time.center|)) ^ 4 := by
      have h : 0 < P.length + |w - P.time.center| := by positivity
      rw [mul_pow]
      field_simp
      ring
    _ ≤ _ := by gcongr

/-- At a point, the time interval and the frequency interval are fixed by the scale. -/
private theorem tile_eq_of_same_scale_of_mem {T : Finset Tile} {Q P R : Tile} {x : ℝ}
    (hT : IsUpperTree T Q) (hP : P ∈ T) (hR : R ∈ T) (hxP : x ∈ P.time.carrier)
    (hxR : x ∈ R.time.carrier) (hs : P.time.1 = R.time.1) : P = R := by
  have h₁ : P.time.length = R.time.length := congrArg (fun j : ℤ => (2 : ℝ) ^ j) hs
  have h₂ : P.frequency.length = R.frequency.length :=
    congrArg (fun j : ℤ => (2 : ℝ) ^ (-j)) hs
  have ht : P.time = R.time := DyadicInterval.carrier_injective
    (Subset.antisymm (DyadicInterval.subset_of_length_le_of_mem h₁.le hxP hxR)
      (DyadicInterval.subset_of_length_le_of_mem h₁.ge hxR hxP))
  have hfP := P.frequency.right_subset (hT.2 P hP)
  have hfR := R.frequency.right_subset (hT.2 R hR)
  have hf : P.frequency = R.frequency := DyadicInterval.carrier_injective
    (Subset.antisymm (DyadicInterval.subset_of_length_le_of_mem h₂.le hfP hfR)
      (DyadicInterval.subset_of_length_le_of_mem h₂.ge hfR hfP))
  have hk : P.frequencyIndex = R.frequencyIndex := congrArg Prod.snd hf
  cases P
  cases R
  congr

private theorem sum_sub_succ_le_one (A : Finset ℤ) (F : ℤ → ℝ)
    (hF₀ : ∀ j, 0 ≤ F j) (hF₁ : ∀ j, F j ≤ 1)
    (hF : ∀ j, F j ≤ F (j + 1)) :
    ∑ j ∈ A, (F (j + 1) - F j) ≤ 1 := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  let lo := A.min' hA
  let hi := A.max' hA
  let B := A.image (fun j => (j - lo).toNat)
  let G : ℕ → ℝ := fun n => F (lo + n)
  have hn (j : ℤ) (hj : j ∈ A) : ((j - lo).toNat : ℤ) = j - lo :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (A.min'_le j hj))
  have hinj : Set.InjOn (fun j => (j - lo).toNat) ↑A := by
    intro i hi j hj he
    have h := congrArg (fun k : ℕ => (k : ℤ)) he
    rw [hn i hi, hn j hj] at h
    omega
  have hsub : B ⊆ Finset.range ((hi - lo).toNat + 1) := by
    intro n hnB
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hnB
    have hlo : lo ≤ j := A.min'_le j hj
    have hhi : j ≤ hi := A.le_max' j hj
    exact Finset.mem_range.mpr (by omega)
  calc
    _ = ∑ n ∈ B, (G (n + 1) - G n) := by
      rw [Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [G, Nat.cast_add, Nat.cast_one, hn j hj]
      ring_nf
    _ ≤ ∑ n ∈ Finset.range ((hi - lo).toNat + 1), (G (n + 1) - G n) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by
        simp only [G, Nat.cast_add, Nat.cast_one, ← add_assoc]
        exact sub_nonneg.mpr (hF _))
    _ ≤ 1 := by
      rw [Finset.sum_range_sub]
      exact sub_le_self _ (hF₀ _ ) |>.trans (hF₁ _)

/-- Dominate the scale weights by successive differences of the bounded increasing
function `j ↦ 2^j / (d + 2^j)`. -/
private theorem dyadic_weight_sum (A : Finset ℤ) {d : ℝ} (hd : 0 < d) :
    ∑ j ∈ A, ((2 : ℝ) ^ j) ^ 2 / ((2 : ℝ) ^ j + d) ^ 4 ≤ 2 / d ^ 2 := by
  let F : ℤ → ℝ := fun j => (2 : ℝ) ^ j / (d + (2 : ℝ) ^ j)
  have hdiff (j : ℤ) : F (j + 1) - F j =
      d * (2 : ℝ) ^ j / ((d + (2 : ℝ) ^ j) * (d + 2 * (2 : ℝ) ^ j)) := by
    dsimp [F]
    rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have hp : 0 < (2 : ℝ) ^ j := by positivity
    field_simp
    ring
  have hb := sum_sub_succ_le_one A F (fun j => by dsimp [F]; positivity)
    (fun j => by dsimp [F]; exact (div_le_one (by positivity)).mpr (by linarith))
    (fun j => sub_nonneg.mp (by rw [hdiff]; positivity))
  calc
    _ ≤ ∑ j ∈ A, (2 / d ^ 2) * (F (j + 1) - F j) := by
      apply Finset.sum_le_sum
      intro j _
      rw [hdiff]
      set l := (2 : ℝ) ^ j
      have hl : 0 < l := by positivity
      have hsmall : d * l ≤ (l + d) ^ 2 := by nlinarith
      have hprod : d * l * (d + 2 * l) ≤ 2 * (l + d) ^ 3 := calc
        _ ≤ (l + d) ^ 2 * (2 * (l + d)) := by gcongr; linarith
        _ = _ := by ring
      have he : (2 / d ^ 2) * (d * l / ((d + l) * (d + 2 * l))) =
          2 * l / (d * (l + d) * (d + 2 * l)) := by
        field_simp
        ring
      rw [he]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      calc
        l ^ 2 * (d * (l + d) * (d + 2 * l)) = l * (l + d) * (d * l * (d + 2 * l)) := by ring
        _ ≤ l * (l + d) * (2 * (l + d) ^ 3) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = _ := by ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2 / d ^ 2)

private theorem euclidean_norm_le_sum {ι : Type*} [Fintype ι] (v : EuclideanSpace ℂ ι) :
    ‖v‖ ≤ ∑ i, ‖v i‖ := by
  apply le_of_sq_le_sq _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _

theorem localVectorKernel_difference :
    Specs.FourierAN06.TimeFrequency.LocalVectorKernelDifference := by
  intro φ _
  obtain ⟨C, hC, hderiv⟩ := normalizedPacket_deriv_decay φ
  refine ⟨32 * C, by positivity, fun T Q hT x y z hxz hyz => ?_⟩
  classical
  let W := T.filter (fun P => x ∈ P.time.carrier)
  let d := |x - z|
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hxz)
  have hcomp (P : T) :
      ‖(localVectorKernel φ T Q x y - localVectorKernel φ T Q x z) P‖ ≤
        if x ∈ P.val.time.carrier then
          (16 * C * |y - z|) * P.val.length ^ 2 / (P.val.length + d) ^ 4 else 0 := by
    change ‖(P.val.time.carrier.indicator _ x : ℂ) -
      P.val.time.carrier.indicator _ x‖ ≤ _
    split_ifs with hx
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      have hc (u : ℝ) : (starRingEnd ℂ) (normalizedPacket φ Q P.val u) =
          ↑(P.val.length ^ (-(1 / 2 : ℝ))) *
            (starRingEnd ℂ) (demodulatedPacket φ Q P.val u) := by
        rw [normalizedPacket_eq, map_mul, Complex.conj_ofReal]
      rw [← hc, ← hc, ← map_sub, Complex.norm_conj]
      apply (normalizedPacket_diff_bound φ Q P.val hC
        (hderiv Q P.val (frequency_distance_le hT P.property)) hx hyz).trans_eq
      ring
    · simp [indicator_of_notMem hx]
  have hinj : Set.InjOn (fun P : Tile => P.time.1) ↑W := by
    intro P hP R hR hs
    have hP' := Finset.mem_filter.mp hP
    have hR' := Finset.mem_filter.mp hR
    exact tile_eq_of_same_scale_of_mem hT hP'.1 hR'.1 hP'.2 hR'.2 hs
  calc
    _ ≤ _ := euclidean_norm_le_sum _
    _ ≤ ∑ P : T, if x ∈ P.val.time.carrier then
        (16 * C * |y - z|) * P.val.length ^ 2 / (P.val.length + d) ^ 4 else 0 :=
      Finset.sum_le_sum fun P _ => hcomp P
    _ = (16 * C * |y - z|) * ∑ j ∈ W.image (fun P => P.time.1),
        ((2 : ℝ) ^ j) ^ 2 / ((2 : ℝ) ^ j + d) ^ 4 := by
      rw [Finset.sum_image hinj, Finset.mul_sum]
      dsimp only [W]
      rw [Finset.sum_filter, ← Finset.sum_attach T]
      apply Finset.sum_congr rfl
      intro P _
      split_ifs
      · change _ = (16 * C * |y - z|) * (P.val.length ^ 2 / (P.val.length + d) ^ 4)
        ring
      · rfl
    _ ≤ (16 * C * |y - z|) * (2 / d ^ 2) :=
      mul_le_mul_of_nonneg_left (dyadic_weight_sum _ hd) (by positivity)
    _ = _ := by dsimp [d]; ring

private theorem continuous_localVectorKernel_right (φ : SchwartzMap ℝ ℂ) (T : Finset Tile)
    (Q : Tile) (x : ℝ) : Continuous (localVectorKernel φ T Q x) := by
  apply (PiLp.continuous_toLp 2 (fun _ : T => ℂ)).comp
  apply continuous_pi
  intro P
  change Continuous (fun y =>
    P.val.time.carrier.indicator (fun _ => _) x)
  by_cases hx : x ∈ P.val.time.carrier
  · simp only [indicator_of_mem hx,
      Specs.FourierAN06.TimeFrequency.demodulatedPacket,
      Specs.FourierAN06.TimeFrequency.packet]
    fun_prop
  · simp only [indicator_of_notMem hx]
    exact continuous_const

private theorem localVectorKernel_bounded (φ : SchwartzMap ℝ ℂ) (T : Finset Tile) (Q : Tile) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x y : ℝ, ‖localVectorKernel φ T Q x y‖ ≤ M := by
  classical
  obtain ⟨C, hC, hφ⟩ := profile_decay φ 4
  refine ⟨∑ P : T, C * P.val.length⁻¹,
    Finset.sum_nonneg (fun P _ => mul_nonneg hC.le (inv_nonneg.mpr (Tile.length_pos P.val).le)),
    fun x y => ?_⟩
  apply (euclidean_norm_le_sum _).trans
  apply Finset.sum_le_sum
  intro P _
  by_cases hx : x ∈ P.val.time.carrier
  · change ‖P.val.time.carrier.indicator (fun _ => _) x‖ ≤ _
    rw [indicator_of_mem hx]
    have hc : (starRingEnd ℂ) (normalizedPacket φ Q P.val y) =
        ↑(P.val.length ^ (-(1 / 2 : ℝ))) *
          (starRingEnd ℂ) (demodulatedPacket φ Q P.val y) := by
      rw [normalizedPacket_eq, map_mul, Complex.conj_ofReal]
    rw [← hc, Complex.norm_conj]
    simp only [normalizedPacket, norm_mul, modulation_norm, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_inv, abs_of_pos (Tile.length_pos P.val)]
    rw [mul_comm C]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Tile.length_pos P.val).le)
    apply (hφ _).trans
    exact mul_le_of_le_one_right hC.le
      (Real.rpow_le_one_of_one_le_of_nonpos (by simp) (by norm_num))
  · change ‖P.val.time.carrier.indicator (fun _ => _) x‖ ≤ _
    simp only [indicator_of_notMem hx, norm_zero]
    exact mul_nonneg hC.le (inv_nonneg.mpr (Tile.length_pos P.val).le)

private theorem localVector_eq_integral_kernel (φ : SchwartzMap ℝ ℂ) (T : Finset Tile)
    (Q : Tile) {g : ℝ → ℂ} (hg : Integrable g volume) (x : ℝ) :
    localVector φ T Q g x = ∫ y, g y • localVectorKernel φ T Q x y := by
  classical
  obtain ⟨M, _, hM⟩ := localVectorKernel_bounded φ T Q
  have hi : Integrable (fun y => g y • localVectorKernel φ T Q x y) volume :=
    hg.smul_bdd M (continuous_localVectorKernel_right φ T Q x).aestronglyMeasurable
      (ae_of_all _ (hM x))
  ext P
  change _ = EuclideanSpace.proj P (∫ y, g y • localVectorKernel φ T Q x y)
  rw [← (EuclideanSpace.proj P).integral_comp_comm hi]
  change (_ : ℂ) = ∫ y, g y *
    P.val.time.carrier.indicator
      (fun _ => ↑(P.val.length ^ (-(1 / 2 : ℝ))) *
        (starRingEnd ℂ) (demodulatedPacket φ Q P.val y)) x
  change P.val.time.carrier.indicator
    (fun _ => ↑(P.val.length ^ (-(1 / 2 : ℝ))) * demodulatedCoefficient φ Q g P.val) x = _
  by_cases hx : x ∈ P.val.time.carrier
  · simp only [indicator_of_mem hx, demodulatedCoefficient,
      Specs.FourierAN06.TimeFrequency.demodulatedCoefficient, ← integral_const_mul]
    congr 1
    funext y
    ring
  · simp [indicator_of_notMem hx]

private theorem localVector_congr_ae (φ : SchwartzMap ℝ ℂ) (T : Finset Tile) (Q : Tile)
    {g h : ℝ → ℂ} (he : g =ᵐ[volume] h) : localVector φ T Q g = localVector φ T Q h := by
  have hcoef (P : Tile) : demodulatedCoefficient φ Q g P = demodulatedCoefficient φ Q h P :=
    integral_congr_ae (he.mono fun y hy => by dsimp only; rw [hy])
  funext x
  ext P
  simp only [localVector, Specs.FourierAN06.TimeFrequency.localVector, PiLp.toLp_apply, hcoef]

/-- At each point the kernel integral is continuous on the source space L¹. -/
private def localVectorAtL1 (φ : SchwartzMap ℝ ℂ) (T : Finset Tile) (Q : Tile) (x : ℝ) :
    Lp ℂ 1 (volume : Measure ℝ) →L[ℂ] EuclideanSpace ℂ T := by
  let M := Classical.choose (localVectorKernel_bounded φ T Q)
  have hM := (Classical.choose_spec (localVectorKernel_bounded φ T Q)).2
  let K := localVectorKernel φ T Q x
  have hKm : AEStronglyMeasurable K volume :=
    (continuous_localVectorKernel_right φ T Q x).aestronglyMeasurable
  have hKi (g : Lp ℂ 1 (volume : Measure ℝ)) : Integrable (fun y => g y • K y) volume :=
    (L1.integrable_coeFn g).smul_bdd M hKm (ae_of_all _ (hM x))
  let L : Lp ℂ 1 (volume : Measure ℝ) →ₗ[ℂ] EuclideanSpace ℂ T :=
    { toFun := fun g => ∫ y, g y • K y
      map_add' := fun g h => by
        change (∫ y, (g + h) y • K y) = _
        rw [← integral_add (hKi g) (hKi h)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add g h] with y hy
        simp only [hy, Pi.add_apply, add_smul]
      map_smul' := fun c g => by
        change (∫ y, (c • g) y • K y) = c • ∫ y, g y • K y
        rw [← integral_smul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c g] with y hy
        simp only [hy, Pi.smul_apply, smul_eq_mul, mul_smul] }
  refine L.mkContinuous M fun g => ?_
  change ‖∫ y, g y • K y‖ ≤ M * ‖g‖
  rw [L1.norm_eq_integral_norm, ← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono (hKi g).norm ((L1.integrable_coeFn g).norm.const_mul M)
  intro y
  dsimp only
  rw [norm_smul, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hM x y) (norm_nonneg _)

private theorem localVectorAtL1_apply (φ : SchwartzMap ℝ ℂ) (T : Finset Tile) (Q : Tile)
    (x : ℝ) (g : Lp ℂ 1 (volume : Measure ℝ)) :
    localVectorAtL1 φ T Q x g = localVector φ T Q g x :=
  (localVector_eq_integral_kernel φ T Q (L1.integrable_coeFn g) x).symm

open private decayWeight decayWeight_integrable from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.TimeFrequency.PacketBessel

/-- This rescaled weight has constant integral, independent of the center and the scale. -/
private def scaledDecay (c r x : ℝ) : ℝ := r⁻¹ * decayWeight ((x - c) / r)

private theorem scaledDecay_integral (c : ℝ) {r : ℝ} (hr : 0 < r) :
    Integrable (scaledDecay c r) volume ∧
      (∫ x, scaledDecay c r x) = ∫ x, decayWeight x := by
  constructor
  · unfold scaledDecay
    exact ((decayWeight_integrable.comp_div hr.ne').comp_sub_right c).const_mul _
  · change (∫ x, r⁻¹ * (fun u : ℝ => decayWeight (u / r)) (x - c)) = _
    have hshift : (∫ x : ℝ, (fun u : ℝ => decayWeight (u / r)) (x - c)) =
        ∫ x : ℝ, decayWeight (x / r) := by
      simpa only [sub_eq_add_neg] using
        integral_add_right_eq_self (μ := volume) (fun u : ℝ => decayWeight (u / r)) (-c)
    rw [integral_const_mul, hshift, Measure.integral_comp_div, smul_eq_mul,
      abs_of_pos hr, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]

private theorem scaledDecay_nonneg (c x : ℝ) {r : ℝ} (hr : 0 < r) :
    0 ≤ scaledDecay c r x := by
  unfold scaledDecay decayWeight
  positivity

private theorem scaledDecay_controls_tail {c r x : ℝ} (hr : 0 < r) (hd : r ≤ |x - c|) :
    r / |x - c| ^ 2 ≤ 4 * scaledDecay c r x := by
  have ha : 0 < |x - c| := hr.trans_le hd
  have hbase : 1 + |(x - c) / r| = (r + |x - c|) / r := by
    rw [abs_div, abs_of_pos hr, add_div, div_self hr.ne']
  have hpositive : 0 < r + |x - c| := by positivity
  unfold scaledDecay decayWeight
  rw [hbase, Real.rpow_neg (by positivity), Real.rpow_two]
  have hsq : (r + |x - c|) ^ 2 ≤ 4 * |x - c| ^ 2 := by
    calc
      _ ≤ (2 * |x - c|) ^ 2 := by gcongr; linarith
      _ = _ := by ring
  calc
    _ ≤ 4 * r / (r + |x - c|) ^ 2 := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hsq hr.le]
    _ = _ := by field_simp

private theorem eLpNorm_one_eq_ofReal_integral_norm {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f : α → E} (hf : Integrable f μ) :
    eLpNorm f 1 μ = ENNReal.ofReal (∫ x, ‖f x‖ ∂μ) := by
  rw [eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable,
    ofReal_integral_norm_eq_lintegral_enorm hf]

private def expandedInterval (I : DyadicInterval) : Set ℝ :=
  Ioo (I.center - I.length) (I.center + I.length)

private theorem expandedInterval_volume (I : DyadicInterval) :
    volume (expandedInterval I) = 2 * volume I.carrier := by
  rw [expandedInterval, Real.volume_Ioo, DyadicInterval.volume_carrier]
  rw [show I.center + I.length - (I.center - I.length) = 2 * I.length by ring]
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]

private theorem localVector_cancel_pointwise (φ : SchwartzMap ℝ ℂ) (T : Finset Tile)
    (Q : Tile) {C : ℝ} (hC : 0 < C)
    (hK : ∀ x y z : ℝ, x ≠ z → 2 * |y - z| ≤ |x - z| →
      ‖localVectorKernel φ T Q x y - localVectorKernel φ T Q x z‖ ≤
        C * |y - z| / |x - z| ^ 2)
    (I : DyadicInterval) {b : ℝ → ℂ} (hb : Integrable b volume)
    (hs : Function.support b ⊆ I.carrier) (hmean : (∫ y, b y) = 0)
    {x : ℝ} (hx : x ∉ expandedInterval I) :
    ‖localVector φ T Q b x‖ ≤ (4 * C * ∫ y, ‖b y‖) * scaledDecay I.center I.length x := by
  let K := localVectorKernel φ T Q x
  obtain ⟨M, _, hM⟩ := localVectorKernel_bounded φ T Q
  have hi : Integrable (fun y => b y • K y) volume :=
    hb.smul_bdd M (continuous_localVectorKernel_right φ T Q x).aestronglyMeasurable
      (ae_of_all _ (hM x))
  have hp := I.length_pos
  have hx' : I.length ≤ |x - I.center| := by
    by_contra! h
    have h' := abs_lt.mp h
    exact hx ⟨by linarith [h'.1], by linarith [h'.2]⟩
  have hdiff : Integrable (fun y => b y • (K y - K I.center)) volume := by
    simpa only [smul_sub, Pi.sub_def] using hi.sub (hb.smul_const (K I.center))
  have he : localVector φ T Q b x = ∫ y, b y • (K y - K I.center) := by
    rw [localVector_eq_integral_kernel φ T Q hb x]
    simp_rw [smul_sub]
    rw [integral_sub hi (hb.smul_const _), integral_smul_const, hmean, zero_smul, sub_zero]
  let w := scaledDecay I.center I.length x
  have hw : 0 ≤ w := scaledDecay_nonneg _ _ hp
  calc
    _ ≤ ∫ y, ‖b y • (K y - K I.center)‖ := by
      rw [he]
      exact norm_integral_le_integral_norm _
    _ ≤ ∫ y, (4 * C * w) * ‖b y‖ := by
      apply integral_mono hdiff.norm (hb.norm.const_mul _)
      intro y
      dsimp only
      by_cases hy : y ∈ I.carrier
      · have hy' := abs_sub_center_le hy
        have hk := hK x y I.center (fun he => by rw [he, sub_self, abs_zero] at hx'; linarith)
          (by linarith)
        rw [norm_smul, mul_comm (4 * C * w)]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        apply hk.trans
        calc
          _ ≤ C * (I.length / |x - I.center| ^ 2) := by
            rw [← mul_div_assoc]
            gcongr
            linarith
          _ ≤ C * (4 * w) :=
            mul_le_mul_of_nonneg_left (scaledDecay_controls_tail hp hx') hC.le
          _ = _ := by ring
      · have hzero : b y = 0 := by
          by_contra hn
          exact hy (hs hn)
        simp [hzero]
    _ = _ := by rw [integral_const_mul]; ring

private theorem localVector_cancel_integral (φ : SchwartzMap ℝ ℂ) (T : Finset Tile)
    (Q : Tile) {C : ℝ} (hC : 0 < C)
    (hK : ∀ x y z : ℝ, x ≠ z → 2 * |y - z| ≤ |x - z| →
      ‖localVectorKernel φ T Q x y - localVectorKernel φ T Q x z‖ ≤
        C * |y - z| / |x - z| ^ 2)
    (I : DyadicInterval) {b : ℝ → ℂ} (hb : Integrable b volume)
    (hs : Function.support b ⊆ I.carrier) (hmean : (∫ y, b y) = 0) :
    eLpNorm (localVector φ T Q b) 1 (volume.restrict (expandedInterval I)ᶜ) ≤
      ENNReal.ofReal (4 * C * ∫ x, decayWeight x) * eLpNorm b 1 volume := by
  let E := (expandedInterval I)ᶜ
  let A : ℝ := ∫ y, ‖b y‖
  have hA : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  have hD : 0 ≤ (∫ x, decayWeight x) := integral_nonneg fun x => by unfold decayWeight; positivity
  have hw := scaledDecay_integral I.center I.length_pos
  have hw₀ := fun x => scaledDecay_nonneg I.center x I.length_pos
  have hcomp : ∀ᵐ x ∂volume.restrict E,
      ‖localVector φ T Q b x‖ ≤ (4 * C * A) * scaledDecay I.center I.length x := by
    refine (ae_restrict_mem (show MeasurableSet E from measurableSet_Ioo.compl)).mono fun x hx => ?_
    exact localVector_cancel_pointwise φ T Q hC hK I hb hs hmean hx
  have hbound : Integrable (fun x => (4 * C * A) * scaledDecay I.center I.length x) volume :=
    hw.1.const_mul _
  have hi : Integrable (localVector φ T Q b) (volume.restrict E) :=
    hbound.integrableOn.mono' (measurable_localVector φ T Q b).aestronglyMeasurable hcomp
  rw [eLpNorm_one_eq_ofReal_integral_norm hi, eLpNorm_one_eq_ofReal_integral_norm hb,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∫ x in E, (4 * C * A) * scaledDecay I.center I.length x :=
      integral_mono_ae hi.norm hbound.integrableOn hcomp
    _ ≤ ∫ x, (4 * C * A) * scaledDecay I.center I.length x :=
      integral_mono_measure Measure.restrict_le_self (ae_of_all _ (fun x =>
        mul_nonneg (by positivity) (hw₀ x))) hbound
    _ = _ := by rw [integral_const_mul, hw.2]; dsimp [A]; ring

open ExpandedFA.SingularIntegrals

private def lineInterval (q : CZ.DyadicCube 1) : DyadicInterval := (q.1, q.2 0)

private theorem lineInterval_preimage (q : CZ.DyadicCube 1) :
    lineCoord ⁻¹' (lineInterval q).carrier = CZ.cube q := by
  ext u
  change ((q.2 0 : ℝ) * (2 : ℝ) ^ q.1 ≤ lineCoord u ∧
    lineCoord u < ((q.2 0 : ℝ) + 1) * (2 : ℝ) ^ q.1) ↔ _
  simp only [lineCoord_apply, CZ.cube, mem_ofPred_eq, CZ.side, mul_comm]
  exact ⟨fun h i => by simpa only [Fin.eq_zero i] using h, fun h => h 0⟩

private theorem lineInterval_volume (q : CZ.DyadicCube 1) :
    volume (lineInterval q).carrier = volume (CZ.cube q) := by
  rw [← lineInterval_preimage,
    lineCoord_measurePreserving.measure_preimage_emb lineCoord.measurableEmbedding]

private theorem goodPart_energy (g a : ℝ → ℂ) (hg : Integrable g volume)
    (ha : Integrable a volume) {t : ℝ} (ht : 0 < t)
    (hTop : eLpNorm a ∞ volume ≤ ENNReal.ofReal (2 * t))
    (h₁ : eLpNorm a 1 volume ≤ eLpNorm g 1 volume) :
    MemLp a 2 volume ∧ (eLpNorm a 2 volume).toReal ^ 2 ≤ 2 * t * ∫ x, ‖g x‖ := by
  have ht₂ : 0 ≤ 2 * t := by positivity
  have hbound : ∀ᵐ x ∂volume, ‖a x‖ ≤ 2 * t := by
    rw [eLpNorm_exponent_top ha.aestronglyMeasurable] at hTop
    filter_upwards [ae_le_eLpNormEssSup (f := a) (μ := volume)] with x hx
    exact (ENNReal.ofReal_le_ofReal_iff ht₂).mp
      ((by simpa only [ofReal_norm] using hx :
        ENNReal.ofReal ‖a x‖ ≤ eLpNormEssSup a volume).trans hTop)
  have hpoint : ∀ᵐ x ∂volume, ‖a x‖ ^ 2 ≤ (2 * t) * ‖a x‖ := by
    filter_upwards [hbound] with x hx
    exact (pow_two ‖a x‖).symm ▸ mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have hsq : Integrable (fun x => ‖a x‖ ^ 2) volume := by
    apply (ha.norm.const_mul (2 * t)).mono' (ha.aestronglyMeasurable.norm.pow 2)
    filter_upwards [hpoint] with x hx
    change ‖‖a x‖ ^ 2‖ ≤ _
    simpa only [Real.norm_of_nonneg (sq_nonneg ‖a x‖)] using hx
  have ha₂ := (memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).mpr hsq
  refine ⟨ha₂, ?_⟩
  have h₁' : (∫ x, ‖a x‖) ≤ ∫ x, ‖g x‖ := by
    rw [eLpNorm_one_eq_ofReal_integral_norm ha, eLpNorm_one_eq_ofReal_integral_norm hg] at h₁
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => norm_nonneg _)).mp h₁
  rw [eLpNorm_two_sq ha₂]
  calc
    _ ≤ ∫ x, (2 * t) * ‖a x‖ := integral_mono_ae hsq (ha.norm.const_mul _) hpoint
    _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left h₁' ht₂

private structure LineDecomposition (g : ℝ → ℂ) (t : ℝ) (S : Set (CZ.DyadicCube 1))
    (a : ℝ → ℂ) (b : S → ℝ → ℂ) : Prop where
  good_integrable : Integrable a volume
  good_two : MemLp a 2 volume
  good_energy : (eLpNorm a 2 volume).toReal ^ 2 ≤ 2 * t * ∫ x, ‖g x‖
  measure_bound : (∑' q : S, volume (lineInterval q.val).carrier) ≤
    eLpNorm g 1 volume / ENNReal.ofReal t
  bad_integrable : ∀ q : S, Integrable (b q) volume
  bad_support : ∀ q : S, Function.support (b q) ⊆ (lineInterval q.val).carrier
  bad_mean : ∀ q : S, (∫ x, b q x) = 0
  bad_one_bound : (∑' q : S, eLpNorm (b q) 1 volume) ≤ 2 * eLpNorm g 1 volume
  series_one : ∃ hb : ∀ q : S, MemLp (b q) 1 volume,
    ∃ hs : MemLp (g - a) 1 volume, HasSum (fun q => (hb q).toLp (b q)) (hs.toLp (g - a))

/-- Transport the complete (d=1) decomposition through the coordinate equivalence. -/
private theorem line_decomposition (g : ℝ → ℂ) (hg : Integrable g volume)
    (t : ℝ) (ht : 0 < t) :
    ∃ (S : Set (CZ.DyadicCube 1)) (a : ℝ → ℂ) (b : S → ℝ → ℂ),
      LineDecomposition g t S a b := by
  let F : CZ.Point 1 → ℂ := g ∘ lineCoord
  have hF : Integrable F volume := lineCoord_measurePreserving.integrable_comp_of_integrable hg
  have hpres := lineCoord_measurePreserving.symm lineCoord
  obtain ⟨S, A, hD⟩ := calderonZygmund_decomposition 1 (by omega) F hF t ht
  let a : ℝ → ℂ := A ∘ lineCoord.symm
  let b : S → ℝ → ℂ := fun q => CZ.badPiece F q.val ∘ lineCoord.symm
  have hne : eLpNorm F 1 volume = eLpNorm g 1 volume :=
    eLpNorm_comp_measurePreserving hg.aestronglyMeasurable lineCoord_measurePreserving
  have ha : Integrable a volume := hpres.integrable_comp_of_integrable hD.good_integrable
  have hAn (p : ℝ≥0∞) : eLpNorm a p volume = eLpNorm A p volume :=
    eLpNorm_comp_measurePreserving hD.good_integrable.aestronglyMeasurable hpres
  have hbe (q : S) : Integrable (b q) volume :=
    hpres.integrable_comp_of_integrable (hD.bad_integrable q)
  obtain ⟨ha₂, haEnergy⟩ := goodPart_energy g a hg ha ht
    (by simpa only [hAn, pow_one] using hD.good_infinity)
    (by simpa only [hAn, hne] using hD.good_one)
  refine ⟨S, a, b, ⟨ha, ha₂, haEnergy, ?_, hbe, ?_, ?_, ?_, ?_⟩⟩
  · simpa only [lineInterval_volume, hne] using hD.measure_bound
  · intro q x hx
    have hx' : lineCoord.symm x ∈ CZ.cube (q : CZ.DyadicCube 1) := hD.bad_support q hx
    rw [← lineInterval_preimage] at hx'
    simpa only [mem_preimage, lineCoord.apply_symm_apply] using hx'
  · intro q
    rw [show (∫ x, b q x) = ∫ x, CZ.badPiece F q.val x from hpres.integral_comp' (CZ.badPiece F q.val)]
    exact hD.bad_mean q
  · have hbNorm (q : S) :
        eLpNorm (b q) 1 volume = eLpNorm (CZ.badPiece F q.val) 1 volume :=
      eLpNorm_comp_measurePreserving (hD.bad_integrable q).aestronglyMeasurable hpres
    simpa only [hbNorm, hne] using hD.bad_one_bound
  · obtain ⟨_, hb₁, hs₁, hseries⟩ := hD.series_one
    have he : (F - A) ∘ lineCoord.symm = g - a := by
      ext x
      simp [F, a]
    have hseries' :=
      (Lp.compMeasurePreservingₗᵢ (p := 1) (E := ℂ) ℂ lineCoord.symm hpres).toContinuousLinearMap.hasSum
        hseries
    change HasSum (fun q => Lp.compMeasurePreserving _ hpres ((hb₁ q).toLp _))
      (Lp.compMeasurePreserving _ hpres (hs₁.toLp _)) at hseries'
    simp only [Lp.toLp_compMeasurePreserving] at hseries'
    refine ⟨fun q => (hb₁ q).comp_measurePreserving hpres, ?_, ?_⟩
    · exact he ▸ hs₁.comp_measurePreserving hpres
    · cases he
      exact hseries'

private theorem localVectorAtL1_toLp (φ : SchwartzMap ℝ ℂ) (T : Finset Tile) (Q : Tile)
    (x : ℝ) {g : ℝ → ℂ} (hg : MemLp g 1 volume) :
    localVectorAtL1 φ T Q x (hg.toLp g) = localVector φ T Q g x := by
  rw [localVectorAtL1_apply, localVector_congr_ae φ T Q hg.coeFn_toLp]

private theorem localVector_add (φ : SchwartzMap ℝ ℂ) (T : Finset Tile) (Q : Tile)
    {g h : ℝ → ℂ} (hg : Integrable g volume) (hh : Integrable h volume) (x : ℝ) :
    localVector φ T Q (g + h) x = localVector φ T Q g x + localVector φ T Q h x := by
  have hg₁ := memLp_one_iff_integrable.mpr hg
  have hh₁ := memLp_one_iff_integrable.mpr hh
  rw [← localVectorAtL1_toLp φ T Q x (hg₁.add hh₁), ← localVectorAtL1_toLp φ T Q x hg₁,
    ← localVectorAtL1_toLp φ T Q x hh₁, ← map_add, MemLp.toLp_add]

private theorem localVector_badPart_bound (φ : SchwartzMap ℝ ℂ) (T : Finset Tile)
    (Q : Tile) {C : ℝ} (hC : 0 < C)
    (hK : ∀ x y z : ℝ, x ≠ z → 2 * |y - z| ≤ |x - z| →
      ‖localVectorKernel φ T Q x y - localVectorKernel φ T Q x z‖ ≤
        C * |y - z| / |x - z| ^ 2)
    {g a : ℝ → ℂ} {t : ℝ} {S : Set (CZ.DyadicCube 1)} {b : S → ℝ → ℂ}
    (hD : LineDecomposition g t S a b) :
    eLpNorm (localVector φ T Q (g - a)) 1
        (volume.restrict (⋃ q : S, expandedInterval (lineInterval q.val))ᶜ) ≤
      ENNReal.ofReal (2 * (4 * C * ∫ x, decayWeight x)) * eLpNorm g 1 volume := by
  let E := (⋃ q : S, expandedInterval (lineInterval q.val))ᶜ
  let V := localVector φ T Q
  let D := 4 * C * ∫ x, decayWeight x
  have hD₀ : 0 ≤ D := mul_nonneg (by positivity)
    (integral_nonneg fun _ => by unfold decayWeight; positivity)
  obtain ⟨hb, hs, hsum⟩ := hD.series_one
  have hseries (x : ℝ) : HasSum (fun q => V (b q) x) (V (g - a) x) := by
    simpa only [V, localVectorAtL1_toLp] using (localVectorAtL1 φ T Q x).hasSum hsum
  have hv (q : S) : AEMeasurable (fun x => ‖V (b q) x‖ₑ) (volume.restrict E) :=
    (measurable_localVector φ T Q (b q)).enorm.aemeasurable
  have he (q : S) : E ⊆ (expandedInterval (lineInterval q.val))ᶜ :=
    compl_subset_compl.mpr (subset_iUnion (fun q : S => expandedInterval (lineInterval q.val)) q)
  calc
    _ = ∫⁻ x in E, ‖V (g - a) x‖ₑ :=
      eLpNorm_one_eq_lintegral_enorm (measurable_localVector φ T Q (g - a)).aestronglyMeasurable
    _ ≤ ∫⁻ x in E, ∑' q : S, ‖V (b q) x‖ₑ := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [← (hseries x).tsum_eq]
      exact enorm_tsum_le_tsum_enorm
    _ = ∑' q : S, eLpNorm (V (b q)) 1 (volume.restrict E) := by
      rw [lintegral_tsum hv]
      congr 1
      funext q
      exact (eLpNorm_one_eq_lintegral_enorm
        (measurable_localVector φ T Q (b q)).aestronglyMeasurable).symm
    _ ≤ ∑' q : S, ENNReal.ofReal D * eLpNorm (b q) 1 volume := by
      apply ENNReal.tsum_le_tsum
      intro q
      exact (eLpNorm_mono_measure _ (Measure.restrict_mono (he q) le_rfl)).trans
        (localVector_cancel_integral φ T Q hC hK (lineInterval q.val)
          (hD.bad_integrable q) (hD.bad_support q) (hD.bad_mean q))
    _ ≤ _ := by
      change _ ≤ ENNReal.ofReal (2 * D) * eLpNorm g 1 volume
      rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_ofNat]
      calc
        _ ≤ ENNReal.ofReal D * (2 * eLpNorm g 1 volume) :=
          mul_le_mul le_rfl hD.bad_one_bound bot_le bot_le
        _ = _ := by ring

private theorem measure_norm_gt_le_L1 {E : Type*} [NormedAddCommGroup E]
    (μ : Measure ℝ) (f : ℝ → E) {t : ℝ} (ht : 0 < t) :
    μ {x | t < ‖f x‖} ≤ (ENNReal.ofReal t)⁻¹ * eLpNorm f 1 μ := by
  have hs : {x | t < ‖f x‖} ⊆ {x | ENNReal.ofReal t ≤ ‖f x‖ₑ} := by
    intro x hx
    change ENNReal.ofReal t ≤ ‖f x‖ₑ
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hx.le
  apply (measure_mono hs).trans
  simpa using meas_ge_le_mul_pow_eLpNorm_enorm (p := 1) μ (by norm_num) (by norm_num)
    (ENNReal.ofReal_ne_zero_iff.mpr ht) (by simp)

private theorem measure_norm_gt_le_L2 {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : MemLp f 2 volume) {t : ℝ} (ht : 0 < t) :
    volume {x | t < ‖f x‖} ≤ ENNReal.ofReal ((eLpNorm f 2 volume).toReal ^ 2 / t ^ 2) := by
  have hs : {x | t < ‖f x‖} ⊆ {x | ENNReal.ofReal t ≤ ‖f x‖ₑ} := by
    intro x hx
    change ENNReal.ofReal t ≤ ‖f x‖ₑ
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hx.le
  apply (measure_mono hs).trans
  have hm := meas_ge_le_mul_pow_eLpNorm_enorm (p := 2) (f := f)
    volume (by norm_num) (by norm_num) (ENNReal.ofReal_ne_zero_iff.mpr ht) (by simp)
  have hv : eLpNorm f 2 volume = ENNReal.ofReal (eLpNorm f 2 volume).toReal :=
    (ENNReal.ofReal_toReal hf.eLpNorm_ne_top).symm
  have he :
      (ENNReal.ofReal t)⁻¹ ^ (2 : ℝ) * (eLpNorm f 2 volume) ^ (2 : ℝ) =
        ENNReal.ofReal ((eLpNorm f 2 volume).toReal ^ 2 / t ^ 2) := by
    conv_lhs => rw [hv]
    rw [ENNReal.rpow_two, ENNReal.rpow_two, ← ENNReal.inv_pow,
      ← ENNReal.ofReal_pow ht.le, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ← ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_div_of_pos (sq_pos_of_pos ht)]
  simpa only [ENNReal.toReal_ofNat, he] using hm

theorem localVector_weak_one : Specs.FourierAN06.TimeFrequency.LocalVectorWeakOne := by
  intro φ hφ
  obtain ⟨A, hA, hL2⟩ := localVector_L2 φ hφ
  obtain ⟨C, hC, hK⟩ := localVectorKernel_difference φ hφ
  let D := 4 * C * ∫ x, decayWeight x
  have hD₀ : 0 ≤ D := mul_nonneg (by positivity)
    (integral_nonneg fun _ => by unfold decayWeight; positivity)
  refine ⟨8 * A + 2 + 4 * D, by positivity, fun T Q hT g hg _ t ht => ?_⟩
  obtain ⟨S, a, b, h⟩ := line_decomposition g hg t ht
  let F : Set ℝ := ⋃ q : S, expandedInterval (lineInterval q.val)
  let G := localVector φ T Q a
  let B := localVector φ T Q (g - a)
  have hBmeas : MeasurableSet {x | t / 2 < ‖B x‖} :=
    measurableSet_lt measurable_const (measurable_localVector φ T Q (g - a)).norm
  have ht₂ : 0 < t / 2 := by positivity
  have hgood : volume {x | t / 2 < ‖G x‖} ≤ ENNReal.ofReal (8 * A / t) * eLpNorm g 1 volume := by
    obtain ⟨hG₂, _, hG⟩ := hL2 T Q hT a h.good_two
    apply (measure_norm_gt_le_L2 hG₂ ht₂).trans
    rw [eLpNorm_one_eq_ofReal_integral_norm hg, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ A * (2 * t * ∫ x, ‖g x‖) / (t / 2) ^ 2 :=
        div_le_div_of_nonneg_right (hG.trans (mul_le_mul_of_nonneg_left h.good_energy hA.le))
          (sq_nonneg _)
      _ = _ := by field_simp; ring
  have hregion : volume F ≤ ENNReal.ofReal (2 / t) * eLpNorm g 1 volume := by
    calc
      volume F ≤ ∑' q : S, volume (expandedInterval (lineInterval q.val)) :=
        measure_iUnion_le _
      _ = 2 * ∑' q : S, volume (lineInterval q.val).carrier := by
        simp only [expandedInterval_volume, ENNReal.tsum_mul_left]
      _ ≤ 2 * (eLpNorm g 1 volume / ENNReal.ofReal t) := by gcongr; exact h.measure_bound
      _ = _ := by
        rw [ENNReal.ofReal_div_of_pos ht, ENNReal.ofReal_ofNat, div_eq_mul_inv, div_eq_mul_inv]
        ring
  have hbad : (volume.restrict Fᶜ) {x | t / 2 < ‖B x‖} ≤
      ENNReal.ofReal (4 * D / t) * eLpNorm g 1 volume := by
    apply (measure_norm_gt_le_L1 (volume.restrict Fᶜ) B ht₂).trans
    have hB := localVector_badPart_bound φ T Q hC (hK T Q hT) h
    apply (mul_le_mul le_rfl hB bot_le bot_le).trans_eq
    rw [← mul_assoc, ← ENNReal.ofReal_inv_of_pos ht₂, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    field_simp
    ring
  have hsplit (x : ℝ) : localVector φ T Q g x = G x + B x := by
    rw [← localVector_add φ T Q h.good_integrable (hg.sub h.good_integrable) x]
    congr 2
    abel
  have hsubset : {x | t < ‖localVector φ T Q g x‖} ⊆
      ({x | t / 2 < ‖G x‖} ∪ F) ∪ ({x | t / 2 < ‖B x‖} ∩ Fᶜ) := by
    intro x hx
    by_cases ha : t / 2 < ‖G x‖
    · exact Or.inl (Or.inl ha)
    by_cases hxF : x ∈ F
    · exact Or.inl (Or.inr hxF)
    apply Or.inr
    refine ⟨?_, hxF⟩
    change t < ‖localVector φ T Q g x‖ at hx
    rw [hsplit] at hx
    by_contra hb
    change ¬ t / 2 < ‖B x‖ at hb
    linarith [norm_add_le (G x) (B x), le_of_not_gt ha, le_of_not_gt hb]
  apply (measure_mono hsubset).trans
  apply (measure_union_le _ _).trans
  have hmeasure := measure_union_le (μ := (volume : Measure ℝ)) {x | t / 2 < ‖G x‖} F
  rw [← Measure.restrict_apply hBmeas]
  apply (add_le_add (hmeasure.trans (add_le_add hgood hregion)) hbad).trans_eq
  rw [← add_mul, ← add_mul,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2
  ring

end

end FourierAN06.TimeFrequency
