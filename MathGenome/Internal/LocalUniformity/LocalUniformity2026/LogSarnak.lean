import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.LogSarnak
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Arith
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Loglaw
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SquareRemoval

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.OrbitBound
open Filter
open scoped BigOperators ENat

namespace LocalUniformity.LogSarnak

universe u

/-- Subexponential growth makes the contribution from the number of orbit
segments and the fixed number of phases arbitrarily small. -/
private theorem coverPenalty_small (N : ℕ → ℕ∞) (hN : SubexponentialCoverGrowth N)
    (q : ℕ) (hq : 0 < q) (ε : ℝ) (hε : 0 < ε) :
    ∃ J : ℕ, 0 < J ∧
      2 * Real.sqrt (2 * Real.log (4 * (q : ℝ) * ((N (J + 1)).toNat : ℝ)) / J) ≤ ε := by
  let a : ℝ := (ε / 2) ^ 2 / 6
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hN a ha)
  obtain ⟨L, hL⟩ := exists_nat_ge (Real.log (4 * (q : ℝ)) / a)
  let J : ℕ := max 1 (max K L)
  have hJ : 0 < J := (Nat.zero_lt_one).trans_le (le_max_left ..)
  have hKJ : K ≤ J := (le_max_left K L).trans (le_max_right 1 _)
  have hLJ : L ≤ J := (le_max_right K L).trans (le_max_right 1 _)
  have hqJ : Real.log (4 * (q : ℝ)) ≤ a * J := by
    rw [mul_comm a (J : ℝ)]
    exact (div_le_iff₀ ha).mp (hL.trans (show (L : ℝ) ≤ (J : ℝ) by exact_mod_cast hLJ))
  have hcover : ((N (J + 1)).toNat : ℝ) ≤ Real.exp (a * (J + 1 : ℕ)) := by
    have hb := hK (J + 1) (hKJ.trans (Nat.le_succ J))
    have hb' := (ENat.toENNReal_mono (ENat.natCast_toNat_le_self (N (J + 1)))).trans hb
    have hc := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb'
    simpa [ENNReal.toReal_ofReal (Real.exp_pos _).le] using hc
  have hlog : Real.log (4 * (q : ℝ) * ((N (J + 1)).toNat : ℝ)) ≤ 3 * a * J := by
    by_cases hzero : (N (J + 1)).toNat = 0
    · simp [hzero]
      positivity
    · rw [Real.log_mul (by positivity) (by exact_mod_cast hzero)]
      have hc := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hzero) hcover
      rw [Real.log_exp] at hc
      push_cast at hc
      have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
      nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hJ')]
  refine ⟨J, hJ, ?_⟩
  have hJpos : 0 < (J : ℝ) := by exact_mod_cast hJ
  have hrad : 2 * Real.log (4 * (q : ℝ) * ((N (J + 1)).toNat : ℝ)) / J ≤
      (ε / 2) ^ 2 := by
    apply (div_le_iff₀ hJpos).2
    have heq : (ε / 2) ^ 2 = 6 * a := by dsimp [a]; ring
    rw [heq]
    linarith
  have hs := Real.sqrt_le_sqrt hrad
  rw [Real.sqrt_sq (by positivity : 0 ≤ ε / 2)] at hs
  linarith

private theorem logAverage_const_mul (X ω : ℝ) (c : ℂ) (g : ArithmeticSequence) :
    logAverage X ω (fun n => c * g n) = c * logAverage X ω g := by
  unfold logAverage
  rw [← mul_div_assoc, Finset.mul_sum]
  simp only [mul_div_assoc]

private theorem logAverage_le {X ω : ℝ} (hadm : LogAdmissible X ω)
    {g : ArithmeticSequence} {b : ℕ → ℝ}
    (hb : ∀ n ∈ logWindow X ω, ‖g n‖ ≤ b n) :
    ‖logAverage X ω g‖ ≤ ‖logAverage X ω (fun n => (b n : ℂ))‖ := by
  have hlog : 0 < Real.log ω := Real.log_pos (by linarith [hadm.1])
  have hsum : 0 ≤ ∑ n ∈ logWindow X ω, b n / (n : ℝ) :=
    Finset.sum_nonneg fun n hn =>
      div_nonneg ((norm_nonneg _).trans (hb n hn)) (Nat.cast_nonneg n)
  unfold logAverage
  have hcast : (∑ n ∈ logWindow X ω, (b n : ℂ) / (n : ℂ)) =
      ((∑ n ∈ logWindow X ω, b n / (n : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast]
  simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog.le,
    abs_of_nonneg hsum]
  apply div_le_div_of_nonneg_right _ hlog.le
  calc
    _ ≤ ∑ n ∈ logWindow X ω, ‖g n / (n : ℂ)‖ := norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum fun n hn => by
      rw [norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (hb n hn) (Nat.cast_nonneg n)

private theorem logAverage_sub (X ω : ℝ) (g g' : ArithmeticSequence) :
    logAverage X ω g - logAverage X ω g' = logAverage X ω (fun n => g n - g' n) := by
  simp only [logAverage, sub_div, Finset.sum_sub_distrib]

private theorem liouville_term_le_one (w F : ℂ) (hw : ‖w‖ ≤ 1) (hF : ‖F‖ ≤ 1)
    (n : ℕ) (hn : 0 < n) : ‖w * liouville n * F‖ ≤ 1 := by
  simp only [norm_mul]
  have hl := Arith.liouville_one_bounded n hn
  have hwl : ‖w‖ * ‖liouville n‖ ≤ 1 := by
    simpa only [one_mul] using mul_le_mul hw hl (norm_nonneg _) zero_le_one
  simpa only [one_mul] using mul_le_mul hwl hF (norm_nonneg _) zero_le_one

private theorem liouville_unit
    (cover : OrbitBoundSpec.orbitCoverBoundStatement.{u})
    (limsup : OrbitBoundSpec.orbitLimsupStatement.{u})
    {Y : Type u} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (T : Y → Y) (hT : Continuous T) (hent : HasZeroOrbitBallEntropy T)
    (F : Y → ℂ) (hF : Continuous F) (hF₁ : ∀ y, ‖F y‖ ≤ 1)
    (w : ArithmeticSequence) (hw : OneBounded w)
    (q : ℕ) (hq : 0 < q) (hper : ∀ n, 0 < n → w (n + q) = w n)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Ω : ℝ, ∀ X ω : ℝ, LogAdmissible X ω → Ω ≤ ω →
      ∀ y, ‖logAverage X ω (fun n => w n * liouville n * F ((T^[n]) y))‖ ≤ ε := by
  obtain ⟨δ, hδ, hcover⟩ := cover T hT hent F hF hF₁ w hw q hq hper
    (ε / 8) (by positivity)
  obtain ⟨J, hJ, hpenalty⟩ :=
    coverPenalty_small _ (hent δ hδ) q hq (ε / 8) (by positivity)
  obtain ⟨Ω, hΩ⟩ := limsup T hT hent F hF hF₁ w hw q hq hper J hJ
    (ε / 8) (by positivity)
  obtain ⟨C, _, hC⟩ := Loglaw.massEstimate
  refine ⟨max Ω (Real.exp (C + 1)), ?_⟩
  intro X ω hadm hω y
  let g := OrbitBoundSpec.orbitSequence T F w
  have hs := hΩ X ω hadm ((le_max_left ..).trans hω)
  have hgb : ∀ z, ‖LoglawSpec.harmonicExpectation X ω (g z)‖ ≤
      OrbitBoundSpec.signOrbitMean T F w q J + ε / 8 := by
    intro z
    have hb : BddAbove (Set.range fun z => ‖LoglawSpec.harmonicExpectation X ω (g z)‖) := by
      refine ⟨‖logAverage X ω (fun _ => (1 : ℂ))‖ *
        ‖(Real.log ω : ℂ) / (LoglawSpec.harmonicMass X ω : ℂ)‖, ?_⟩
      rintro _ ⟨v, rfl⟩
      have hn : (Real.log ω : ℂ) ≠ 0 := by
        exact_mod_cast (Real.log_pos (by linarith [hadm.1])).ne'
      have he : LoglawSpec.harmonicExpectation X ω (g v) =
          logAverage X ω (g v) * ((Real.log ω : ℂ) / (LoglawSpec.harmonicMass X ω : ℂ)) := by
        unfold LoglawSpec.harmonicExpectation logAverage
        rw [← mul_div_assoc, div_mul_cancel₀ _ hn]
      change ‖LoglawSpec.harmonicExpectation X ω (g v)‖ ≤ _
      rw [he, norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact logAverage_le hadm (b := fun _ => 1) fun n hn => by
        have hp := ((mem_logWindow X ω n).mp hn).1
        exact liouville_term_le_one _ _ (hw n hp) (hF₁ _) n hp
    exact (le_ciSup hb z).trans hs
  have hnorm : ‖LoglawSpec.harmonicExpectation X ω (g y)‖ ≤ ε / 2 := by
    linarith [hgb y, hcover J hJ]
  have hmass := (Loglaw.probability X ω hadm).1
  have hlog := Real.log_pos (show 1 < ω by linarith [hadm.1])
  have hlarge : C + 1 ≤ Real.log ω := by
    rw [← Real.log_exp (C + 1)]
    exact Real.log_le_log (Real.exp_pos _) ((le_max_right ..).trans hω)
  have hratio : LoglawSpec.harmonicMass X ω / Real.log ω ≤ 2 := by
    apply (div_le_iff₀ hlog).2
    linarith [(abs_le.mp (hC X ω hadm)).2]
  have he : logAverage X ω (g y) =
      LoglawSpec.harmonicExpectation X ω (g y) *
        ((LoglawSpec.harmonicMass X ω : ℂ) / (Real.log ω : ℂ)) := by
    unfold LoglawSpec.harmonicExpectation logAverage
    rw [← mul_div_assoc, div_mul_cancel₀ _ (by exact_mod_cast hmass.ne')]
  change ‖logAverage X ω (g y)‖ ≤ ε
  rw [he, norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos hmass, abs_of_pos hlog]
  calc
    _ ≤ (ε / 2) * 2 := mul_le_mul hnorm hratio (by positivity) (by positivity)
    _ = ε := by ring

private theorem moebius_unit
    (cover : OrbitBoundSpec.orbitCoverBoundStatement.{u})
    (limsup : OrbitBoundSpec.orbitLimsupStatement.{u})
    {Y : Type u} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (T : Y → Y) (hT : Continuous T) (hent : HasZeroOrbitBallEntropy T)
    (F : Y → ℂ) (hF : Continuous F) (hF₁ : ∀ y, ‖F y‖ ≤ 1)
    (w : ArithmeticSequence) (hw : OneBounded w)
    (q : ℕ) (hq : 0 < q) (hper : ∀ n, 0 < n → w (n + q) = w n)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Ω : ℝ, ∀ X ω : ℝ, LogAdmissible X ω → Ω ≤ ω →
      ∀ y, ‖logAverage X ω (fun n => w n * moebius n * F ((T^[n]) y))‖ ≤ ε := by
  obtain ⟨C, _, hC⟩ := SquareRemoval.logAverage_cutoff_error_le 1 0 le_rfl
  let P := max 2 (C / (ε / 2))
  have hP : 2 ≤ P := le_max_left ..
  have hPpos : 0 < P := by linarith
  have hCP : C / P ≤ ε / 2 := by
    rw [div_le_iff₀ hPpos, mul_comm, ← div_le_iff₀ (show 0 < ε / 2 by positivity)]
    exact le_max_right ..
  let s := SquareRemovalSpec.cutoff P
  let p := ∏ r ∈ primesUpTo P, r ^ 2
  have hp : 0 < p := Finset.prod_pos fun r hr =>
    pow_pos ((mem_primesUpTo P r).mp hr).1.pos _
  have hsper : Function.Periodic s p := SquareRemoval.cutoff_periodic P hP
  have hs₁ (n : ℕ) : ‖s n‖ ≤ 1 := by
    unfold s SquareRemovalSpec.cutoff
    rw [Complex.norm_prod]
    apply Finset.prod_le_one₀
    · exact fun _ _ => norm_nonneg _
    · intro r _
      by_cases h : r ^ 2 ∣ n <;> simp [h]
  let w' : ArithmeticSequence := fun n => w n * s n
  have hw' : OneBounded w' := fun n hn => by
    rw [show w' n = w n * s n from rfl, norm_mul]
    simpa only [one_mul] using (mul_le_mul (hw n hn) (hs₁ n) (norm_nonneg _) zero_le_one)
  have hwp : ∀ k n : ℕ, 0 < n → w (n + k * q) = w n := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro n hn
      rw [Nat.succ_mul, ← Nat.add_assoc, hper _ (by omega), ih n hn]
  have hw'per : ∀ n, 0 < n → w' (n + p * q) = w' n := by
    intro n hn
    have hs' : s (n + p * q) = s n := by
      rw [Nat.mul_comm p q]
      simpa only [Nat.nsmul_eq_mul] using hsper.nsmul q n
    simp only [w', hs', hwp p n hn]
  obtain ⟨Ω, hΩ⟩ := liouville_unit cover limsup T hT hent F hF hF₁ w' hw'
    (p * q) (Nat.mul_pos hp hq) hw'per (ε / 2) (by positivity)
  refine ⟨Ω, ?_⟩
  intro X ω hadm hω y
  let g : ArithmeticSequence := fun n => w n * moebius n * F ((T^[n]) y)
  let g' : ArithmeticSequence := fun n => w' n * liouville n * F ((T^[n]) y)
  have herror : ‖logAverage X ω g - logAverage X ω g'‖ ≤ ε / 2 := by
    rw [logAverage_sub]
    refine (logAverage_le hadm (b := fun n => ‖s n - moebius n ^ 2‖) ?_).trans ?_
    · intro n hn
      have hpos := ((mem_logWindow X ω n).mp hn).1
      have he : g n - g' n =
          w n * liouville n * F ((T^[n]) y) * (moebius n ^ 2 - s n) := by
        dsimp [g, g', w']
        conv_lhs => rw [Arith.moebius_eq_sq_mul_liouville n hpos]
        ring
      rw [he, norm_mul, norm_sub_rev (moebius n ^ 2) (s n)]
      have hcoeff := liouville_term_le_one _ _ (hw n hpos) (hF₁ ((T^[n]) y)) n hpos
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
    · exact (by simpa only [one_mul, add_zero] using hC P X ω hP hadm :
          ‖logAverage X ω (fun n => (‖s n - moebius n ^ 2‖ : ℂ))‖ ≤ C / P).trans hCP
  change ‖logAverage X ω g‖ ≤ ε
  calc
    _ ≤ ‖logAverage X ω g - logAverage X ω g'‖ + ‖logAverage X ω g'‖ := norm_le_norm_sub_add _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add herror (hΩ X ω hadm hω y)
    _ = ε := by ring

theorem logSarnak_conditional
    (cover : OrbitBoundSpec.orbitCoverBoundStatement.{u})
    (limsup : OrbitBoundSpec.orbitLimsupStatement.{u}) :
    LogSarnakSpec.logSarnakStatement.{u} := by
  intro Y _ _ _ T hT hent F hF w hw f hf ε hε
  obtain ⟨⟨Cw, hCw, hwb⟩, q, hq, hper⟩ := hw
  have hb : BddAbove (Set.range fun y => ‖F y‖) := by
    apply IsCompact.bddAbove
    exact isCompact_range hF.norm
  obtain ⟨CF, hFb⟩ := hb
  let A := max 1 Cw
  let B := max 1 CF
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left ..)
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left ..)
  let w₁ : ArithmeticSequence := fun n => w n / (A : ℂ)
  let F₁ : Y → ℂ := fun y => F y / (B : ℂ)
  have hw₁ : OneBounded w₁ := by
    intro n hn
    simp only [w₁, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA]
    exact (div_le_one hA).mpr ((hwb n hn).trans (le_max_right ..))
  have hF₁ : ∀ y, ‖F₁ y‖ ≤ 1 := by
    intro y
    simp only [F₁, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB]
    exact (div_le_one hB).mpr ((hFb (Set.mem_range_self y)).trans (le_max_right ..))
  have hF₁cont : Continuous F₁ := hF.div_const _
  have hw₁per : ∀ n, 0 < n → w₁ (n + q) = w₁ n := by
    intro n hn
    simp only [w₁, hper n hn]
  let η := (ε / 2) / (A * B)
  have hη : 0 < η := by dsimp [η]; positivity
  have hunit : ∃ Ω : ℝ, ∀ X ω : ℝ, LogAdmissible X ω → Ω ≤ ω →
      ∀ y, ‖logAverage X ω (fun n => w₁ n * f n * F₁ ((T^[n]) y))‖ ≤ η := by
    rcases hf with rfl | rfl
    · exact liouville_unit cover limsup T hT hent F₁ hF₁cont hF₁ w₁ hw₁ q hq hw₁per η hη
    · exact moebius_unit cover limsup T hT hent F₁ hF₁cont hF₁ w₁ hw₁ q hq hw₁per η hη
  obtain ⟨Ω, hΩ⟩ := hunit
  refine ⟨Ω, ?_⟩
  rintro ⟨X, ω⟩ hadm hω
  have hbound (y : Y) : ‖logAverage X ω (fun n => w n * f n * F ((T^[n]) y))‖ ≤ ε / 2 := by
    have he (n : ℕ) : w n * f n * F ((T^[n]) y) =
        ((A * B : ℝ) : ℂ) * (w₁ n * f n * F₁ ((T^[n]) y)) := by
      dsimp [w₁, F₁]
      push_cast
      have hAc : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
      have hBc : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
      field_simp
    simp_rw [he]
    rw [logAverage_const_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos hA hB)]
    calc
      _ ≤ (A * B) * η := mul_le_mul_of_nonneg_left (hΩ X ω hadm hω y) (by positivity)
      _ = ε / 2 := by dsimp [η]; rw [mul_div_cancel₀ _ (mul_pos hA hB).ne']
  have hsup : (⨆ y : Y, ‖logAverage X ω (fun n => w n * f n * F ((T^[n]) y))‖) ≤ ε / 2 :=
    ciSup_le hbound
  have hnonneg : 0 ≤ ⨆ y : Y, ‖logAverage X ω (fun n => w n * f n * F ((T^[n]) y))‖ := by
    classical
    exact (norm_nonneg _).trans
      (le_ciSup ⟨ε / 2, Set.forall_mem_range.mpr hbound⟩ (Classical.choice ‹Nonempty Y›))
  change |⨆ y : Y, ‖logAverage X ω (fun n => w n * f n * F ((T^[n]) y))‖| < ε
  rw [abs_of_nonneg hnonneg]
  exact hsup.trans_lt (by linarith)

end LocalUniformity.LogSarnak

universe v8_closure_a7b64ed2d839a4a3_u0
theorem _root_.«LocalUniformity».«LogSarnak».«logSarnak» : _root_.«LocalUniformity».«LogSarnakSpec».«logSarnakStatement».{v8_closure_a7b64ed2d839a4a3_u0} :=
  @_root_.«LocalUniformity».«LogSarnak».«logSarnak_conditional».{v8_closure_a7b64ed2d839a4a3_u0} (@_root_.«LocalUniformity».«OrbitBound».«orbitCoverBound».{v8_closure_a7b64ed2d839a4a3_u0}) (@_root_.«LocalUniformity».«OrbitBound».«orbitLimsup».{v8_closure_a7b64ed2d839a4a3_u0})
