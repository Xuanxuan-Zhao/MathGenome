import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.TimeFrequency.Tiles
import MathGenome.Internal.HarmonicAnalysis01.AN06.Geometry.Dyadic
import MathGenome.Internal.HarmonicAnalysis01.AN06.Maximal.Balls
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! Geometry and elementary bounds for the common time-frequency data. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

set_option autoImplicit false

namespace FourierAN06.TimeFrequency

noncomputable section

abbrev DyadicInterval := Specs.FourierAN06.TimeFrequency.DyadicInterval
abbrev DyadicInterval.length (I : DyadicInterval) : ℝ :=
  Specs.FourierAN06.TimeFrequency.DyadicInterval.length I
abbrev DyadicInterval.lower (I : DyadicInterval) : ℝ :=
  Specs.FourierAN06.TimeFrequency.DyadicInterval.lower I
abbrev DyadicInterval.upper (I : DyadicInterval) : ℝ :=
  Specs.FourierAN06.TimeFrequency.DyadicInterval.upper I
abbrev DyadicInterval.carrier (I : DyadicInterval) : Set ℝ :=
  Specs.FourierAN06.TimeFrequency.DyadicInterval.carrier I
abbrev DyadicInterval.center (I : DyadicInterval) : ℝ :=
  Specs.FourierAN06.TimeFrequency.DyadicInterval.center I
abbrev DyadicInterval.left (I : DyadicInterval) : DyadicInterval :=
  Specs.FourierAN06.TimeFrequency.DyadicInterval.left I
abbrev DyadicInterval.right (I : DyadicInterval) : DyadicInterval :=
  Specs.FourierAN06.TimeFrequency.DyadicInterval.right I

abbrev dyadicIndexEquiv := Specs.FourierAN06.TimeFrequency.dyadicIndexEquiv
abbrev lineCoord := Specs.FourierAN06.TimeFrequency.lineCoord

abbrev Tile := Specs.FourierAN06.TimeFrequency.Tile
abbrev Tile.time (P : Tile) : DyadicInterval := Specs.FourierAN06.TimeFrequency.Tile.time P
abbrev Tile.frequencyIndex (P : Tile) : ℤ := Specs.FourierAN06.TimeFrequency.Tile.frequencyIndex P
abbrev Tile.frequency (P : Tile) : DyadicInterval := Specs.FourierAN06.TimeFrequency.Tile.frequency P
abbrev Tile.length (P : Tile) : ℝ := Specs.FourierAN06.TimeFrequency.Tile.length P
abbrev Tile.below (P Q : Tile) : Prop := Specs.FourierAN06.TimeFrequency.Tile.below P Q

abbrev Tile.mk (I : DyadicInterval) (k : ℤ) : Tile := ⟨I, k⟩

abbrev IsTree := Specs.FourierAN06.TimeFrequency.IsTree
abbrev IsUpperTree := Specs.FourierAN06.TimeFrequency.IsUpperTree
abbrev AdmissibleProfile := Specs.FourierAN06.TimeFrequency.AdmissibleProfile
abbrev packet := Specs.FourierAN06.TimeFrequency.packet
abbrev coefficient := Specs.FourierAN06.TimeFrequency.coefficient
abbrev chi := Specs.FourierAN06.TimeFrequency.chi
abbrev densityIntegral := Specs.FourierAN06.TimeFrequency.densityIntegral
abbrev density := Specs.FourierAN06.TimeFrequency.density
abbrev treeSize := Specs.FourierAN06.TimeFrequency.treeSize
abbrev size := Specs.FourierAN06.TimeFrequency.size
abbrev packetOutput := Specs.FourierAN06.TimeFrequency.packetOutput
abbrev intervalMaximal := @Specs.FourierAN06.TimeFrequency.intervalMaximal
abbrev UniformProfileEstimate := Specs.FourierAN06.TimeFrequency.UniformProfileEstimate

theorem lineCoord_measurePreserving : MeasurePreserving lineCoord :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))

@[simp] theorem lineCoord_apply (x : EuclideanSpace ℝ (Fin 1)) : lineCoord x = x 0 := rfl

theorem lineCoord_isometry : Isometry lineCoord := by
  refine Isometry.of_dist_eq fun x y => ?_
  rw [PiLp.dist_eq_of_L2, Fin.sum_univ_one, Real.sqrt_sq dist_nonneg]
  rfl

theorem carrier_preimage (I : DyadicInterval) :
    lineCoord ⁻¹' I.carrier = AN06.Geometry.dyadicBox
      ((AN06.Geometry.standardDyadicGrid 1).cube (dyadicIndexEquiv I)) := by
  ext x
  rw [Set.mem_preimage, AN06.Geometry.mem_standardDyadicCube]
  change x 0 ∈ Ico ((I.2 : ℝ) * I.length) (((I.2 : ℝ) + 1) * I.length) ↔
    ∀ i : Fin 1, I.length * (I.2 : ℝ) ≤ x i ∧ x i < I.length * ((I.2 : ℝ) + 1)
  rw [Fin.forall_fin_one]
  simp only [mem_Ico, mul_comm]

namespace DyadicInterval

theorem length_pos (I : DyadicInterval) : 0 < I.length := zpow_pos zero_lt_two _

theorem upper_sub_lower (I : DyadicInterval) : I.upper - I.lower = I.length := by
  change ((I.2 : ℝ) + 1) * I.length - (I.2 : ℝ) * I.length = I.length
  ring

theorem lower_lt_upper (I : DyadicInterval) : I.lower < I.upper :=
  sub_pos.mp (I.upper_sub_lower.symm ▸ I.length_pos)

@[simp] theorem volume_carrier (I : DyadicInterval) : volume I.carrier = ENNReal.ofReal I.length := by
  change volume (Ico I.lower I.upper) = _
  rw [Real.volume_Ico, upper_sub_lower]

theorem measurableSet_carrier (I : DyadicInterval) : MeasurableSet I.carrier := measurableSet_Ico

theorem length_le_of_subset {I J : DyadicInterval} (h : I.carrier ⊆ J.carrier) : I.length ≤ J.length := by
  have hEnds := (Ico_subset_Ico_iff I.lower_lt_upper).mp h
  rw [← I.upper_sub_lower, ← J.upper_sub_lower]
  exact sub_le_sub hEnds.2 hEnds.1

theorem carrier_injective : Function.Injective (carrier : DyadicInterval → Set ℝ) := by
  intro I J h
  have hEnds := (Ico_eq_Ico_iff (Or.inl I.lower_lt_upper)).mp h
  have hLength : I.length = J.length := by rw [← I.upper_sub_lower, ← J.upper_sub_lower, hEnds.1, hEnds.2]
  have hScale : I.1 = J.1 := zpow_right_injective₀ (a := (2 : ℝ)) zero_lt_two (by norm_num) hLength
  have hEndpoint : (I.2 : ℝ) = (J.2 : ℝ) := by
    have he := hEnds.1
    change (I.2 : ℝ) * I.length = (J.2 : ℝ) * J.length at he
    rw [← hLength] at he
    exact mul_right_cancel₀ I.length_pos.ne' he
  exact Prod.ext hScale (Int.cast_injective hEndpoint)

@[simp] theorem left_length (I : DyadicInterval) : I.left.length = I.length / 2 := by
  change (2 : ℝ) ^ (I.1 - 1) = (2 : ℝ) ^ I.1 / 2
  rw [zpow_sub₀ two_ne_zero, zpow_one]

@[simp] theorem right_length (I : DyadicInterval) : I.right.length = I.length / 2 :=
  I.left_length

theorem left_carrier (I : DyadicInterval) : I.left.carrier = Ico I.lower I.center := by
  change Ico ((↑(2 * I.2) : ℝ) * I.left.length)
    (((↑(2 * I.2) : ℝ) + 1) * I.left.length) = _
  rw [I.left_length]
  push_cast
  simp only [lower, center, Specs.FourierAN06.TimeFrequency.DyadicInterval.lower,
    Specs.FourierAN06.TimeFrequency.DyadicInterval.center]
  congr 1 <;> ring

theorem right_carrier (I : DyadicInterval) : I.right.carrier = Ico I.center I.upper := by
  change Ico ((↑(2 * I.2 + 1) : ℝ) * I.right.length)
    (((↑(2 * I.2 + 1) : ℝ) + 1) * I.right.length) = _
  rw [I.right_length]
  push_cast
  simp only [center, upper, Specs.FourierAN06.TimeFrequency.DyadicInterval.center,
    Specs.FourierAN06.TimeFrequency.DyadicInterval.upper]
  congr 1 <;> ring

@[simp] theorem center_mem_right (I : DyadicInterval) : I.center ∈ I.right.carrier := by
  rw [I.right_carrier]
  refine ⟨le_rfl, ?_⟩
  change ((I.2 : ℝ) + 1 / 2) * I.length < ((I.2 : ℝ) + 1) * I.length
  exact mul_lt_mul_of_pos_right (by linarith) I.length_pos

end DyadicInterval

namespace Tile

theorem length_pos (P : Tile) : 0 < P.length := P.time.length_pos

theorem length_mul_frequency_length (P : Tile) : P.time.length * P.frequency.length = 1 := by
  change (2 : ℝ) ^ P.time.1 * (2 : ℝ) ^ (-P.time.1) = 1
  rw [← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero]

theorem length_le {P Q : Tile} (h : P ≤ Q) : P.length ≤ Q.length :=
  DyadicInterval.length_le_of_subset h.1

end Tile

instance : PartialOrder Tile where
  le := Tile.below
  le_refl _ := ⟨Subset.rfl, Subset.rfl⟩
  le_trans _ _ _ hPQ hQR := ⟨hPQ.1.trans hQR.1, hQR.2.trans hPQ.2⟩
  le_antisymm P Q hPQ hQP := by
    have hTime := DyadicInterval.carrier_injective (hPQ.1.antisymm hQP.1)
    have hFreq := DyadicInterval.carrier_injective (hQP.2.antisymm hPQ.2)
    cases P
    cases Q
    congr
    exact congrArg Prod.snd hFreq

theorem singleton_upperTree (P : Tile) : IsUpperTree {P} P := by
  constructor
  · intro R hR
    rw [Finset.mem_singleton.mp hR]
  · intro R hR
    rw [Finset.mem_singleton.mp hR]
    exact DyadicInterval.center_mem_right P.frequency

/-- A Schwartz representative of the packet given by its pointwise formula. -/
def packetSchwartz (φ : SchwartzMap ℝ ℂ) (P : Tile) : SchwartzMap ℝ ℂ :=
  let dilation := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 P.length P.length_pos.ne')
  let phase := fun x : ℝ => Complex.exp ((↑(2 * Real.pi * P.frequency.left.center * x) : ℂ) *
    Complex.I)
  ((P.length ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • SchwartzMap.smulLeftCLM ℂ phase
    ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ dilation.symm φ).compSubConstCLM ℂ P.time.center)

@[simp] theorem packetSchwartz_apply (φ : SchwartzMap ℝ ℂ) (P : Tile) (y : ℝ) :
    packetSchwartz φ P y = packet φ P y := by
  let phase := fun x : ℝ => Complex.exp ((↑(2 * Real.pi * P.frequency.left.center * x) : ℂ) *
    Complex.I)
  have hPhase : phase.HasTemperateGrowth := by
    dsimp [phase]
    exact Complex.hasTemperateGrowth_exp_mul_I.comp (by fun_prop)
  unfold packetSchwartz
  simp only [smul_apply]
  change _ • SchwartzMap.smulLeftCLM ℂ phase _ y = _
  rw [SchwartzMap.smulLeftCLM_apply_apply hPhase]
  simp [phase, smul_eq_mul, div_eq_mul_inv, packet,
    Specs.FourierAN06.TimeFrequency.packet, mul_assoc]

private def chiProfile (x : ℝ) : ℝ := (1 + |x|) ^ (-10 : ℤ)

theorem chi_nonneg (I : DyadicInterval) (x : ℝ) : 0 ≤ chi I x := by
  change 0 ≤ I.length⁻¹ * (1 + |x - I.center| / I.length) ^ (-10 : ℤ)
  have := I.length_pos
  positivity

private theorem chi_eq_scaled (I : DyadicInterval) :
    chi I = fun x => I.length⁻¹ * chiProfile ((x - I.center) / I.length) := by
  funext x
  simp only [chi, Specs.FourierAN06.TimeFrequency.chi, chiProfile, abs_div,
    abs_of_pos I.length_pos]

theorem chi_integrable (I : DyadicInterval) : Integrable (chi I) volume := by
  have h : Integrable chiProfile volume := by
    change Integrable (fun x : ℝ => (1 + |x|) ^ (-10 : ℤ)) volume
    simpa [Real.norm_eq_abs, ← Real.rpow_intCast] using
      (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 10) (by simp))
  rw [chi_eq_scaled]
  exact ((h.comp_div I.length_pos.ne').comp_sub_right I.center).const_mul I.length⁻¹

private theorem integral_chiProfile : (∫ x, chiProfile x) = 2 / 9 := by
  change (∫ x, (fun t : ℝ => (1 + t) ^ (-10 : ℤ)) |x|) = _
  rw [integral_comp_abs (f := fun t => (1 + t) ^ (-10 : ℤ))]
  have hShift := (measurePreserving_add_right (volume : Measure ℝ) 1).setIntegral_preimage_emb
    ((Homeomorph.addRight (1 : ℝ)).measurableEmbedding)
    (fun x : ℝ => x ^ (-10 : ℤ)) (Ioi 1)
  have hPre : (fun x : ℝ => x + 1) ⁻¹' Ioi 1 = Ioi 0 := by
    ext x
    simp
  rw [hPre] at hShift
  simp only [add_comm _ (1 : ℝ)] at hShift
  rw [hShift]
  have hPow (y : ℝ) : y ^ (-10 : ℤ) = y ^ (-10 : ℝ) := by
    rw [← Real.rpow_intCast]
    norm_num
  simp_rw [hPow]
  rw [integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
  norm_num

theorem integral_chi (I : DyadicInterval) : (∫ x, chi I x) = 2 / 9 := by
  rw [chi_eq_scaled]
  rw [integral_const_mul, integral_sub_right_eq_self (fun x => chiProfile (x / I.length)),
    Measure.integral_comp_div, abs_of_pos I.length_pos, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ I.length_pos.ne', one_mul, integral_chiProfile]

theorem densityIntegral_nonneg (F : Set ℝ) (N : ℝ → ℝ) (Q : Tile) :
    0 ≤ densityIntegral F N Q :=
  integral_nonneg (chi_nonneg Q.time)

theorem densityIntegral_le (F : Set ℝ) (N : ℝ → ℝ) (Q : Tile) :
    densityIntegral F N Q ≤ 2 / 9 := by
  change (∫ x in F ∩ N ⁻¹' Q.frequency.carrier, chi Q.time x) ≤ _
  rw [← integral_chi Q.time]
  exact setIntegral_le_integral (chi_integrable Q.time) (ae_of_all _ (chi_nonneg Q.time))

theorem density_le (P : Finset Tile) (F : Set ℝ) (N : ℝ → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ R ∈ P, ∀ Q : Tile, R ≤ Q → densityIntegral F N Q ≤ d) : density P F N ≤ d := by
  apply csSup_le (Set.insert_nonempty _ _)
  intro v hv
  rcases hv with rfl | ⟨R, hR, Q, hRQ, rfl⟩
  · exact hd
  · exact h R hR Q hRQ

theorem density_le_two_ninths (P : Finset Tile) (F : Set ℝ) (N : ℝ → ℝ) :
    density P F N ≤ 2 / 9 :=
  density_le P F N (by norm_num) (fun _ _ Q _ => densityIntegral_le F N Q)

private theorem densityValues_bddAbove (P : Finset Tile) (F : Set ℝ) (N : ℝ → ℝ) :
    BddAbove (insert 0 {v | ∃ R ∈ P, ∃ Q : Tile, R ≤ Q ∧ v = densityIntegral F N Q}) := by
  refine ⟨2 / 9, ?_⟩
  intro v hv
  rcases hv with rfl | ⟨R, hR, Q, hRQ, rfl⟩
  · norm_num
  · exact densityIntegral_le F N Q

theorem le_density (P : Finset Tile) (F : Set ℝ) (N : ℝ → ℝ) {R Q : Tile}
    (hR : R ∈ P) (hRQ : R ≤ Q) : densityIntegral F N Q ≤ density P F N :=
  le_csSup (densityValues_bddAbove P F N) (Or.inr ⟨R, hR, Q, hRQ, rfl⟩)

theorem density_nonneg (P : Finset Tile) (F : Set ℝ) (N : ℝ → ℝ) : 0 ≤ density P F N :=
  le_csSup (densityValues_bddAbove P F N) (mem_insert _ _)

@[simp] theorem density_empty (F : Set ℝ) (N : ℝ → ℝ) : density ∅ F N = 0 := by
  apply le_antisymm (density_le ∅ F N le_rfl ?_) (density_nonneg ∅ F N)
  simp

theorem size_le (P : Finset Tile) (φ : SchwartzMap ℝ ℂ) (f : ℝ → ℂ) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ U ⊆ P, ∀ Q : Tile, IsUpperTree U Q → treeSize φ f U Q ≤ s) : size P φ f ≤ s := by
  apply csSup_le (Set.insert_nonempty _ _)
  intro v hv
  rcases hv with rfl | ⟨U, hU, Q, hT, rfl⟩
  · exact hs
  · exact h U hU Q hT

private theorem sizeValues_bddAbove (P : Finset Tile) (φ : SchwartzMap ℝ ℂ) (f : ℝ → ℂ) :
    BddAbove (insert 0 {v | ∃ U ⊆ P, ∃ Q : Tile, IsUpperTree U Q ∧ v = treeSize φ f U Q}) := by
  refine ⟨Real.sqrt (∑ R ∈ P, ‖coefficient φ f R‖ ^ 2 / R.length), ?_⟩
  intro v hv
  rcases hv with hv | ⟨U, hU, Q, hT, rfl⟩
  · rw [hv]
    positivity
  change Real.sqrt ((∑ R ∈ U, ‖coefficient φ f R‖ ^ 2) / Q.length) ≤ _
  apply Real.sqrt_le_sqrt
  rw [Finset.sum_div]
  calc
    _ ≤ ∑ R ∈ U, ‖coefficient φ f R‖ ^ 2 / R.length := by
      apply Finset.sum_le_sum
      intro R hR
      exact div_le_div_of_nonneg_left (sq_nonneg _) R.length_pos (Tile.length_le (hT.1 R hR))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hU (fun R _ _ =>
      div_nonneg (sq_nonneg _) (Tile.length_pos R).le)

theorem le_size (P : Finset Tile) (φ : SchwartzMap ℝ ℂ) (f : ℝ → ℂ) {U : Finset Tile}
    {Q : Tile} (hU : U ⊆ P) (hT : IsUpperTree U Q) : treeSize φ f U Q ≤ size P φ f :=
  le_csSup (sizeValues_bddAbove P φ f) (Or.inr ⟨U, hU, Q, hT, rfl⟩)

theorem size_nonneg (P : Finset Tile) (φ : SchwartzMap ℝ ℂ) (f : ℝ → ℂ) : 0 ≤ size P φ f :=
  le_csSup (sizeValues_bddAbove P φ f) (mem_insert _ _)

@[simp] theorem size_empty (φ : SchwartzMap ℝ ℂ) (f : ℝ → ℂ) : size ∅ φ f = 0 := by
  apply le_antisymm (size_le ∅ φ f le_rfl ?_) (size_nonneg ∅ φ f)
  intro U hU Q _
  have hEmpty : U = ∅ := Finset.subset_empty.mp hU
  simp [hEmpty, treeSize, Specs.FourierAN06.TimeFrequency.treeSize]

theorem norm_coefficient_le_size (P : Finset Tile) (φ : SchwartzMap ℝ ℂ) (f : ℝ → ℂ) {R : Tile}
    (hR : R ∈ P) : ‖coefficient φ f R‖ ≤ size P φ f * Real.sqrt R.length := by
  have h := le_size P φ f (Finset.singleton_subset_iff.mpr hR) (singleton_upperTree R)
  simp only [treeSize, Specs.FourierAN06.TimeFrequency.treeSize, Finset.sum_singleton, Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _)] at h
  exact (div_le_iff₀ (Real.sqrt_pos.2 R.length_pos)).mp h

section Maximal

variable {E : Type*} [NormedAddCommGroup E]

theorem intervalAverage_le_intervalMaximal (f : ℝ → E) {a b x : ℝ} (hx : x ∈ Ioo a b) :
    (∫⁻ y in Ioo a b, ‖f y‖ₑ) / ENNReal.ofReal (b - a) ≤ intervalMaximal f x :=
  le_iSup_of_le a (le_iSup_of_le b (le_iSup_of_le hx le_rfl))

private theorem intervalMaximal_eq_ball (f : ℝ → E) (x : ℝ) :
    intervalMaximal f x =
      ⨆ c : ℝ, ⨆ r : ℝ, ⨆ (_ : 0 < r), ⨆ (_ : x ∈ Metric.ball c r),
        (∫⁻ y in Metric.ball c r, ‖f y‖ₑ) / volume (Metric.ball c r) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun a => iSup_le fun b => iSup_le fun hx => ?_
    let c := (a + b) / 2
    let r := (b - a) / 2
    have hr : 0 < r := half_pos (sub_pos.mpr (hx.1.trans hx.2))
    have hBall : Metric.ball c r = Ioo a b := by
      rw [Real.ball_eq_Ioo]
      congr 1 <;> dsimp [c, r] <;> ring
    rw [← Real.volume_Ioo, ← hBall]
    exact le_iSup_of_le c (le_iSup_of_le r
      (le_iSup_of_le hr (le_iSup_of_le (hBall.symm ▸ hx) le_rfl)))
  · refine iSup_le fun c => iSup_le fun r => iSup_le fun _ => iSup_le fun hx => ?_
    rw [Real.ball_eq_Ioo, Real.volume_Ioo]
    exact intervalAverage_le_intervalMaximal f (Real.ball_eq_Ioo c r ▸ hx)

/-- The interval and Euclidean uncentered ball operators agree in dimension one. -/
theorem intervalMaximal_eq_uncenteredBallMaximal (f : ℝ → E) (x : EuclideanSpace ℝ (Fin 1)) :
    intervalMaximal f (lineCoord x) = AN06.Maximal.uncenteredBallMaximal (f ∘ lineCoord) x := by
  rw [intervalMaximal_eq_ball, AN06.Maximal.uncenteredBallMaximal]
  symm
  refine lineCoord.toEquiv.iSup_congr fun c => iSup_congr fun r => iSup_congr fun _ => ?_
  have hBall : lineCoord ⁻¹' Metric.ball (lineCoord c) r = Metric.ball c r := by
    ext y
    change dist (lineCoord y) (lineCoord c) < r ↔ dist y c < r
    rw [lineCoord_isometry.dist_eq]
  have hMem : lineCoord x ∈ Metric.ball (lineCoord c) r ↔ x ∈ Metric.ball c r :=
    Set.ext_iff.mp hBall x
  apply iSup_congr_Prop hMem
  intro _
  change (∫⁻ y in Metric.ball (lineCoord c) r, ‖f y‖ₑ) / volume (Metric.ball (lineCoord c) r) =
    (∫⁻ y in Metric.ball c r, ‖f (lineCoord y)‖ₑ) / volume (Metric.ball c r)
  rw [← hBall,
    lineCoord_measurePreserving.setLIntegral_comp_preimage_emb lineCoord.measurableEmbedding
      (fun y => ‖f y‖ₑ) (Metric.ball (lineCoord c) r),
    lineCoord_measurePreserving.measure_preimage_emb lineCoord.measurableEmbedding]

theorem intervalMaximal_eq_closed (f : ℝ → E) (x : ℝ) :
    intervalMaximal f x =
      ⨆ a : ℝ, ⨆ b : ℝ, ⨆ (_ : a < b), ⨆ (_ : x ∈ Icc a b),
        (∫⁻ y in Icc a b, ‖f y‖ₑ) / ENNReal.ofReal (b - a) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun a => iSup_le fun b => iSup_le fun hx => ?_
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact le_iSup_of_le a (le_iSup_of_le b
      (le_iSup_of_le (hx.1.trans hx.2) (le_iSup_of_le (Ioo_subset_Icc_self hx) le_rfl)))
  · refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => iSup_le fun hx => ?_
    let M := intervalMaximal f x
    change _ ≤ M
    by_cases hM : M = ∞
    · simp [hM]
    apply (ENNReal.div_le_iff (by simp [hab]) ENNReal.ofReal_ne_top).2
    have hc : Continuous fun ε : ℝ => M * ENNReal.ofReal ((b + ε) - (a - ε)) :=
      (ENNReal.continuous_const_mul hM).comp (ENNReal.continuous_ofReal.comp (by fun_prop))
    have hLim := hc.continuousAt (x := 0).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
    simp only [add_zero, sub_zero] at hLim
    apply ge_of_tendsto hLim
    filter_upwards [self_mem_nhdsWithin] with ε hε
    change 0 < ε at hε
    have hsub : Icc a b ⊆ Ioo (a - ε) (b + ε) := fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hLength : a - ε < b + ε := by linarith
    exact (lintegral_mono_set hsub).trans
      ((ENNReal.div_le_iff (by simp [hLength]) ENNReal.ofReal_ne_top).1
        (intervalAverage_le_intervalMaximal f (hsub hx)))

theorem isOpen_intervalMaximal_superlevel (f : ℝ → E) (t : ℝ≥0∞) :
    IsOpen {x | t < intervalMaximal f x} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  change t < intervalMaximal f x at hx
  unfold intervalMaximal Specs.FourierAN06.TimeFrequency.intervalMaximal at hx
  simp only [lt_iSup_iff] at hx
  obtain ⟨a, b, hxab, hAvg⟩ := hx
  exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds hxab) fun y hy =>
    hAvg.trans_le (intervalAverage_le_intervalMaximal f hy)

theorem measurable_intervalMaximal (f : ℝ → E) : Measurable (intervalMaximal f) :=
  measurable_of_Ioi fun t => (isOpen_intervalMaximal_superlevel f t).measurableSet

end Maximal

end

end FourierAN06.TimeFrequency
