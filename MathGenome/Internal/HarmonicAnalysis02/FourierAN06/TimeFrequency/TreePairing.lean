import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.TimeFrequency.TreePairing
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.TimeFrequency.TreeDensityGeometry
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.TimeFrequency.UpperTreeBlocks
import MathGenome.Internal.HarmonicAnalysis01.AN06.Maximal.Comparison
import MathGenome.Internal.HarmonicAnalysis01.AN06.Maximal.HardyLittlewood
import Batteries.Tactic.OpenPrivate

open MeasureTheory Set
open scoped Classical ENNReal

set_option autoImplicit false

namespace FourierAN06.TimeFrequency

noncomputable section

open private squareDecay squareDecay_integrable squareDecay_integral squareDecay_nonneg
  disjoint_time_at_scale from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.TimeFrequency.TreeDensityGeometry
open private DyadicInterval.length_le_right_of_length_lt from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.TimeFrequency.PacketBessel

private def selected (φ : SchwartzMap ℝ ℂ) (T : Finset Tile) (b : Tile → ℂ)
    (N : ℝ → ℝ) (x : ℝ) : ℂ :=
  ∑ P ∈ T.filter (fun P => N x ∈ P.frequency.right.carrier), b P * packet φ P x

private theorem selected_eq_sum_indicator (φ : SchwartzMap ℝ ℂ) (T : Finset Tile)
    (b : Tile → ℂ) (N : ℝ → ℝ) (x : ℝ) :
    selected φ T b N x =
      ∑ P ∈ T, (N ⁻¹' P.frequency.right.carrier).indicator (fun y => b P * packet φ P y) x := by
  rw [selected, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro P _
  rfl

private theorem packet_measurable (φ : SchwartzMap ℝ ℂ) (P : Tile) :
    Measurable (packet φ P) := by
  rw [← funext (packetSchwartz_apply φ P)]
  exact (packetSchwartz φ P).continuous.measurable

private theorem selected_measurable (φ : SchwartzMap ℝ ℂ) (T : Finset Tile) (b : Tile → ℂ)
    {N : ℝ → ℝ} (hN : Measurable N) : Measurable (selected φ T b N) := by
  simp_rw [funext (selected_eq_sum_indicator φ T b N)]
  exact Finset.measurable_sum _ fun P _ =>
    (measurable_const.mul (packet_measurable φ P)).indicator
      (hN P.frequency.right.measurableSet_carrier)

private theorem packet_bound (φ : SchwartzMap ℝ ℂ) (n : ℕ) (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Tile) (x : ℝ) (S : ℝ) (b : ℂ),
      ‖b‖ ≤ S * Real.sqrt P.length →
      ‖b * packet φ P x‖ ≤ C * S * ((1 + |x - P.time.center| / P.length)^n)⁻¹ := by
  obtain ⟨C, hC, henv⟩ := packet_envelope φ n (by exact_mod_cast hn)
  refine ⟨C, hC, ?_⟩
  intro P x S b hb
  have hl := P.length_pos
  let a := 1 + |x - P.time.center| / P.length
  have ha : 0 < a := by dsimp [a]; positivity
  have he := henv P x
  change ‖packet φ P x‖ ≤ C * P.length ^ (-(1/2 : ℝ)) * a ^ (-(n : ℝ)) at he
  rw [Real.rpow_neg hl.le, ← Real.sqrt_eq_rpow, Real.rpow_neg ha.le,
    Real.rpow_natCast] at he
  have hS : 0 ≤ S := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hb) (Real.sqrt_pos.2 hl)
  rw [norm_mul]
  change _ ≤ C * S * (a ^ n)⁻¹
  calc
    _ ≤ (S * Real.sqrt P.length) * (C * (Real.sqrt P.length)⁻¹ * (a ^ n)⁻¹) :=
      mul_le_mul hb he (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [show (S * Real.sqrt P.length) * (C * (Real.sqrt P.length)⁻¹ * (a ^ n)⁻¹) =
        (C * S * (a ^ n)⁻¹) * (Real.sqrt P.length * (Real.sqrt P.length)⁻¹) by ring,
        mul_inv_cancel₀ (Real.sqrt_pos.2 hl).ne', mul_one]

private theorem small_packet_bound {φ : SchwartzMap ℝ ℂ} {C S : ℝ}
    (hCS : 0 ≤ C * S) (P : Tile) (J : DyadicInterval) (b : ℂ) {x : ℝ}
    (hx : x ∈ J.carrier)
    (h : ‖b * packet φ P x‖ ≤ C * S * ((1 + |x - P.time.center| / P.length)^20)⁻¹) :
    ‖b * packet φ P x‖ ≤ C * S * smallTileWeight J P * chi P.time x := by
  have hl := P.length_pos
  have hd := intervalDistance_le_abs_sub (I := J) (J := P.time) hx P.time.center_mem
  let a := 1 + |x - P.time.center| / P.length
  let d := 1 + intervalDistance J P.time / P.length
  have ha : 0 < a := by dsimp [a]; positivity
  have hd₀ : 0 < d := by dsimp [d]; positivity [intervalDistance_nonneg J P.time]
  have hda : d ≤ a := add_le_add_right (div_le_div_of_nonneg_right hd hl.le) 1
  change ‖b * packet φ P x‖ ≤ C*S * (P.length * d^(-10 : ℤ)) *
    (P.length⁻¹ * a^(-10 : ℤ))
  simp only [zpow_neg, zpow_ofNat]
  calc
    _ ≤ C*S * (a^20)⁻¹ := h
    _ = C*S * (a^10)⁻¹ * (a^10)⁻¹ := by
      rw [show a^20 = a^10 * a^10 by ring, mul_inv_rev]; ring
    _ ≤ C*S * (d^10)⁻¹ * (a^10)⁻¹ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (inv_anti₀ (pow_pos hd₀ _) (pow_le_pow_left₀ hd₀.le hda 10)) hCS) (by positivity)
    _ = _ := by field_simp [hl.ne']

/-- Average the decay over the disjoint tile times at a fixed scale. -/
private theorem one_scale_sum {T A : Finset Tile} {Q : Tile}
    (hT : IsTree T Q) (hA : A ⊆ T) (n : ℤ) (hscale : ∀ P ∈ A, P.time.1 = n) (x : ℝ) :
    (∑ P ∈ A, ((1 + |x - P.time.center| / P.length)^2)⁻¹) ≤ 8 := by
  let l := (2 : ℝ)^n
  have hl : 0 < l := zpow_pos zero_lt_two _
  have hdisj : (↑A : Set Tile).PairwiseDisjoint (fun P => P.time.carrier) :=
    fun P hP R hR hne =>
      disjoint_time_at_scale hT (hA hP) (hA hR) ((hscale P hP).trans (hscale R hR).symm) hne
  have hfi : Integrable (fun y => (4/l) * squareDecay x l y) volume :=
    (squareDecay_integrable x hl).const_mul _
  calc
    _ ≤ ∑ P ∈ A, ∫ y in P.time.carrier, (4/l) * squareDecay x l y := by
      apply Finset.sum_le_sum
      intro P hP
      have hlen : P.length = l := congrArg (fun j : ℤ => (2 : ℝ)^j) (hscale P hP)
      let c := ((1 + |x - P.time.center| / P.length)^2)⁻¹
      have hvol : volume P.time.carrier ≠ ∞ := by rw [P.time.volume_carrier]; exact ENNReal.ofReal_ne_top
      have hb : ∀ y ∈ P.time.carrier, c / l ≤ (4/l) * squareDecay x l y := by
        intro y hy
        change P.time.lower ≤ y ∧ y < P.time.upper at hy
        have hyc : |y - P.time.center| ≤ l := by
          apply abs_le.mpr
          have hc := P.time.center_eq_lower_add
          have hw := P.time.upper_sub_lower
          change P.time.length = l at hlen
          rw [hlen] at hc hw
          constructor <;> linarith [hy.1, hy.2]
        let a := 1 + |x - P.time.center| / l
        let d := 1 + |y - x| / l
        have ha : 0 < a := by dsimp [a]; positivity
        have hd : 0 < d := by dsimp [d]; positivity
        have hdist : |y - x| ≤ l + |x - P.time.center| := by
          calc
            _ ≤ |y - P.time.center| + |P.time.center - x| := abs_sub_le _ _ _
            _ ≤ _ := by rw [abs_sub_comm P.time.center x]; gcongr
        have hda : d ≤ 2*a := by
          have hd' := (div_le_div_of_nonneg_right hdist hl.le)
          rw [add_div, div_self hl.ne'] at hd'
          dsimp [a, d]
          linarith [div_nonneg (abs_nonneg (x - P.time.center)) hl.le]
        have hinv : (a ^ 2)⁻¹ ≤ 4 * (d ^ 2)⁻¹ := by
          have hp : d^2 ≤ 4 * a^2 := by nlinarith [sq_nonneg (2*a-d)]
          apply (le_div_iff₀ (pow_pos hd 2)).2
          rw [← div_eq_inv_mul]
          exact (div_le_iff₀ (pow_pos ha 2)).2 hp
        change c / l ≤ (4/l) * (d^2)⁻¹
        dsimp [c]
        rw [hlen]
        calc
          _ ≤ (4 * (d^2)⁻¹) / l := div_le_div_of_nonneg_right hinv hl.le
          _ = _ := by ring
      have hm := setIntegral_mono_on (integrableOn_const (C := c / l) hvol)
        hfi.integrableOn P.time.measurableSet_carrier hb
      rw [setIntegral_const, Measure.real, P.time.volume_carrier,
        ENNReal.toReal_ofReal P.time.length_pos.le, smul_eq_mul] at hm
      change c ≤ _
      change P.time.length = l at hlen
      rw [hlen, mul_div_cancel₀ _ hl.ne'] at hm
      exact hm
    _ = ∫ y in ⋃ P ∈ A, P.time.carrier, (4/l) * squareDecay x l y :=
      (integral_biUnion_finset A (fun P _ => P.time.measurableSet_carrier)
        hdisj (fun _ _ => hfi.integrableOn)).symm
    _ ≤ ∫ y, (4/l) * squareDecay x l y := setIntegral_le_integral hfi
      (ae_of_all _ fun y => mul_nonneg (by positivity) (squareDecay_nonneg x l y))
    _ = 8 := by rw [integral_const_mul, squareDecay_integral _ hl]; field_simp; norm_num

private theorem lower_active_same_scale {T : Finset Tile} {Q P R : Tile} {ν : ℝ}
    (hT : IsTree T Q) (hP : P ∈ T) (hR : R ∈ T)
    (hPl : Q.frequency.center ∉ P.frequency.right.carrier)
    (hRl : Q.frequency.center ∉ R.frequency.right.carrier)
    (hPν : ν ∈ P.frequency.right.carrier) (hRν : ν ∈ R.frequency.right.carrier) :
    P.time.1 = R.time.1 := by
  have left_mem (A : Tile) (hA : A ∈ T)
      (hAl : Q.frequency.center ∉ A.frequency.right.carrier) :
      Q.frequency.center ∈ A.frequency.left.carrier := by
    have h := (hT A hA).2 Q.frequency.center_mem
    rw [A.frequency.left_carrier]
    rw [A.frequency.right_carrier] at hAl
    exact ⟨h.1, lt_of_not_ge (fun hle => hAl ⟨hle, h.2⟩)⟩
  have impossible (A B : Tile) (hA : A ∈ T) (hB : B ∈ T)
      (hBl : Q.frequency.center ∉ B.frequency.right.carrier)
      (hAν : ν ∈ A.frequency.right.carrier) (hBν : ν ∈ B.frequency.right.carrier)
      (hlt : A.frequency.length < B.frequency.length) : False := by
    have hlen := DyadicInterval.length_le_right_of_length_lt hlt
    rw [B.frequency.right_length, ← B.frequency.left_length] at hlen
    have hsub := DyadicInterval.subset_of_length_le_of_mem hlen
      ((hT A hA).2 Q.frequency.center_mem) (left_mem B hB hBl)
    exact Set.disjoint_left.mp (DyadicInterval.disjoint_left_right B.frequency)
      (hsub (A.frequency.right_subset hAν)) hBν
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact impossible R P hR hP hPl hRν hPν (DyadicInterval.length_lt_iff.mpr (by
      change -R.time.1 < -P.time.1
      omega))
  · exact impossible P R hP hR hRl hPν hRν (DyadicInterval.length_lt_iff.mpr (by
      change -P.time.1 < -R.time.1
      omega))

private theorem intervalMaximal_L2 :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : ℝ → ℂ), MemLp u 2 volume →
      eLpNorm (intervalMaximal u) 2 volume ≤ ENNReal.ofReal C * eLpNorm u 2 volume := by
  obtain ⟨C, hC⟩ := AN06.Maximal.centeredBallMaximal_strong_finite 1 (by decide) 2 (by norm_num)
  refine ⟨2 * ((C : ℝ) + 1), by positivity, ?_⟩
  intro u hu
  let v := u ∘ lineCoord
  have hv : MemLp v 2 volume := hu.comp_measurePreserving lineCoord_measurePreserving
  let m := AN06.Maximal.centeredBallMaximal v
  have hm : Measurable m := AN06.Maximal.centeredBallMaximal_measurable 1 (by decide) v
  have hbound := (hC v (by simpa using hv)).1
  have hstrong : eLpNorm m 2 volume ≤ (C : ℝ≥0∞) * eLpNorm u 2 volume := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)
      hm.aestronglyMeasurable]
    simp only [enorm_eq_self, ENNReal.toReal_ofNat]
    simpa only [show ENNReal.ofReal 2 = 2 by simp,
      show eLpNorm v 2 volume = eLpNorm u 2 volume from
        eLpNorm_comp_measurePreserving hu.aestronglyMeasurable lineCoord_measurePreserving] using hbound
  have hmu := (measurable_intervalMaximal u).aestronglyMeasurable (μ := volume)
  rw [← eLpNorm_comp_measurePreserving hmu lineCoord_measurePreserving]
  calc
    _ ≤ eLpNorm (fun x => (2 : ℝ≥0∞) * m x) 2 volume := by
      apply eLpNorm_mono_enorm (hmu.comp_measurePreserving lineCoord_measurePreserving)
      intro x
      simp only [Function.comp_apply, enorm_eq_self, intervalMaximal_eq_uncenteredBallMaximal]
      simpa [m, v] using AN06.Maximal.uncenteredBallMaximal_le_centered v x
    _ = 2 * eLpNorm m 2 volume := eLpNorm_const_mul_ennreal hm.aestronglyMeasurable
    _ ≤ _ := by
      calc
        _ ≤ 2 * ((C : ℝ≥0∞) * eLpNorm u 2 volume) := mul_le_mul_right hstrong _
        _ = (2 * (C : ℝ≥0∞)) * eLpNorm u 2 volume := by ring
        _ ≤ _ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat,
            ENNReal.ofReal_add C.coe_nonneg (by positivity), ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_one]
          gcongr
          exact le_self_add

private theorem setLIntegral_le_L2 {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    {E : Set ℝ} :
    (∫⁻ x in E, g x) ≤ eLpNorm g 2 volume * volume E ^ (1/2 : ℝ) := by
  have hm := hg.aestronglyMeasurable (μ := volume.restrict E)
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (show (1 : ℝ≥0∞) ≤ 2 by norm_num) hm
  rw [eLpNorm_one_eq_lintegral_enorm hm, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at h
  simp only [enorm_eq_self, ENNReal.toReal_one, one_div_one, ENNReal.toReal_ofNat,
    show (1 : ℝ) - 1/2 = 1/2 by norm_num] at h
  exact h.trans (mul_le_mul_left (eLpNorm_mono_measure g Measure.restrict_le_self) _)

/-- A pointwise bound across two sets transfers to their integrals via the measure ratio. -/
private theorem lintegral_le_mul_lintegral_of_bound
    {G J : Set ℝ} {f g : ℝ → ℝ≥0∞} {A : ℝ≥0∞} (hG : MeasurableSet G) (hJ : MeasurableSet J)
    (hvol : volume G ≤ A * volume J)
    (hfg : ∀ x ∈ G, ∀ y ∈ J, f x ≤ g y) :
    (∫⁻ x in G, f x) ≤ A * ∫⁻ y in J, g y := by
  let m := ⨅ y : J, g y
  calc
    _ ≤ ∫⁻ _x in G, m := setLIntegral_mono' hG (fun x hx => le_iInf fun y => hfg x hx y y.2)
    _ = m * volume G := setLIntegral_const _ _
    _ ≤ m * (A * volume J) := mul_le_mul_right hvol _
    _ = A * ∫⁻ _y in J, m := by rw [setLIntegral_const]; ac_rfl
    _ ≤ _ := by
      apply mul_le_mul_right
      exact setLIntegral_mono' hJ (fun y hy => iInf_le (fun z : J => g z) ⟨y,hy⟩)

private theorem small_selected_lintegral (φ : SchwartzMap ℝ ℂ)
    (T : Finset Tile) (b : Tile → ℂ) (J : DyadicInterval)
    {F : Set ℝ} {N : ℝ → ℝ} {C S : ℝ}
    (hF : MeasurableSet F) (hN : Measurable N) (hCS : 0 ≤ C*S)
    (henv : ∀ (P : Tile) (x : ℝ), P ∈ T →
      ‖b P * packet φ P x‖ ≤ C*S * ((1 + |x - P.time.center| / P.length)^20)⁻¹) :
    (∫⁻ x in F ∩ J.carrier,
      ‖selected φ (T.filter (fun P => P.length ≤ 2 * J.length)) b N x‖ₑ) ≤
      ENNReal.ofReal (C*S*density T F N) *
        ∑ P ∈ T.filter (fun P => P.length ≤ 2 * J.length), ENNReal.ofReal (smallTileWeight J P) := by
  let A := T.filter (fun P => P.length ≤ 2 * J.length)
  let g := fun (P : Tile) (x : ℝ) =>
    (N ⁻¹' P.frequency.right.carrier).indicator (fun y => b P * packet φ P y) x
  have hg (P : Tile) : Measurable (g P) :=
    (measurable_const.mul (packet_measurable φ P)).indicator (hN P.frequency.right.measurableSet_carrier)
  calc
    _ ≤ ∫⁻ x in F ∩ J.carrier, ∑ P ∈ A, ‖g P x‖ₑ := by
      apply lintegral_mono
      intro x
      change ‖selected φ A b N x‖ₑ ≤ ∑ P ∈ A, ‖g P x‖ₑ
      rw [selected_eq_sum_indicator]
      exact enorm_sum_le _ _
    _ = ∑ P ∈ A, ∫⁻ x in F ∩ J.carrier, ‖g P x‖ₑ :=
      lintegral_finsetSum _ (fun P _ => (hg P).enorm)
    _ ≤ ∑ P ∈ A, ENNReal.ofReal (C*S*density T F N) *
        ENNReal.ofReal (smallTileWeight J P) := by
      apply Finset.sum_le_sum
      intro P hP
      have hp := Finset.mem_of_mem_filter P hP
      let E := N ⁻¹' P.frequency.right.carrier
      have hE : MeasurableSet E := hN P.frequency.right.measurableSet_carrier
      have ht : MeasurableSet (F ∩ J.carrier ∩ E) :=
        (hF.inter J.measurableSet_carrier).inter hE
      have hw := smallTileWeight_nonneg J P
      have hden :
          (∫⁻ x in F ∩ N ⁻¹' P.frequency.carrier, ENNReal.ofReal (chi P.time x)) ≤
            ENNReal.ofReal (density T F N) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (chi_integrable P.time).integrableOn
          (ae_of_all _ (chi_nonneg P.time))]
        exact ENNReal.ofReal_le_ofReal (le_density T F N hp ⟨Subset.rfl, Subset.rfl⟩)
      have hg' : (fun x => ‖g P x‖ₑ) =
          E.indicator (fun x => ‖b P * packet φ P x‖ₑ) := by
        funext x
        by_cases hx : x ∈ E <;> simp [g, E, hx]
      rw [hg', lintegral_indicator hE, Measure.restrict_restrict hE, Set.inter_comm E]
      calc
        _ ≤ ∫⁻ x in F ∩ J.carrier ∩ E,
            ENNReal.ofReal (C*S*smallTileWeight J P) * ENNReal.ofReal (chi P.time x) := by
          apply setLIntegral_mono' ht
          intro x hx
          rw [← ENNReal.ofReal_mul (mul_nonneg hCS hw), ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal
            (small_packet_bound hCS P J (b P) hx.1.2 (henv P x hp))
        _ = ENNReal.ofReal (C*S*smallTileWeight J P) *
              ∫⁻ x in F ∩ J.carrier ∩ E, ENNReal.ofReal (chi P.time x) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (C*S*smallTileWeight J P) * ENNReal.ofReal (density T F N) := by
          apply mul_le_mul_right
          have hsub : F ∩ J.carrier ∩ E ⊆ F ∩ N ⁻¹' P.frequency.carrier :=
            fun x hx => ⟨hx.1.1, P.frequency.right_subset hx.2⟩
          exact (lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl).trans hden
        _ = _ := by
          rw [ENNReal.ofReal_mul hCS, ENNReal.ofReal_mul hCS]
          ac_rfl
    _ = _ := by rw [Finset.mul_sum]

private theorem selected_split (φ : SchwartzMap ℝ ℂ) (A : Finset Tile) (b : Tile → ℂ)
    (N : ℝ → ℝ) (x : ℝ) (p : Tile → Prop) [DecidablePred p] :
    selected φ A b N x =
      selected φ (A.filter p) b N x + selected φ (A.filter (fun P => ¬p P)) b N x := by
  simp only [selected_eq_sum_indicator]
  exact (Finset.sum_filter_add_sum_filter_not A p _).symm

private theorem small_or_large (P : Tile) (J : DyadicInterval) :
    ¬P.length ≤ 2 * J.length ↔ 4 * J.length ≤ P.length := by
  have h1 : DyadicInterval.length (J.1 + 1, 0) = 2 * J.length := by
    change (2 : ℝ) ^ (J.1 + 1) = 2 * 2 ^ J.1
    rw [zpow_add₀ (by norm_num), zpow_one, mul_comm]
  have h2 : DyadicInterval.length (J.1 + 2, 0) = 4 * J.length := by
    change (2 : ℝ) ^ (J.1 + 2) = 4 * 2 ^ J.1
    rw [zpow_add₀ (by norm_num), mul_comm]
    norm_num
  rw [← h1, ← h2]
  change (¬P.time.length ≤ _) ↔ _ ≤ P.time.length
  rw [DyadicInterval.length_le_iff, DyadicInterval.length_le_iff]
  change (¬P.time.1 ≤ J.1 + 1) ↔ J.1 + 2 ≤ P.time.1
  omega

private theorem lower_selected_bound (φ : SchwartzMap ℝ ℂ)
    (T : Finset Tile) (Q : Tile) (b : Tile → ℂ) (J : DyadicInterval) (N : ℝ → ℝ)
    {C S : ℝ} (hCS : 0 ≤ C*S) (hT : IsTree T Q)
    (henv : ∀ (P : Tile) (x : ℝ), P ∈ T →
      ‖b P * packet φ P x‖ ≤ C*S * ((1 + |x - P.time.center| / P.length)^2)⁻¹)
    (x : ℝ) :
    ‖selected φ ((T.filter (fun P => 4 * J.length ≤ P.length)).filter
      (fun P => Q.frequency.center ∉ P.frequency.right.carrier)) b N x‖ₑ ≤ ENNReal.ofReal (8*C*S) := by
  let A := ((T.filter (fun P => 4 * J.length ≤ P.length)).filter
      (fun P => Q.frequency.center ∉ P.frequency.right.carrier)).filter
      (fun P => N x ∈ P.frequency.right.carrier)
  have hA (P : Tile) (hP : P ∈ A) : P ∈ T ∧
      Q.frequency.center ∉ P.frequency.right.carrier ∧ N x ∈ P.frequency.right.carrier := by
    dsimp [A] at hP
    have h := Finset.mem_filter.mp hP
    have h' := Finset.mem_filter.mp h.1
    exact ⟨Finset.mem_of_mem_filter _ h'.1, h'.2, h.2⟩
  change ‖∑ P ∈ A, b P * packet φ P x‖ₑ ≤ _
  by_cases hNE : A.Nonempty
  · obtain ⟨R, hR⟩ := hNE
    rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by nlinarith only [hCS])]
    calc
      _ ≤ ∑ P ∈ A, ‖b P * packet φ P x‖ := norm_sum_le _ _
      _ ≤ ∑ P ∈ A, C*S * ((1 + |x - P.time.center| / P.length)^2)⁻¹ :=
        Finset.sum_le_sum fun P hP => henv P x (hA P hP).1
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        have h := one_scale_sum hT (fun P hP => (hA P hP).1) R.time.1
          (fun P hP => lower_active_same_scale hT (hA P hP).1 (hA R hR).1
            (hA P hP).2.1 (hA R hR).2.1 (hA P hP).2.2 (hA R hR).2.2) x
        convert mul_le_mul_of_nonneg_left h hCS using 1
        ring
  · simp [Finset.not_nonempty_iff_eq_empty.mp hNE]

private def upperTiles (T : Finset Tile) (Q : Tile) : Finset Tile :=
  T.filter (fun P => Q.frequency.center ∈ P.frequency.right.carrier)

private theorem upperTiles_isUpperTree {T : Finset Tile} {Q : Tile} (hT : IsTree T Q) :
    IsUpperTree (upperTiles T Q) Q :=
  ⟨fun P hP => hT P (Finset.mem_filter.mp hP).1, fun _ hP => (Finset.mem_filter.mp hP).2⟩

private def upperSynthesis (φ : SchwartzMap ℝ ℂ) (T : Finset Tile) (Q : Tile)
    (b : Tile → ℂ) (x : ℝ) : ℂ :=
  ∑ P ∈ upperTiles T Q, b P * packet φ P x

private theorem upperSynthesis_memLp (φ : SchwartzMap ℝ ℂ) (T : Finset Tile) (Q : Tile)
    (b : Tile → ℂ) : MemLp (upperSynthesis φ T Q b) 2 volume := by
  let u : SchwartzMap ℝ ℂ := ∑ P ∈ upperTiles T Q, b P • packetSchwartz φ P
  have hu : (u : ℝ → ℂ) = upperSynthesis φ T Q b := by
    funext x
    simp [u, upperSynthesis, smul_eq_mul]
  rw [← hu]
  exact u.memLp _

/-- On a partition interval the large-tile contribution is supported on the selector set. -/
private theorem restricted_large_selected (φ : SchwartzMap ℝ ℂ)
    (T : Finset Tile) (b : Tile → ℂ) (J : DyadicInterval)
    {F : Set ℝ} {N : ℝ → ℝ}
    (hF : MeasurableSet F) (hN : Measurable N) :
    (∫⁻ x in F ∩ J.carrier,
      ‖selected φ (T.filter (fun P => 4 * J.length ≤ P.length)) b N x‖ₑ) =
      ∫⁻ x in largeTileSet T F N J,
        ‖selected φ (T.filter (fun P => 4 * J.length ≤ P.length)) b N x‖ₑ := by
  let G := largeTileSet T F N J
  let A := T.filter (fun P => 4 * J.length ≤ P.length)
  have hG := largeTileSet_measurable T J hF hN
  have hsub : G ⊆ F ∩ J.carrier := fun _ hx => hx.1
  calc
    _ = ∫⁻ x in F ∩ J.carrier, G.indicator (fun x => ‖selected φ A b N x‖ₑ) x := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (hF.inter J.measurableSet_carrier)] with x hx
      by_cases hxG : x ∈ G
      · rw [Set.indicator_of_mem hxG]
      · rw [Set.indicator_of_notMem hxG]
        have hempty : A.filter (fun P => N x ∈ P.frequency.right.carrier) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro P hP
          apply hxG
          refine ⟨hx, ?_⟩
          change N x ∈ ⋃ P ∈ T, ⋃ (_ : 4 * J.length ≤ P.length), P.frequency.right.carrier
          have hp := Finset.mem_filter.mp hP
          have hpa := Finset.mem_filter.mp hp.1
          exact mem_iUnion.mpr ⟨P, mem_iUnion.mpr ⟨hpa.1, mem_iUnion.mpr ⟨hpa.2, hp.2⟩⟩⟩
        simp [selected, A, hempty]
    _ = _ := by rw [lintegral_indicator hG, Measure.restrict_restrict hG, Set.inter_eq_left.mpr hsub]

private theorem large_selected_lintegral (φ : SchwartzMap ℝ ℂ)
    (T : Finset Tile) (Q : Tile) (b : Tile → ℂ) (J : DyadicInterval)
    {F : Set ℝ} {N : ℝ → ℝ} {C S C₁ C₂ : ℝ}
    (hF : MeasurableSet F) (hN : Measurable N) (hCS : 0 ≤ C*S)
    (hT : IsTree T Q) (hJ : TreePartitionInterval T J)
    (henv : ∀ (P : Tile) (x : ℝ), P ∈ T →
      ‖b P * packet φ P x‖ ≤ C*S * ((1 + |x - P.time.center| / P.length)^2)⁻¹)
    (hG : volume (largeTileSet T F N J) ≤ ENNReal.ofReal (C₁ * density T F N * J.length))
    (hblock : ∀ x ∈ J.carrier, ∀ y ∈ J.carrier,
      ‖∑ P ∈ (upperTiles T Q).filter (fun P => 4 * J.length ≤ P.length ∧
        N x ∈ P.frequency.right.carrier), b P * packet φ P x‖ₑ ≤ ENNReal.ofReal C₂ *
        intervalMaximal (upperSynthesis φ T Q b) y) :
    (∫⁻ x in F ∩ J.carrier, ‖selected φ (T.filter (fun P => 4 * J.length ≤ P.length)) b N x‖ₑ) ≤
      ENNReal.ofReal (C₁ * density T F N) *
        ∫⁻ y in J.carrier ∩ tripleInterval Q.time, (ENNReal.ofReal (8*C*S) +
          ENNReal.ofReal C₂ * intervalMaximal (upperSynthesis φ T Q b) y) := by
  rw [restricted_large_selected φ T b J hF hN]
  by_cases hl : ∃ P ∈ T, 4 * J.length ≤ P.length
  · rw [Set.inter_eq_left.mpr (largeTileLocalization T Q J hT hJ hl)]
    apply lintegral_le_mul_lintegral_of_bound (largeTileSet_measurable T J hF hN)
      J.measurableSet_carrier
    · rwa [J.volume_carrier, ← ENNReal.ofReal_mul' J.length_pos.le]
    · intro x hx y hy
      have h1 := hblock x hx.1.2 y hy
      have h2 := lower_selected_bound φ T Q b J N hCS hT henv x
      have hfilter :
          (((T.filter (fun P => 4 * J.length ≤ P.length)).filter
            (fun P => Q.frequency.center ∈ P.frequency.right.carrier)).filter
            (fun P => N x ∈ P.frequency.right.carrier)) =
          (upperTiles T Q).filter (fun P => 4 * J.length ≤ P.length ∧
            N x ∈ P.frequency.right.carrier) := by
        ext P
        simp only [upperTiles, Finset.mem_filter]
        tauto
      rw [selected_split φ _ b N x (fun P => Q.frequency.center ∈ P.frequency.right.carrier)]
      refine (enorm_add_le _ _).trans ?_
      rw [add_comm]
      exact add_le_add h2 (by simpa only [selected, hfilter] using h1)
  · have hA : T.filter (fun P => 4 * J.length ≤ P.length) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      exact fun P hP => hl ⟨P, Finset.mem_filter.mp hP⟩
    simp [selected, hA]

private theorem volume_triple (J : DyadicInterval) :
    volume (tripleInterval J) = ENNReal.ofReal (3 * J.length) := by
  change volume (Ico (J.lower - J.length) (J.upper + J.length)) = _
  rw [Real.volume_Ico]
  congr 1
  linarith [J.upper_sub_lower]

private theorem synthesis_L2_of_size (φ : SchwartzMap ℝ ℂ)
    (T : Finset Tile) (Q : Tile) (f : ℝ → ℂ) (b : Tile → ℂ) {C : ℝ} (hC : 0 < C)
    (hT : IsTree T Q) (hb : ∀ P, ‖b P‖ = ‖coefficient φ f P‖)
    (hsyn : (eLpNorm (upperSynthesis φ T Q b) 2 volume).toReal ^ 2 ≤
      C * ∑ P ∈ upperTiles T Q, ‖b P‖ ^ 2) :
    eLpNorm (upperSynthesis φ T Q b) 2 volume ≤
      ENNReal.ofReal (Real.sqrt C * size T φ f * Real.sqrt Q.length) := by
  let U := upperTiles T Q
  let S := size T φ f
  have hs := le_size T φ f (Finset.filter_subset _ _) (upperTiles_isUpperTree hT)
  have hsum : 0 ≤ ∑ P ∈ U, ‖coefficient φ f P‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq := (sq_le_sq₀ (Real.sqrt_nonneg _) (size_nonneg T φ f)).2 hs
  change (Real.sqrt ((∑ P ∈ U, ‖coefficient φ f P‖ ^ 2) / Q.length)) ^ 2 ≤ S ^ 2 at hsq
  rw [Real.sq_sqrt (div_nonneg hsum Q.length_pos.le)] at hsq
  have henergy := (div_le_iff₀ Q.length_pos).mp hsq
  have hm := upperSynthesis_memLp φ T Q b
  rw [← ENNReal.ofReal_toReal hm.eLpNorm_ne_top]
  apply ENNReal.ofReal_le_ofReal
  refine (sq_le_sq₀ ENNReal.toReal_nonneg (by positivity [size_nonneg T φ f])).mp ?_
  calc
    _ ≤ C * ∑ P ∈ U, ‖coefficient φ f P‖ ^ 2 := by simpa only [hb] using hsyn
    _ ≤ C * (S ^ 2 * Q.length) := mul_le_mul_of_nonneg_left henergy hC.le
    _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt hC.le, Real.sq_sqrt Q.length_pos.le]; ring

set_option maxHeartbeats 800000 in
private theorem selected_lintegral_bound (φ : SchwartzMap ℝ ℂ) (hφ : AdmissibleProfile φ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T : Finset Tile) (Q : Tile) (f : ℝ → ℂ) (b : Tile → ℂ)
        (F : Set ℝ) (N : ℝ → ℝ),
        IsTree T Q → MeasurableSet F → volume F < ∞ → Measurable N →
        (∀ P, ‖b P‖ = ‖coefficient φ f P‖) →
        (∫⁻ x in F, ‖selected φ T b N x‖ₑ) ≤
          ENNReal.ofReal (C * Q.length * size T φ f * density T F N) := by
  obtain ⟨Csmall, hCsmall, hsmall⟩ := packet_bound φ 20 (by decide)
  obtain ⟨Clower, hClower, hlower⟩ := packet_bound φ 2 (by decide)
  obtain ⟨Csum, hCsum, hsum⟩ := smallTileSummation
  obtain ⟨Cden, hCden, hden⟩ := largeTileDensity
  obtain ⟨Cblock, hCblock, hblock⟩ := upperTree_block_maximal φ hφ
  obtain ⟨Cmax, hCmax, hmax⟩ := intervalMaximal_L2
  obtain ⟨Csyn, hCsyn, hsyn⟩ := upperTree_synthesis φ hφ
  let Cupper := Cmax * Real.sqrt Csyn * Real.sqrt 3
  have hCupper : 0 ≤ Cupper := by dsimp [Cupper]; positivity
  refine ⟨Csmall*Csum + Cden*(24*Clower + Cblock*Cupper), by positivity, ?_⟩
  intro T Q f b F N hT hF hFvol hN hb
  by_cases hNE : T.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hNE]
    simp [selected]
  let W := {J : DyadicInterval // TreePartitionInterval T J}
  let S := size T φ f
  let D := density T F N
  let L := tripleInterval Q.time
  let u := upperSynthesis φ T Q b
  let g := intervalMaximal u
  let small := fun J : W => selected φ (T.filter (fun P => P.length ≤ 2 * J.1.length)) b N
  let large := fun J : W => selected φ (T.filter (fun P => 4 * J.1.length ≤ P.length)) b N
  have hQ := Tile.length_pos Q
  have hS : 0 ≤ S := size_nonneg T φ f
  have hD : 0 ≤ D := density_nonneg T F N
  have hL : MeasurableSet L := measurableSet_Ico
  have hg : Measurable g := measurable_intervalMaximal u
  have hb' (P : Tile) (hP : P ∈ T) : ‖b P‖ ≤ S * Real.sqrt P.length :=
    (hb P).trans_le (norm_coefficient_le_size T φ f hP)
  have hU := upperTiles_isUpperTree hT
  have hM : (∫⁻ x in L, g x) ≤ ENNReal.ofReal (Cupper * S * Q.length) := by
    have hu := upperSynthesis_memLp φ T Q b
    have hu' := synthesis_L2_of_size φ T Q f b hCsyn hT hb
      (hsyn (upperTiles T Q) Q hU b)
    calc
      _ ≤ eLpNorm g 2 volume * volume L ^ (1/2 : ℝ) := setLIntegral_le_L2 hg
      _ ≤ (ENNReal.ofReal Cmax * ENNReal.ofReal (Real.sqrt Csyn * S * Real.sqrt Q.length)) *
          volume L ^ (1/2 : ℝ) := by
        exact mul_le_mul_left ((hmax u hu).trans (mul_le_mul_right hu' _)) _
      _ = _ := by
        rw [show volume L = ENNReal.ofReal (3 * Q.length) from volume_triple Q.time,
          ENNReal.ofReal_rpow_of_nonneg (x := 3 * Q.length) (p := 1/2)
            (mul_nonneg (by norm_num) hQ.le) (by norm_num),
          ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3),
          ← ENNReal.ofReal_mul hCmax.le, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        calc
          _ = (Cupper * S) * (Real.sqrt Q.length * Real.sqrt Q.length) := by dsimp [Cupper]; ring
          _ = _ := by rw [Real.mul_self_sqrt Q.length_pos.le]
  have hcover : (⋃ J : W, F ∩ J.1.carrier) = F := by
    ext x
    constructor
    · intro hx
      obtain ⟨J, hJ⟩ := mem_iUnion.mp hx
      exact hJ.1
    · intro hx
      obtain ⟨J, hJ, _⟩ := treePartition T hNE x
      exact mem_iUnion.mpr ⟨⟨J, hJ.1⟩, hx, hJ.2⟩
  have hdisj : Pairwise (Function.onFun Disjoint (fun J : W => J.1.carrier)) :=
    fun J K hne => treePartition_disjoint J.2 K.2 (fun h => hne (Subtype.ext h))
  have hpartSmall :
      (∑' J : W, ∫⁻ x in F ∩ J.1.carrier, ‖small J x‖ₑ) ≤
        ENNReal.ofReal (Csmall * S * D * (Csum * Q.length)) := by
    calc
      _ ≤ ∑' J : W, ENNReal.ofReal (Csmall*S*D) *
          ∑ P ∈ T.filter (fun P => P.length ≤ 2 * J.1.length),
            ENNReal.ofReal (smallTileWeight J.1 P) :=
        ENNReal.tsum_le_tsum (fun J =>
          small_selected_lintegral φ T b J.1 hF hN (by positivity) (fun P x hP =>
            hsmall P x S (b P) (hb' P hP)))
      _ ≤ _ := by
        rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul (by positivity : 0 ≤ Csmall*S*D)]
        exact mul_le_mul_right (hsum T Q hT) _
  have hpartLarge :
      (∑' J : W, ∫⁻ x in F ∩ J.1.carrier, ‖large J x‖ₑ) ≤
        ENNReal.ofReal (Cden * D * ((24*Clower + Cblock*Cupper) * S * Q.length)) := by
    let v := fun x => ENNReal.ofReal (8*Clower*S) + ENNReal.ofReal Cblock * g x
    have hdisjL : Pairwise (Function.onFun Disjoint (fun J : W => J.1.carrier ∩ L)) :=
      fun J K hne => (hdisj hne).mono Set.inter_subset_left Set.inter_subset_left
    calc
      _ ≤ ∑' J : W, ENNReal.ofReal (Cden*D) * ∫⁻ x in J.1.carrier ∩ L, v x :=
        ENNReal.tsum_le_tsum (fun J =>
          large_selected_lintegral φ T Q b J.1 hF hN (by positivity) hT J.2
            (fun P x hP => hlower P x S (b P) (hb' P hP))
            (hden T Q F N J.1 hT hF hFvol hN J.2)
            (fun x hx y hy => hblock (upperTiles T Q) Q hU b J.1 N x y hx hy))
      _ = ENNReal.ofReal (Cden*D) * ∫⁻ x in ⋃ J : W, J.1.carrier ∩ L, v x := by
        rw [ENNReal.tsum_mul_left, lintegral_iUnion (s := fun J : W => J.1.carrier ∩ L)
          (fun J => (DyadicInterval.measurableSet_carrier J.1).inter hL) hdisjL]
      _ ≤ ENNReal.ofReal (Cden*D) * ∫⁻ x in L, v x := by
        apply mul_le_mul_right
        have hsub : (⋃ J : W, J.1.carrier ∩ L) ⊆ L :=
          Set.iUnion_subset (fun _ : W => Set.inter_subset_right)
        exact lintegral_mono' (Measure.restrict_mono (μ := volume) hsub le_rfl) le_rfl
      _ ≤ _ := by
        dsimp [v]
        rw [lintegral_add_left measurable_const, setLIntegral_const,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (by positivity : 0 ≤ Cden*D)]
        apply mul_le_mul_right
        calc
          _ ≤ ENNReal.ofReal (8*Clower*S) * ENNReal.ofReal (3*Q.length) +
            ENNReal.ofReal Cblock * ENNReal.ofReal (Cupper*S*Q.length) := by
            rw [show volume L = _ from volume_triple Q.time]
            exact add_le_add_right (mul_le_mul_right hM _) _
          _ = _ := by
            rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 8*Clower*S),
              ← ENNReal.ofReal_mul hCblock.le,
              ← ENNReal.ofReal_add
                (mul_nonneg (by positivity : 0 ≤ 8*Clower*S) (mul_nonneg (by norm_num) hQ.le))
                (mul_nonneg hCblock.le (mul_nonneg (mul_nonneg hCupper hS) hQ.le))]
            congr 1
            ring
  calc
    _ = ∑' J : W, ∫⁻ x in F ∩ J.1.carrier, ‖selected φ T b N x‖ₑ := by
      rw [← lintegral_iUnion (fun J : W => hF.inter (DyadicInterval.measurableSet_carrier J.1))
        (fun J K hne => (hdisj hne).mono Set.inter_subset_right Set.inter_subset_right), hcover]
    _ ≤ ∑' J : W, ((∫⁻ x in F ∩ J.1.carrier, ‖small J x‖ₑ) +
        (∫⁻ x in F ∩ J.1.carrier, ‖large J x‖ₑ)) := by
      apply ENNReal.tsum_le_tsum
      intro J
      have hms : Measurable (fun x => ‖small J x‖ₑ) :=
        (selected_measurable φ _ b hN).enorm
      rw [← lintegral_add_left hms]
      apply lintegral_mono
      intro x
      change ‖selected φ T b N x‖ₑ ≤ ‖small J x‖ₑ + ‖large J x‖ₑ
      rw [selected_split φ T b N x (fun P => P.length ≤ 2 * J.1.length)]
      simp only [small_or_large]
      exact enorm_add_le _ _
    _ ≤ _ := by
      rw [ENNReal.tsum_add]
      refine (add_le_add hpartSmall hpartLarge).trans_eq ?_
      rw [← ENNReal.ofReal_add
        (mul_nonneg (by positivity : 0 ≤ Csmall*S*D) (mul_nonneg hCsum.le hQ.le))
        (mul_nonneg (by positivity : 0 ≤ Cden*D) (mul_nonneg
          (mul_nonneg (by positivity : 0 ≤ 24*Clower+Cblock*Cupper) hS) hQ.le))]
      congr 1
      change Csmall*S*D*(Csum*Q.length) + Cden*D*((24*Clower+Cblock*Cupper)*S*Q.length) = _
      ring

private theorem exists_phase (w : ℝ) (hw : 0 ≤ w) (z : ℂ) :
    ∃ b : ℂ, ‖b‖ = w ∧ b * z = ((w * ‖z‖ : ℝ) : ℂ) := by
  by_cases hz : z = 0
  · subst z
    exact ⟨w, by simp [abs_of_nonneg hw], by simp⟩
  · have hzn := norm_pos_iff.mpr hz
    refine ⟨((w / ‖z‖ : ℝ) : ℂ) * star z, ?_, ?_⟩
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hw hzn.le),
        norm_star, div_mul_cancel₀ _ hzn.ne']
    · change (((w / ‖z‖ : ℝ) : ℂ) * (starRingEnd ℂ) z) * z = _
      rw [mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
      congr 1
      rw [pow_two, ← mul_assoc, div_mul_cancel₀ _ hzn.ne']

private theorem pairing_le_selected (φ : SchwartzMap ℝ ℂ) (T : Finset Tile)
    (f h : ℝ → ℂ) (F : Set ℝ) (N : ℝ → ℝ)
    (hF : MeasurableSet F) (hN : Measurable N) (hh : Measurable h)
    (hhF : ∀ x, ‖h x‖ ≤ F.indicator (fun _ => (1 : ℝ)) x) :
    ∃ b : Tile → ℂ, (∀ P, ‖b P‖ = ‖coefficient φ f P‖) ∧
      ENNReal.ofReal (∑ P ∈ T, ‖coefficient φ f P‖ *
        ‖∫ x, P.frequency.right.carrier.indicator
          (fun _ => packet φ P x * star (h x)) (N x)‖) ≤
        ∫⁻ x in F, ‖selected φ T b N x‖ₑ := by
  let q := fun (P : Tile) (x : ℝ) =>
    (N ⁻¹' P.frequency.right.carrier).indicator (fun x => packet φ P x * star (h x)) x
  have hq_apply (P : Tile) (x : ℝ) : q P x =
      P.frequency.right.carrier.indicator (fun _ => packet φ P x * star (h x)) (N x) := rfl
  have hh1 (x : ℝ) : ‖h x‖ ≤ 1 := (hhF x).trans (by
    by_cases hx : x ∈ F <;> simp [hx])
  have hhstar : Measurable (fun x => star (h x)) := Complex.continuous_conj.measurable.comp hh
  have hq (P : Tile) : Integrable (q P) volume := by
    have hi : Integrable (packet φ P) volume := by
      rw [← funext (packetSchwartz_apply φ P)]
      exact (packetSchwartz φ P).integrable
    apply hi.mono
    · exact ((packet_measurable φ P).mul hhstar |>.indicator
        (hN P.frequency.right.measurableSet_carrier)).aestronglyMeasurable
    · apply ae_of_all
      intro x
      by_cases hx : N x ∈ P.frequency.right.carrier
      · rw [hq_apply, indicator_of_mem hx, norm_mul, norm_star]
        exact mul_le_of_le_one_right (norm_nonneg _) (hh1 x)
      · rw [hq_apply, indicator_of_notMem hx, norm_zero]
        exact norm_nonneg _
  choose b hb hbprod using fun P : Tile =>
    exists_phase ‖coefficient φ f P‖ (norm_nonneg _) (∫ x, q P x)
  refine ⟨b, hb, ?_⟩
  simp_rw [← hq_apply]
  have hI :
      (∫ x, ∑ P ∈ T, b P * q P x) =
        ((∑ P ∈ T, ‖coefficient φ f P‖ * ‖∫ x, q P x‖ : ℝ) : ℂ) := by
    rw [integral_finsetSum T (fun P _ => (hq P).const_mul (b P)), Complex.ofReal_sum]
    simp_rw [integral_const_mul, hbprod]
  have hnonneg : 0 ≤ ∑ P ∈ T, ‖coefficient φ f P‖ * ‖∫ x, q P x‖ :=
    Finset.sum_nonneg fun P _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  calc
    _ = ‖∫ x, ∑ P ∈ T, b P * q P x‖ₑ := by
      rw [hI, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
    _ ≤ ∫⁻ x, ‖∑ P ∈ T, b P * q P x‖ₑ := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ x, F.indicator (fun x => ‖selected φ T b N x‖ₑ) x := by
      apply lintegral_mono
      intro x
      change ‖∑ P ∈ T, b P * q P x‖ₑ ≤ _
      have hsum :
          (∑ P ∈ T, b P * q P x) = selected φ T b N x * star (h x) := by
        rw [selected_eq_sum_indicator, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro P _
        rw [hq_apply]
        by_cases hx : N x ∈ P.frequency.right.carrier
        · simp [hx, mul_assoc]
        · simp [hx]
      rw [hsum]
      by_cases hx : x ∈ F
      · rw [indicator_of_mem hx, ← ofReal_norm, ← ofReal_norm]
        apply ENNReal.ofReal_le_ofReal
        rw [norm_mul, norm_star]
        exact mul_le_of_le_one_right (norm_nonneg _) (hh1 x)
      · have hz : h x = 0 := norm_le_zero_iff.mp (by simpa only [indicator_of_notMem hx] using hhF x)
        simp [hz, hx]
    _ = _ := lintegral_indicator hF _

/-- Square-integrable inputs have integrable coefficient pairings with every packet. -/
theorem integrable_packet_coefficient (φ : SchwartzMap ℝ ℂ) (P : Tile)
    {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    Integrable (fun x => f x * star (packet φ P x)) volume := by
  have hp : MemLp (packet φ P) 2 volume := by
    rw [← funext (packetSchwartz_apply φ P)]
    exact (packetSchwartz φ P).memLp _
  exact hf.integrable_mul hp.star

/-- The sum of the absolute tile pairings is controlled by the top length, size and density. -/
theorem tree_pairing : Specs.FourierAN06.TimeFrequency.TreePairing := by
  intro φ hφ
  obtain ⟨C, hC, hbound⟩ := selected_lintegral_bound φ hφ
  refine ⟨C, hC, ?_⟩
  intro T Q f h F N hT _ hF hFvol hN hh hhF
  obtain ⟨b, hb, hpair⟩ := pairing_le_selected φ T f h F N hF hN hh hhF
  have hnonneg : 0 ≤ C * Q.length * size T φ f * density T F N :=
    mul_nonneg (mul_nonneg (mul_nonneg hC.le (Tile.length_pos Q).le) (size_nonneg T φ f))
      (density_nonneg T F N)
  apply (ENNReal.ofReal_le_ofReal_iff hnonneg).mp
  exact hpair.trans (hbound T Q f b F N hT hF hFvol hN hb)

end

end FourierAN06.TimeFrequency
