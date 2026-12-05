import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.TimeFrequency.PacketBessel
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.TimeFrequency.SizeForestEnergy
import Batteries.Tactic.OpenPrivate

/-! The synthesis bound for the separated upper trees in size stopping. -/

open MeasureTheory Set
open scoped BigOperators Classical ComplexConjugate ENNReal InnerProductSpace

set_option autoImplicit false

namespace FourierAN06.TimeFrequency

noncomputable section

/-- The spatial decay kernel at length `l`, centered at `c`. -/
private def forestWeight (n : ℕ) (l c x : ℝ) : ℝ :=
  ((1 + |x - c| / l) ^ n)⁻¹

private theorem forestWeight_nonneg {l : ℝ} (hl : 0 < l) (n : ℕ) (c x : ℝ) :
    0 ≤ forestWeight n l c x := by
  unfold forestWeight
  positivity

private theorem forestWeight_integrable {l : ℝ} (hl : 0 < l) (c : ℝ) {n : ℕ}
    (hn : 2 ≤ n) : Integrable (forestWeight n l c) volume := by
  have hbase : Integrable (fun x : ℝ => ((1 + |x|) ^ (2 : ℕ))⁻¹) volume := by
    have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp)
    convert h using 1
    ext x
    rw [Real.norm_eq_abs, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by positivity), Real.rpow_natCast]
  have h2 : Integrable (forestWeight 2 l c) volume := by
    convert (hbase.comp_div hl.ne').comp_sub_right c using 1
    ext x
    simp [forestWeight, abs_div, abs_of_pos hl]
  apply h2.mono'
  · exact ((continuous_const.add ((continuous_id.sub continuous_const).abs.div_const l)).pow n).inv₀
      (by intro x; dsimp; positivity) |>.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (forestWeight_nonneg hl n c x)]
    unfold forestWeight
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by
      have := div_nonneg (abs_nonneg (x - c)) hl.le
      linarith) hn)

private def forestWeightMass : ℝ := ∫ x, forestWeight 2 1 0 x

private theorem forestWeightMass_nonneg : 0 ≤ forestWeightMass :=
  integral_nonneg (forestWeight_nonneg zero_lt_one 2 0)

private theorem integral_forestWeight_two {l : ℝ} (hl : 0 < l) (c : ℝ) :
    (∫ x, forestWeight 2 l c x) = l * forestWeightMass := by
  change (∫ x : ℝ, ((1 + |x - c| / l) ^ (2 : ℕ))⁻¹) = _
  simp only [forestWeightMass, forestWeight, sub_zero, div_one]
  conv_lhs =>
    arg 2
    ext x
    rw [show |x - c| / l = |(x - c) / l| by rw [abs_div, abs_of_pos hl]]
  rw [integral_sub_right_eq_self (fun x : ℝ => ((1 + |x / l|) ^ (2 : ℕ))⁻¹),
    Measure.integral_comp_div (fun x : ℝ => ((1 + |x|) ^ (2 : ℕ))⁻¹), abs_of_pos hl, smul_eq_mul]

private theorem abs_sub_center_le_length {I : DyadicInterval} {x : ℝ} (hx : x ∈ I.carrier) :
    |x - I.center| ≤ I.length := by
  have hx' : I.lower ≤ x ∧ x < I.upper := hx
  have hc : I.center ∈ I.carrier := I.right_subset I.center_mem_right
  have hc' : I.lower ≤ I.center ∧ I.center < I.upper := hc
  rw [abs_le]
  constructor <;> linarith [I.upper_sub_lower, hx'.1, hx'.2, hc'.1, hc'.2]

private theorem forestWeight_sample {l : ℝ} (hl : 0 < l) {I : DyadicInterval}
    (hI : I.length ≤ l) (n : ℕ) (c : ℝ) {x : ℝ} (hx : x ∈ I.carrier) :
    forestWeight n l c I.center ≤ (2 : ℝ) ^ n * forestWeight n l c x := by
  have ht : |x - c| ≤ |I.center - c| + l := by
    calc
      _ ≤ |x - I.center| + |I.center - c| := abs_sub_le _ _ _
      _ ≤ _ := by linarith [abs_sub_center_le_length hx]
  have hd : |x - c| / l ≤ |I.center - c| / l + 1 := by
    simpa only [add_div, div_self hl.ne'] using div_le_div_of_nonneg_right ht hl.le
  have hA : 0 < 1 + |I.center - c| / l := by positivity
  have hB : 0 < 1 + |x - c| / l := by positivity
  have hb : 1 + |x - c| / l ≤ 2 * (1 + |I.center - c| / l) := by
    linarith [div_nonneg (abs_nonneg (I.center - c)) hl.le]
  rw [forestWeight, forestWeight, ← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ (pow_pos hA _) (pow_pos hB _), one_mul, ← mul_pow]
  exact pow_le_pow_left₀ hB.le hb _

/-- On disjoint intervals of length at most `l`, weighted midpoint sampling
is bounded by integration over any measurable set containing the intervals. -/
private theorem sum_forestWeight_samples {ι : Type*}
    (s : Finset ι) (I : ι → DyadicInterval) {l : ℝ} (hl : 0 < l) (c : ℝ)
    {n : ℕ} (hn : 2 ≤ n) {E : Set ℝ}
    (hsub : ∀ i ∈ s, (I i).carrier ⊆ E) (hlen : ∀ i ∈ s, (I i).length ≤ l)
    (hdisj : (↑s : Set ι).PairwiseDisjoint (fun i => (I i).carrier)) :
    (∑ i ∈ s, (I i).length * forestWeight n l c (I i).center) ≤
      (2 : ℝ) ^ n * ∫ x in E, forestWeight n l c x := by
  let w := forestWeight n l c
  have hw : Integrable w volume := forestWeight_integrable hl c hn
  have hunion : (⋃ i ∈ s, (I i).carrier) ⊆ E :=
    iUnion₂_subset fun i hi => hsub i hi
  calc
    _ = ∑ i ∈ s, ∫ _ in (I i).carrier, w (I i).center := by
      apply Finset.sum_congr rfl
      intro i _
      rw [setIntegral_const, measureReal_def, DyadicInterval.volume_carrier,
        ENNReal.toReal_ofReal (I i).length_pos.le, smul_eq_mul]
    _ ≤ ∑ i ∈ s, ∫ x in (I i).carrier, (2 : ℝ) ^ n * w x := by
      apply Finset.sum_le_sum
      intro i hi
      refine setIntegral_mono_on ?_ (hw.const_mul _).integrableOn
        (I i).measurableSet_carrier (fun _ hx => forestWeight_sample hl (hlen i hi) n c hx)
      refine integrableOn_const (by simp : volume (I i).carrier ≠ ∞)
    _ = ∫ x in ⋃ i ∈ s, (I i).carrier, (2 : ℝ) ^ n * w x := by
      symm
      exact integral_biUnion_finset s (fun i _ => (I i).measurableSet_carrier) hdisj
        (fun _ _ => (hw.const_mul _).integrableOn)
    _ ≤ ∫ x in E, (2 : ℝ) ^ n * w x := by
      exact setIntegral_mono_set (hw.const_mul _).integrableOn
        (Filter.Eventually.of_forall fun x => mul_nonneg (by positivity)
          (forestWeight_nonneg hl n c x)) (Filter.Eventually.of_forall hunion)
    _ = _ := integral_const_mul _ _

/-- On the exterior, two of the four powers of decay can be spent on the
distance from the center to the relevant boundary endpoint. -/
private theorem forestWeight_tail {l : ℝ} (hl : 0 < l) (Q : DyadicInterval)
    {c : ℝ} (hc : c ∈ Q.carrier) :
    (∫ x in Q.carrierᶜ, forestWeight 4 l c x) ≤
      l * forestWeightMass *
        (forestWeight 2 l Q.lower c + forestWeight 2 l Q.upper c) := by
  have compare {x u v : ℝ} (hu : |c - u| ≤ |x - c|) (hv : |x - v| ≤ |x - c|) :
      forestWeight 4 l c x ≤ forestWeight 2 l u c * forestWeight 2 l v x := by
    have mono {r s : ℝ} (h : |r| ≤ |s|) :
        ((1 + |s| / l) ^ (2 : ℕ))⁻¹ ≤ ((1 + |r| / l) ^ (2 : ℕ))⁻¹ := by
      apply inv_anti₀ (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      exact add_le_add_right (div_le_div_of_nonneg_right h hl.le) 1
    have hh : forestWeight 4 l c x = forestWeight 2 l c x * forestWeight 2 l c x := by
      unfold forestWeight
      rw [← mul_inv, ← pow_add]
    rw [hh]
    exact mul_le_mul (mono hu) (mono hv) (forestWeight_nonneg hl 2 c x)
      (forestWeight_nonneg hl 2 u c)
  let g : ℝ → ℝ := fun x =>
    forestWeight 2 l Q.lower c * forestWeight 2 l Q.lower x +
      forestWeight 2 l Q.upper c * forestWeight 2 l Q.upper x
  have hgi : Integrable g volume :=
    ((forestWeight_integrable hl Q.lower le_rfl).const_mul _).add
      ((forestWeight_integrable hl Q.upper le_rfl).const_mul _)
  have hg x : 0 ≤ g x := by
    unfold g
    exact add_nonneg (mul_nonneg (forestWeight_nonneg hl 2 _ _) (forestWeight_nonneg hl 2 _ _))
      (mul_nonneg (forestWeight_nonneg hl 2 _ _) (forestWeight_nonneg hl 2 _ _))
  calc
    _ ≤ ∫ x in Q.carrierᶜ, g x := by
      apply setIntegral_mono_on (forestWeight_integrable hl c (by decide)).integrableOn
        hgi.integrableOn Q.measurableSet_carrier.compl
      intro x hx
      have hc' : Q.lower ≤ c ∧ c < Q.upper := hc
      have hx' : ¬(Q.lower ≤ x ∧ x < Q.upper) := hx
      push Not at hx'
      by_cases h : x < Q.lower
      · have h' := h.le
        unfold g
        apply (compare (u := Q.lower) (v := Q.lower) ?_ ?_).trans
          (le_add_of_nonneg_right (mul_nonneg (forestWeight_nonneg hl 2 _ _)
            (forestWeight_nonneg hl 2 _ _)))
        · rw [abs_of_nonneg (sub_nonneg.mpr hc'.1),
            abs_of_nonpos (sub_nonpos.mpr (h'.trans hc'.1))]
          linarith
        · rw [abs_of_nonpos (sub_nonpos.mpr h'),
            abs_of_nonpos (sub_nonpos.mpr (h'.trans hc'.1))]
          linarith [hc'.1]
      · have h' := hx' (le_of_not_gt h)
        unfold g
        apply (compare (u := Q.upper) (v := Q.upper) ?_ ?_).trans
          (le_add_of_nonneg_left (mul_nonneg (forestWeight_nonneg hl 2 _ _)
            (forestWeight_nonneg hl 2 _ _)))
        · rw [abs_of_nonpos (sub_nonpos.mpr hc'.2.le),
            abs_of_nonneg (sub_nonneg.mpr (hc'.2.le.trans h'))]
          linarith
        · rw [abs_of_nonneg (sub_nonneg.mpr h'),
            abs_of_nonneg (sub_nonneg.mpr (hc'.2.le.trans h'))]
          linarith [hc'.2]
    _ ≤ ∫ x, g x := setIntegral_le_integral hgi (Filter.Eventually.of_forall hg)
    _ = _ := by
      unfold g
      rw [integral_add ((forestWeight_integrable hl Q.lower le_rfl).const_mul _)
        ((forestWeight_integrable hl Q.upper le_rfl).const_mul _)]
      rw [integral_const_mul, integral_const_mul, integral_forestWeight_two hl,
        integral_forestWeight_two hl]
      ring

private theorem dyadic_eq_of_length_eq_of_mem {I J : DyadicInterval} {x : ℝ}
    (h : I.length = J.length) (hx : x ∈ I.carrier) (hy : x ∈ J.carrier) : I = J :=
  DyadicInterval.carrier_injective
    ((DyadicInterval.subset_of_length_le_of_mem h.le hx hy).antisymm
      (DyadicInterval.subset_of_length_le_of_mem h.ge hy hx))

private theorem upperTree_disjoint_time_of_length_eq {U : Finset Tile} {Q p r : Tile}
    (hU : IsUpperTree U Q) (hp : p ∈ U) (hr : r ∈ U) (hL : p.length = r.length)
    (hne : p ≠ r) : Disjoint p.time.carrier r.time.carrier := by
  by_contra hn
  obtain ⟨x, hx, hy⟩ := Set.not_disjoint_iff.mp hn
  have hTime : p.time = r.time := dyadic_eq_of_length_eq_of_mem hL hx hy
  have hFreqLength : p.frequency.length = r.frequency.length := by
    change (2 : ℝ) ^ (-p.time.1) = (2 : ℝ) ^ (-r.time.1)
    rw [hTime]
  have hFreq := dyadic_eq_of_length_eq_of_mem hFreqLength
    (p.frequency.right_subset (hU.2 p hp)) (r.frequency.right_subset (hU.2 r hr))
  apply hne
  apply le_antisymm
  · change p.time.carrier ⊆ r.time.carrier ∧ r.frequency.carrier ⊆ p.frequency.carrier
    simp [hTime, hFreq]
  · change r.time.carrier ⊆ p.time.carrier ∧ p.frequency.carrier ⊆ r.frequency.carrier
    simp [hTime, hFreq]

/-- At one scale disjointness allows integration over the whole line, giving
a bound proportional to the scale. The sum of scales is at most twice the top length. -/
private theorem sum_tree_boundary_weight (U : Finset Tile) (Q : Tile)
    (hU : IsUpperTree U Q) (c : ℝ) :
    (∑ p ∈ U, p.length * forestWeight 2 p.length c p.time.center) ≤
      8 * Q.length * forestWeightMass := by
  let k (p : Tile) := (Q.time.1 - p.time.1).toNat
  let scale (i : ℕ) := Q.length * (1 / 2 : ℝ) ^ i
  have hscale (p : Tile) (hp : p ∈ U) : p.length = scale (k p) := by
    have hle : p.time.1 ≤ Q.time.1 := by
      by_contra! h
      exact (not_lt_of_ge (Tile.length_le (hU.1 p hp)))
        (zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) h)
    have hk : (k p : ℤ) = Q.time.1 - p.time.1 := Int.toNat_of_nonneg (sub_nonneg.mpr hle)
    have he : p.time.1 = Q.time.1 - (k p : ℤ) := by omega
    change (2 : ℝ) ^ p.time.1 = (2 : ℝ) ^ Q.time.1 * (1 / 2 : ℝ) ^ k p
    rw [he, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, one_div, inv_pow, div_eq_mul_inv]
  have hOneScale (i : ℕ) :
      (∑ p ∈ U.filter (fun p => k p = i), p.length * forestWeight 2 p.length c p.time.center)
        ≤ 4 * scale i * forestWeightMass := by
    let S := U.filter (fun p => k p = i)
    have hL (p : Tile) (hp : p ∈ S) : p.length = scale i :=
      (hscale p (Finset.mem_filter.mp hp).1).trans (congrArg scale (Finset.mem_filter.mp hp).2)
    have hl : 0 < scale i := mul_pos Q.length_pos (pow_pos (by norm_num) _)
    have hd : (↑S : Set Tile).PairwiseDisjoint (fun p => p.time.carrier) := by
      intro p hp r hr hne
      exact upperTree_disjoint_time_of_length_eq hU (Finset.mem_filter.mp hp).1
        (Finset.mem_filter.mp hr).1 ((hL p hp).trans (hL r hr).symm) hne
    calc
      _ = ∑ p ∈ S, p.time.length * forestWeight 2 (scale i) c p.time.center := by
        exact Finset.sum_congr rfl fun p hp => by rw [← hL p hp]; rfl
      _ ≤ (2 : ℝ) ^ (2 : ℕ) * ∫ x in (univ : Set ℝ), forestWeight 2 (scale i) c x :=
        sum_forestWeight_samples S Tile.time hl c le_rfl (fun _ _ => subset_univ _)
          (fun p hp => (hL p hp).le) hd
      _ = _ := by rw [Measure.restrict_univ, integral_forestWeight_two hl]; ring
  have hGeo : (∑ i ∈ U.image k, (1 / 2 : ℝ) ^ i) ≤ 2 := by
    exact ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num)).sum_le_tsum (U.image k) (fun _ _ => by positivity)).trans_eq tsum_geometric_two
  calc
    _ = ∑ i ∈ U.image k, ∑ p ∈ U.filter (fun p => k p = i),
        p.length * forestWeight 2 p.length c p.time.center :=
      (Finset.sum_fiberwise_of_maps_to (fun _ hp => Finset.mem_image_of_mem k hp) _).symm
    _ ≤ ∑ i ∈ U.image k, 4 * scale i * forestWeightMass :=
      Finset.sum_le_sum fun i _ => hOneScale i
    _ = (4 * Q.length * forestWeightMass) * ∑ i ∈ U.image k, (1 / 2 : ℝ) ^ i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by unfold scale; ring
    _ ≤ (4 * Q.length * forestWeightMass) * 2 :=
      mul_le_mul_of_nonneg_left hGeo
        (mul_nonneg (mul_nonneg (by norm_num) Q.length_pos.le) forestWeightMass_nonneg)
    _ = _ := by ring

private theorem sum_tree_tails (U : Finset Tile) (Q : Tile) (hU : IsUpperTree U Q) :
    (∑ p ∈ U, ∫ x in Q.time.carrierᶜ, forestWeight 4 p.length p.time.center x) ≤
      16 * forestWeightMass ^ 2 * Q.length := by
  calc
    _ ≤ ∑ p ∈ U, p.length * forestWeightMass *
        (forestWeight 2 p.length Q.time.lower p.time.center +
          forestWeight 2 p.length Q.time.upper p.time.center) :=
      Finset.sum_le_sum fun p hp => forestWeight_tail p.length_pos Q.time
        ((hU.1 p hp).1 (p.time.right_subset p.time.center_mem_right))
    _ = forestWeightMass * ((∑ p ∈ U, p.length * forestWeight 2 p.length Q.time.lower p.time.center) +
        ∑ p ∈ U, p.length * forestWeight 2 p.length Q.time.upper p.time.center) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ forestWeightMass * (8 * Q.length * forestWeightMass + 8 * Q.length * forestWeightMass) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (sum_tree_boundary_weight U Q hU Q.time.lower)
          (sum_tree_boundary_weight U Q hU Q.time.upper)) forestWeightMass_nonneg
    _ = _ := by ring

private def lowerFrequencyNested (p r : Tile) : Prop :=
  p.frequency.carrier ⊆ r.frequency.left.carrier

private theorem length_le_of_lowerFrequencyNested {p r : Tile}
    (h : lowerFrequencyNested p r) : r.length ≤ p.length := by
  have hs := DyadicInterval.length_le_of_subset (h.trans r.frequency.left_subset)
  apply le_of_mul_le_mul_right _ r.frequency.length_pos
  calc
    r.length * r.frequency.length = 1 := r.length_mul_frequency_length
    _ = p.length * p.frequency.length := p.length_mul_frequency_length.symm
    _ ≤ p.length * r.frequency.length := mul_le_mul_of_nonneg_left hs p.length_pos.le

open private DyadicInterval.length_le_right_of_length_lt
  from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.TimeFrequency.PacketBessel

private theorem frequency_cases (p r : Tile) :
    p.frequency = r.frequency ∨ lowerFrequencyNested p r ∨ lowerFrequencyNested r p ∨
      Disjoint p.frequency.left.carrier r.frequency.left.carrier := by
  by_cases hd : Disjoint p.frequency.left.carrier r.frequency.left.carrier
  · exact Or.inr (Or.inr (Or.inr hd))
  obtain ⟨x, hp, hr⟩ := Set.not_disjoint_iff.mp hd
  have hnest {I J : DyadicInterval} (h : I.length < J.length)
      (hi : x ∈ I.left.carrier) (hj : x ∈ J.left.carrier) : I.carrier ⊆ J.left.carrier := by
    have hl : I.length ≤ J.left.length := by
      simpa only [DyadicInterval.left_length, DyadicInterval.right_length] using
        DyadicInterval.length_le_right_of_length_lt h
    exact DyadicInterval.subset_of_length_le_of_mem hl (I.left_subset hi) hj
  rcases lt_trichotomy p.frequency.length r.frequency.length with h | h | h
  · exact Or.inr (Or.inl (hnest h hp hr))
  · exact Or.inl (dyadic_eq_of_length_eq_of_mem h (p.frequency.left_subset hp)
      (r.frequency.left_subset hr))
  · exact Or.inr (Or.inr (Or.inl (hnest h hr hp)))

private def weightedGram (φ : SchwartzMap ℝ ℂ) (b : Tile → ℂ) (p r : Tile) : ℝ :=
  ‖⟪b r • packetL2 φ r, b p • packetL2 φ p⟫_ℂ‖

private theorem weightedGram_eq (φ : SchwartzMap ℝ ℂ) (b : Tile → ℂ) (p r : Tile) :
    weightedGram φ b p r = ‖b p‖ * ‖b r‖ * ‖coefficient φ (packet φ p) r‖ := by
  simp only [weightedGram, inner_smul_left, inner_smul_right, norm_mul, RCLike.norm_conj,
    inner_packetL2]
  ring

private theorem weightedGram_symm (φ : SchwartzMap ℝ ℂ) (b : Tile → ℂ) (p r : Tile) :
    weightedGram φ b p r = weightedGram φ b r p := norm_inner_symm _ _

private theorem norm_synthesis_sq_le_sum_weightedGram (φ : SchwartzMap ℝ ℂ)
    (b : Tile → ℂ) (T : Finset Tile) :
    ‖∑ p ∈ T, b p • packetL2 φ p‖ ^ 2 ≤ ∑ p ∈ T, ∑ r ∈ T, weightedGram φ b p r := by
  let W := ∑ p ∈ T, b p • packetL2 φ p
  calc
    _ = (⟪W, W⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) W).symm
    _ ≤ ‖⟪W, W⟫_ℂ‖ := Complex.re_le_norm _
    _ = ‖∑ p ∈ T, ∑ r ∈ T, ⟪b r • packetL2 φ r, b p • packetL2 φ p⟫_ℂ‖ := by
      simp only [W, inner_sum, sum_inner]
    _ ≤ _ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)

private theorem sum_weightedGram_split (φ : SchwartzMap ℝ ℂ) (hφ : AdmissibleProfile φ)
    (b : Tile → ℂ) (T : Finset Tile) :
    (∑ p ∈ T, ∑ r ∈ T, weightedGram φ b p r) ≤
      (∑ p ∈ T, ∑ r ∈ T.filter (fun r => r.frequency = p.frequency), weightedGram φ b p r) +
        2 * (∑ p ∈ T, ∑ r ∈ T.filter (fun r => lowerFrequencyNested p r), weightedGram φ b p r) := by
  classical
  let diagonal p r := if r.frequency = p.frequency then weightedGram φ b p r else 0
  let nested p r := if lowerFrequencyNested p r then weightedGram φ b p r else 0
  have hD (p r : Tile) : 0 ≤ diagonal p r := by
    unfold diagonal weightedGram
    split_ifs <;> positivity
  have hN (p r : Tile) : 0 ≤ nested p r := by
    unfold nested weightedGram
    split_ifs <;> positivity
  have hPair (p r : Tile) :
      weightedGram φ b p r ≤ diagonal p r + nested p r + nested r p := by
    rcases frequency_cases p r with h | h | h | h
    · have hEq : diagonal p r = weightedGram φ b p r := ite_eq_left h.symm
      rw [hEq]
      linarith [hN p r, hN r p]
    · have hEq : nested p r = weightedGram φ b p r := ite_eq_left h
      rw [hEq]
      linarith [hD p r, hN r p]
    · have hEq : nested r p = weightedGram φ b p r :=
        (ite_eq_left h).trans (weightedGram_symm φ b r p)
      rw [hEq]
      linarith [hD p r, hN p r]
    · have hZero : weightedGram φ b p r = 0 := by
        rw [weightedGram_eq, ← inner_packetL2, inner_packetL2_eq_zero_of_disjoint φ hφ h.symm,
          norm_zero, mul_zero]
      rw [hZero]
      exact add_nonneg (add_nonneg (hD p r) (hN p r)) (hN r p)
  calc
    _ ≤ ∑ p ∈ T, ∑ r ∈ T, (diagonal p r + nested p r + nested r p) :=
      Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun r _ => hPair p r
    _ = (∑ p ∈ T, ∑ r ∈ T, diagonal p r) + 2 * (∑ p ∈ T, ∑ r ∈ T, nested p r) := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun p r => nested r p)]
      ring
    _ = _ := by simp only [diagonal, nested, Finset.sum_filter]

private theorem sum_weightedGram_same_frequency (φ : SchwartzMap ℝ ℂ) (b : Tile → ℂ)
    (T : Finset Tile) {C : ℝ}
    (hRow : ∀ p : Tile,
      (∑ r ∈ T.filter (fun r => r.frequency = p.frequency),
        ‖coefficient φ (packet φ p) r‖) ≤ C) :
    (∑ p ∈ T, ∑ r ∈ T.filter (fun r => r.frequency = p.frequency), weightedGram φ b p r) ≤
      C * ∑ p ∈ T, ‖b p‖ ^ 2 := by
  let K p r := if r.frequency = p.frequency then ‖coefficient φ (packet φ p) r‖ else 0
  have hK (p r : Tile) : 0 ≤ K p r := by
    unfold K
    split_ifs <;> positivity
  have hSymm (p r : Tile) : K p r = K r p := by
    unfold K
    by_cases he : r.frequency = p.frequency
    · rw [ite_eq_left he, ite_eq_left he.symm, ← inner_packetL2, ← inner_packetL2]
      exact norm_inner_symm _ _
    · rw [ite_eq_right he, ite_eq_right (Ne.symm he)]
  have hSwap : (∑ p ∈ T, ∑ r ∈ T, ‖b r‖ ^ 2 * K p r) =
      ∑ p ∈ T, ∑ r ∈ T, ‖b p‖ ^ 2 * K p r := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => by rw [hSymm r p]
  calc
    _ = ∑ p ∈ T, ∑ r ∈ T, ‖b p‖ * ‖b r‖ * K p r := by
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro r _
      by_cases he : r.frequency = p.frequency
      · simp only [K, ite_eq_left he, weightedGram_eq]
      · simp only [K, ite_eq_right he, mul_zero]
    _ ≤ ∑ p ∈ T, ∑ r ∈ T, ((‖b p‖ ^ 2 * K p r + ‖b r‖ ^ 2 * K p r) / 2) := by
      apply Finset.sum_le_sum
      intro p _
      apply Finset.sum_le_sum
      intro r _
      have h : ‖b p‖ * ‖b r‖ ≤ (‖b p‖ ^ 2 + ‖b r‖ ^ 2) / 2 := by
        nlinarith [sq_nonneg (‖b p‖ - ‖b r‖)]
      calc
        _ ≤ ((‖b p‖ ^ 2 + ‖b r‖ ^ 2) / 2) * K p r := mul_le_mul_of_nonneg_right h (hK p r)
        _ = _ := by ring
    _ = ∑ p ∈ T, ∑ r ∈ T, ‖b p‖ ^ 2 * K p r := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib, hSwap]
      ring
    _ ≤ ∑ p ∈ T, ‖b p‖ ^ 2 * C := by
      simp only [← Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p _
      exact mul_le_mul_of_nonneg_left (by simpa only [K, Finset.sum_filter] using hRow p)
        (sq_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, mul_comm]

private theorem weightedGram_nested_le (φ : SchwartzMap ℝ ℂ) (P : Finset Tile) (f : ℝ → ℂ)
    {A : ℝ} {p r : Tile} (hp : p ∈ P) (hr : r ∈ P)
    (hGram : ‖coefficient φ (packet φ p) r‖ ≤ A * Real.sqrt (r.length / p.length) *
      (1 + |p.time.center - r.time.center| / p.length) ^ (-4 : ℝ)) :
    weightedGram φ (coefficient φ f) p r ≤
      A * size P φ f ^ 2 * (r.length * forestWeight 4 p.length p.time.center r.time.center) := by
  have hS := size_nonneg P φ f
  have hl : Real.sqrt p.length * Real.sqrt r.length * Real.sqrt (r.length / p.length) =
      r.length := by
    rw [Real.sqrt_div r.length_pos.le]
    calc
      _ = (Real.sqrt r.length * Real.sqrt r.length) *
          (Real.sqrt p.length / Real.sqrt p.length) := by ring
      _ = _ := by rw [Real.mul_self_sqrt r.length_pos.le,
        div_self (Real.sqrt_pos.2 p.length_pos).ne', mul_one]
  let w := forestWeight 4 p.length p.time.center r.time.center
  have hw : (1 + |p.time.center - r.time.center| / p.length) ^ (-4 : ℝ) = w := by
    unfold w forestWeight
    have hBase : 0 ≤ 1 + |p.time.center - r.time.center| / p.length :=
      add_nonneg zero_le_one (div_nonneg (abs_nonneg _) p.length_pos.le)
    rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hBase,
      Real.rpow_natCast, abs_sub_comm]
  rw [hw] at hGram
  rw [weightedGram_eq]
  calc
    _ ≤ (size P φ f * Real.sqrt p.length) * (size P φ f * Real.sqrt r.length) *
          (A * Real.sqrt (r.length / p.length) * w) := by
      exact mul_le_mul
        (mul_le_mul (norm_coefficient_le_size P φ f hp) (norm_coefficient_le_size P φ f hr)
          (norm_nonneg _) (by positivity)) hGram (norm_nonneg _) (by positivity)
    _ = A * size P φ f ^ 2 *
        ((Real.sqrt p.length * Real.sqrt r.length * Real.sqrt (r.length / p.length)) * w) := by ring
    _ = _ := by rw [hl]

private theorem sum_weightedGram_nested_tree (φ : SchwartzMap ℝ ℂ) (P T U : Finset Tile)
    (Q : Tile) (f : ℝ → ℂ) (hT : T ⊆ P) (hUT : U ⊆ T) (hU : IsUpperTree U Q)
    (hAway : ∀ p ∈ U, ∀ r ∈ T, lowerFrequencyNested p r →
      Disjoint r.time.carrier Q.time.carrier)
    (hDisj : ∀ p ∈ T, {r : Tile | r ∈ T ∧ lowerFrequencyNested p r}.PairwiseDisjoint
      (fun r => r.time.carrier))
    {A : ℝ} (hA : 0 ≤ A)
    (hGram : ∀ p r : Tile, r.length ≤ p.length →
      ‖coefficient φ (packet φ p) r‖ ≤ A * Real.sqrt (r.length / p.length) *
        (1 + |p.time.center - r.time.center| / p.length) ^ (-4 : ℝ)) :
    (∑ p ∈ U, ∑ r ∈ T.filter (fun r => lowerFrequencyNested p r),
      weightedGram φ (coefficient φ f) p r) ≤
        (A * (256 * forestWeightMass ^ 2)) * size P φ f ^ 2 * Q.length := by
  let B := A * size P φ f ^ 2
  have hB : 0 ≤ B := mul_nonneg hA (sq_nonneg _)
  have hBound (p : Tile) (hp : p ∈ U) :
      (∑ r ∈ T.filter (fun r => lowerFrequencyNested p r), weightedGram φ (coefficient φ f) p r)
        ≤ (B * 16) * ∫ x in Q.time.carrierᶜ, forestWeight 4 p.length p.time.center x := by
    let S := T.filter (fun r => lowerFrequencyNested p r)
    have hh (r : Tile) (hr : r ∈ S) : r ∈ T ∧ lowerFrequencyNested p r :=
      Finset.mem_filter.mp hr
    have hSub (r : Tile) (hr : r ∈ S) : r.time.carrier ⊆ Q.time.carrierᶜ :=
      fun _ hx hqx => Set.disjoint_left.mp (hAway p hp r (hh r hr).1 (hh r hr).2) hx hqx
    have hLen (r : Tile) (hr : r ∈ S) : r.length ≤ p.length :=
      length_le_of_lowerFrequencyNested (hh r hr).2
    have hPair : (↑S : Set Tile).PairwiseDisjoint (fun r => r.time.carrier) :=
      Set.Pairwise.mono (fun r hr => hh r hr) (hDisj p (hUT hp))
    calc
      _ ≤ ∑ r ∈ S, B * (r.length * forestWeight 4 p.length p.time.center r.time.center) :=
        Finset.sum_le_sum fun r hr => weightedGram_nested_le φ P f (hT (hUT hp))
          (hT (hh r hr).1) (hGram p r (hLen r hr))
      _ ≤ B * ((2 : ℝ) ^ (4 : ℕ) *
          ∫ x in Q.time.carrierᶜ, forestWeight 4 p.length p.time.center x) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (sum_forestWeight_samples S Tile.time p.length_pos p.time.center (by decide)
            hSub hLen hPair) hB
      _ = _ := by ring
  calc
    _ ≤ ∑ p ∈ U, (B * 16) * ∫ x in Q.time.carrierᶜ, forestWeight 4 p.length p.time.center x :=
      Finset.sum_le_sum hBound
    _ ≤ (B * 16) * (16 * forestWeightMass ^ 2 * Q.length) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_tree_tails U Q hU) (by positivity)
    _ = _ := by unfold B; ring

private theorem sum_coefficient_sq_le_size_sq (φ : SchwartzMap ℝ ℂ) (f : ℝ → ℂ)
    {P U : Finset Tile} {Q : Tile} (hP : U ⊆ P) (hU : IsUpperTree U Q) :
    (∑ p ∈ U, ‖coefficient φ f p‖ ^ 2) ≤ size P φ f ^ 2 * Q.length := by
  have h := le_size P φ f hP hU
  change Real.sqrt ((∑ p ∈ U, ‖coefficient φ f p‖ ^ 2) / Q.length) ≤ size P φ f at h
  apply (div_le_iff₀ Q.length_pos).mp
  calc
    _ = (Real.sqrt ((∑ p ∈ U, ‖coefficient φ f p‖ ^ 2) / Q.length)) ^ 2 :=
      (Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) Q.length_pos.le)).symm
    _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h _

/-- The size forest energy estimate in the Hilbert-space representation. -/
theorem sizeForestEnergy_L2 (φ : SchwartzMap ℝ ℂ) (hφ : AdmissibleProfile φ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : Finset Tile) (f : ℝ → ℂ)
        (ι : Type*) (J : Finset ι) (U : ι → Finset Tile) (Q : ι → Tile),
        (∀ j ∈ J, U j ⊆ P) →
        (∀ j ∈ J, IsUpperTree (U j) (Q j)) →
        (↑J : Set ι).PairwiseDisjoint U →
        let T := J.biUnion U
        (∀ j ∈ J, ∀ p ∈ U j, ∀ r ∈ T, p.frequency.carrier ⊆ r.frequency.left.carrier →
          Disjoint r.time.carrier (Q j).time.carrier) →
        (∀ p ∈ T, {r : Tile | r ∈ T ∧ p.frequency.carrier ⊆ r.frequency.left.carrier}.PairwiseDisjoint
          (fun r => r.time.carrier)) →
        ‖∑ p ∈ T, coefficient φ f p • packetL2 φ p‖ ^ 2 ≤
          C * size P φ f ^ 2 * ∑ j ∈ J, (Q j).length := by
  obtain ⟨C, hC, hRow⟩ := packet_gram_row φ
  obtain ⟨A, hA, hGram⟩ := packet_gram φ 4 (by norm_num)
  let D := A * (256 * forestWeightMass ^ 2)
  have hD : 0 ≤ D := mul_nonneg hA.le (mul_nonneg (by norm_num) (sq_nonneg _))
  refine ⟨C + 2 * D, add_pos_of_pos_of_nonneg hC (mul_nonneg (by norm_num) hD), ?_⟩
  intro P f ι J U Q hUP hU hdisj T hAway hDisj
  let b := coefficient φ f
  have hUT (j : ι) (hj : j ∈ J) : U j ⊆ T :=
    fun _ hp => Finset.mem_biUnion.mpr ⟨j, hj, hp⟩
  have hT : T ⊆ P := by
    intro p hp
    obtain ⟨j, hj, hp⟩ := Finset.mem_biUnion.mp hp
    exact hUP j hj hp
  have hEnergy :
      (∑ p ∈ T, ‖b p‖ ^ 2) ≤ size P φ f ^ 2 * ∑ j ∈ J, (Q j).length := by
    rw [Finset.sum_biUnion hdisj, Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj => sum_coefficient_sq_le_size_sq φ f (hUP j hj) (hU j hj)
  have hNested :
      (∑ p ∈ T, ∑ r ∈ T.filter (fun r => lowerFrequencyNested p r), weightedGram φ b p r) ≤
        D * size P φ f ^ 2 * ∑ j ∈ J, (Q j).length := by
    rw [Finset.sum_biUnion hdisj, Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj =>
      sum_weightedGram_nested_tree φ P T (U j) (Q j) f hT (hUT j hj) (hU j hj) (hAway j hj)
        hDisj hA.le hGram
  calc
    _ ≤ ∑ p ∈ T, ∑ r ∈ T, weightedGram φ b p r := norm_synthesis_sq_le_sum_weightedGram φ b T
    _ ≤ (∑ p ∈ T, ∑ r ∈ T.filter (fun r => r.frequency = p.frequency), weightedGram φ b p r) +
        2 * (∑ p ∈ T, ∑ r ∈ T.filter (fun r => lowerFrequencyNested p r), weightedGram φ b p r) :=
      sum_weightedGram_split φ hφ b T
    _ ≤ C * (∑ p ∈ T, ‖b p‖ ^ 2) +
        2 * (D * size P φ f ^ 2 * ∑ j ∈ J, (Q j).length) :=
      add_le_add (sum_weightedGram_same_frequency φ b T (hRow T))
        (mul_le_mul_of_nonneg_left hNested (by norm_num))
    _ ≤ C * (size P φ f ^ 2 * ∑ j ∈ J, (Q j).length) +
        2 * (D * size P φ f ^ 2 * ∑ j ∈ J, (Q j).length) :=
      add_le_add (mul_le_mul_of_nonneg_left hEnergy hC.le) le_rfl
    _ = _ := by ring

theorem sizeForestEnergy : Specs.FourierAN06.TimeFrequency.SizeForestEnergy := by
  intro φ hφ
  obtain ⟨C, hC, hBound⟩ := sizeForestEnergy_L2 φ hφ
  refine ⟨C, hC, ?_⟩
  intro P f _hf ι J U Q hUP hU hdisj T hAway hDisj
  let W : SchwartzMap ℝ ℂ := ∑ p ∈ T, coefficient φ f p • packetSchwartz φ p
  have hW : (W : ℝ → ℂ) = fun x => ∑ p ∈ T, coefficient φ f p * packet φ p x := by
    funext x
    simp [W, smul_eq_mul]
  have hL2 : W.toLp 2 volume = ∑ p ∈ T, coefficient φ f p • packetL2 φ p := by
    change SchwartzMap.toLpCLM ℂ ℂ 2 volume W = _
    simp [W, map_sum, packetL2]
  rw [← hW, ← SchwartzMap.norm_toLp, hL2]
  exact hBound P f ι J U Q hUP hU hdisj hAway hDisj

end

end FourierAN06.TimeFrequency
