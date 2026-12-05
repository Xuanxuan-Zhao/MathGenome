import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.TimeFrequency.Tiles
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.TimeFrequency.MassStopping
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Preorder.Finite

/-! The density stopping estimate for finite tile collections. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace FourierAN06.TimeFrequency

noncomputable section

namespace DyadicInterval

/-- Of two intersecting dyadic intervals, the shorter lies in the longer. -/
theorem carrier_subset_of_length_le_of_inter {I J : DyadicInterval}
    (hlen : I.length ≤ J.length) (hi : (I.carrier ∩ J.carrier).Nonempty) :
    I.carrier ⊆ J.carrier := by
  let G := AN06.Geometry.standardDyadicGrid 1
  have hG := AN06.Geometry.standard_isDyadicGrid 1
  have hlevel : G.level (dyadicIndexEquiv I) ≤ G.level (dyadicIndexEquiv J) := by
    change I.1 ≤ J.1
    exact (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlen
  obtain ⟨x, hxI, hxJ⟩ := hi
  have hi' : (AN06.Geometry.dyadicBox (G.cube (dyadicIndexEquiv I)) ∩
      AN06.Geometry.dyadicBox (G.cube (dyadicIndexEquiv J))).Nonempty := by
    refine ⟨lineCoord.symm x, ?_, ?_⟩
    · rw [← carrier_preimage]
      simpa only [mem_preimage, MeasurableEquiv.apply_symm_apply] using hxI
    · rw [← carrier_preimage]
      simpa only [mem_preimage, MeasurableEquiv.apply_symm_apply] using hxJ
  have hancestor := AN06.Geometry.dyadicAncestor_of_inter G hG _ _ hlevel hi'
  have hsub := (AN06.Geometry.dyadicAncestor_spec G hG (dyadicIndexEquiv I)
    (G.level (dyadicIndexEquiv J) - G.level (dyadicIndexEquiv I)).toNat).2
  rw [hancestor, ← carrier_preimage, ← carrier_preimage] at hsub
  intro y hy
  simpa only [mem_preimage, MeasurableEquiv.apply_symm_apply] using
    hsub (a := lineCoord.symm y) (by simpa using hy)

private theorem dist_center_le_length {I : DyadicInterval} {x : ℝ} (hx : x ∈ I.carrier) :
    dist x I.center ≤ I.length := by
  have hlo : I.center - I.lower = I.length / 2 := by
    change ((I.2 : ℝ) + 1 / 2) * I.length - (I.2 : ℝ) * I.length = _
    ring
  have hhi := I.upper_sub_lower
  change I.lower ≤ x ∧ x < I.upper at hx
  have hl := I.length_pos
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [hx.1, hx.2]

end DyadicInterval

namespace Tile

private theorem frequency_length_le {P Q : Tile} (h : P.length ≤ Q.length) :
    Q.frequency.length ≤ P.frequency.length := by
  have hexp := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h
  apply (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr
  exact neg_le_neg hexp

/-- Intersecting time and frequency intervals give the tile order in the direction of time length. -/
theorem le_of_length_le_of_inter {P Q : Tile} (h : P.length ≤ Q.length)
    (ht : (P.time.carrier ∩ Q.time.carrier).Nonempty)
    (hf : (P.frequency.carrier ∩ Q.frequency.carrier).Nonempty) : P ≤ Q :=
  ⟨DyadicInterval.carrier_subset_of_length_le_of_inter h ht,
    DyadicInterval.carrier_subset_of_length_le_of_inter (frequency_length_le h)
      (by rwa [inter_comm])⟩

end Tile

private def dilatedTime (r : ℝ) (Q : Tile) : Set ℝ :=
  Metric.closedBall Q.time.center (r * Q.length)

private def dilatedRectangle (r : ℝ) (Q : Tile) : Set (ℝ × ℝ) :=
  dilatedTime r Q ×ˢ Q.frequency.carrier

private def densityEvent (F : Set ℝ) (N : ℝ → ℝ) (r : ℝ) (Q : Tile) : Set ℝ :=
  (F ∩ N ⁻¹' Q.frequency.carrier) ∩ dilatedTime r Q

private theorem measurableSet_densityEvent {F : Set ℝ} {N : ℝ → ℝ}
    (hF : MeasurableSet F) (hN : Measurable N) (r : ℝ) (Q : Tile) :
    MeasurableSet (densityEvent F N r Q) :=
  (hF.inter (hN Q.frequency.measurableSet_carrier)).inter Metric.isClosed_closedBall.measurableSet

private theorem densityEvent_subset {F : Set ℝ} {N : ℝ → ℝ} {r : ℝ} {Q : Tile} :
    densityEvent F N r Q ⊆ F :=
  fun _ hx => hx.1.1

private theorem sum_length_le_of_disjoint {S : Finset Tile} {A : Set ℝ}
    (hdisj : (↑S : Set Tile).PairwiseDisjoint fun Q => Q.time.carrier)
    (hsub : ∀ Q ∈ S, Q.time.carrier ⊆ A) (hA : volume A ≠ ∞) :
    (∑ Q ∈ S, Q.length) ≤ volume.real A := by
  have hu : (⋃ Q ∈ S, Q.time.carrier) ⊆ A := by
    simpa only [iUnion_subset_iff] using hsub
  have hvol := measureReal_biUnion_finset (μ := volume) hdisj
    (fun Q _ => Q.time.measurableSet_carrier)
    (fun Q _ => Q.time.volume_carrier ▸ ENNReal.ofReal_ne_top)
  have hc (Q : Tile) : volume.real Q.time.carrier = Q.length := by
    rw [measureReal_def, Q.time.volume_carrier, ENNReal.toReal_ofReal Q.time.length_pos.le]
    rfl
  simp only [hc] at hvol
  exact hvol ▸ measureReal_mono hu hA

private theorem frequency_subset_of_rectangle_inter {P Q : Tile} {r : ℝ}
    (hlen : P.length ≤ Q.length)
    (hi : (dilatedRectangle r P ∩ dilatedRectangle r Q).Nonempty) :
    Q.frequency.carrier ⊆ P.frequency.carrier := by
  obtain ⟨x, hxP, hxQ⟩ := hi
  exact DyadicInterval.carrier_subset_of_length_le_of_inter (Tile.frequency_length_le hlen)
    ⟨x.2, hxQ.2, hxP.2⟩

private theorem time_subset_of_rectangle_inter {P Q : Tile} {r : ℝ} (hr : 1 ≤ r)
    (hlen : P.length ≤ Q.length)
    (hi : (dilatedRectangle r P ∩ dilatedRectangle r Q).Nonempty) :
    P.time.carrier ⊆ dilatedTime (3 * r) Q := by
  obtain ⟨x, hxP, hxQ⟩ := hi
  have hP : dist x.1 P.time.center ≤ r * P.length := hxP.1
  have hQ : dist x.1 Q.time.center ≤ r * Q.length := hxQ.1
  have hr' : 0 ≤ r := by linarith
  have hmul := mul_le_mul_of_nonneg_left hlen hr'
  intro y hy
  change dist y Q.time.center ≤ (3 * r) * Q.length
  have hyP := DyadicInterval.dist_center_le_length hy
  have hlen' : P.length ≤ r * P.length := le_mul_of_one_le_left P.length_pos.le hr
  calc
    dist y Q.time.center ≤ dist y P.time.center + dist P.time.center Q.time.center :=
      dist_triangle _ _ _
    _ ≤ P.length + (dist P.time.center x.1 + dist x.1 Q.time.center) :=
      add_le_add hyP (dist_triangle _ _ _)
    _ ≤ (3 * r) * Q.length := by
      rw [dist_comm P.time.center x.1]
      linarith

private theorem not_disjoint_own_rectangle (Q : Tile) {r : ℝ} (hr : 1 ≤ r) :
    ¬ Disjoint (dilatedRectangle r Q) (dilatedRectangle r Q) := by
  have hc : Q.time.center ∈ dilatedTime r Q := by
    have : 0 ≤ r * Q.length := mul_nonneg (by linarith) Q.length_pos.le
    simpa [dilatedTime] using this
  have hf : Q.frequency.lower ∈ Q.frequency.carrier := ⟨le_rfl, Q.frequency.lower_lt_upper⟩
  exact not_disjoint_iff_nonempty_inter.mpr ⟨(Q.time.center, Q.frequency.lower), ⟨hc, hf⟩, ⟨hc, hf⟩⟩

/-- At one dilation, select disjoint rectangles by repeatedly taking a longest remaining tile.
All time intervals discarded in one step are disjoint and lie in a fixed dilation of the
selected time interval. -/
private theorem exists_disjoint_dilated_rectangles (S : Finset Tile) {r : ℝ} (hr : 1 ≤ r)
    (hS : (↑S : Set Tile).Pairwise fun P Q => ¬ P ≤ Q) :
    ∃ K ⊆ S, (↑K : Set Tile).PairwiseDisjoint (dilatedRectangle r) ∧
      (∑ Q ∈ S, Q.length) ≤ (6 * r) * (∑ Q ∈ K, Q.length) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain rfl | hne := S.eq_empty_or_nonempty
    · exact ⟨∅, Finset.Subset.rfl, by simp, by simp⟩
    obtain ⟨R, hRS, hmax⟩ := S.exists_max_image Tile.length hne
    let near (Q : Tile) := ¬ Disjoint (dilatedRectangle r Q) (dilatedRectangle r R)
    let A := S.filter near
    let B := S.filter fun Q => ¬ near Q
    have hAS : A ⊆ S := Finset.filter_subset _ _
    have hBS : B ⊆ S := Finset.filter_subset _ _
    have hRA : R ∈ A :=
      Finset.mem_filter.mpr ⟨hRS, not_disjoint_own_rectangle R hr⟩
    have hRB : R ∉ B := fun hR => (Finset.mem_filter.mp hR).2 (Finset.mem_filter.mp hRA).2
    have hsB : B ⊂ S := (Finset.ssubset_iff_subset_ne).mpr
      ⟨hBS, fun h => hRB (h ▸ hRS)⟩
    obtain ⟨K, hKB, hKdis, hKlen⟩ := ih B hsB (hS.mono hBS)
    have hRnotK : R ∉ K := fun h => hRB (hKB h)
    have hK' : (↑(insert R K) : Set Tile).PairwiseDisjoint (dilatedRectangle r) := by
      rw [Finset.coe_insert]
      refine hKdis.insert_of_notMem hRnotK ?_
      intro Q hQ
      exact (not_not.mp (Finset.mem_filter.mp (hKB hQ)).2).symm
    refine ⟨insert R K, Finset.insert_subset hRS (hKB.trans hBS), hK', ?_⟩
    have hinter (Q : Tile) (hQ : Q ∈ A) :
        (dilatedRectangle r Q ∩ dilatedRectangle r R).Nonempty :=
      not_disjoint_iff_nonempty_inter.mp (Finset.mem_filter.mp hQ).2
    have hfreq (Q : Tile) (hQ : Q ∈ A) : R.frequency.carrier ⊆ Q.frequency.carrier :=
      frequency_subset_of_rectangle_inter (hmax Q (hAS hQ)) (hinter Q hQ)
    have hAdis : (↑A : Set Tile).PairwiseDisjoint fun Q => Q.time.carrier := by
      intro P hP Q hQ hne
      by_contra hc
      have ht := not_disjoint_iff_nonempty_inter.mp hc
      have hf : (P.frequency.carrier ∩ Q.frequency.carrier).Nonempty := by
        have hx : R.frequency.lower ∈ R.frequency.carrier := ⟨le_rfl, R.frequency.lower_lt_upper⟩
        exact ⟨_, hfreq P hP hx, hfreq Q hQ hx⟩
      rcases le_total P.length Q.length with h | h
      · exact hS (hAS hP) (hAS hQ) hne (Tile.le_of_length_le_of_inter h ht hf)
      · exact hS (hAS hQ) (hAS hP) hne.symm
          (Tile.le_of_length_le_of_inter h (by rwa [inter_comm]) (by rwa [inter_comm]))
    have hvol : volume (dilatedTime (3 * r) R) = ENNReal.ofReal ((6 * r) * R.length) := by
      rw [dilatedTime, Real.volume_closedBall]
      congr 1
      ring
    have hAlen := sum_length_le_of_disjoint hAdis
      (fun Q hQ => time_subset_of_rectangle_inter hr (hmax Q (hAS hQ)) (hinter Q hQ))
      (hvol ▸ ENNReal.ofReal_ne_top)
    have hr' : 0 ≤ r := by linarith
    rw [measureReal_def, hvol, ENNReal.toReal_ofReal (show 0 ≤ (6 * r) * R.length by
      exact mul_nonneg (mul_nonneg (by norm_num) hr') R.length_pos.le)] at hAlen
    have hAB : A ∪ B = S := Finset.filter_union_filter_not_eq near S
    have hABdis : Disjoint A B := Finset.disjoint_filter_filter_not _ _ _
    rw [← hAB, Finset.sum_union hABdis, Finset.sum_insert hRnotK, mul_add]
    exact add_le_add hAlen hKlen

private theorem packing_at_dilation (S : Finset Tile) {F : Set ℝ} {N : ℝ → ℝ}
    (hF : MeasurableSet F) (hFfin : volume F < ∞) (hN : Measurable N)
    {δ r : ℝ} (hδ : 0 < δ) (hr : 1 ≤ r)
    (hS : (↑S : Set Tile).Pairwise fun P Q => ¬ P ≤ Q)
    (hmass : ∀ Q ∈ S, δ * r ^ 2 / 16 * Q.length ≤ volume.real (densityEvent F N r Q)) :
    (∑ Q ∈ S, Q.length) ≤ 96 * volume.real F / δ / r := by
  obtain ⟨K, hKS, hKdis, hlen⟩ := exists_disjoint_dilated_rectangles S hr hS
  have hedis : (↑K : Set Tile).PairwiseDisjoint (densityEvent F N r) := by
    intro P hP Q hQ hne
    refine Set.disjoint_left.mpr fun x hxP hxQ => ?_
    have hxP' : (x, N x) ∈ dilatedRectangle r P := ⟨hxP.2, hxP.1.2⟩
    have hxQ' : (x, N x) ∈ dilatedRectangle r Q := ⟨hxQ.2, hxQ.1.2⟩
    exact Set.disjoint_left.mp (hKdis hP hQ hne) hxP' hxQ'
  have hsub : (⋃ Q ∈ K, densityEvent F N r Q) ⊆ F := by
    exact iUnion_subset fun _ => iUnion_subset fun _ => densityEvent_subset
  have hKmass : (∑ Q ∈ K, volume.real (densityEvent F N r Q)) ≤ volume.real F := by
    rw [← measureReal_biUnion_finset hedis (fun Q _ => measurableSet_densityEvent hF hN r Q)
      (fun _ _ => ((measure_mono densityEvent_subset).trans_lt hFfin).ne)]
    exact measureReal_mono hsub hFfin.ne
  have hfactor : δ * r ^ 2 / 16 * (∑ Q ∈ K, Q.length) ≤ volume.real F := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun Q hQ => hmass Q (hKS hQ)).trans hKmass
  have hrpos : 0 < r := by linarith
  calc
    (∑ Q ∈ S, Q.length) ≤ (6 * r) * (∑ Q ∈ K, Q.length) := hlen
    _ = (96 / δ / r) * (δ * r ^ 2 / 16 * (∑ Q ∈ K, Q.length)) := by
      field_simp
      ring
    _ ≤ (96 / δ / r) * volume.real F := by gcongr
    _ = 96 * volume.real F / δ / r := by ring

private theorem exists_dilation_bound (Q : Tile) (x : ℝ) :
    ∃ k : ℕ, x ∈ dilatedTime ((2 : ℝ) ^ k) Q ∧
      chi Q.time x ≤ 8 / (Q.length * ((2 : ℝ) ^ k) ^ 3) := by
  let t := |x - Q.time.center| / Q.length
  have hl := Q.length_pos
  have ht : 0 ≤ t := div_nonneg (abs_nonneg _) hl.le
  have hex : ∃ k : ℕ, t ≤ (2 : ℝ) ^ k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt t (by norm_num : (1 : ℝ) < 2)
    exact ⟨k, hk.le⟩
  let k := Nat.find hex
  have hk : t ≤ (2 : ℝ) ^ k := Nat.find_spec hex
  have hr : (2 : ℝ) ^ k ≤ 2 * (1 + t) := by
    cases h : k with
    | zero => rw [pow_zero]; linarith
    | succ j =>
      have hj : j < Nat.find hex := by change j < k; omega
      have hj' : (2 : ℝ) ^ j < t := lt_of_not_ge (Nat.find_min hex hj)
      rw [pow_succ]
      linarith
  have hb : 1 ≤ 1 + t := by linarith
  have hpow : ((2 : ℝ) ^ k) ^ 3 ≤ 8 * (1 + t) ^ 10 := calc
    _ ≤ (2 * (1 + t)) ^ 3 := pow_le_pow_left₀ (by positivity) hr _
    _ = 8 * (1 + t) ^ 3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (by norm_num)) (by norm_num)
  refine ⟨k, ?_, ?_⟩
  · change dist x Q.time.center ≤ _
    rw [Real.dist_eq]
    exact (div_le_iff₀ hl).mp hk
  · change Q.length⁻¹ * (1 + t) ^ (-10 : ℤ) ≤ _
    rw [zpow_neg]
    change Q.length⁻¹ * ((1 + t) ^ (10 : ℕ))⁻¹ ≤ _
    rw [← mul_inv, ← one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    calc
      1 * (Q.length * ((2 : ℝ) ^ k) ^ 3) = Q.length * ((2 : ℝ) ^ k) ^ 3 := one_mul _
      _ ≤ Q.length * (8 * (1 + t) ^ 10) := mul_le_mul_of_nonneg_left hpow hl.le
      _ = 8 * (Q.length * (1 + t) ^ 10) := by ring

/-- A tile of density above the threshold has a large frequency-selected subset at one
dyadic dilation of its time interval. -/
private theorem exists_dilation_mass {F : Set ℝ} {N : ℝ → ℝ}
    (hF : MeasurableSet F) (hFfin : volume F < ∞) (hN : Measurable N)
    {δ : ℝ} (hδ : 0 < δ) {Q : Tile} (hQ : δ < densityIntegral F N Q) :
    ∃ k : ℕ, δ * ((2 : ℝ) ^ k) ^ 2 / 16 * Q.length ≤
      volume.real (densityEvent F N ((2 : ℝ) ^ k) Q) := by
  by_contra! hsmall
  apply hQ.not_ge
  let E := F ∩ N ⁻¹' Q.frequency.carrier
  have hE : MeasurableSet E := hF.inter (hN Q.frequency.measurableSet_carrier)
  let A (k : ℕ) := densityEvent F N ((2 : ℝ) ^ k) Q
  let w (k : ℕ) : ℝ := 8 / (Q.length * ((2 : ℝ) ^ k) ^ 3)
  let g (k : ℕ) := (A k).indicator (fun _ => ENNReal.ofReal (w k))
  have hlen := Q.length_pos
  have hw (k : ℕ) : 0 ≤ w k := by dsimp [w]; positivity
  have hm (k : ℕ) : MeasurableSet (A k) :=
    measurableSet_densityEvent hF hN _ _
  have hfin (k : ℕ) : volume (A k) ≠ ∞ := ((measure_mono densityEvent_subset).trans_lt hFfin).ne
  -- The least dilation containing x supplies one summand that dominates its weight.
  have hpoint (x : ℝ) : E.indicator (fun y => ENNReal.ofReal (chi Q.time y)) x ≤
      ∑' k, g k x := by
    by_cases hx : x ∈ E
    · obtain ⟨k, hmem, hchi⟩ := exists_dilation_bound Q x
      have hAx : x ∈ A k := ⟨hx, hmem⟩
      rw [indicator_of_mem hx]
      calc
        ENNReal.ofReal (chi Q.time x) ≤ g k x := by
          change ENNReal.ofReal (chi Q.time x) ≤
            (A k).indicator (fun _ => ENNReal.ofReal (w k)) x
          rw [indicator_of_mem hAx]
          exact ENNReal.ofReal_le_ofReal hchi
        _ ≤ ∑' j, g j x := ENNReal.le_tsum (f := fun j => g j x) k
    · simp [indicator_of_notMem hx]
  have hterm (k : ℕ) : (∫⁻ x, g k x) ≤ ENNReal.ofReal (δ / 2 / (2 : ℝ) ^ k) := by
    have hsmall' : volume.real (A k) ≤ δ * ((2 : ℝ) ^ k) ^ 2 / 16 * Q.length := (hsmall k).le
    have heq : w k * (δ * ((2 : ℝ) ^ k) ^ 2 / 16 * Q.length) = δ / 2 / (2 : ℝ) ^ k := by
      have hp : (0 : ℝ) < 2 ^ k := by positivity
      dsimp [w]
      field_simp
      ring
    calc
      (∫⁻ x, g k x) = ENNReal.ofReal (w k) * volume (A k) := lintegral_indicator_const (hm k) _
      _ = ENNReal.ofReal (w k * volume.real (A k)) := by
        rw [ENNReal.ofReal_mul (hw k), measureReal_def, ENNReal.ofReal_toReal (hfin k)]
      _ ≤ ENNReal.ofReal (w k * (δ * ((2 : ℝ) ^ k) ^ 2 / 16 * Q.length)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsmall' (hw k))
      _ = _ := by rw [heq]
  have hbound : (∫⁻ x in E, ENNReal.ofReal (chi Q.time x)) ≤ ENNReal.ofReal δ := calc
    _ = ∫⁻ x, E.indicator (fun y => ENNReal.ofReal (chi Q.time y)) x :=
      (lintegral_indicator hE _).symm
    _ ≤ ∫⁻ x, ∑' k, g k x := lintegral_mono hpoint
    _ = ∑' k, ∫⁻ x, g k x :=
      lintegral_tsum fun k => (measurable_const.indicator (hm k)).aemeasurable
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (δ / 2 / (2 : ℝ) ^ k) := ENNReal.tsum_le_tsum hterm
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
        (summable_geometric_two' δ), tsum_geometric_two']
  change (∫ x in E, chi Q.time x) ≤ δ
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (chi_nonneg Q.time))
    (chi_integrable Q.time).restrict.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq (ENNReal.toReal_ofReal hδ.le)

private theorem sum_length_le_of_density_witnesses (S : Finset Tile) {F : Set ℝ} {N : ℝ → ℝ}
    (hF : MeasurableSet F) (hFfin : volume F < ∞) (hN : Measurable N) {δ : ℝ} (hδ : 0 < δ)
    (hS : (↑S : Set Tile).Pairwise fun P Q => ¬ P ≤ Q)
    (hwitness : ∀ Q ∈ S, δ < densityIntegral F N Q) :
    (∑ Q ∈ S, Q.length) ≤ 192 * (volume F).toReal / δ := by
  classical
  have hex (Q : Tile) : ∃ k : ℕ, Q ∈ S → δ * ((2 : ℝ) ^ k) ^ 2 / 16 * Q.length ≤
      volume.real (densityEvent F N ((2 : ℝ) ^ k) Q) := by
    by_cases hQ : Q ∈ S
    · obtain ⟨k, hk⟩ := exists_dilation_mass hF hFfin hN hδ (hwitness Q hQ)
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h => (hQ h).elim⟩
  choose scale hscale using hex
  let J := Finset.range (S.sup scale + 1)
  have hmapped (Q : Tile) (hQ : Q ∈ S) : scale Q ∈ J :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hQ))
  let A := 192 * volume.real F / δ
  have hv : 0 ≤ volume.real F := ENNReal.toReal_nonneg
  have hA : 0 ≤ A := by dsimp [A]; positivity
  calc
    (∑ Q ∈ S, Q.length) = ∑ k ∈ J, ∑ Q ∈ S.filter (fun Q => scale Q = k), Q.length :=
      (Finset.sum_fiberwise_of_maps_to hmapped Tile.length).symm
    _ ≤ ∑ k ∈ J, A / 2 / (2 : ℝ) ^ k := by
      apply Finset.sum_le_sum
      intro k _
      have hsk : S.filter (fun Q => scale Q = k) ⊆ S := Finset.filter_subset _ _
      calc
        (∑ Q ∈ S.filter (fun Q => scale Q = k), Q.length) ≤
            96 * volume.real F / δ / (2 : ℝ) ^ k := by
          refine packing_at_dilation _ hF hFfin hN hδ
            (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (hS.mono hsk) ?_
          intro Q hQ
          have h := hscale Q (hsk hQ)
          rwa [(Finset.mem_filter.mp hQ).2] at h
        _ = A / 2 / (2 : ℝ) ^ k := by dsimp [A]; ring
    _ ≤ ∑' k : ℕ, A / 2 / (2 : ℝ) ^ k :=
      (summable_geometric_two' A).sum_le_tsum J (fun _ _ => by positivity)
    _ = A := tsum_geometric_two' A

/-- The mass stopping part of AN06-C01-07 for the shared time-frequency tiles. -/
theorem mass_stopping :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : Finset Tile) (F : Set ℝ) (N : ℝ → ℝ),
        MeasurableSet F → volume F < ∞ → Measurable N →
        ∀ δ : ℝ, 0 < δ →
          ∃ (tops : Finset Tile) (trees : Tile → Finset Tile),
            (∀ Q ∈ tops, trees Q ⊆ P ∧ IsTree (trees Q) Q) ∧
            density (P \ tops.biUnion trees) F N ≤ δ ∧
            (∑ Q ∈ tops, Q.length) ≤ C * (volume F).toReal / δ := by
  classical
  refine ⟨192, by norm_num, ?_⟩
  intro P F N hF hFfin hN δ hδ
  let bad (R : Tile) := ∃ Q : Tile, R ≤ Q ∧ δ < densityIntegral F N Q
  have hex (R : Tile) : ∃ Q : Tile, bad R → R ≤ Q ∧ δ < densityIntegral F N Q := by
    by_cases hR : bad R
    · obtain ⟨Q, hQ⟩ := hR
      exact ⟨Q, fun _ => hQ⟩
    · exact ⟨R, fun h => (hR h).elim⟩
  choose witness hwitness using hex
  -- Select witnesses from the finite bad subcollection, then keep their maximal elements.
  let W := (P.filter bad).image witness
  let tops := W.filter (fun Q => Maximal (· ∈ W) Q)
  let trees (Q : Tile) := P.filter (· ≤ Q)
  have hmax (Q : Tile) (hQ : Q ∈ tops) : Maximal (· ∈ W) Q := (Finset.mem_filter.mp hQ).2
  have hdisj : (↑tops : Set Tile).Pairwise fun R Q => ¬ R ≤ Q := by
    intro R hR Q hQ hne hRQ
    exact hne (le_antisymm hRQ ((hmax R hR).2 (hmax Q hQ).1 hRQ))
  refine ⟨tops, trees, fun Q _ => ⟨Finset.filter_subset _ _, ?_⟩, ?_, ?_⟩
  · intro R hR
    exact (Finset.mem_filter.mp hR).2
  · apply density_le _ _ _ hδ.le
    intro R hR Q hRQ
    by_contra! hgt
    have hbad : bad R := ⟨Q, hRQ, hgt⟩
    obtain ⟨hRP, hRnot⟩ := Finset.mem_sdiff.mp hR
    have hW : witness R ∈ W := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hRP, hbad⟩)
    obtain ⟨T, hRT, hT⟩ := W.exists_le_maximal hW
    exact hRnot (Finset.mem_biUnion.mpr ⟨T, Finset.mem_filter.mpr ⟨hT.1, hT⟩,
      Finset.mem_filter.mpr ⟨hRP, (hwitness R hbad).1.trans hRT⟩⟩)
  · refine sum_length_le_of_density_witnesses tops hF hFfin hN hδ hdisj ?_
    intro Q hQ
    obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp (hmax Q hQ).1
    exact (hwitness R (Finset.mem_filter.mp hR).2).2

end

end FourierAN06.TimeFrequency
