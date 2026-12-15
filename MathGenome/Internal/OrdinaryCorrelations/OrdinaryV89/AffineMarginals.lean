import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineMarginals
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineRecords
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApResidueLaws
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.SpecificLimits.Basic

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal BoundedContinuousFunction

namespace OrdinaryV89.AffineMarginals

open AffineRecords AffineMarginalsSpec

noncomputable section

private theorem continuous_compactTime : Continuous compactTime := by
  apply Continuous.subtype_mk
  have hc : Continuous (fun x : ℝ => (Real.toNNReal x : ℝ)) :=
    by simpa [Real.coe_toNNReal'] using (continuous_id.max continuous_const : Continuous (fun x : ℝ => max x 0))
  exact hc.div (continuous_const.add hc) (fun x => by positivity)

private theorem compactTime_inj_pos {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : compactTime x = compactTime y) : x = y := by
  have h' := congrArg Subtype.val h
  change (Real.toNNReal x : ℝ) / (1 + Real.toNNReal x) =
    (Real.toNNReal y : ℝ) / (1 + Real.toNNReal y) at h'
  rw [Real.coe_toNNReal x hx, Real.coe_toNNReal y hy] at h'
  have he := (div_eq_div_iff (by positivity) (by positivity)).mp h'
  linarith only [he]

theorem timeAtomless : timeAtomlessStatement := by
  intro t ht x
  rw [timeLaw, Measure.map_apply continuous_compactTime.measurable (measurableSet_singleton x)]
  rw [cond_apply measurableSet_Ioc]
  have hs : (Ioc 0 t ∩ compactTime ⁻¹' {x}).Subsingleton := by
    intro a ha b hb
    exact compactTime_inj_pos ha.1.1.le hb.1.1.le
      ((mem_singleton_iff.mp ha.2).trans (mem_singleton_iff.mp hb.2).symm)
  rw [hs.countable.measure_zero volume, mul_zero]

/-- Inverting the compactification recovers normalized Lebesgue measure on the
original prefix interval. -/
theorem timeLaw_map_realTime (t : ℝ) :
    (timeLaw t).map (fun x : unitInterval => (x : ℝ) / (1 - (x : ℝ))) =
      ProbabilityTheory.cond (volume : Measure ℝ) (Ioc 0 t) := by
  have hm : Measurable (fun x : unitInterval => (x : ℝ) / (1 - (x : ℝ))) :=
    measurable_subtype_coe.div (measurable_const.sub measurable_subtype_coe)
  rw [timeLaw, Measure.map_map hm continuous_compactTime.measurable]
  refine (Measure.map_congr ?_).trans (Measure.map_id)
  change _ =ᵐ[ProbabilityTheory.cond (volume : Measure ℝ) (Ioc 0 t)] id
  apply ae_cond_of_forall_mem measurableSet_Ioc
  intro u hu
  have hu₀ : 0 ≤ u := hu.1.le
  change (Real.toNNReal u : ℝ) / (1 + Real.toNNReal u) /
    (1 - (Real.toNNReal u : ℝ) / (1 + Real.toNNReal u)) = u
  rw [Real.coe_toNNReal u hu₀]
  have h₁ : (1 + u) ≠ 0 := by positivity
  have h₂ : 1 - u / (1 + u) = (1 + u)⁻¹ := by field_simp; ring
  rw [h₂, div_inv_eq_mul, div_mul_cancel₀ _ h₁]

private theorem floor_rat_residue (q : ℕ) (hq : 0 < q) (v : ℕ)
    (x : ℝ) (hx : 0 ≤ x) :
    ⌊((⌊x⌋₊ : ℚ) - v) / q⌋ = ⌊(x - v) / (q : ℝ)⌋ := by
  apply le_antisymm
  · apply Int.le_floor.mpr
    apply (le_div_iff₀ (by exact_mod_cast hq)).mpr
    have h := Int.floor_le (((⌊x⌋₊ : ℚ) - v) / q)
    have hh := (le_div_iff₀ (by exact_mod_cast hq)).mp h
    have hh' : (⌊((⌊x⌋₊ : ℚ) - v) / q⌋ : ℝ) * q ≤ (⌊x⌋₊ : ℝ) - v := by
      exact_mod_cast hh
    linarith [Nat.floor_le hx]
  · apply Int.le_floor.mpr
    apply (le_div_iff₀ (by exact_mod_cast hq)).mpr
    have h := (le_div_iff₀ (by exact_mod_cast hq)).mp (Int.floor_le ((x - v) / (q : ℝ)))
    have hh : ((⌊(x - v) / (q : ℝ)⌋ * (q : ℤ) + (v : ℤ) : ℤ) : ℝ) ≤ x := by
      push_cast
      linarith
    have hh' := Int.le_floor.mpr hh
    rw [← Int.natCast_floor_eq_floor hx] at hh'
    have hh'' : (⌊(x - v) / (q : ℝ)⌋ : ℚ) * q + v ≤ (⌊x⌋₊ : ℚ) := by
      exact_mod_cast hh'
    linarith

private theorem card_residue_interval (q : ℕ) [NeZero q] (r : ZMod q)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    ((Finset.filter (fun n : ℕ => (n : ZMod q) = r)
      (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊)).card : ℝ) =
        (⌊(b - r.val) / (q : ℝ)⌋ : ℝ) - (⌊(a - r.val) / (q : ℝ)⌋ : ℝ) := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have he : ∀ n : ℕ, (n : ZMod q) = r ↔ n ≡ r.val [MOD q] := by
    intro n
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  simp only [he]
  have h := Nat.Ioc_filter_modEq_card (a := ⌊a⌋₊) (b := ⌊b⌋₊) hq r.val
  have hR : (↑(Finset.filter (fun n : ℕ => n ≡ r.val [MOD q])
      (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊)).card : ℝ) =
      ↑(max (⌊((⌊b⌋₊ : ℚ) - r.val) / q⌋ - ⌊((⌊a⌋₊ : ℚ) - r.val) / q⌋) 0) := by
    exact_mod_cast h
  rw [hR, floor_rat_residue q hq _ b (ha.trans hab), floor_rat_residue q hq _ a ha]
  have hle : ⌊(a - r.val) / (q : ℝ)⌋ ≤ ⌊(b - r.val) / (q : ℝ)⌋ :=
    Int.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right hab _) (by positivity))
  have hm : 0 ≤ ⌊(b - r.val) / (q : ℝ)⌋ - ⌊(a - r.val) / (q : ℝ)⌋ := sub_nonneg.mpr hle
  exact_mod_cast (max_eq_left hm :
    max (⌊(b - r.val) / (q : ℝ)⌋ - ⌊(a - r.val) / (q : ℝ)⌋) 0 = _)

private theorem tendsto_scaled_floor (a c : ℝ) :
    Tendsto (fun N : ℝ => (⌊a * N + c⌋ : ℝ) / N) atTop (𝓝 a) := by
  have hlim (d : ℝ) :
      Tendsto (fun N : ℝ => a + d / N) atTop (𝓝 a) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.add (tendsto_const_nhds.mul
      (tendsto_inv_atTop_zero (𝕜 := ℝ)) : Tendsto (fun N : ℝ => d * N⁻¹) atTop (𝓝 (d * 0)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim (c - 1)) (hlim c)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
    apply (le_div_iff₀ hN).mpr
    rw [add_mul, div_mul_cancel₀ _ hN.ne']
    linarith [Int.lt_floor_add_one (a * N + c)]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
    apply (div_le_iff₀ hN).mpr
    rw [add_mul, div_mul_cancel₀ _ hN.ne']
    linarith [Int.floor_le (a * N + c)]

private def cutoff (t b : ℝ) : ℝ :=
  if b ≤ 0 then 0 else if 1 ≤ b then t else min t (b / (1 - b))

private lemma cutoff_mem {t : ℝ} (ht : 0 < t) (b : ℝ) : cutoff t b ∈ Icc 0 t := by
  unfold cutoff
  split_ifs with h₀ h₁
  · exact ⟨le_rfl, ht.le⟩
  · exact ⟨ht.le, le_rfl⟩
  · exact ⟨le_min ht.le (div_nonneg (by linarith) (by linarith)), min_le_left ..⟩

private lemma compactTime_le_iff {t u : ℝ} (hu : u ∈ Ioc 0 t) (b : ℝ) :
    (compactTime u : ℝ) ≤ b ↔ u ≤ cutoff t b := by
  have hu₀ : 0 < u := hu.1
  change (Real.toNNReal u : ℝ) / (1 + Real.toNNReal u) ≤ b ↔ _
  rw [Real.coe_toNNReal u hu₀.le, cutoff]
  split_ifs with h₀ h₁
  · exact iff_of_false (not_le.mpr ((lt_of_le_of_lt h₀ (by positivity)))) hu₀.not_ge
  · exact iff_of_true
      (le_trans ((div_le_iff₀ (by positivity)).2 (by linarith)) h₁) hu.2
  · rw [le_min_iff, and_iff_right hu.2, div_le_iff₀ (by positivity),
      le_div_iff₀ (by linarith)]
    constructor <;> intro h <;> linarith only [h]

private lemma cutoff_mono {t : ℝ} (ht : 0 < t) : Monotone (cutoff t) := by
  intro a b hab
  rcases (cutoff_mem ht a).1.eq_or_lt with hz | hz
  · exact hz ▸ (cutoff_mem ht b).1
  · have ha : cutoff t a ∈ Ioc 0 t := ⟨hz, (cutoff_mem ht a).2⟩
    exact (compactTime_le_iff ha b).1 (((compactTime_le_iff ha a).2 le_rfl).trans hab)

private def timeInterval (a b : ℝ) : Set unitInterval :=
  Subtype.val ⁻¹' Ioc a b

private lemma compactTime_mem_interval {u t : ℝ} (hu : u ∈ Ioc 0 t) (a b : ℝ) :
    compactTime u ∈ timeInterval a b ↔ u ∈ Ioc (cutoff t a) (cutoff t b) := by
  change (a < (compactTime u : ℝ) ∧ (compactTime u : ℝ) ≤ b) ↔ _
  rw [mem_Ioc, ← not_le, ← not_le (a := u), compactTime_le_iff hu a, compactTime_le_iff hu b]

private lemma measurable_timeInterval (a b : ℝ) : MeasurableSet (timeInterval a b) :=
  measurable_subtype_coe measurableSet_Ioc

private lemma timeLaw_interval {t a b : ℝ} (ht : 0 < t) (hab : a ≤ b) :
    (timeLaw t).real (timeInterval a b) = (cutoff t b - cutoff t a) / t := by
  rw [measureReal_def, timeLaw, Measure.map_apply continuous_compactTime.measurable
    (measurable_timeInterval _ _), cond_apply measurableSet_Ioc]
  have he : Ioc 0 t ∩ compactTime ⁻¹' timeInterval a b = Ioc (cutoff t a) (cutoff t b) := by
    ext x
    constructor
    · exact fun h => (compactTime_mem_interval h.1 ..).1 h.2
    · intro h
      have hx : x ∈ Ioc 0 t := ⟨lt_of_le_of_lt (cutoff_mem ht a).1 h.1,
        h.2.trans (cutoff_mem ht b).2⟩
      exact ⟨hx, (compactTime_mem_interval hx ..).2 h⟩
  rw [he, Real.volume_Ioc, Real.volume_Ioc, sub_zero, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal ht.le,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (cutoff_mono ht hab))]
  ring

private lemma prefixIndices_eq (x : ℝ) : prefixIndices x = Finset.Ioc 0 ⌊x⌋₊ := by
  ext n
  rw [mem_prefixIndices, Finset.mem_Ioc]
  by_cases hn : 0 < n
  · rw [and_iff_right hn, and_iff_right hn]
    exact (Nat.le_floor_iff' hn.ne').symm
  · simp [hn]

theorem continuous_project (k : ℕ) : Continuous (project (k := k)) :=
  continuous_fst.prodMk (continuous_fst.comp continuous_snd |>.prodMk
    (continuous_fst.comp (continuous_snd.comp continuous_snd)))

private lemma interval_rectangle_mass {k : ℕ} (v : Factors k) {t N a b : ℝ}
    (ht : 0 < t) (hN : 0 < N) (q : ℕ) [NeZero q] (r : ZMod q)
    {C : Set (Phases k)} (hC : MeasurableSet C) :
    ((finiteLaw v N t).map project).real
      (timeInterval a b ×ˢ ((ProfiniteInt.residue q ⁻¹' {r}) ×ˢ C)) =
      ((Finset.filter (fun n : ℕ => (n : ZMod q) = r)
        (Finset.Ioc ⌊4 * cutoff t a * N⌋₊ ⌊4 * cutoff t b * N⌋₊)).card : ℝ) /
        (⌊4 * t * N⌋₊ : ℝ) * (phaseLaw k).real C := by
  classical
  let s := prefixIndices (4 * t * N)
  let d := Finset.filter (fun n : ℕ => (n : ZMod q) = r)
        (Finset.Ioc ⌊4 * cutoff t a * N⌋₊ ⌊4 * cutoff t b * N⌋₊)
  have hd : d ⊆ s := by
    intro n hn
    have hh := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
    dsimp [s]
    rw [prefixIndices_eq, Finset.mem_Ioc]
    exact ⟨lt_of_le_of_lt (Nat.zero_le _) hh.1,
      hh.2.trans (Nat.floor_mono (by gcongr; exact (cutoff_mem ht b).2))⟩
  have hr := (ProfiniteInt.continuous_residue q).measurable (measurableSet_singleton r)
  have hm := (measurable_timeInterval a b).prod (hr.prod hC)
  rw [finiteLaw, measureReal_def, Measure.map_map (continuous_project k).measurable
    (measurable_sample v N), Measure.map_apply
    ((continuous_project k).measurable.comp (measurable_sample v N)) hm]
  let E : Set (ℕ × Phases k) := (project ∘ fun p : ℕ × Phases k => sample v N p.1 p.2)
    ⁻¹' (timeInterval a b ×ˢ ((ProfiniteInt.residue q ⁻¹' {r}) ×ˢ C))
  change (((uniformOn (s : Set ℕ)).prod (phaseLaw k)) E).toReal = _
  have he : (s : Set ℕ) ×ˢ (Set.univ : Set (Phases k)) ∩ E = (d : Set ℕ) ×ˢ C := by
    ext ⟨n, ζ⟩
    have hcut (hn : n ∈ s) : (n : ℝ) / (4 * N) ∈ Ioc 0 t := by
      have hh := (mem_prefixIndices _ _).1 hn
      have hn₀ := hh.1
      exact ⟨by positivity, (div_le_iff₀ (by positivity)).2 (by linarith [hh.2])⟩
    have hsample (hn : n ∈ s) :
        (n, ζ) ∈ E ↔ n ∈ d ∧ ζ ∈ C := by
      change (compactTime ((n : ℝ) / (4 * N)) ∈ timeInterval a b ∧
        ProfiniteInt.residue q (n : ProfiniteInt) = r ∧ ζ ∈ C) ↔ _
      rw [compactTime_mem_interval (hcut hn), Finset.mem_filter, Finset.mem_Ioc, mem_Ioc,
        lt_div_iff₀ (by positivity), div_le_iff₀ (by positivity), map_natCast]
      have ha := (cutoff_mem ht a).1
      have hb := (cutoff_mem ht b).1
      have hna := Nat.le_floor_iff (n := n) (a := (4 * cutoff t a * N : ℝ))
        (by positivity : 0 ≤ 4 * cutoff t a * N)
      have hnb := Nat.le_floor_iff (n := n) (a := (4 * cutoff t b * N : ℝ))
        (by positivity : 0 ≤ 4 * cutoff t b * N)
      have hlt : ⌊4 * cutoff t a * N⌋₊ < n ↔ 4 * cutoff t a * N < (n : ℝ) := by
        simpa only [not_le] using not_congr hna
      rw [hlt, hnb, show cutoff t a * (4 * N) = 4 * cutoff t a * N by ring,
        show cutoff t b * (4 * N) = 4 * cutoff t b * N by ring]
      tauto
    constructor
    · rintro ⟨⟨hn, _⟩, h⟩
      exact (hsample hn).1 h
    · intro h
      exact ⟨⟨hd h.1, mem_univ _⟩, (hsample (hd h.1)).2 h⟩
  have hnull : ((uniformOn (s : Set ℕ)).prod (phaseLaw k))
      (((s : Set ℕ) ×ˢ (Set.univ : Set (Phases k)))ᶜ) = 0 := by
    rw [show ((s : Set ℕ) ×ˢ (Set.univ : Set (Phases k)))ᶜ = (s : Set ℕ)ᶜ ×ˢ
      (Set.univ : Set (Phases k)) from by ext p; simp,
      Measure.prod_prod, uniformOn, cond_apply s.measurableSet]
    simp [Set.inter_compl_self]
  have he' : ((uniformOn (s : Set ℕ)).prod (phaseLaw k)) E =
      ((uniformOn (s : Set ℕ)).prod (phaseLaw k)) ((d : Set ℕ) ×ˢ C) := by
    rw [← he, Set.inter_comm, measure_inter_conull hnull]
  rw [he', Measure.prod_prod, uniformOn_apply_finset, ENNReal.toReal_mul,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    Finset.inter_eq_right.mpr hd]
  dsimp [s, d]
  rw [prefixIndices_eq, Nat.card_Ioc, Nat.sub_zero, measureReal_def]

private lemma tendsto_rectangle_singleton {k : ℕ} (v : Factors k) {t : ℝ} (ht : 0 < t)
    (a b : ℝ) (q : ℕ) [NeZero q] (r : ZMod q) {C : Set (Phases k)}
    (hC : MeasurableSet C) :
    let E := timeInterval a b ×ˢ ((ProfiniteInt.residue q ⁻¹' {r}) ×ˢ C)
    Tendsto (fun N : ℝ => ((finiteLaw v N t).map project).real E) atTop
      (𝓝 ((marginalLaw k t).real E)) := by
  dsimp only
  by_cases hab : a ≤ b
  · have ha := (cutoff_mem ht a).1
    have hb := (cutoff_mem ht b).1
    have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
    have hfour : (4 * t : ℝ) ≠ 0 := by positivity
    have hlim (u : ℝ) :
        Tendsto (fun N : ℝ => (⌊(4 * u * N - r.val) / (q : ℝ)⌋ : ℝ) / N) atTop
          (𝓝 (4 * u / q)) := by
      convert tendsto_scaled_floor (4 * u / q) (-(r.val : ℝ) / q) using 1
      funext N
      congr 2
      ring
    have hden : Tendsto (fun N : ℝ => (⌊4 * t * N⌋₊ : ℝ) / N) atTop (𝓝 (4 * t)) := by
      apply (tendsto_scaled_floor (4 * t) 0).congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
      have he := Int.natCast_floor_eq_floor (show 0 ≤ 4 * t * N by positivity)
      simp only [add_zero]
      exact congrArg (fun z : ℤ => (z : ℝ) / N) he.symm
    have h := (((hlim (cutoff t b)).sub (hlim (cutoff t a))).div hden hfour).mul
      (tendsto_const_nhds (x := (phaseLaw k).real C))
    rw [marginalLaw, measureReal_prod_prod, measureReal_prod_prod,
      timeLaw_interval ht hab]
    have hr : ProfiniteInt.haar.real (ProfiniteInt.residue q ⁻¹' {r}) = (q : ℝ)⁻¹ := by
      rw [measureReal_def, show ProfiniteInt.residue q ⁻¹' {r} =
        {z | ProfiniteInt.residue q z = r} from rfl,
        ProfiniteInt.haar_residue_mass q r, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    rw [hr, show (cutoff t b - cutoff t a) / t * ((q : ℝ)⁻¹ * (phaseLaw k).real C) =
      ((4 * cutoff t b / q - 4 * cutoff t a / q) / (4 * t)) * (phaseLaw k).real C
      from by field_simp]
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
    rw [interval_rectangle_mass v ht hN q r hC,
      card_residue_interval q r _ _ (by positivity)
        (by gcongr; exact cutoff_mono ht hab)]
    dsimp
    rw [← sub_div, div_div_div_cancel_right₀ hN.ne']
  · simp [timeInterval, Ioc_eq_empty (not_lt_of_ge (le_of_not_ge hab))]

theorem marginalLaw_probability (k : ℕ) {t : ℝ} (ht : 0 < t) :
    IsProbabilityMeasure (marginalLaw k t) := by
  let : IsProbabilityMeasure (ProbabilityTheory.cond (volume : Measure ℝ) (Ioc 0 t)) :=
    cond_isProbabilityMeasure_of_finite
      (by rw [Real.volume_Ioc, sub_zero]; exact (ENNReal.ofReal_pos.mpr ht).ne')
      (by simp [Real.volume_Ioc])
  let : IsProbabilityMeasure (timeLaw t) :=
    (Measure.isProbabilityMeasure_map_iff continuous_compactTime.measurable.aemeasurable).2
      inferInstance
  unfold marginalLaw
  infer_instance

private lemma tendsto_rectangle {k : ℕ} (v : Factors k) {t : ℝ} (ht : 0 < t)
    (a b : ℝ) (q : ℕ) [NeZero q] (A : Set (ZMod q)) {C : Set (Phases k)}
    (hC : MeasurableSet C) :
    let E := timeInterval a b ×ˢ ((ProfiniteInt.residue q ⁻¹' A) ×ˢ C)
    Tendsto (fun N : ℝ => ((finiteLaw v N t).map project).real E) atTop
      (𝓝 ((marginalLaw k t).real E)) := by
  classical
  dsimp only
  let s : Finset (ZMod q) := (Set.toFinite A).toFinset
  let f (r : ZMod q) := timeInterval a b ×ˢ ((ProfiniteInt.residue q ⁻¹' {r}) ×ˢ C)
  have he : timeInterval a b ×ˢ ((ProfiniteInt.residue q ⁻¹' A) ×ˢ C) = ⋃ r ∈ s, f r := by
    ext x
    simp [s, f]
  have hd : (↑s : Set (ZMod q)).PairwiseDisjoint f := by
    intro i _ j _ hij
    refine Set.disjoint_left.mpr ?_
    intro x hi hj
    have hi' : ProfiniteInt.residue q x.2.1 = i := hi.2.1
    have hj' : ProfiniteInt.residue q x.2.1 = j := hj.2.1
    exact hij (hi'.symm.trans hj')
  have hm (r : ZMod q) : MeasurableSet (f r) :=
    (measurable_timeInterval a b).prod
      (((ProfiniteInt.continuous_residue q).measurable (measurableSet_singleton r)).prod hC)
  have hlim := tendsto_finsetSum s (fun r _ => tendsto_rectangle_singleton v ht a b q r hC)
  -- Use additivity only for finite measures, including the empty finite prefix.
  let (N : ℝ) : IsFiniteMeasure (uniformOn (↑(prefixIndices (4 * t * N)) : Set ℕ)) := by
    by_cases h : (prefixIndices (4 * t * N)).Nonempty
    · let : IsProbabilityMeasure _ := isProbabilityMeasure_uniformOn (prefixIndices (4 * t * N)).finite_toSet h
      infer_instance
    · have hz : prefixIndices (4 * t * N) = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      rw [hz, Finset.coe_empty, uniformOn_empty_meas]
      infer_instance
  let (N : ℝ) : IsFiniteMeasure (finiteLaw v N t) := by
    unfold finiteLaw
    infer_instance
  let : IsProbabilityMeasure (marginalLaw k t) := marginalLaw_probability k ht
  have hsum (N : ℝ) :
      ((finiteLaw v N t).map project).real (⋃ r ∈ s, f r) =
        ∑ r ∈ s, ((finiteLaw v N t).map project).real (f r) :=
    measureReal_biUnion_finset hd (fun r _ => hm r) (fun r _ => measure_ne_top _ _)
  rw [he, measureReal_biUnion_finset hd (fun r _ => hm r) (fun r _ => measure_ne_top _ _)]
  simpa only [hsum] using hlim

open private residueSets residueSets_pi residueSets_basis from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApResidueLaws

private def timeIntervals : Set (Set unitInterval) := Set.range (fun p : ℝ × ℝ => timeInterval p.1 p.2)

private lemma timeIntervals_pi : IsPiSystem timeIntervals := by
  rintro _ ⟨⟨a,b⟩, rfl⟩ _ ⟨⟨c,d⟩, rfl⟩ _
  refine ⟨(max a c, min b d), ?_⟩
  ext x
  simp only [timeInterval, mem_preimage, mem_inter_iff, mem_Ioc,
    max_lt_iff, le_min_iff]
  tauto

private lemma timeIntervals_nhds {x : unitInterval} {U : Set unitInterval} (hU : U ∈ 𝓝 x) :
    ∃ V ∈ timeIntervals, V ∈ 𝓝 x ∧ V ⊆ U := by
  rw [nhds_subtype, Filter.mem_comap] at hU
  obtain ⟨W, hW, hWU⟩ := hU
  obtain ⟨a, b, ⟨ha, hb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hW
  obtain ⟨c, hc, hcb⟩ := exists_between hb
  refine ⟨timeInterval a c, ⟨(a,c), rfl⟩, ?_, ?_⟩
  · exact continuous_subtype_val.continuousAt (mem_of_superset
      (Ioo_mem_nhds ha hc) (fun y hy => ⟨hy.1, hy.2.le⟩))
  · exact fun y hy => hWU (hab ⟨hy.1, hy.2.trans_lt hcb⟩)

theorem convergence : convergenceStatement := by
  intro k v t ht f
  let ν : ProbabilityMeasure (Marginal k) := ⟨marginalLaw k t, marginalLaw_probability k ht⟩
  let μ (N : ℝ) : ProbabilityMeasure (Marginal k) := if hN : 1 ≤ 4 * t * N then
    ⟨(finiteLaw v N t).map project, by
      let : IsProbabilityMeasure _ := finiteLaw_probability v N t ht hN
      exact (Measure.isProbabilityMeasure_map_iff
        (continuous_project k).measurable.aemeasurable).2 inferInstance⟩
    else ν
  have hcut : ∀ᶠ N : ℝ in atTop, 1 ≤ 4 * t * N := by
    filter_upwards [eventually_ge_atTop (1 / (4 * t))] with N hN
    have hh := (div_le_iff₀ (show 0 < 4 * t by positivity)).mp hN
    linarith only [hh]
  have hμ : ∀ᶠ N in atTop, (μ N : Measure (Marginal k)) = (finiteLaw v N t).map project :=
    hcut.mono fun N hN => by simp [μ, hN]
  let S := Set.image2 (· ×ˢ ·) timeIntervals
    (Set.image2 (· ×ˢ ·) residueSets {C : Set (Phases k) | IsOpen C})
  have hS : IsPiSystem S := timeIntervals_pi.prod (residueSets_pi.prod isPiSystem_isOpen)
  have hmeas : ∀ E ∈ S, MeasurableSet E := by
    rintro E ⟨_, ⟨⟨a,b⟩, rfl⟩, _, ⟨_, ⟨q,A,rfl⟩, C, hC, rfl⟩, rfl⟩
    exact (measurable_timeInterval a b).prod
      (((ProfiniteInt.continuous_residue q.val).measurable
        (isOpen_discrete A).measurableSet).prod (show IsOpen C from hC).measurableSet)
  have hn : ∀ (U : Set (Marginal k)), IsOpen U → ∀ x ∈ U, ∃ E ∈ S, E ∈ 𝓝 x ∧ E ⊆ U := by
    rintro U hU ⟨x,z,ζ⟩ hx
    obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.mp (hU.mem_nhds hx)
    obtain ⟨Wz, hz, Wζ, hζ, hWW⟩ := mem_nhds_prod_iff.mp hW
    obtain ⟨V', hV', hx', hsubV⟩ := timeIntervals_nhds hV
    obtain ⟨Wz', hWz', hz', hsubz⟩ := residueSets_basis.mem_nhds_iff.mp hz
    obtain ⟨Wζ', hsubζ, hoζ, hmζ⟩ := mem_nhds_iff.mp hζ
    refine ⟨V' ×ˢ (Wz' ×ˢ Wζ'), ?_, ?_, ?_⟩
    · exact ⟨_, hV', _, ⟨_, hWz', _, hoζ, rfl⟩, rfl⟩
    · exact (prod_mem_nhds_iff.mpr ⟨hx',
        prod_mem_nhds_iff.mpr ⟨residueSets_basis.isOpen hWz' |>.mem_nhds hz',
          hoζ.mem_nhds hmζ⟩⟩)
    · exact fun y hy => hVW ⟨hsubV hy.1, hWW ⟨hsubz hy.2.1, hsubζ hy.2.2⟩⟩
  have hlim : ∀ E ∈ S, Tendsto (fun N => μ N E) atTop (𝓝 (ν E)) := by
    rintro E ⟨_, ⟨⟨a,b⟩, rfl⟩, _, ⟨_, ⟨q,A,rfl⟩, C, hC, rfl⟩, rfl⟩
    apply NNReal.tendsto_coe.mp
    simp only [← ProbabilityMeasure.measureReal_eq_coe_coeFn]
    exact (tendsto_rectangle v ht a b q.val A (show IsOpen C from hC).measurableSet).congr'
      (hμ.mono fun N hN => by dsimp only; rw [hN])
  have hweak := hS.tendsto_probabilityMeasure_of_tendsto_of_mem hmeas hn hlim
  exact ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak) f).congr'
    (hμ.mono fun N hN => by dsimp only; rw [hN])

end

end OrdinaryV89.AffineMarginals
