import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.TransGrowth
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.D03_07
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D03_08
import Batteries.Tactic.OpenPrivate

noncomputable section
open D12Complex Filter MeasureTheory Set Topology
namespace FourVolumeAnalysis.Nevanlinna
open private count_bound from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.TransGrowth
open private sums from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.Ramification

private def upperRatio (F : Map) (n : ℝ → ℝ) : EReal :=
  limsup (fun r => ((n r / characteristic F r : ℝ) : EReal)) atTop

variable {F : Map}

private lemma grows (h : TranscendentalMeromorphic F) :
    Tendsto (characteristic F) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ Real.tendsto_log_atTop
  filter_upwards [(transGrowth F h).eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 1] with r hr ht
  exact (one_le_div (Real.log_pos ht)).mp hr

private lemma bounds (h : TranscendentalMeromorphic F) (a : RiemannSphere) :
    0 ≤ upperRatio F (reducedCounting F a) ∧
    upperRatio F (reducedCounting F a) ≤ upperRatio F (counting F a) ∧
    upperRatio F (counting F a) ≤ 1 := by
  have hcounts : ∀ᶠ r : ℝ in atTop, 0 ≤ reducedCounting F a r ∧
      reducedCounting F a r ≤ counting F a r := by
    filter_upwards [eventually_ge_atTop 1] with r hr
    obtain ⟨u,v⟩ := sums F a r hr (finiteMultiplicity F h.1.1 a r).toFinset
      (fun z hz hn => (Set.Finite.mem_toFinset _).mpr ⟨hz,hn⟩)
    rw [u,v]
    exact ⟨Finset.sum_nonneg fun z _ => mul_nonneg (Nat.cast_nonneg _) (weight_nonneg r hr z),
      Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (min_le_right _ _)) (weight_nonneg r hr z)⟩
  have hp := (grows h).eventually (eventually_gt_atTop 0)
  unfold upperRatio
  refine ⟨?_, limsup_le_limsup ?_, ?_⟩
  · calc
      (0 : EReal) = limsup (fun _ : ℝ => (0 : EReal)) atTop := by simp
      _ ≤ _ := by
        refine limsup_le_limsup ?_
        filter_upwards [hp, hcounts] with r hr hc
        exact EReal.coe_nonneg.mpr (div_nonneg hc.1 hr.le)
  · filter_upwards [hp, hcounts] with r hr hc
    exact EReal.coe_le_coe (div_le_div_of_nonneg_right hc.2 hr.le)
  · obtain ⟨C,hC⟩ := count_bound h.1.1 a
    have ht : Tendsto (fun r => 1 + C / characteristic F r) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := C)).div_atTop (grows h))
    refine le_trans (b := limsup (fun r => ((1 + C / characteristic F r : ℝ) : EReal)) atTop)
      (limsup_le_limsup ?_) (by simpa using (EReal.tendsto_coe.mpr ht).limsup_eq.le)
    filter_upwards [hp, eventually_ge_atTop 1] with r hr hr1
    apply EReal.coe_le_coe
    simpa [add_div, div_self hr.ne'] using div_le_div_of_nonneg_right (hC r hr1) hr.le

private lemma errorLimit (h : TranscendentalMeromorphic F) (C : ℝ) :
    Tendsto (fun r => C * (Real.log (1 + characteristic F r) + Real.log r) /
      characteristic F r) atTop (𝓝 0) := by
  have ht := grows h
  have hl : Tendsto (fun r => Real.log r / characteristic F r) atTop (𝓝 0) := by
    simpa only [Pi.inv_def, inv_div] using (transGrowth F h).inv_tendsto_atTop
  have h1 : Tendsto (fun r => 1 + characteristic F r) atTop atTop :=
    tendsto_atTop_mono (fun r => le_add_of_nonneg_left zero_le_one) ht
  have h2 : Tendsto (fun r => 1 / characteristic F r + 1) atTop (𝓝 1) := by
    simpa using (ht.inv_tendsto_atTop.add (tendsto_const_nhds (x := (1 : ℝ))))
  have h3 := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp h1).mul h2
  have h4 : Tendsto (fun r => Real.log (1 + characteristic F r) / characteristic F r)
      atTop (𝓝 0) := by
    rw [zero_mul] at h3
    refine h3.congr' ?_
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with r hr
    dsimp
    field_simp
  simpa only [mul_div_assoc, add_div, zero_add, mul_zero] using
    (tendsto_const_nhds (x := C)).mul (h4.add hl)

private lemma ratioReal {x : EReal} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (x.toReal : EReal) = x :=
  EReal.coe_toReal (ne_of_lt (hx'.trans_lt (EReal.coe_lt_top 1)))
    (ne_of_gt (EReal.bot_lt_zero.trans_le hx))

private lemma pointwise (h : TranscendentalMeromorphic F) (a : RiemannSphere) :
    0 ≤ defect F a ∧ defect F a ≤ reducedDefect F a ∧ reducedDefect F a ≤ 1 := by
  obtain ⟨hp,hm,hu⟩ := bounds h a
  change 0 ≤ 1 - upperRatio F (counting F a) ∧
    1 - upperRatio F (counting F a) ≤ 1 - upperRatio F (reducedCounting F a) ∧
    1 - upperRatio F (reducedCounting F a) ≤ 1
  refine ⟨?_, EReal.sub_le_sub le_rfl hm, ?_⟩
  · rw [← EReal.sub_self (EReal.coe_ne_top 1) (EReal.coe_ne_bot 1)]
    exact EReal.sub_le_sub le_rfl hu
  · simpa using EReal.sub_le_sub (le_refl (1 : EReal)) hp

private lemma outside {E : Set ℝ} (he : volume E < ⊤) {p : ℝ → Prop}
    (hp : ∀ᶠ r in atTop, p r) : ∃ r, r ∉ E ∧ p r := by
  obtain ⟨R,hR⟩ := eventually_atTop.1 hp
  by_contra! hn
  have hsub : Ici R ⊆ E := fun r hr => Classical.byContradiction fun h => hn r h (hR r hr)
  exact he.not_ge (by simpa using (measure_mono hsub : volume (Ici R) ≤ volume E))

private lemma finiteBound (h : TranscendentalMeromorphic F) (A : Finset RiemannSphere) :
    ∑ a ∈ A, reducedDefect F a ≤ 2 := by
  by_cases ha : 3 ≤ A.card
  swap
  · calc
      _ ≤ ∑ _a ∈ A, (1 : EReal) := Finset.sum_le_sum fun a _ => (pointwise h a).2.2
      _ ≤ 2 := by
        simp only [Finset.sum_const, nsmul_one]
        exact_mod_cast (show A.card ≤ 2 by omega)
  let L := fun a => (upperRatio F (reducedCounting F a)).toReal
  have hL (a) : (L a : EReal) = upperRatio F (reducedCounting F a) := by
    obtain ⟨hp,hm,hu⟩ := bounds h a
    exact ratioReal hp (hm.trans hu)
  have heq (a) : reducedDefect F a = ((1 - L a : ℝ) : EReal) := by
    rw [EReal.coe_sub, hL]
    rfl
  simp_rw [heq]
  rw [← EReal.coe_finsetSum]
  suffices (∑ a ∈ A, (1 - L a)) ≤ 2 by exact EReal.coe_le_coe this
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  obtain ⟨E,_,_,hv,C,_,H⟩ := secondMainTheorem F h.1 A ha
  by_contra! hbad
  let ε := ((A.card : ℝ) - ∑ a ∈ A, L a - 2) / ((A.card : ℝ) + 2)
  have he : 0 < ε := div_pos (by linarith) (by positivity)
  have hall : ∀ᶠ r : ℝ in atTop, ∀ a ∈ A,
      reducedCounting F a r / characteristic F r ≤ L a + ε := by
    apply (eventually_all_finset A).mpr
    intro a _
    have hx : upperRatio F (reducedCounting F a) < ((L a + ε : ℝ) : EReal) :=
      (hL a).symm.trans_lt (EReal.coe_lt_coe (lt_add_of_pos_right _ he))
    unfold upperRatio at hx
    exact (eventually_lt_of_limsup_lt hx).mono fun r hr => (EReal.coe_lt_coe_iff.mp hr).le
  obtain ⟨r,hout,⟨hr,hpos,herr,hs⟩⟩ := outside hv
    ((eventually_ge_atTop (1 : ℝ)).and (((grows h).eventually (eventually_gt_atTop 0)).and
      (((errorLimit h C).eventually (gt_mem_nhds he)).and hall)))
  have hh := (le_div_iff₀ hpos).mpr (H r hr hout)
  change (A.card : ℝ) - 2 ≤ ((∑ a ∈ A, reducedCounting F a r) +
    C * (Real.log (1 + characteristic F r) + Real.log r)) / characteristic F r at hh
  rw [add_div, Finset.sum_div] at hh
  have hsum := Finset.sum_le_sum hs
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  have hε : ε * ((A.card : ℝ) + 2) = (A.card : ℝ) - ∑ a ∈ A, L a - 2 :=
    div_mul_cancel₀ _ (by positivity)
  linarith

private lemma omitted (a : RiemannSphere) (ha : a ∉ range F) : defect F a = 1 := by
  have hn (z : ℂ) : F z ≠ a := fun he => ha ⟨z, he⟩
  have hz (r : ℝ) : counting F a r = 0 := by
    simp [counting, Expected.counting, Expected.multiplicity, hn]
  simp [defect, hz]

private lemma atMostTwo (h : TranscendentalMeromorphic F) :
    ((range F)ᶜ).encard ≤ 2 := by
  classical
  by_contra! hc
  have h3 : ((3 : ℕ) : ℕ∞) ≤ ((range F)ᶜ).encard := by
    generalize ((range F)ᶜ).encard = n at *
    cases n with
    | top => exact le_top
    | coe n =>
      have hn : 2 < n := by exact_mod_cast hc
      exact_mod_cast (show 3 ≤ n by omega)
  obtain ⟨g,hg,hi⟩ := (le_encard_iff_exists_fin_injective _ 3).mp h3
  let A := Finset.univ.image g
  have hcard : A.card = 3 := by simp [A, Finset.card_image_of_injective _ hi]
  have hs : (∑ _a ∈ A, (1 : EReal)) ≤ 2 := by
    refine le_trans (Finset.sum_le_sum ?_) (finiteBound h A)
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact (omitted _ (hg i)).symm.le.trans (pointwise h _).2.1
  rw [Finset.sum_const, nsmul_one, hcard] at hs
  have : (3 : ℕ) ≤ 2 := by exact_mod_cast hs
  omega

theorem defectRelation : Expected.defectRelation := by
  intro F h
  refine ⟨pointwise h, ?_, ?_, fun a ha => omitted a ha, atMostTwo h⟩
  · exact iSup_mono fun A => Finset.sum_le_sum fun a _ => (pointwise h a).2.1
  · exact iSup_le (finiteBound h)

end FourVolumeAnalysis.Nevanlinna
