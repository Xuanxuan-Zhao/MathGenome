import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineFinite
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineReadingField
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set MeasurableSpace
open scoped ENNReal symmDiff Topology

namespace OrdinaryV89.AffineFinite

open AffineRecords AffineModelSpec AffineFieldsSpec AffineReadingFieldSpec CodingModelSpec

noncomputable section

variable {k : ℕ} {v : Factors k} (A : Model v)

private abbrev Reading := {G // IsFiniteReading A G}

private def coordinates (q : ℕ+) (s : Finset (Reading A)) (y : PositiveRecord k) :
    ℝ × Phases k × ZMod q.val × (s → ℂ) :=
  (A.prefixModel.u y, y.val.2.2.1, ProfiniteInt.residue q.val (A.prefixModel.z y),
    fun G : s => G.val.val y)

@[instance_reducible]
private def finiteField (q : ℕ+) (s : Finset (Reading A)) :
    MeasurableSpace (PositiveRecord k) :=
  MeasurableSpace.comap (coordinates A q s) inferInstance

private theorem finiteField_le {q q' : ℕ+} {s s' : Finset (Reading A)}
    (hq : q.val ∣ q'.val) (hs : s ⊆ s') :
    finiteField A q s ≤ finiteField A q' s' := by
  let R (x : ℝ × Phases k × ZMod q'.val × (s' → ℂ)) :
      ℝ × Phases k × ZMod q.val × (s → ℂ) :=
    (x.1, x.2.1, ZMod.castHom hq (ZMod q.val) x.2.2.1,
      fun G => x.2.2.2 ⟨G.val, hs G.property⟩)
  have hR : Measurable R :=
    measurable_fst.prodMk (measurable_snd.fst.prodMk
      ((measurable_of_countable (ZMod.castHom hq (ZMod q.val))).comp
        measurable_snd.snd.fst |>.prodMk
        (Measurable.of_eval fun G => (measurable_pi_apply (⟨G.val, hs G.property⟩ : s')).comp
          measurable_snd.snd.snd)))
  apply measurable_iff_comap_le.mp
  have he : coordinates A q s = R ∘ coordinates A q' s' := by
    funext y
    change (_, _, ProfiniteInt.residue q.val (A.prefixModel.z y), _) =
      (_, _, ZMod.castHom hq (ZMod q.val) (ProfiniteInt.residue q'.val (A.prefixModel.z y)), _)
    rw [ProfiniteInt.residue_compatible q.val q'.val hq]
    rfl
  rw [he]
  exact hR.comp (measurable_iff_comap_le.mpr le_rfl)

private theorem finiteField_directed (q₁ q₂ : ℕ+) (s₁ s₂ : Finset (Reading A)) :
    ∃ q s, finiteField A q₁ s₁ ≤ finiteField A q s ∧
      finiteField A q₂ s₂ ≤ finiteField A q s := by
  classical
  exact ⟨q₁ * q₂, s₁ ∪ s₂, finiteField_le A (dvd_mul_right _ _) Finset.subset_union_left,
    finiteField_le A (dvd_mul_left _ _) Finset.subset_union_right⟩

private theorem prefix_ac (B : Cutoff) : A.prefixModel.M B ≪ reference A := by
  rw [(AffineReference.prefix_density A B).2.2.1]
  exact withDensity_absolutelyContinuous _ _

private abbrev prefixCompletion (B : Cutoff) : MeasurableSpace (PositiveRecord k) :=
  inferInstanceAs (MeasurableSpace (NullMeasurableSpace (PositiveRecord k) (A.prefixModel.M B)))

private theorem finiteField_le_completion (B : Cutoff) (q : ℕ+) (s : Finset (Reading A)) :
    finiteField A q s ≤ prefixCompletion A B := by
  apply measurable_iff_comap_le.mp
  have hread (G : s) : Measurable[prefixCompletion A B] (G.val.val) := by
    obtain ⟨a, b, W, _, hW, _, h⟩ := G.val.property
    rw [h]
    have hm : NullMeasurable W (reference A) :=
      hW.mono (AffineFields.dilationInvariantUnder_le_completedSpace A univ) le_rfl
    have hq := (AffineReference.shift_nonsingular A b).quasiMeasurePreserving.comp
      (AffineReference.dilation_nonsingular A a)
    intro T hT
    exact (hm.comp_quasiMeasurePreserving hq hT).mono_ac (prefix_ac A B)
  have hu : Measurable[prefixCompletion A B] A.prefixModel.u :=
    A.prefixModel.measurable_u.mono (fun _ h => h.nullMeasurableSet) le_rfl
  have hp : Measurable[prefixCompletion A B] (fun y : PositiveRecord k => y.val.2.2.1) :=
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
      measurable_subtype_coe))).mono (fun _ h => h.nullMeasurableSet) le_rfl
  have hz : Measurable[prefixCompletion A B] (fun y => ProfiniteInt.residue q.val (A.prefixModel.z y)) :=
    ((ProfiniteInt.continuous_residue q.val).measurable.comp A.prefixModel.measurable_z).mono
      (fun _ h => h.nullMeasurableSet) le_rfl
  let _ : MeasurableSpace (PositiveRecord k) := prefixCompletion A B
  exact hu.prodMk (hp.prodMk (hz.prodMk (Measurable.of_eval hread)))

/-- Sets that have a finite-coordinate representative modulo prefix-null sets. -/
private def eventAlgebra (B : Cutoff) : Set (Set (PositiveRecord k)) :=
  {E | ∃ q s T, MeasurableSet[finiteField A q s] T ∧ T =ᵐ[A.prefixModel.M B] E}

private theorem eventAlgebra_ring (B : Cutoff) : IsSetRing (eventAlgebra A B) := by
  refine ⟨⟨1, ∅, ∅, @MeasurableSet.empty _ (finiteField A 1 ∅), EventuallyEq.rfl⟩, ?_, ?_⟩
  · rintro E F ⟨q₁, s₁, U, hU, eU⟩ ⟨q₂, s₂, V, hV, eV⟩
    obtain ⟨q, s, h₁, h₂⟩ := finiteField_directed A q₁ q₂ s₁ s₂
    exact ⟨q, s, U ∪ V, (h₁ U hU).union (h₂ V hV), eU.union eV⟩
  · rintro E F ⟨q₁, s₁, U, hU, eU⟩ ⟨q₂, s₂, V, hV, eV⟩
    obtain ⟨q, s, h₁, h₂⟩ := finiteField_directed A q₁ q₂ s₁ s₂
    exact ⟨q, s, U \ V, (h₁ U hU).diff (h₂ V hV), eU.diff eV⟩

private theorem generated_le_completion (B : Cutoff) :
    generateFrom (eventAlgebra A B) ≤ prefixCompletion A B := by
  apply generateFrom_le
  rintro E ⟨q, s, T, hT, he⟩
  have ht : NullMeasurableSet T (A.prefixModel.M B) := finiteField_le_completion A B q s T hT
  exact ht.congr he

private theorem finiteField_le_generated (B : Cutoff) (q : ℕ+) (s : Finset (Reading A)) :
    finiteField A q s ≤ generateFrom (eventAlgebra A B) :=
  fun T hT => measurableSet_generateFrom ⟨q, s, T, hT, EventuallyEq.rfl⟩

open private residueSets_basis from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApResidueLaws

private theorem completedReadingField_le_generated (B : Cutoff) :
    completedReadingField A ≤ generateFrom (eventAlgebra A B) := by
  classical
  let u := A.prefixModel.u
  let z := A.prefixModel.z
  have hc (q : ℕ+) (s : Finset (Reading A)) : Measurable[generateFrom (eventAlgebra A B)] (coordinates A q s) :=
    measurable_iff_comap_le.mpr (finiteField_le_generated A B q s)
  have hu : Measurable[generateFrom (eventAlgebra A B)] u := by
    let _ : MeasurableSpace (PositiveRecord k) := generateFrom (eventAlgebra A B)
    exact (hc 1 ∅).fst
  have hp : Measurable[generateFrom (eventAlgebra A B)] (fun y : PositiveRecord k => y.val.2.2.1) := by
    let _ : MeasurableSpace (PositiveRecord k) := generateFrom (eventAlgebra A B)
    exact (hc 1 ∅).snd.fst
  have hz : Measurable[generateFrom (eventAlgebra A B)] z := by
    intro U hU
    have hle : (inferInstance : MeasurableSpace ProfiniteInt) ≤
        MeasurableSpace.map z (generateFrom (eventAlgebra A B)) := by
      rw [show (inferInstance : MeasurableSpace ProfiniteInt) = borel ProfiniteInt from
        BorelSpace.measurable_eq, TopologicalSpace.IsTopologicalBasis.borel_eq_generateFrom residueSets_basis]
      apply generateFrom_le
      rintro _ ⟨q, T, rfl⟩
      let _ : MeasurableSpace (PositiveRecord k) := generateFrom (eventAlgebra A B)
      exact (hc ⟨q.val, Nat.pos_of_ne_zero q.property⟩ ∅).snd.snd.fst
        ((isOpen_discrete T).measurableSet)
    exact hle U hU
  refine sup_le (sup_le ?_ (iSup_le fun G => ?_)) (generateFrom_le fun E hE => ?_)
  · let _ : MeasurableSpace (PositiveRecord k) := generateFrom (eventAlgebra A B)
    exact measurable_iff_comap_le.mp (hu.prodMk (hz.prodMk hp))
  · let _ : MeasurableSpace (PositiveRecord k) := generateFrom (eventAlgebra A B)
    apply measurable_iff_comap_le.mp
    exact (measurable_pi_apply ⟨G, Finset.mem_singleton_self G⟩).comp (hc 1 {G}).snd.snd.snd
  · exact measurableSet_generateFrom ⟨1, ∅, ∅, @MeasurableSet.empty _ (finiteField A 1 ∅),
      (ae_eq_empty.mpr (prefix_ac A B hE)).symm⟩


private theorem approximate_event (B : Cutoff) {E : Set (PositiveRecord k)}
    (hE : MeasurableSet[generateFrom (eventAlgebra A B)] E) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ q s T, MeasurableSet[finiteField A q s] T ∧ A.prefixModel.M B (T ∆ E) < δ := by
  let μ := A.prefixModel.M B
  let _ : IsProbabilityMeasure μ := A.prefixModel.probability B
  let ν : Measure[prefixCompletion A B] (PositiveRecord k) := μ.completion
  let _ : IsFiniteMeasure ν := ⟨by change μ univ < ∞; exact measure_lt_top μ _⟩
  let hle : generateFrom (eventAlgebra A B) ≤ prefixCompletion A B := generated_le_completion A B
  have hall : univ ∈ eventAlgebra A B := ⟨1, ∅, univ, @MeasurableSet.univ _ (finiteField A 1 ∅), EventuallyEq.rfl⟩
  let _ : MeasurableSpace (PositiveRecord k) := generateFrom (eventAlgebra A B)
  have hcover : ∃ D : Set (Set (PositiveRecord k)), D.Countable ∧ D ⊆ eventAlgebra A B ∧
      (ν.trim hle) (⋃₀ D)ᶜ = 0 := by
    refine ⟨{univ}, countable_singleton _, singleton_subset_iff.mpr hall, ?_⟩
    simp
  obtain ⟨U, hU, hμ⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (μ := ν.trim hle) (eventAlgebra_ring A B) hcover rfl hE hδ
  rw [trim_measurableSet_eq hle ((measurableSet_generateFrom hU).symmDiff hE)] at hμ
  obtain ⟨q, s, T, hT, he⟩ := hU
  exact ⟨q, s, T, hT, (measure_congr (he.symmDiff EventuallyEq.rfl)).trans_lt hμ⟩

private theorem common_field {ι : Type*} [Fintype ι] (T : ι → Set (PositiveRecord k))
    (hT : ∀ i, ∃ q s, MeasurableSet[finiteField A q s] (T i)) :
    ∃ q s, ∀ i, MeasurableSet[finiteField A q s] (T i) := by
  classical
  suffices ∀ I : Finset ι, ∃ q s, ∀ i ∈ I, MeasurableSet[finiteField A q s] (T i) by
    obtain ⟨q, s, h⟩ := this Finset.univ
    exact ⟨q, s, fun i => h i (Finset.mem_univ i)⟩
  intro I
  induction I using Finset.induction_on with
  | empty => exact ⟨1, ∅, by simp⟩
  | @insert i I hi IH =>
    obtain ⟨q₁, s₁, h₁⟩ := hT i
    obtain ⟨q₂, s₂, h₂⟩ := IH
    obtain ⟨q, s, e₁, e₂⟩ := finiteField_directed A q₁ q₂ s₁ s₂
    refine ⟨q, s, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact e₁ _ h₁
    · exact e₂ _ (h₂ _ hj)

private theorem approximate_simple (B : Cutoff)
    (g : @SimpleFunc (PositiveRecord k) (generateFrom (eventAlgebra A B)) ℝ)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ (q : ℕ+) (s : Finset (Reading A)) (G : PositiveRecord k → ℝ) (E : Set (PositiveRecord k)),
      Measurable[finiteField A q s] G ∧ NullMeasurableSet E (A.prefixModel.M B) ∧
      A.prefixModel.M B E < δ ∧ Set.EqOn G g Eᶜ := by
  classical
  let μ := A.prefixModel.M B
  let _ : MeasurableSpace (PositiveRecord k) := generateFrom (eventAlgebra A B)
  let ι := g.range
  obtain ⟨η, hη, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hδ.ne' ι
  let S (i : ι) : Set (PositiveRecord k) := g ⁻¹' {i.val}
  have hS (i : ι) : MeasurableSet[generateFrom (eventAlgebra A B)] (S i) :=
    g.measurableSet_preimage _
  choose q s T hT hsmall using fun i : ι => approximate_event A B (hS i) (hη i)
  obtain ⟨q', s', hT'⟩ := common_field A T (fun i => ⟨q i, s i, hT i⟩)
  let E := ⋃ i, T i ∆ S i
  let G (y : PositiveRecord k) := ∑ i : ι, (T i).indicator (fun _ => i.val) y
  have hG : Measurable[finiteField A q' s'] G := by
    let _ : MeasurableSpace (PositiveRecord k) := finiteField A q' s'
    exact Finset.measurable_sum _ fun i _ => measurable_const.indicator (hT' i)
  refine ⟨q', s', G, E, hG, NullMeasurableSet.iUnion (fun i =>
    (finiteField_le_completion A B q' s' _ (hT' i)).symmDiff
      (generated_le_completion A B _ (hS i))), ?_, ?_⟩
  · exact (measure_iUnion_le _).trans_lt ((ENNReal.tsum_le_tsum fun i => (hsmall i).le).trans_lt hsum)
  · intro y hy
    have heq (i : ι) : y ∈ T i ↔ g y = i.val := by
      have hn : y ∉ T i ∆ S i := fun h => hy (mem_iUnion.mpr ⟨i, h⟩)
      have h := (show (y ∈ T i → g y = i.val) ∧ (g y = i.val → y ∈ T i) by
        simpa [S, mem_symmDiff] using hn)
      exact ⟨h.1, h.2⟩
    let j : ι := ⟨g y, g.mem_range_self y⟩
    change (∑ i : ι, (T i).indicator (fun _ => i.val) y) = g y
    rw [Finset.sum_eq_single j, indicator_of_mem ((heq j).mpr rfl)]
    · intro i _ hij
      exact indicator_of_notMem (fun h => hij (Subtype.ext ((heq i).mp h).symm)) _
    · simp

private def clip (x : ℝ) : ℝ := max (-1) (min 1 x)

private theorem continuous_clip : Continuous clip :=
  continuous_const.max (continuous_const.min continuous_id)

private theorem abs_clip (x : ℝ) : |clip x| ≤ 1 := by
  apply abs_le.mpr
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem clip_eq {x : ℝ} (hx : |x| ≤ 1) : clip x = x := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp hx
  simp [clip, min_eq_right h₂, max_eq_right h₁]

private theorem error_bound {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |x - y| ^ 2 ≤ 4 := by
  have h : |x - y| ≤ 2 := (abs_sub _ _).trans (by linarith)
  nlinarith [abs_nonneg (x - y)]

theorem finiteReadings : AffineFiniteSpec.finiteReadingsStatement := by
  classical
  intro k v A V B ε hV hb hε
  let μ := A.prefixModel.M B
  let _ : IsProbabilityMeasure μ := A.prefixModel.probability B
  have hm : generateFrom (eventAlgebra A B) ≤ prefixCompletion A B := generated_le_completion A B
  have hV' : Measurable[generateFrom (eventAlgebra A B)] V := hV.mono
    ((AffineReadingField.testField_le_completedReadingField A).trans
      (completedReadingField_le_generated A B)) le_rfl
  have hstrong : StronglyMeasurable[generateFrom (eventAlgebra A B)] V := by
    let _ : MeasurableSpace (PositiveRecord k) := generateFrom (eventAlgebra A B)
    exact hV'.stronglyMeasurable
  obtain ⟨g, hg⟩ := hstrong
  have gm (n : ℕ) : Measurable[generateFrom (eventAlgebra A B)] (g n) := by
    let _ : MeasurableSpace (PositiveRecord k) := generateFrom (eventAlgebra A B)
    exact (g n).measurable
  let err (f : PositiveRecord k → ℝ) (y : PositiveRecord k) := |V y - clip (f y)| ^ 2
  have err_bound (f : PositiveRecord k → ℝ) (y : PositiveRecord k) : err f y ≤ 4 :=
    error_bound (hb y) (abs_clip _)
  have err_norm (f : PositiveRecord k → ℝ) (y : PositiveRecord k) : ‖err f y‖ ≤ 4 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [err]; positivity)]
    exact err_bound f y
  have err_meas (f : PositiveRecord k → ℝ) (hf : NullMeasurable f μ) :
      AEStronglyMeasurable (err f) μ := by
    have hbase : AEMeasurable V μ :=
      NullMeasurable.aemeasurable (hV'.mono hm le_rfl : NullMeasurable V μ)
    have hclip : AEMeasurable (clip ∘ f) μ :=
      continuous_clip.measurable.comp_aemeasurable hf.aemeasurable
    have hdiff : AEMeasurable (fun y => V y - clip (f y)) μ := hbase.sub hclip
    simpa only [err, sq_abs] using (hdiff.pow_const 2).aestronglyMeasurable
  have err_int (f : PositiveRecord k → ℝ) (hf : NullMeasurable f μ) : Integrable (err f) μ :=
    (integrable_const (4 : ℝ)).mono' (err_meas f hf) (Eventually.of_forall (err_norm f))
  have hlim : Tendsto (fun n => ∫ y, err (g n) y ∂μ) atTop (𝓝 0) := by
    simpa using (tendsto_integral_of_dominated_convergence (μ := μ) (f := fun _ => (0 : ℝ))
      (fun _ => 4) (fun n => err_meas (g n) ((gm n).mono hm le_rfl))
      (integrable_const 4)
      (fun n => Eventually.of_forall (err_norm (g n)))
      (Eventually.of_forall fun y => by
        have hh : Continuous (fun x => |V y - clip x| ^ 2) :=
          (continuous_const.sub continuous_clip).abs.pow 2
        simpa [err, Function.comp_def, clip_eq (hb y)] using hh.continuousAt.tendsto.comp (hg y)))
  obtain ⟨n, hn⟩ := ((tendsto_order.1 hlim).2 (ε / 2) (by positivity)).exists
  obtain ⟨q, s, G, E, hG, hE, hsmall, heq⟩ :=
    approximate_simple A B (g n) (ENNReal.ofReal_pos.mpr (show 0 < ε / 8 by positivity))
  obtain ⟨F, hF, hrepr⟩ := hG.exists_eq_measurable_comp (f := coordinates A q s)
  refine ⟨q, s, clip ∘ F, continuous_clip.measurable.comp hF, fun y => abs_clip _, ?_⟩
  change (∫ y, err (F ∘ coordinates A q s) y ∂μ) < ε
  rw [← hrepr]
  have hI : Integrable (E.indicator (fun _ : PositiveRecord k => (4 : ℝ))) μ :=
    (integrable_const _).indicator₀ hE
  have hgn := err_int (g n) ((gm n).mono hm le_rfl)
  have hGint := err_int G (hG.mono (finiteField_le_completion A B q s) le_rfl)
  have hineq : (∫ y, err G y ∂μ) ≤
      (∫ y, err (g n) y ∂μ) + μ.real E * 4 := by
    rw [← smul_eq_mul, ← setIntegral_const, ← integral_indicator₀ hE, ← integral_add hgn hI]
    apply integral_mono_ae hGint (hgn.add hI)
    filter_upwards [] with y
    by_cases hy : y ∈ E
    · rw [Pi.add_apply, indicator_of_mem hy]
      exact (err_bound G y).trans (le_add_of_nonneg_left (sq_nonneg _))
    · rw [Pi.add_apply, indicator_of_notMem hy, add_zero]
      exact le_of_eq (by simp only [err, heq hy])
  have hreal : μ.real E < ε / 8 := by
    have H := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hsmall
    rwa [ENNReal.toReal_ofReal (by positivity : 0 ≤ ε / 8)] at H
  linarith

end
end OrdinaryV89.AffineFinite
