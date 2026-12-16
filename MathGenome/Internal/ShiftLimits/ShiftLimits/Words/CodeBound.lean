import MathGenome.Internal.ShiftLimits.ShiftLimits.Words.Grouping
import MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcConcavity
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PastRate
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Words.CodeBound

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators Topology Function

namespace ShiftLimits

noncomputable section

set_option maxHeartbeats 800000

abbrev labelConditionalLaw := @CodeBoundSpec.labelConditionalLaw
abbrev meanConditionalArcEntropy := @CodeBoundSpec.meanConditionalArcEntropy

open private letterEntropy_map letterEntropy_pair_eq letterEntropy_comp_le
  measurePreserving_translate translate from MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PastRate
open private measurableSet_translatedArc letterEntropyBits_sum continuous_binaryEntropy
  measurable_arcProbability_fixed arcProbability_mem_Icc from MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcContinuity
open private integrable_comp_of_ae_unitInterval from MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.BinaryConcavity

private theorem map_preserving {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : ProbabilityMeasure Ω) {f : Ω → E} (hf : Measurable f) :
    MeasurePreserving f (P : Measure Ω) (P.map f : Measure E) :=
  ⟨hf, rfl⟩

private theorem labelConditionalLaw_apply {Ω L : Type*} [MeasurableSpace Ω]
    [MeasurableSpace L] (P : ProbabilityMeasure Ω) {Z : Ω → Circle}
    (hZ : Measurable Z) (B : Ω → L) (b : L)
    (hb : (P : Measure Ω) (B ⁻¹' {b}) ≠ 0) {s : Set Circle} (hs : MeasurableSet s) :
    (labelConditionalLaw P Z hZ B b : Measure Circle) s =
      cond (P : Measure Ω) (B ⁻¹' {b}) (Z ⁻¹' s) := by
  let R : ProbabilityMeasure Ω := ⟨_, cond_isProbabilityMeasure hb⟩
  have hK : labelConditionalLaw P Z hZ B b = R.map Z := by
    classical
    simp [labelConditionalLaw, CodeBoundSpec.labelConditionalLaw, hb, R]
  exact (congrArg (fun ν : ProbabilityMeasure Circle => (ν : Measure Circle) s) hK).trans
    (Measure.map_apply hZ hs)

private theorem conditional_arc_bit {Ω L : Type*} [MeasurableSpace Ω]
    [MeasurableSpace L] [MeasurableSingletonClass L] [Fintype L]
    {α : ℝ} (hα : IsArcLength α) (P : ProbabilityMeasure Ω)
    {Z : Ω → Circle} (hZ : Measurable Z) {B : Ω → L} (hB : Measurable B)
    (u : Circle) :
    conditionalEntropyGivenBits (P : Measure Ω)
        (fun x => @decide (Z x ∈ translatedArc α u) (Classical.propDecidable _)) B =
      ∑ b, (P : Measure Ω).real (B ⁻¹' {b}) *
        binaryEntropy (arcProbability α (labelConditionalLaw P Z hZ B b) u) := by
  classical
  let s := translatedArc α u
  let A : Ω → Bool := fun x => decide (Z x ∈ s)
  have hs : MeasurableSet s := measurableSet_translatedArc hα u
  have ht : A ⁻¹' {true} = Z ⁻¹' s := by ext x; simp [A]
  have hf : A ⁻¹' {false} = Z ⁻¹' sᶜ := by ext x; simp [A]
  have hA : Measurable A := by
    apply measurable_to_countable'
    intro a
    cases a
    · rw [hf]; exact hZ hs.compl
    · rw [ht]; exact hZ hs
  change EntropySpec.conditionalEntropyGivenBits (P : Measure Ω) A B = _
  rw [conditionalEntropyGivenFibres (P : Measure Ω) hA hB]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : (P : Measure Ω) (B ⁻¹' {b}) = 0
  · simp [measureReal_def, hb]
  congr 1
  let K := labelConditionalLaw P Z hZ B b
  have hq (v : Set Circle) (hv : MeasurableSet v) :
      ((P : Measure Ω) (B ⁻¹' {b} ∩ Z ⁻¹' v)).toReal /
          ((P : Measure Ω) (B ⁻¹' {b})).toReal = (K : Measure Circle).real v := by
    rw [measureReal_def, labelConditionalLaw_apply P hZ B b hb hv]
    have he := congrArg ENNReal.toReal
      (cond_mul_eq_inter (hB (measurableSet_singleton b)) (Z ⁻¹' v) (P : Measure Ω))
    rw [ENNReal.toReal_mul] at he
    exact (div_eq_iff (ENNReal.toReal_ne_zero.mpr ⟨hb, measure_ne_top _ _⟩)).mpr he.symm
  have hv :
      (fun a : Bool => ((P : Measure Ω) (B ⁻¹' {b} ∩ A ⁻¹' {a})).toReal /
        ((P : Measure Ω) (B ⁻¹' {b})).toReal) =
        fun a => (K : Measure Circle).real ((fun z : Circle => decide (z ∈ s)) ⁻¹' {a}) := by
    funext a
    cases a
    · rw [hf, hq _ hs.compl]; congr 1; ext z; simp
    · rw [ht, hq _ hs]; congr 1; ext z; simp
  rw [hv]
  have he := letterEntropyBits_sum K (fun z : Circle => decide (z ∈ s))
  change entropyBits _ = _
  change EntropySpec.letterEntropyBits (K : Measure Circle) (fun z : Circle => decide (z ∈ s)) = _
  rw [he, Fintype.sum_bool]
  have htrue : (fun z : Circle => decide (z ∈ s)) ⁻¹' {true} = s := by ext z; simp
  have hfalse : (fun z : Circle => decide (z ∈ s)) ⁻¹' {false} = sᶜ := by ext z; simp
  rw [htrue, hfalse, measureReal_compl hs, probReal_univ]
  rfl

private theorem integrable_binary_arc {α : ℝ} (hα : IsArcLength α)
    (K : ProbabilityMeasure Circle) :
    Integrable (fun u => binaryEntropy (arcProbability α K u)) (circleHaar : Measure Circle) :=
  integrable_comp_of_ae_unitInterval (measurable_arcProbability_fixed hα K).aemeasurable
    (Eventually.of_forall (arcProbability_mem_Icc α K)) continuous_binaryEntropy

private theorem wordCodeBoundWithLabels {Ω L K : Type*} [MeasurableSpace Ω]
    [MeasurableSpace L] [MeasurableSingletonClass L] [Fintype L]
    [MeasurableSpace K] [MeasurableSingletonClass K] [Fintype K] {m : ℕ}
    {α : ℝ} (hα : IsArcLength α) (P : ProbabilityMeasure Ω)
    {W : Ω → CircleWord m} (hW : Measurable W)
    {B : Ω → L} (hB : Measurable B) (c : Fin m → L → K) :
    arcWordEntropy α (P.map W) ≤ letterEntropyBits (P : Measure Ω) B +
      ∑ i : Fin m, meanConditionalArcEntropy α P (fun ω => W ω i)
        ((measurable_pi_apply i).comp hW) (c i ∘ B) := by
  classical
  let μ : Measure Ω := P
  let Q : Measure (CircleWord m) := arcWordHaar m
  let : IsProbabilityMeasure Q := by dsimp [Q, arcWordHaar, ArcSpec.arcWordHaar]; infer_instance
  let A (u : CircleWord m) : Ω → Fin m → Bool := arcWordBits α u ∘ W
  let Kᵢ (i : Fin m) (b : K) := labelConditionalLaw P (fun ω => W ω i)
    ((measurable_pi_apply i).comp hW) (c i ∘ B) b
  let g (i : Fin m) (b : K) (u : CircleWord m) :=
    μ.real ((c i ∘ B) ⁻¹' {b}) * binaryEntropy (arcProbability α (Kᵢ i b) (u i))
  have hg (i : Fin m) (b : K) : Integrable (g i b) Q :=
    (((measurePreserving_eval (μ := fun _ : Fin m => (circleHaar : Measure Circle)) i).integrable_comp_of_integrable (integrable_binary_arc hα (Kᵢ i b))).const_mul _)
  have hi (u : CircleWord m) : Measurable (arcWordBits α u) :=
    (measurable_arc_word_bits α hα m).comp (measurable_const.prodMk measurable_id)
  have hpoint (u : CircleWord m) :
      letterEntropyBits (P.map W : Measure (CircleWord m)) (arcWordBits α u) ≤
        letterEntropyBits μ B + ∑ i, ∑ b, g i b u := by
    have hA : Measurable (A u) := (hi u).comp hW
    have ha (i : Fin m) : Measurable (fun x => A u x i) := (measurable_pi_apply i).comp hA
    rw [← letterEntropy_map (map_preserving P hW) (hi u)]
    calc
      letterEntropyBits μ (A u) ≤ letterEntropyBits μ (fun x => (B x, A u x)) :=
        letterEntropy_comp_le μ (hB.prodMk hA) Prod.snd
      _ = letterEntropyBits μ B + conditionalEntropyGivenBits μ (A u) B :=
        letterEntropy_pair_eq μ hB hA
      _ ≤ _ := by
        apply add_le_add_right
        refine (conditionalEntropyBlockSubadditive μ hB.comap_le ha).trans ?_
        apply Finset.sum_le_sum
        intro i _
        have hc : Measurable (c i) := measurable_of_finite _
        refine (conditionalEntropyDecreases μ (F := MeasurableSpace.comap (c i ∘ B) ‹MeasurableSpace K›)
          ?_ hB.comap_le (ha i)).trans ?_
        · exact (hc.comp (measurable_iff_comap_le.mpr le_rfl)).comap_le
        · exact le_of_eq (conditional_arc_bit hα P ((measurable_pi_apply i).comp hW)
            (hc.comp hB) (u i))
  have hL : Integrable (fun u => letterEntropyBits (P.map W : Measure (CircleWord m))
      (arcWordBits α u)) Q := by
    apply Integrable.of_bound
      ((measurable_arc_word_entropy_integrand α hα m).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (Real.log (Fintype.card (Fin m → Bool)) / Real.log 2)
    filter_upwards [] with u
    have h := letterEntropyRangeBound (P.map W : Measure (CircleWord m)) (hi u)
    change ‖EntropySpec.letterEntropyBits (P.map W : Measure (CircleWord m)) (arcWordBits α u)‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    refine h.2.trans (div_le_div_of_nonneg_right (Real.log_le_log ?_ ?_) (Real.log_nonneg (by norm_num)))
    · exact_mod_cast (Set.range_nonempty (arcWordBits α u)).ncard_pos
    · exact_mod_cast (by simpa [Nat.card_eq_fintype_card] using (Set.ncard_le_card (range (arcWordBits α u))))
  calc
    _ ≤ ∫ u, letterEntropyBits μ B + ∑ i, ∑ b, g i b u ∂Q :=
      integral_mono hL ((integrable_const _).add
        (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun b _ => hg i b)) hpoint
    _ = _ := by
      rw [integral_add (integrable_const _) (integrable_finsetSum _ fun i _ =>
          integrable_finsetSum _ fun b _ => hg i b), integral_const]
      simp only [probReal_univ, one_smul]
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun b _ => hg i b)]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum _ (fun b _ => hg i b)]
      apply Finset.sum_congr rfl
      intro b _
      rw [show (fun u => g i b u) = fun u =>
          μ.real ((c i ∘ B) ⁻¹' {b}) * binaryEntropy (arcProbability α (Kᵢ i b) (u i)) from rfl,
        integral_const_mul]
      congr 1
      have hp : MeasurePreserving (Function.eval i) Q (circleHaar : Measure Circle) :=
        measurePreserving_eval (μ := fun _ : Fin m => (circleHaar : Measure Circle)) i
      let ψ := fun u => binaryEntropy (arcProbability α (Kᵢ i b) u)
      change (∫ u, ψ (u i) ∂Q) = ∫ u, ψ u ∂(circleHaar : Measure Circle)
      calc
        _ = ∫ u, ψ u ∂(Q.map (Function.eval i)) := (integral_map hp.measurable.aemeasurable
          (by rw [hp.map_eq]; exact (integrable_binary_arc hα (Kᵢ i b)).aestronglyMeasurable)).symm
        _ = _ := by rw [hp.map_eq]

theorem wordCodeBound : CodeBoundSpec.wordCodeBoundStatement := by
  intro Ω L _ _ _ _ m _ α hα P W hW B hB
  exact wordCodeBoundWithLabels hα P hW hB (fun _ => id)

private theorem arcWordEntropy_nonneg {m : ℕ} {α : ℝ} (hα : IsArcLength α)
    (W : ProbabilityMeasure (CircleWord m)) : 0 ≤ arcWordEntropy α W := by
  apply integral_nonneg
  intro u
  exact (letterEntropyRangeBound (W : Measure (CircleWord m))
    ((measurable_arc_word_bits α hα m).comp (measurable_const.prodMk measurable_id))).1

private theorem meanConditionalArcEntropy_comp {Ω Ξ L : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] [MeasurableSpace L] [MeasurableSingletonClass L] [Fintype L]
    (α : ℝ) {P : ProbabilityMeasure Ω} {R : ProbabilityMeasure Ξ} {f : Ω → Ξ}
    (hf : MeasurePreserving f (P : Measure Ω) (R : Measure Ξ))
    {Z : Ξ → Circle} (hZ : Measurable Z) {B : Ξ → L} (hB : Measurable B) :
    meanConditionalArcEntropy α P (Z ∘ f) (hZ.comp hf.measurable) (B ∘ f) =
      meanConditionalArcEntropy α R Z hZ B := by
  classical
  apply Finset.sum_congr rfl
  intro b _
  have hb := hf.measure_preimage (hB (measurableSet_singleton b)).nullMeasurableSet
  change (P : Measure Ω) ((B ∘ f) ⁻¹' {b}) = (R : Measure Ξ) (B ⁻¹' {b}) at hb
  simp only [measureReal_def, hb]
  by_cases h : (R : Measure Ξ) (B ⁻¹' {b}) = 0
  · simp [h]
  have hK : labelConditionalLaw P (Z ∘ f) (hZ.comp hf.measurable) (B ∘ f) b =
      labelConditionalLaw R Z hZ B b := by
    apply Subtype.ext
    apply Measure.ext
    intro s hs
    erw [labelConditionalLaw_apply P _ _ _ (hb.trans_ne h) hs,
      labelConditionalLaw_apply R _ _ _ h hs,
      cond_apply (hB.comp hf.measurable (measurableSet_singleton b)),
      cond_apply (hB (measurableSet_singleton b)), hb]
    congr 1
    exact hf.measure_preimage ((hB (measurableSet_singleton b)).inter (hZ hs)).nullMeasurableSet
  exact congrArg (fun K => ((R : Measure Ξ) (B ⁻¹' {b})).toReal * arcEntropy α K) hK

theorem stationaryCodeBound : CodeBoundSpec.stationaryCodeBoundStatement := by
  intro L _ _ _ α hα Γ hΓ
  let E := Circle × L
  let f : Path E → Path Circle := fun x i => (x i).1
  let g : Path E → Path L := fun x i => (x i).2
  have hf : Measurable f := measurable_pi_iff.mpr fun i => measurable_fst.comp (measurable_pi_apply i)
  have hg : Measurable g := measurable_pi_iff.mpr fun i => measurable_snd.comp (measurable_pi_apply i)
  let R := Γ.map g
  have hR : Stationary R := by
    change R.map shift = R
    apply Subtype.ext
    change (Measure.map shift (Measure.map g (Γ : Measure (Path E)))) = _
    rw [Measure.map_map measurable_shift hg]
    change Measure.map (g ∘ shift) (Γ : Measure (Path E)) = _
    rw [← Measure.map_map hg measurable_shift,
      ((stationary_iff_measurePreserving Γ).mp hΓ).map_eq]
    rfl
  let k := meanConditionalArcEntropy α Γ (fun x => (x 0).1)
    (measurable_fst.comp (measurable_pi_apply 0)) (fun x => (x 0).2)
  have hb (m : ℕ) :
      arcBlockEntropy α (Γ.map f) m ≤
        letterEntropyBits (R : Measure (Path L)) (word m) + (m : ℝ) * k := by
    have hm : Measurable (word m : Path L → Fin m → L) :=
      measurable_pi_iff.mpr fun i => measurable_pi_apply _
    have hw : Measurable (word m : Path Circle → CircleWord m) :=
      measurable_pi_iff.mpr fun i => measurable_pi_apply _
    have he : wordLaw m (Γ.map f) = Γ.map (word m ∘ f) := by
      apply Subtype.ext
      exact Measure.map_map hw hf
    change arcWordEntropy α (wordLaw m (Γ.map f)) ≤ _
    rw [he, ← letterEntropy_map (map_preserving Γ hg) hm]
    refine (wordCodeBoundWithLabels hα Γ (hw.comp hf) (hm.comp hg)
      (fun i b => b i)).trans ?_
    apply add_le_add_right
    have heach (i : Fin m) :
        meanConditionalArcEntropy α Γ (fun x : Path E => (word m (f x)) i)
          ((measurable_pi_apply i).comp (hw.comp hf)) ((fun b : Fin m → L => b i) ∘ (word m ∘ g))
          = k := by
      have h := meanConditionalArcEntropy_comp α (measurePreserving_translate Γ hΓ (i.val : ℤ))
        (measurable_fst.comp (measurable_pi_apply 0))
        (measurable_snd.comp (measurable_pi_apply 0))
      have hcoord (j j' : ℤ) (hj : j = j') :
          meanConditionalArcEntropy α Γ (fun x : Path E => (x j).1)
              (measurable_fst.comp (measurable_pi_apply j)) (fun x => (x j).2) =
            meanConditionalArcEntropy α Γ (fun x : Path E => (x j').1)
              (measurable_fst.comp (measurable_pi_apply j')) (fun x => (x j').2) := by
        cases hj
        rfl
      exact (hcoord (i.val : ℤ) (0 + (i.val : ℤ)) (zero_add _).symm).trans h
    calc
      _ = ∑ _ : Fin m, k := Finset.sum_congr rfl fun i _ => heach i
      _ ≤ _ := by simp [nsmul_eq_mul]
  change arcEntropyRate α (Γ.map f) ≤ entropyRate R + k
  apply ge_of_tendsto ((entropyRateTendsto R hR).add tendsto_const_nhds)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  let n : ℕ+ := ⟨m, by omega⟩
  have hinf : arcEntropyRate α (Γ.map f) ≤ arcBlockEntropy α (Γ.map f) m / (m : ℝ) :=
    ciInf_le (show BddBelow (range fun j : ℕ+ =>
        arcBlockEntropy α (Γ.map f) (j : ℕ) / ((j : ℕ) : ℝ)) from
      ⟨0, by rintro _ ⟨j, rfl⟩; exact div_nonneg (arcWordEntropy_nonneg hα _) (by positivity)⟩) n
  refine hinf.trans ?_
  rw [div_le_iff₀ hm']
  convert hb m using 1
  rw [add_mul, div_mul_cancel₀ _ hm'.ne', mul_comm k]

private theorem measure_label_partition {Ω L : Type*} [MeasurableSpace Ω]
    [MeasurableSpace L] [MeasurableSingletonClass L] [Fintype L] (μ : Measure Ω)
    {B : Ω → L} (hB : Measurable B) {s : Set Ω} (hs : MeasurableSet s) :
    (∑ b, μ (B ⁻¹' {b} ∩ s)) = μ s := by
  classical
  have hu : (⋃ b : L, B ⁻¹' {b} ∩ s) = s := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
    exact ⟨fun ⟨_, _, hx⟩ => hx, fun hx => ⟨B x, rfl, hx⟩⟩
  have hd : Pairwise (Disjoint on fun b : L => B ⁻¹' {b} ∩ s) := by
    intro a b hab
    refine Set.disjoint_left.mpr fun x hx hy => hab ?_
    exact (mem_singleton_iff.mp hx.1).symm.trans (mem_singleton_iff.mp hy.1)
  calc
    _ = ∑' b : L, μ (B ⁻¹' {b} ∩ s) := (tsum_fintype _).symm
    _ = μ (⋃ b : L, B ⁻¹' {b} ∩ s) :=
      (measure_iUnion hd (fun b => (hB (measurableSet_singleton b)).inter hs)).symm
    _ = _ := congrArg μ hu

private theorem pooledResidual_apply {m : ℕ} [NeZero m]
    (Γ : ProbabilityMeasure (CircleWord m × CircleWord m)) {s : Set Circle}
    (hs : MeasurableSet s) :
    (pooledResidual Γ : Measure Circle) s =
      (∑ i : Fin m, (Γ : Measure (CircleWord m × CircleWord m))
        ((fun p => p.1 i * (p.2 i)⁻¹) ⁻¹' s)) * (m : ℝ≥0∞)⁻¹ := by
  let R : (CircleWord m × CircleWord m) × Fin m → Circle :=
    fun p => p.1.1 p.2 * (p.1.2 p.2)⁻¹
  change (Measure.map R ((Γ : Measure (CircleWord m × CircleWord m)).prod
    (uniformOn (univ : Set (Fin m))))) s = _
  rw [Measure.map_apply (measurable_groupingResidual m) hs,
    Measure.prod_apply_symm (measurable_groupingResidual m hs), lintegral_fintype,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [uniformOn_univ, Measure.count_singleton, Fintype.card_fin, one_div, mul_comm]
  exact mul_comm _ _

theorem pooledCodeBound : CodeBoundSpec.pooledCodeBoundStatement := by
  classical
  intro Ω L _ _ _ _ m _ α hα P W hW B hB c
  let μ : Measure Ω := P
  let U : ProbabilityMeasure (Fin m) := ⟨uniformOn univ, inferInstance⟩
  let Q : ProbabilityMeasure (Fin m × L) :=
    ⟨(U : Measure (Fin m)).prod (P.map B : Measure L), inferInstance⟩
  let K (i : Fin m) (b : L) := labelConditionalLaw P (fun x => W x i)
    ((measurable_pi_apply i).comp hW) B b
  let Λ : Fin m × L → ProbabilityMeasure Circle :=
    fun p => rotateLaw (c p.2 p.1)⁻¹ (K p.1 p.2)
  have hΛ : AEMeasurable Λ (Q : Measure (Fin m × L)) := (measurable_of_finite _).aemeasurable
  have hwgt (i : Fin m) (b : L) :
      (Q : Measure (Fin m × L)) {(i,b)} = (m : ℝ≥0∞)⁻¹ * μ (B ⁻¹' {b}) := by
    change ((U : Measure (Fin m)).prod (P.map B : Measure L)) {(i,b)} = _
    rw [← singleton_prod_singleton, Measure.prod_prod,
      ProbabilityMeasure.map_apply' _ hB.aemeasurable (measurableSet_singleton b)]
    change uniformOn (univ : Set (Fin m)) {i} * _ = _
    rw [uniformOn_univ, Measure.count_singleton, Fintype.card_fin, one_div]
  let f : Ω → CircleWord m × CircleWord m := fun x => (W x, c (B x))
  have hf : Measurable f := hW.prodMk ((measurable_of_finite c).comp hB)
  have hbary := (arcEntropy_finiteMixture_gap α hα Q Λ hΛ).1
  have hρ : barycentre Q Λ hΛ = pooledResidual (P.map f) := by
    apply Subtype.ext
    apply Measure.ext
    intro s hs
    change (ArcSpec.barycentre Q Λ hΛ : Measure Circle) s = _
    rw [hbary, Measure.finsetSum_apply _ _ s]
    erw [pooledResidual_apply (P.map f) hs]
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    let A : Set Ω := (fun x => W x i * (c (B x) i)⁻¹) ⁻¹' s
    have hA : MeasurableSet A :=
      ((((measurable_pi_apply i).comp hW).mul
        (((measurable_of_finite (fun b => c b i)).comp hB).inv))) hs
    let S : Set (CircleWord m × CircleWord m) := (fun p => p.1 i * (p.2 i)⁻¹) ⁻¹' s
    have hS : MeasurableSet S :=
      (((measurable_pi_apply i).comp measurable_fst).mul
        (((measurable_pi_apply i).comp measurable_snd).inv)) hs
    have hmap : (P.map f : Measure (CircleWord m × CircleWord m)) S = μ A :=
      ProbabilityMeasure.map_apply' _ hf.aemeasurable hS
    change _ = (P.map f : Measure (CircleWord m × CircleWord m)) S * _
    rw [hmap]
    rw [← measure_label_partition μ hB hA, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    rw [Measure.smul_apply, smul_eq_mul, hwgt]
    by_cases hb : μ (B ⁻¹' {b}) = 0
    · rw [hb, mul_zero, zero_mul, measure_inter_null_of_null_left _ hb, zero_mul]
    let v := (c b i)⁻¹
    have hv : Measurable (fun z : Circle => v * z) := measurable_const.mul measurable_id
    change ((m : ℝ≥0∞)⁻¹ * μ (B ⁻¹' {b})) *
        (rotateLaw v (K i b) : Measure Circle) s = _
    change _ * (Measure.map (fun z : Circle => v * z) (K i b : Measure Circle)) s = _
    have hK : (K i b : Measure Circle) ((fun z : Circle => v * z) ⁻¹' s) =
        cond μ (B ⁻¹' {b}) ((fun x => v * W x i) ⁻¹' s) :=
      labelConditionalLaw_apply P (Z := fun x => W x i)
        ((measurable_pi_apply i).comp hW) B b hb (hv hs)
    rw [Measure.map_apply hv hs, hK]
    calc
      _ = ((cond μ (B ⁻¹' {b})) ((fun x => v * W x i) ⁻¹' s) *
          μ (B ⁻¹' {b})) * (m : ℝ≥0∞)⁻¹ := by ac_rfl
      _ = _ := by
        rw [cond_mul_eq_inter (hB (measurableSet_singleton b))]
        have hset : B ⁻¹' {b} ∩ (fun x => v * W x i) ⁻¹' s = B ⁻¹' {b} ∩ A := by
          ext x
          simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, A]
          exact and_congr_right fun hx => by rw [hx, mul_comm v]
        rw [hset]
  have hgap := (arcEntropy_finiteMixture_gap α hα Q Λ hΛ).2
  have hnonneg : 0 ≤ (2 / Real.log 2) *
      ∑ j : Fin m × L, (Q : Measure (Fin m × L)).real {j} *
        arcDistance α (Λ j) (barycentre Q Λ hΛ) ^ 2 := by positivity
  have hle := sub_nonneg.mp (hnonneg.trans hgap)
  change _ ≤ arcEntropy α (barycentre Q Λ hΛ) at hle
  rw [hρ] at hle
  have hsum : (∑ j : Fin m × L, (Q : Measure (Fin m × L)).real {j} * arcEntropy α (Λ j)) =
      (m : ℝ)⁻¹ * ∑ i : Fin m, meanConditionalArcEntropy α P (fun x => W x i)
        ((measurable_pi_apply i).comp hW) B := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [show meanConditionalArcEntropy α P (fun x => W x i)
      ((measurable_pi_apply i).comp hW) B =
        ∑ b, μ.real (B ⁻¹' {b}) * arcEntropy α (K i b) from rfl, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [measureReal_def, hwgt, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    change _ * arcEntropy α (rotateLaw (c b i)⁻¹ (K i b)) = _
    have hrot : arcEntropy α (rotateLaw (c b i)⁻¹ (K i b)) = arcEntropy α (K i b) :=
      arc_entropy_rotate α hα _ _
    rw [hrot, mul_assoc]
    rfl
  change (∑ j : Fin m × L, (Q : Measure (Fin m × L)).real {j} * arcEntropy α (Λ j)) ≤ _ at hle
  rw [hsum] at hle
  have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  change _ ≤ (m : ℝ) * arcEntropy α (pooledResidual (P.map f))
  rw [inv_mul_eq_div] at hle
  exact (div_le_iff₀ hm).mp hle |>.trans_eq (mul_comm _ _)

private theorem groupingClassEntropy_nonneg {m : ℕ}
    (W : ProbabilityMeasure (CircleWord m)) (Γ : RandomizedGrouping W) :
    0 ≤ groupingClassEntropy Γ.val := by
  classical
  obtain ⟨s, hs, hm⟩ := Γ.property.2
  rw [groupingClassEntropy_eq_sum Γ.val hs.toFinset (by simpa using hm)]
  exact div_nonneg (Finset.sum_nonneg fun _ _ =>
    Real.negMulLog_nonneg measureReal_nonneg measureReal_le_one) (Real.log_nonneg (by norm_num))

theorem groupingCostSubWordEntropy : CodeBoundSpec.groupingCostSubWordEntropyStatement := by
  classical
  intro m _ α coefficient hα W Γ
  let P := Γ.val
  let μ : Measure (CircleWord m × CircleWord m) := P
  obtain ⟨s, hs, hmass⟩ := Γ.property.2
  have hfull : μ (Prod.snd ⁻¹' s) = 1 := by
    rwa [ProbabilityMeasure.map_apply' _ measurable_snd.aemeasurable hs.measurableSet] at hmass
  have hsne : s.Nonempty := by
    by_contra! h
    rw [h, preimage_empty, measure_empty] at hfull
    exact zero_ne_one hfull
  let b₀ : s := ⟨hsne.choose, hsne.choose_spec⟩
  let : Fintype s := hs.fintype
  let B : CircleWord m × CircleWord m → s :=
    fun p => if h : p.2 ∈ s then ⟨p.2, h⟩ else b₀
  have hB : Measurable B := by
    apply measurable_to_countable'
    intro b
    by_cases hb : b = b₀
    · have he : B ⁻¹' {b} = (Prod.snd ⁻¹' s)ᶜ ∪ Prod.snd ⁻¹' {b.val} := by
        ext p
        by_cases hp : p.2 ∈ s <;> simp [B, hp, hb, ← Subtype.val_inj]
      rw [he]
      exact (measurable_snd hs.measurableSet).compl.union
        (measurable_snd (measurableSet_singleton _))
    · have he : B ⁻¹' {b} = Prod.snd ⁻¹' {b.val} := by
        ext p
        by_cases hp : p.2 ∈ s
        · simp [B, hp, ← Subtype.val_inj]
        · have hne : p.2 ≠ b.val := fun h => hp (h.symm ▸ b.property)
          simp [B, hp, Ne.symm hb, hne]
      rw [he]
      exact measurable_snd (measurableSet_singleton _)
  have hsAE : ∀ᵐ p ∂μ, p.2 ∈ s := by
    change (Prod.snd ⁻¹' s) ∈ ae μ
    exact (prob_compl_eq_zero_iff (measurable_snd hs.measurableSet)).2 hfull
      |> mem_ae_iff.mpr
  have hcAE : (Subtype.val ∘ B) =ᵐ[μ] Prod.snd := by
    filter_upwards [hsAE] with p hp
    simp [B, hp]
  have hΓ : P.map (fun p => (p.1, (B p).val)) = P := by
    apply Subtype.ext
    change Measure.map _ μ = μ
    refine (Measure.map_congr (g := id) ?_).trans Measure.map_id
    filter_upwards [hcAE] with p hp
    exact Prod.ext rfl hp
  have hH : letterEntropyBits μ B = groupingClassEntropy P := by
    have heB := letterEntropyBits_sum P B
    change EntropySpec.letterEntropyBits (P : Measure _) B = _
    rw [heB,
      groupingClassEntropy_eq_sum P hs.toFinset (by simpa using hmass)]
    congr 1
    let e : s ≃ {a // a ∈ hs.toFinset} :=
      Equiv.subtypeEquivRight (fun a => hs.mem_toFinset.symm)
    trans ∑ a : s, Real.negMulLog ((P.map Prod.snd : Measure (CircleWord m)).real {a.val})
    · apply Finset.sum_congr rfl
      intro a _
      congr 1
      rw [measureReal_def, measureReal_def,
        ProbabilityMeasure.map_apply' _ measurable_snd.aemeasurable (measurableSet_singleton _)]
      congr 1
      have he : B ⁻¹' {a} = (Subtype.val ∘ B) ⁻¹' {a.val} := by
        ext p
        simp [← Subtype.val_inj]
      rw [he]
      exact measure_congr (hcAE.preimage {a.val})
    · calc
        _ = ∑ a : {a // a ∈ hs.toFinset},
            Real.negMulLog ((P.map Prod.snd : Measure (CircleWord m)).real {a.val}) :=
          e.sum_comp (fun a => Real.negMulLog ((P.map Prod.snd : Measure (CircleWord m)).real {a.val}))
        _ = _ := Finset.sum_attach hs.toFinset
          (fun a => Real.negMulLog ((P.map Prod.snd : Measure (CircleWord m)).real {a}))
  have h₁ := wordCodeBound α hα P Prod.fst measurable_fst B hB
  have h₂ := pooledCodeBound α hα P Prod.fst measurable_fst B hB Subtype.val
  have hfst : P.map Prod.fst = W := Γ.property.1
  erw [hfst] at h₁
  change _ ≤ (m : ℝ) * arcEntropy α (pooledResidual (P.map (fun p => (p.1, (B p).val)))) at h₂
  erw [hΓ] at h₂
  change EntropySpec.letterEntropyBits (P : Measure _) B = _ at hH
  rw [hH] at h₁
  change _ ≤ coefficient * groupingClassEntropy P + (m : ℝ) *
    arcEntropy α (pooledResidual P) - arcWordEntropy α W
  linarith

theorem groupingGapBounds : CodeBoundSpec.groupingGapBoundsStatement := by
  classical
  intro m _ α coefficient hα hcoeff W
  have hl (c : WordGrouping m) : arcWordEntropy α W ≤
      groupingCost α coefficient (groupingJointLaw W c) := by
    let Γ : RandomizedGrouping W := ⟨_, groupingJointLaw_admissible W c⟩
    have h := groupingCostSubWordEntropy α coefficient hα W Γ
    have hn : 0 ≤ (coefficient - 1) * groupingClassEntropy Γ.val :=
      mul_nonneg (sub_nonneg.mpr hcoeff.le) (groupingClassEntropy_nonneg W Γ)
    exact sub_nonneg.mp (hn.trans h)
  let c₀ : WordGrouping m := ⟨fun _ => 1, measurable_const, by simp⟩
  let : Nonempty (WordGrouping m) := ⟨c₀⟩
  exact ⟨sub_nonneg.mpr (le_ciInf hl),
    ciInf_le ⟨arcWordEntropy α W, by rintro _ ⟨c, rfl⟩; exact hl c⟩ c₀⟩

end

end ShiftLimits
