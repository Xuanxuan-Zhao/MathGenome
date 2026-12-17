import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Prediction
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.KernelFields
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ResidueLimits
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Function.FactorsThrough
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ZeroBackground
import Batteries.Tactic.OpenPrivate

open MeasureTheory Set MeasurableSpace Function
open scoped ENNReal BigOperators
open ShiftLimits.ProcessSpec ComplexShiftLimits.EntropySpec

namespace ArithmeticShiftLaws.Prediction

open PredictionSpecs ResidueSpecs

open private map_completion from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel

private abbrev R := OrdinaryV89.ProfiniteInt

private theorem measurable_translate (j : ℤ) : Measurable (translateValue j) :=
  measurable_id.add measurable_const

private theorem translate_zero (z : R) : translateValue 0 z = z := by
  simp [translateValue, diagonalValue]

private theorem translate_succ (j : ℤ) (z : R) :
    translateValue j (translateValue 1 z) = translateValue (j + 1) z := by
  simp [translateValue, diagonalValue, add_comm, add_left_comm]

private theorem integrate_completion {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, f ω ∂P.completion) = ∫⁻ ω, f ω ∂P := by
  have hid : @MeasurePreserving (NullMeasurableSpace Ω P) Ω _ inferInstance id P.completion P :=
    ⟨fun _ hs => hs.nullMeasurableSet, (map_completion P measurable_id).trans Measure.map_id⟩
  exact hid.lintegral_comp hf

private theorem mass_measurable {E : Type*} [MeasurableSpace E] {s : Set E}
    (hs : MeasurableSet s) : Measurable (fun ν : ProbabilityMeasure E => (ν : Measure E) s) :=
  (Measure.measurable_coe hs).comp measurable_subtype_coe

set_option backward.isDefEq.respectTransparency false in
private theorem residue_rectangle {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (p : ProbabilityMeasure Ω) (Z : Ω → R) (X : Ω → Path E)
    (k : R → ProbabilityMeasure E) (h : IsResidueSampling p Z X k)
    (s : Set R) (hs : MeasurableSet s) (J : Finset ℤ) (t : ℤ → Set E)
    (ht : ∀ j, MeasurableSet (t j)) :
    (p : Measure Ω) {ω | Z ω ∈ s ∧ ∀ j ∈ J, X ω j ∈ t j} =
      ∫⁻ z in s, ∏ j ∈ J, (k (translateValue j z) : Measure E) (t j) ∂haarValue := by
  let P : Measure Ω := p
  let B (ω : Ω) (j : ℤ) := translateValue j (Z ω)
  let K (ω : Ω) (j : ℤ) := k (B ω j)
  have hsB : @MeasurableSet Ω (observedField P B univ) (Z ⁻¹' s) := by
    apply le_eventuallyMeasurableSpace
    let i : (univ : Set ℤ) := ⟨0, mem_univ _⟩
    have hm : Measurable (fun (z : ↥(univ : Set ℤ) → R) => z i) := measurable_pi_apply i
    convert (hm hs).preimage (comap_measurable _ : Measurable[MeasurableSpace.comap
      (fun (ω : Ω) (j : (univ : Set ℤ)) => B ω j) inferInstance] _) using 1
    ext ω
    simp [i, B, translate_zero]
  have hm : Measurable (fun z => ∏ j ∈ J, (k (translateValue j z) : Measure E) (t j)) :=
    Finset.measurable_prod _ fun j _ => (mass_measurable (ht j)).comp
      (h.2.2.1.comp (measurable_translate j))
  have hi := (h.2.2.2.2 J).2 (univ.pi fun j : J => t j) (MeasurableSet.univ_pi fun j => ht j)
    (Z ⁻¹' s) hsB
  have hset : {ω | Z ω ∈ s ∧ ∀ j ∈ J, X ω j ∈ t j} =
      Z ⁻¹' s ∩ (fun ω (j : J) => X ω j) ⁻¹' (univ.pi fun j : J => t j) := by
    ext ω
    simp
  rw [hset, ← Measure.completion_apply P, ← hi]
  have hb (ω : Ω) : (finiteKernelProduct K J ω : Measure (J → E))
      (univ.pi fun j : J => t j) = ∏ j ∈ J, (k (translateValue j (Z ω)) : Measure E) (t j) := by
    rw [finiteKernelProduct, ProbabilityMeasure.coe_mk, Measure.pi_pi]
    exact J.prod_attach (fun j => (k (translateValue j (Z ω)) : Measure E) (t j))
  rw [lintegral_congr (fun ω : NullMeasurableSpace Ω P => hb ω)]
  rw [← lintegral_indicator (h.1.measurable hs).nullMeasurableSet,
    ← lintegral_indicator hs]
  change (∫⁻ ω, (s.indicator (fun z => ∏ j ∈ J,
    (k (translateValue j z) : Measure E) (t j))) (Z ω) ∂P.completion) = _
  exact (integrate_completion P ((hm.indicator hs).comp h.1.measurable)).trans
    (h.1.lintegral_comp (hm.indicator hs))

set_option backward.isDefEq.respectTransparency false in
private theorem residue_joint_stationary {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (p : ProbabilityMeasure Ω) (Z : Ω → R) (X : Ω → Path E)
    (k : R → ProbabilityMeasure E) (h : IsResidueSampling p Z X k) :
    Stationary (p.map (fun ω => pairPaths (fun j => translateValue j (Z ω)) (X ω))) := by
  classical
  let T : R → R := translateValue 1
  let F (ω : Ω) := (Z ω, X ω)
  let G (ω : Ω) : R × Path E := (T (Z ω), shift (X ω))
  let H (zx : R × Path E) : Path (R × E) := pairPaths (fun j => translateValue j zx.1) zx.2
  have hT : MeasurePreserving T haarValue haarValue :=
    ResidueLimits.translationInvariant (diagonalValue 1)
  have hF : Measurable F := h.1.measurable.prodMk h.2.1
  have hshift : Measurable (shift : Path E → Path E) :=
    measurable_pi_iff.mpr fun j => measurable_pi_apply (j + 1)
  have hG : Measurable G := (hT.measurable.comp h.1.measurable).prodMk (hshift.comp h.2.1)
  have hH : Measurable H := measurable_pi_iff.mpr fun j =>
    ((measurable_translate j).comp measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd)
  let C := squareCylinders (fun _ : ℤ => {s : Set E | MeasurableSet s})
  let D := {s : Set R | MeasurableSet s}
  have hCuniv : univ ∈ C := ⟨∅, fun _ => univ, by simp, by simp⟩
  have hspan : IsCountablySpanning C := ⟨fun _ => univ, fun _ => hCuniv, iUnion_const _⟩
  have hgen : MeasurableSpace.generateFrom (image2 (· ×ˢ ·) D C) =
      (inferInstance : MeasurableSpace (R × Path E)) :=
    generateFrom_eq_prod generateFrom_measurableSet
      generateFrom_squareCylinders isCountablySpanning_measurableSet
      hspan
  have hmaps : (p : Measure Ω).map G = (p : Measure Ω).map F := by
    apply ext_of_generate_finite _ hgen.symm
      (isPiSystem_measurableSet.prod
        (isPiSystem_squareCylinders (fun _ => isPiSystem_measurableSet) fun _ => MeasurableSet.univ))
    · rintro _ ⟨s, hs, _, ⟨J, t, ht, rfl⟩, rfl⟩
      change MeasurableSet s at hs
      have ht' (j : ℤ) : MeasurableSet (t j) := ht j (mem_univ j)
      rw [Measure.map_apply hG (hs.prod (MeasurableSet.pi J.countable_toSet fun j _ => ht' j)),
        Measure.map_apply hF (hs.prod (MeasurableSet.pi J.countable_toSet fun j _ => ht' j))]
      let e : ℤ ↪ ℤ := (Equiv.addRight (1 : ℤ)).toEmbedding
      have he (j : ℤ) : e j = j + 1 := rfl
      have hevent : G ⁻¹' (s ×ˢ (↑J : Set ℤ).pi t) =
          {ω | Z ω ∈ T ⁻¹' s ∧ ∀ j ∈ J.map e, X ω j ∈ t (j - 1)} := by
        ext ω
        simp [G, shift, he]
      rw [hevent, residue_rectangle p Z X k h _ (hT.measurable hs) _ _ (fun j => ht' (j - 1))]
      change _ = (p : Measure Ω) {ω | Z ω ∈ s ∧ ∀ j ∈ J, X ω j ∈ t j}
      rw [residue_rectangle p Z X k h s hs J t ht']
      have hf : Measurable (fun z => ∏ j ∈ J, (k (translateValue j z) : Measure E) (t j)) :=
        Finset.measurable_prod _ fun j _ => (mass_measurable (ht' j)).comp
          (h.2.2.1.comp (measurable_translate j))
      rw [← lintegral_indicator (hT.measurable hs), ← lintegral_indicator hs,
        ← hT.lintegral_comp (hf.indicator hs)]
      apply lintegral_congr
      intro z
      by_cases hz : T z ∈ s
      · simp [hz, Set.indicator_of_mem, Finset.prod_map, he, T, translate_succ]
      · simp [hz]
    · simp
  apply ProbabilityMeasure.toMeasure_injective
  change ((p : Measure Ω).map (H ∘ F)).map shift = (p : Measure Ω).map (H ∘ F)
  have heq : shift ∘ (H ∘ F) = H ∘ G := by
    funext ω j
    simp [H, F, G, shift, pairPaths, T, translate_succ]
  calc
    _ = (p : Measure Ω).map (shift ∘ (H ∘ F)) := Measure.map_map (measurable_pi_iff.mpr fun j => measurable_pi_apply (j + 1)) (hH.comp hF)
    _ = (p : Measure Ω).map (H ∘ G) := congrArg (fun f => (p : Measure Ω).map f) heq
    _ = ((p : Measure Ω).map G).map H := (Measure.map_map hH hG).symm
    _ = ((p : Measure Ω).map F).map H := congrArg (Measure.map H) hmaps
    _ = _ := Measure.map_map hH hF

private theorem recover_residue_kernel {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [StandardBorelSpace E] (p : ProbabilityMeasure Ω) (Z : Ω → R) (X : Ω → Path E)
    (k : R → ProbabilityMeasure E) (h : IsResidueSampling p Z X k) :
    ∃ q : Path E → Path (ProbabilityMeasure E),
      (fun ω => k (Z ω)) =ᵐ[(p : Measure Ω)] (fun ω => q (X ω) 0) ∧
      KernelFieldsSpecs.ObservedKernel (p.map X) q ∧
      IsConditionalLaw (p : Measure Ω) (observedField (p : Measure Ω) X {j | j < 0})
        (fun ω => X ω 0) (fun ω => k (Z ω)) ∧
      processEntropy (p.map X) =
        ∫⁻ ω : NullMeasurableSpace Ω (p : Measure Ω), atomicEntropy (k (Z ω))
          ∂(p : Measure Ω).completion := by
  let B (ω : Ω) := ComplexShiftLimits.ZeroBackgroundSpec.profiniteResiduePath (Z ω)
  let K (ω : Ω) (j : ℤ) := k (translateValue j (Z ω))
  have hb : Measurable ComplexShiftLimits.ZeroBackgroundSpec.profiniteResiduePath :=
    measurable_pi_iff.mpr fun j => measurable_translate j
  have hz : processEntropy (p.map B) = 0 := by
    have hmap : p.map B = ComplexShiftLimits.ZeroBackgroundSpec.profiniteResidueLaw :=
      ProbabilityMeasure.toMeasure_injective
        ((Measure.map_map hb h.1.measurable).symm.trans
          (congrArg (Measure.map ComplexShiftLimits.ZeroBackgroundSpec.profiniteResiduePath) h.1.map_eq))
    rw [hmap]
    exact ComplexShiftLimits.profiniteResidueEntropyZero
  obtain ⟨q, hq, hobs, _, _, _, hsite, _, _, hent⟩ :=
    KernelFields.realizedRecovery p B X (hb.comp h.1.measurable) h.2.1
        (residue_joint_stationary p Z X k h) hz K h.2.2.2
  refine ⟨q, ?_, hobs, ?_, ?_⟩
  · filter_upwards [hq] with ω hω
    have heq := congrFun hω (0 : ℤ)
    exact (congrArg k (translate_zero (Z ω))).symm.trans heq
  · simpa only [K, translate_zero] using hsite 0
  · simpa only [K, translate_zero] using hent

theorem residueEntropy : ResidueEntropy := by
  intro Ω E _ _ _ p Z X k h
  obtain ⟨_, _, _, _, he⟩ := recover_residue_kernel p Z X k h
  have hf := ComplexShiftLimits.AtomicEntropy.measurableInLaw.comp h.2.2.1
  exact he.trans ((integrate_completion (p : Measure Ω) (hf.comp h.1.measurable)).trans
      (h.1.lintegral_comp hf))

private theorem measurable_maximizer {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    [Finite E] [Nonempty E] [MeasurableSingletonClass E] (f : E → A → ℝ≥0∞) (hf : ∀ a, Measurable (f a)) :
    ∃ g : A → E, Measurable g ∧ ∀ x a, f a x ≤ f (g x) x := by
  classical
  let := Fintype.ofFinite E
  suffices ∀ J : Finset E, ∃ g : A → E, Measurable g ∧
      ∀ x a, a ∈ J → f a x ≤ f (g x) x by
    obtain ⟨g, hg, hmax⟩ := this Finset.univ
    exact ⟨g, hg, fun x a => hmax x a (Finset.mem_univ a)⟩
  intro J
  induction J using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => Classical.choice inferInstance, measurable_const, by simp⟩
  | @insert a J ha ih =>
    obtain ⟨g, hg, hmax⟩ := ih
    have hm : Measurable (fun x => f (g x) x) :=
      (measurable_from_prod_countable_right (f := fun z : E × A => f z.1 z.2) hf).comp
        (hg.prodMk measurable_id)
    let s := {x | f (g x) x ≤ f a x}
    refine ⟨s.piecewise (fun _ => a) g, measurable_const.piecewise (measurableSet_le hm (hf a)) hg, ?_⟩
    intro x b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · by_cases hx : x ∈ s
      · simp [Set.piecewise_eq_of_mem s _ _ hx]
      · exact Set.piecewise_eq_of_notMem s _ _ hx ▸ le_of_not_ge hx
    · by_cases hx : x ∈ s
      · simpa only [Set.piecewise_eq_of_mem s _ _ hx] using (hmax x b hb).trans hx
      · simpa only [Set.piecewise_eq_of_notMem s _ _ hx] using hmax x b hb

set_option backward.isDefEq.respectTransparency false in
private theorem success_probability {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSingletonClass E] [Fintype E] (P : Measure Ω)
    {Y : Ω → E} (hY : Measurable Y) {K : Ω → ProbabilityMeasure E} (hK : Measurable K)
    {G : MeasurableSpace Ω} (hc : @IsConditionalLaw Ω E mΩ _ P G Y K) {g : Ω → E}
    (hg : Measurable[mΩ] g) (hgG : Measurable[G] g) :
    P {ω | g ω = Y ω} = ∫⁻ ω, (K ω : Measure E) {g ω} ∂P := by
  classical
  let A (a : E) := g ⁻¹' {a}
  let B (a : E) := A a ∩ Y ⁻¹' {a}
  let f (a : E) := fun ω => (K ω : Measure E) {a}
  have hAg a : @MeasurableSet Ω mΩ (A a) := hg (measurableSet_singleton a)
  have hB a : @MeasurableSet Ω mΩ (B a) := (hAg a).inter (hY (measurableSet_singleton a))
  have hdisj : Pairwise (Disjoint on B) := by
    intro a b hab
    refine Set.disjoint_left.mpr fun ω hωa hωb => hab ?_
    exact (show g ω = a from hωa.1).symm.trans (show g ω = b from hωb.1)
  have hset : {ω | g ω = Y ω} = ⋃ a, B a := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, B, A, mem_inter_iff, mem_preimage, mem_singleton_iff]
    exact ⟨fun h => ⟨Y ω, h, rfl⟩, fun ⟨a, h₁, h₂⟩ => h₁.trans h₂.symm⟩
  have hf a : Measurable[mΩ] ((A a).indicator (f a)) :=
    ((mass_measurable (measurableSet_singleton a)).comp hK).indicator (hAg a)
  have he a : P (B a) = ∫⁻ ω, (A a).indicator (f a) ω ∂P := by
    calc
      _ = P.completion (B a) := (Measure.completion_apply _ _).symm
      _ = ∫⁻ ω in A a, f a ω ∂P.completion :=
        (hc.2 _ (measurableSet_singleton a) _ (hgG (measurableSet_singleton a))).symm
      _ = ∫⁻ ω, (A a).indicator (f a) ω ∂P.completion :=
        (lintegral_indicator (hAg a).nullMeasurableSet _).symm
      _ = _ := @integrate_completion Ω mΩ P _ (hf a)
  rw [hset, measure_iUnion hdisj hB, tsum_fintype]
  simp_rw [he]
  rw [← lintegral_finsetSum Finset.univ (fun a _ => hf a)]
  apply lintegral_congr
  intro ω
  rw [Finset.sum_eq_single (g ω)]
  · simp [A, f]
  · intro a _ ha
    simp [A, ha.symm]
  · simp

theorem residuePrediction : ResiduePrediction := by
  classical
  intro Ω E _ _ _ _ p Z X k h
  let : Fintype E := Fintype.ofFinite E
  let : Nonempty E := (k 0).nonempty
  obtain ⟨q, he, hobs, hc, _⟩ := recover_residue_kernel p Z X k h
  let past (x : Path E) (j : {j : ℤ // j < 0}) := x j
  have hqm : Measurable[MeasurableSpace.comap past inferInstance] (fun x => q x 0) := hobs.1 0
  have hscore (a : E) : ∃ f : ({j : ℤ // j < 0} → E) → ℝ≥0∞, Measurable f ∧
      ∀ x : Path E, (q x 0 : Measure E) {a} = f (past x) := by
    obtain ⟨f, hf, heq⟩ :=
      ((mass_measurable (measurableSet_singleton a)).comp hqm).exists_eq_measurable_comp
    exact ⟨f, hf, congrFun heq⟩
  choose f hf hqf using hscore
  obtain ⟨g₀, hg₀, hmax⟩ := measurable_maximizer f hf
  have hm : Measurable (fun z : R => ⨆ a : E, (k z : Measure E) {a}) :=
    Measurable.iSup fun a => (mass_measurable (measurableSet_singleton a)).comp h.2.2.1
  have hpast : Measurable past := measurable_pi_iff.mpr fun j => measurable_pi_apply (j : ℤ)
  have hsuccess (g : ({j : ℤ // j < 0} → E) → E) (hg : Measurable g) :
      (p : Measure Ω) {ω | g (past (X ω)) = X ω 0} =
        ∫⁻ ω, (k (Z ω) : Measure E) {g (past (X ω))} ∂(p : Measure Ω) := by
    have hgG : Measurable[observedField (p : Measure Ω) X {j | j < 0}]
        (fun ω => g (past (X ω))) := by
      exact (hg.comp (comap_measurable (past ∘ X))).mono
        (show MeasurableSpace.comap (past ∘ X) inferInstance ≤
          completedField (p : Measure Ω) (MeasurableSpace.comap (past ∘ X) inferInstance)
          from le_eventuallyMeasurableSpace) le_rfl
    exact success_probability _ ((measurable_pi_apply (0 : ℤ)).comp h.2.1)
      (h.2.2.1.comp h.1.measurable) hc (hg.comp (hpast.comp h.2.1)) hgG
  constructor
  · refine ⟨g₀, hg₀, ?_⟩
    rw [← h.1.lintegral_comp hm, hsuccess g₀ hg₀]
    apply lintegral_congr_ae
    filter_upwards [he] with ω hω
    have hqω (a : E) : (k (Z ω) : Measure E) {a} = f a (past (X ω)) := by
      rw [show k (Z ω) = q (X ω) 0 from hω, hqf]
    simp_rw [hqω]
    exact le_antisymm (iSup_le (hmax _)) (le_iSup (fun a : E => f a (past (X ω))) _)
  · rintro s ⟨g, hg, rfl⟩
    rw [hsuccess g hg, ← h.1.lintegral_comp hm]
    exact lintegral_mono fun ω => le_iSup (fun a : E => (k (Z ω) : Measure E) {a}) _

end ArithmeticShiftLaws.Prediction
