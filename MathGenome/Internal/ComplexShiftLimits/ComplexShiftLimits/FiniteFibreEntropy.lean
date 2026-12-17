import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.FiniteFibreEntropy
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.AtomicEntropy
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

open private pointInformation_measurable from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.AtomicEntropy

namespace ComplexShiftLimits.FiniteFibreEntropy

noncomputable section

abbrev lift := @Specs.lift

private theorem ae_in_fibre {B X : Type*} [MeasurableSpace B] [MeasurableSpace X]
    [MeasurableSingletonClass B] {p : X → B} (hp : Measurable p)
    (μ : Measure X) [IsProbabilityMeasure μ] {b : B} (h : μ (p ⁻¹' {b}) = 1) :
    ∀ᵐ x ∂μ, p x = b := by
  exact (mem_ae_iff_prob_eq_one (hp (measurableSet_singleton b))).2 h

theorem singletonMass : Specs.SingletonMass := by
  intro B X _ _ _ _ ν κ _ p hp h x
  change (ν : Measure B).bind κ {x} = _
  rw [Measure.bind_apply (measurableSet_singleton x) κ.aemeasurable]
  calc
    (∫⁻ b, κ b {x} ∂(ν : Measure B)) =
        ∫⁻ b, Set.indicator {p x} (fun _ ↦ κ (p x) {x}) b ∂(ν : Measure B) := by
      refine lintegral_congr_ae (h.mono fun b hb ↦ ?_)
      by_cases he : b = p x
      · subst b
        simp
      · rw [Set.indicator_of_notMem (by simpa using he)]
        exact measure_mono_null (fun y hy ↦ by
          have hxy : y = x := hy
          subst y
          exact fun hmem ↦ he (Eq.symm hmem)) (mem_ae_iff.1 (ae_in_fibre hp (κ b) hb))
    _ = _ := by
      rw [lintegral_indicator (measurableSet_singleton _), setLIntegral_const, mul_comm]

private theorem of_ae_of_mass_ne_zero {B : Type*} [MeasurableSpace B]
    {μ : Measure B} {P : B → Prop} (h : ∀ᵐ b ∂μ, P b)
    {b : B} (hb : μ {b} ≠ 0) : P b := by
  by_contra hbad
  exact hb (measure_mono_null (fun y hy ↦ by
    have : y = b := hy
    simpa [this] using hbad) (ae_iff.1 h))

private theorem fibre_singleton_eq_inv {B X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {p : X → B} {b : B}
    (μ : Measure X) {n : ℕ} (hn : 0 < n)
    (hfull : μ (p ⁻¹' {b}) = 1) (hcard : Nat.card {x : X // p x = b} = n)
    (hequal : ∀ x y : X, p x = b → p y = b → μ {x} = μ {y})
    {x : X} (hx : p x = b) : μ {x} = (n : ℝ≥0∞)⁻¹ := by
  classical
  have : Finite {y : X // p y = b} := Nat.finite_of_card_ne_zero (hcard ▸ hn.ne')
  let := Fintype.ofFinite {y : X // p y = b}
  have hcover : (⋃ y : {y : X // p y = b}, {(y : X)}) = p ⁻¹' {b} := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_preimage]
    exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ z.property, fun hy ↦ ⟨⟨y, hy⟩, rfl⟩⟩
  have hd : Pairwise (Function.onFun Disjoint (fun y : {y : X // p y = b} ↦ {(y : X)})) :=
    fun y z h ↦ Set.disjoint_singleton.2 (fun he ↦ h (Subtype.ext he))
  have hsum : (n : ℝ≥0∞) * μ {x} = 1 := by
    rw [← hfull, ← hcover, measure_iUnion hd (fun _ ↦ measurableSet_singleton _)]
    simp_rw [fun y : {y : X // p y = b} ↦ hequal y x y.property hx]
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      hcard, nsmul_eq_mul]
  calc
    μ {x} = (n : ℝ≥0∞)⁻¹ * ((n : ℝ≥0∞) * μ {x}) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast hn.ne') (by simp), one_mul]
    _ = _ := by rw [hsum, mul_one]

private theorem finiteLiftMass {B X : Type*} [MeasurableSpace B] [StandardBorelSpace B]
    [MeasurableSpace X] [StandardBorelSpace X]
    (ν : ProbabilityMeasure B) (κ : Kernel B X) [IsMarkovKernel κ]
    (p : X → B) (hp : Measurable p) (n : ℕ) (hn : 0 < n)
    (h : ∀ᵐ b ∂(ν : Measure B),
      κ b (p ⁻¹' {b}) = 1 ∧ Nat.card {x : X // p x = b} = n ∧
        ∀ x y : X, p x = b → p y = b → κ b {x} = κ b {y})
    (x : X) : (lift ν κ : Measure X) {x} = (ν : Measure B) {p x} / (n : ℝ≥0∞) := by
  rw [singletonMass ν κ p hp (h.mono fun _ hb ↦ hb.1), div_eq_mul_inv]
  by_cases hz : (ν : Measure B) {p x} = 0
  · simp [hz]
  · have hb := of_ae_of_mass_ne_zero h hz
    rw [fibre_singleton_eq_inv (κ (p x)) hn hb.1 hb.2.1 hb.2.2 rfl]

private theorem pointInformation_div {B X : Type*} [MeasurableSpace B] [MeasurableSpace X]
    (ν : ProbabilityMeasure B) (μ : ProbabilityMeasure X) (b : B) (x : X)
    (n : ℕ) (hn : 0 < n)
    (hm : (μ : Measure X) {x} = (ν : Measure B) {b} / (n : ℝ≥0∞)) :
    EntropySpec.pointInformation μ x =
      EntropySpec.pointInformation ν b + ENNReal.ofReal (Real.logb 2 n) := by
  by_cases hz : (ν : Measure B) {b} = 0
  · simp [EntropySpec.pointInformation, hm, hz]
  · have hq : (μ : Measure X) {x} ≠ 0 := by
      rw [hm, div_eq_mul_inv]
      exact mul_ne_zero hz (by simp)
    have hlog : Real.logb 2 ((ν : Measure B) {b}).toReal ≤ 0 :=
      Real.logb_nonpos (by norm_num) ENNReal.toReal_nonneg
        (ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using prob_le_one))
    have hnlog : 0 ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
    have hreal : ((ν : Measure B) {b}).toReal ≠ 0 :=
      (ENNReal.toReal_pos hz (measure_ne_top _ _)).ne'
    simp only [EntropySpec.pointInformation, ite_eq_right hz, ite_eq_right hq]
    rw [hm, ENNReal.toReal_div, ENNReal.toReal_natCast,
      Real.logb_div hreal (by exact_mod_cast hn.ne'), neg_sub, sub_eq_add_neg, add_comm,
      ENNReal.ofReal_add (neg_nonneg.mpr hlog) hnlog]

theorem finiteUniform : Specs.FiniteUniform := by
  intro B X _ _ _ _ ν κ _ p hp n hn h
  change EntropySpec.atomicEntropy (lift ν κ) = _
  unfold EntropySpec.atomicEntropy
  change (∫⁻ x, EntropySpec.pointInformation (lift ν κ) x
      ∂(ν : Measure B).bind κ) = _
  rw [Measure.lintegral_bind κ.aemeasurable (pointInformation_measurable (lift ν κ)).aemeasurable]
  have hfor (b : B) (hb : κ b (p ⁻¹' {b}) = 1) :
      (∫⁻ x, EntropySpec.pointInformation (lift ν κ) x ∂κ b) =
        EntropySpec.pointInformation ν b + ENNReal.ofReal (Real.logb 2 n) := by
    rw [← show (∫⁻ _ : X, EntropySpec.pointInformation ν b +
        ENNReal.ofReal (Real.logb 2 n) ∂κ b) = EntropySpec.pointInformation ν b +
          ENNReal.ofReal (Real.logb 2 n) by simp [lintegral_const]]
    refine lintegral_congr_ae ((ae_in_fibre hp (κ b) hb).mono fun x hx ↦ ?_)
    exact pointInformation_div ν (lift ν κ) b x n hn
      (by simpa only [hx] using finiteLiftMass ν κ p hp n hn h x)
  rw [lintegral_congr_ae (h.mono fun b hb ↦ hfor b hb.1),
    lintegral_add_right _ measurable_const]
  simp [lintegral_const]

theorem nonatomic : Specs.Nonatomic := by
  intro B X _ _ _ _ ν κ _ h
  have hz (x : X) : (lift ν κ : Measure X) {x} = 0 := by
    change (ν : Measure B).bind κ {x} = 0
    rw [Measure.bind_apply (measurableSet_singleton x) κ.aemeasurable,
      lintegral_congr_ae (h.mono fun b hb ↦ hb x), lintegral_zero]
  simp [EntropySpec.atomicEntropy, EntropySpec.pointInformation, hz]

theorem injectiveObservation : Specs.InjectiveObservation := by
  intro X Y _ _ _ _ μ f hf hi
  exact AtomicEntropy.embeddingInvariant μ (hf.measurableEmbedding hi)

private def fibreEquivKernel {B X : Type*} [Group B] [Group X]
    (p : X →* B) {b : B} (a : X) (ha : p a = b) :
    p.ker ≃ {x : X // p x = b} where
  toFun t := ⟨a * (t : X), by simp [ha, MonoidHom.mem_ker.mp t.property]⟩
  invFun x := ⟨a⁻¹ * (x : X), by
    rw [MonoidHom.mem_ker, map_mul, map_inv, ha, x.property, inv_mul_cancel]⟩
  left_inv t := Subtype.ext (inv_mul_cancel_left a (t : X))
  right_inv x := Subtype.ext (mul_inv_cancel_left a (x : X))

theorem uniformRoots : Specs.UniformRoots := by
  intro ν κ _ r hr h
  let p := powMonoidHom (α := Circle) r
  have hp : Measurable p := (continuous_id.pow r).measurable
  have : NeZero r := ⟨hr.ne'⟩
  have hker : Nat.card p.ker = r := by
    have e : p.ker ≃ rootsOfUnity r Circle :=
      Equiv.subtypeEquiv (toUnits (G := Circle)).toEquiv (fun z ↦ by
        rw [MonoidHom.mem_ker, mem_rootsOfUnity']
        rfl)
    exact (Nat.card_congr e).trans (HasEnoughRootsOfUnity.natCard_rootsOfUnity Circle r)
  have hfull : ∀ᵐ b ∂(ν : Measure Circle),
      κ b (p ⁻¹' {b}) = 1 ∧ Nat.card {x : Circle // p x = b} = r ∧
        ∀ x y : Circle, p x = b → p y = b → κ b {x} = κ b {y} := by
    refine h.mono fun b hb ↦ ⟨hb.1, ?_, hb.2⟩
    obtain ⟨a, ha⟩ := (Circle.isQuotientCoveringMap_npow r).surjective b
    exact (Nat.card_congr (fibreEquivKernel p a ha)).symm.trans hker
  exact ⟨finiteLiftMass ν κ p hp r hr hfull, finiteUniform ν κ p hp r hr hfull⟩

private theorem invariantSingletons {G : Type*} [Group G]
    [MeasurableSpace G] [MeasurableSingletonClass G] [MeasurableMul G]
    (μ : Measure G) [Measure.IsMulLeftInvariant μ] (x y : G) :
    μ {x} = μ {y} := by
  have hpre : (fun z ↦ (y * x⁻¹) * z) ⁻¹' {y} = {x} := by
    ext z
    change (y * x⁻¹) * z = y ↔ z = x
    rw [mul_assoc, mul_eq_left, inv_mul_eq_one, eq_comm]
  rw [← hpre, measure_preimage_mul]

private theorem infiniteInvariantSingleton {G : Type*} [Group G] [Infinite G]
    [MeasurableSpace G] [MeasurableSingletonClass G] [MeasurableMul G]
    (η : ProbabilityMeasure G) [Measure.IsMulLeftInvariant (η : Measure G)] (x : G) :
    (η : Measure G) {x} = 0 := by
  by_contra hn
  let e := Infinite.natEmbedding G
  let s : ℕ → Set G := fun i ↦ {e i}
  have hd : Pairwise (Function.onFun Disjoint s) :=
    fun i j hij ↦ Set.disjoint_singleton.2 (fun he ↦ hij (e.injective he))
  have hs : (η : Measure G) (⋃ i, s i) = ⊤ := by
    rw [measure_iUnion hd (fun _ ↦ measurableSet_singleton _)]
    simp_rw [s, fun i : ℕ ↦ invariantSingletons (η : Measure G) (e i) x]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hn
  exact measure_ne_top (η : Measure G) _ hs

theorem haarCosets : Specs.HaarCosets := by
  intro B X _ _ _ _ _ _ _ p hp ν κ _ η _ h
  classical
  have : MeasurableMul p.ker :=
    ⟨fun a ↦ (measurable_subtype_coe.const_mul (a : X)).subtype_mk,
     fun a ↦ (measurable_subtype_coe.mul_const (a : X)).subtype_mk⟩
  have hfibre (b : B) (a : X) (ha : p a = b)
      (hκ : κ b = (η : Measure p.ker).map (fun t : p.ker ↦ a * (t : X))) :
      κ b (p ⁻¹' {b}) = 1 ∧ ∀ x : X, κ b {x} =
        if hx : p x = b then (η : Measure p.ker) { (fibreEquivKernel p a ha).symm ⟨x, hx⟩ }
        else 0 := by
    let f := fibreEquivKernel p a ha
    have hm : Measurable (fun t : p.ker ↦ a * (t : X)) :=
      measurable_subtype_coe.const_mul a
    constructor
    · rw [hκ, Measure.map_apply hm (hp (measurableSet_singleton b))]
      have hpre : (fun t : p.ker ↦ a * (t : X)) ⁻¹' (p ⁻¹' {b}) = Set.univ := by
        ext t
        simp [ha, MonoidHom.mem_ker.mp t.property]
      rw [hpre, measure_univ]
    · intro x
      rw [hκ, Measure.map_apply hm (measurableSet_singleton x)]
      split_ifs with hx
      · congr 1
        ext t
        change (f t : X) = x ↔ t = f.symm ⟨x, hx⟩
        rw [Equiv.eq_symm_apply]
        exact ⟨fun he ↦ Subtype.ext (a1 := f t) (a2 := ⟨x, hx⟩) he,
          fun he ↦ congrArg Subtype.val he⟩
      · have hpre : (fun t : p.ker ↦ a * (t : X)) ⁻¹' {x} = ∅ := by
          ext t
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
          intro hh
          exact hx (hh ▸ (f t).property)
        rw [hpre, measure_empty]
  constructor
  · intro hn
    have hfull : ∀ᵐ b ∂(ν : Measure B),
        κ b (p ⁻¹' {b}) = 1 ∧ Nat.card {x : X // p x = b} = Nat.card p.ker ∧
          ∀ x y : X, p x = b → p y = b → κ b {x} = κ b {y} := by
      refine h.mono fun b ⟨a, ha, hκ⟩ ↦ ?_
      obtain ⟨hs, hm⟩ := hfibre b a ha hκ
      refine ⟨hs, (Nat.card_congr (fibreEquivKernel p a ha)).symm, ?_⟩
      intro x y hx hy
      rw [hm x, hm y, dite_eq_left hx, dite_eq_left hy]
      exact invariantSingletons (η : Measure p.ker) _ _
    exact ⟨finiteLiftMass ν κ p hp _ hn hfull, finiteUniform ν κ p hp _ hn hfull⟩
  · intro hz
    have : Infinite p.ker := by
      rcases finite_or_infinite p.ker with hfin | hinf
      · exact False.elim (Nat.card_pos.ne' hz)
      · exact hinf
    refine nonatomic ν κ (h.mono fun b ⟨a, ha, hκ⟩ x ↦ ?_)
    rw [(hfibre b a ha hκ).2 x]
    split_ifs
    · exact infiniteInvariantSingleton η _
    · rfl

theorem finiteIndexLattice : Specs.FiniteIndexLattice := by
  intro s v p hrow ν κ _ η _ h index hp hc
  have hm : Measurable p := by
    apply Measurable.of_eval
    intro i
    simp_rw [hrow]
    exact Finset.measurable_prod _ fun j _ ↦ (continuous_apply j |>.zpow (v i j)).measurable
  have hn : 0 < Nat.card p.ker := hc.symm ▸ hp
  simpa only [hc] using (haarCosets p hm ν κ η h).1 hn

end
end ComplexShiftLimits.FiniteFibreEntropy
