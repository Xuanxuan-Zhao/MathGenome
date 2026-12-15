import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingRemoveWeight
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingLift
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRowLaws
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace OrdinaryV89.CodingRemoveWeight

open CodingModelSpec CodingObservableSpec CodingTestsSpec CodingTableSpec
open CodingCodeSpec CodingLiftSpec CodingRowsSpec CodingRemoveWeightSpec
open CodingBackgroundSpec (information message longCutoff samplePhase initialInformation)

noncomputable section
universe u
variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {M : PrefixModel Ω}
variable {κ : ℝ} {N : ℕ+}

abbrev prediction := @CodingRemoveWeightSpec.prediction

private theorem abs_sign (V : Observable M) (a : ℕ+) : |V.χ a| = 1 := by
  rcases V.sign a with h | h <;> simp [h]

theorem bounded : boundedStatement := by
  intro Ω _ M κ N D V b g hg x n
  unfold CodingRemoveWeightSpec.prediction
  rw [abs_mul, abs_mul, abs_sign, mul_one, abs_of_nonneg (D.w₀.bounds _).1]
  exact (mul_le_mul_of_nonneg_right (D.w₀.bounds _).2 (abs_nonneg _)).trans
    (by simpa only [one_mul] using hg _ _)

private def tagWeight (b : Table κ N.val) (π : CodingWeightSpec.DivisorLaw)
    (t : Auxiliary b π) : ℝ≥0∞ :=
  ENNReal.ofReal (π.mass t.1.val) * (t.1.val.val : ℝ≥0∞)⁻¹ *
    (segmentCount b t.1.val : ℝ≥0∞)⁻¹

private theorem taggedLaw (b : Table κ N.val) (π : CodingWeightSpec.DivisorLaw)
    (μ : Measure Ω) [SFinite μ] :
    (auxiliaryLaw b π).prod μ =
      ∑ t : Auxiliary b π, tagWeight b π t • μ.map (Prod.mk t) := by
  classical
  simp only [auxiliaryLaw, tagWeight, ← Measure.sum_fintype, Measure.prod_sum_left,
    Measure.prod_smul_left, Measure.dirac_prod]

private theorem ae_tagged (b : Table κ N.val) (π : CodingWeightSpec.DivisorLaw)
    (μ : Measure Ω) [SFinite μ] {p : Auxiliary b π × Ω → Prop}
    (h : ∀ t, ∀ᵐ x ∂μ, p (t, x)) :
    ∀ᵐ x ∂(auxiliaryLaw b π).prod μ, p x := by
  classical
  rw [taggedLaw, ae_finsetSum_measure_iff]
  intro t _
  exact Measure.ae_smul_measure ((measurableEmbedding_prodMk_left t).ae_map_iff.mpr (h t)) _

private theorem lift_nonsingular (b : Table κ N.val) (a : ℕ+) (α j : ℕ) :
    QuasiMeasurePreserving (liftedSample M b a α j)
      M.toPrefixData.reference M.toPrefixData.reference :=
  (CodingObservable.shift_preserves M (-(α : ℤ))).2.quasiMeasurePreserving.comp
    ((CodingObservable.dilation_nonsingular M a).comp
      (CodingObservable.shift_preserves M (-((j * starredLength (scale b) N.val : ℕ) : ℤ))).2.quasiMeasurePreserving)

private theorem readable_cutoff (D : Block M N) (b : Table κ N.val)
    (n : Fin (starredLength (scale b) N.val)) :
    Measurable[sourceInformation M.toPrefixData b]
      (fun x => D.w₀.toFun (M.z x + (n.val : ProfiniteInt))) := by
  classical
  let reconstruct (v : (p : ↥D.primes) → PrimeIntegers p.val) : ProfiniteInt :=
    fun p => if hp : p ∈ D.primes then v ⟨p,hp⟩ else 0
  have hr : Measurable reconstruct := by
    apply measurable_pi_iff.mpr
    intro p
    by_cases hp : p ∈ D.primes
    · simpa [reconstruct, hp] using (measurable_pi_apply (⟨p,hp⟩ : ↥D.primes))
    · simp [reconstruct, hp]
  have hz : Measurable[sourceInformation M.toPrefixData b]
      (fun x (p : ↥D.primes) => M.z x p.val) := by
    refine @Measurable.of_eval Ω _ _ (sourceInformation M.toPrefixData b) _ _ fun p => ?_
    apply Measurable.of_comap_le
    exact (le_iSup (fun q : {q : Nat.Primes // (q.val : ℝ) ≤ (N.val : ℝ)} =>
      MeasurableSpace.comap (fun x => M.z x q.val) inferInstance)
      ⟨p.val, by exact_mod_cast D.primes_le p.val p.property⟩).trans
        (le_sup_right.trans le_sup_left)
  have he (x : Ω) : D.w₀.toFun (M.z x + (n.val : ProfiniteInt)) =
      D.w₀.toFun (reconstruct (fun p => M.z x p.val) + (n.val : ProfiniteInt)) := by
    apply D.w₀.dependsOn
    intro p hp
    simp [CodingWeightSpec.valuation, reconstruct, hp, Pi.add_apply]
  rw [funext he]
  exact (D.w₀.measurable.comp (hr.add measurable_const)).comp hz

private theorem eventually_comp {X Y Z : Type*} [MeasurableSpace Z]
    {mX : MeasurableSpace X} {mY : MeasurableSpace Y}
    {lX : Filter X} {lY : Filter Y} [CountableInterFilter lX] [CountableInterFilter lY]
    {f : X → Y} {g : Y → Z} (hf : @Measurable X Y mX mY f)
    (hmap : Tendsto f lX lY) (hg : EventuallyMeasurable mY lY g) :
    EventuallyMeasurable mX lX (g ∘ f) := by
  intro s hs
  obtain ⟨A, hA, he⟩ := hg hs
  exact ⟨f ⁻¹' A, hf hA, hmap.eventually he⟩

set_option maxHeartbeats 1200000 in
theorem readable : readableStatement := by
  classical
  intro Ω mΩ M κ N D V b hκ g hg
  let R := M.toPrefixData.reference
  let τ := Auxiliary b D.law
  let B := liftedInformation D V b hκ
  letI : MeasurableSpace (τ × Ω) := MeasurableSpace.prod inferInstance mΩ
  let l (t : τ) := liftedSample M b t.1.val t.2.1.val t.2.2.val
  let Bₜ (t : τ) := sourceInformation M.toPrefixData b ⊔ MeasurableSpace.comap (message V b hκ ∘ l t) inferInstance
  have hl (t : τ) : @Measurable Ω Ω (Bₜ t) (information V b hκ) (l t) := by
    apply Measurable.of_comap_le
    change (initialInformation M.toPrefixData b ⊔
      MeasurableSpace.comap (message V b hκ) inferInstance).comap (l t) ≤ Bₜ t
    rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp]
    exact sup_le_sup_right (CodingLift.background M b _ _ _) _
  have hslice (t : τ) :
      EventuallyMeasurable (Bₜ t) (ae R) (fun x => prediction D V b g (t,x)) := by
    refine @Measurable.of_eval Ω _ _ (eventuallyMeasurableSpace (Bₜ t) (ae R)) _ _ fun n => ?_
    have hgl : EventuallyMeasurable (Bₜ t) (ae R) (g ∘ l t) :=
      eventually_comp (hl t) (lift_nonsingular b _ _ _ (M := M)).tendsto_ae hg
    exact (((readable_cutoff D b n).le (le_sup_left : sourceInformation M.toPrefixData b ≤ Bₜ t)).eventuallyMeasurable.mul_const
      (V.χ t.1.val)).mul ((measurable_pi_apply (position b D.law t n)).comp hgl)
  have hleft : MeasurableSpace.prod (⊤ : MeasurableSpace τ)
      (sourceInformation M.toPrefixData b) ≤ B := le_sup_left
  have hright : MeasurableSpace.comap (message V b hκ ∘ sample M b D.law) inferInstance ≤ B :=
    le_sup_right
  have hpart (t : τ) {s : Set Ω} (hs : @MeasurableSet Ω (Bₜ t) s) :
      @MeasurableSet (τ × Ω) B ({t} ×ˢ s) := by
    let mk : Ω → τ × Ω := Prod.mk t
    have hmk : Bₜ t ≤ B.comap mk := by
      apply sup_le
      · apply le_trans _ (MeasurableSpace.comap_mono hleft)
        intro U hU
        exact ⟨univ ×ˢ U, MeasurableSet.univ.prod hU, by ext x; simp [mk]⟩
      · apply le_trans _ (MeasurableSpace.comap_mono hright)
        rw [MeasurableSpace.comap_comp]
        exact le_rfl
    obtain ⟨U, hU, hUs⟩ := MeasurableSpace.measurableSet_comap.mp (hmk s hs)
    have htag : @MeasurableSet (τ × Ω) B ({t} ×ˢ (univ : Set Ω)) :=
      hleft _ ((@measurableSet_singleton τ ⊤ ⟨fun _ => trivial⟩ t).prod MeasurableSet.univ)
    have he : {t} ×ˢ s = ({t} ×ˢ (univ : Set Ω)) ∩ U := by
      rw [← hUs]
      ext ⟨q,x⟩
      by_cases h : q = t
      · subst q; simp [mk]
      · simp [h]
    rw [he]
    exact htag.inter hU
  intro s hs
  choose A hA hEq using fun t : τ => hslice t hs
  refine ⟨⋃ t : τ, {t} ×ˢ A t, MeasurableSet.iUnion (fun t => hpart t (hA t)), ?_⟩
  haveI : IsProbabilityMeasure M.toPrefixData.reference := CodingModel.reference_probability _
  apply ae_tagged
  intro t
  filter_upwards [hEq t] with x hx
  simpa using hx

private theorem z_preserving (M : PrefixModel Ω) (t : Cutoff) :
    MeasurePreserving M.z (M.M t) ProfiniteInt.haar := by
  refine ⟨M.measurable_z, ?_⟩
  haveI : IsProbabilityMeasure (uniformPrefix t) := by
    apply ProbabilityTheory.cond_isProbabilityMeasure_of_finite
    · rw [Real.volume_Ioc, sub_zero]
      exact (ENNReal.ofReal_pos.mpr t.property).ne'
    · rw [Real.volume_Ioc]
      exact ENNReal.ofReal_ne_top
  rw [show M.z = Prod.snd ∘ (fun x => (M.u x, M.z x)) by rfl,
    ← Measure.map_map measurable_snd (M.measurable_u.prodMk M.measurable_z), M.joint_law]
  exact (measurePreserving_snd (μ := uniformPrefix t) (ν := ProfiniteInt.haar)).map_eq

private def hit (s : ℕ) [NeZero s] (i : ℕ) (z : ProfiniteInt) : ℝ :=
  ({z : ProfiniteInt | ProfiniteInt.Divides s (z + (i : ProfiniteInt))}).indicator (fun _ => 1) z

private theorem hit_measurable (s : ℕ) [NeZero s] (i : ℕ) : Measurable (hit s i) :=
  measurable_const.indicator
    (((ProfiniteInt.continuous_residue s).measurable.comp
      (measurable_id.add measurable_const)) (measurableSet_singleton 0))

private theorem hit_bounds (s : ℕ) [NeZero s] (i : ℕ) (z : ProfiniteInt) :
    hit s i z ∈ Icc (0 : ℝ) 1 := by
  classical
  by_cases h : ProfiniteInt.Divides s (z + (i : ProfiniteInt)) <;> simp [hit, h]

open private integral_row_indicator from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRowLaws

private theorem integral_hit (s : ℕ) [NeZero s] (i : ℕ) :
    (∫ z, hit s i z ∂ProfiniteInt.haar) = (s : ℝ)⁻¹ :=
  integral_row_indicator s i

private theorem row_eq_sum {L s : ℕ} [NeZero L] [NeZero s]
    (z : ProfiniteInt) (f : Fin L → ℝ) :
    rowAverage ℝ L s z f =
      ((s : ℝ) / L) * ∑ i : Fin L, hit s i.val z * f i := by
  classical
  simp only [rowAverage, rowIndices, Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : ProfiniteInt.Divides s (z + (i.val : ProfiniteInt)) <;> simp [hit, h]

private theorem row_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {L s : ℕ} [NeZero L] [NeZero s] {z : X → ProfiniteInt} (hz : Measurable z)
    {f : X → Fin L → ℝ} (hf : ∀ i, AEStronglyMeasurable (fun x => f x i) μ)
    {C : ℝ} (hC : ∀ x i, |f x i| ≤ C) :
    Integrable (fun x => rowAverage ℝ L s (z x) (f x)) μ := by
  simp_rw [row_eq_sum]
  apply Integrable.const_mul
  apply integrable_finsetSum
  intro i _
  apply Integrable.of_bound (((hit_measurable s i.val).comp hz).aestronglyMeasurable.mul (hf i)) C
  refine ae_of_all _ fun x => ?_
  change |hit s i.val (z x) * f x i| ≤ C
  rw [abs_mul, abs_of_nonneg (hit_bounds s i.val (z x)).1]
  exact (mul_le_mul_of_nonneg_right (hit_bounds s i.val (z x)).2 (abs_nonneg _)).trans
    (by simpa using hC x i)

private theorem row_mono {L s : ℕ} [NeZero L] [NeZero s] (z : ProfiniteInt)
    {f g : Fin L → ℝ} (h : ∀ i, f i ≤ g i) :
    rowAverage ℝ L s z f ≤ rowAverage ℝ L s z g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i) (by positivity)

private theorem row_add {L s : ℕ} [NeZero L] [NeZero s] (z : ProfiniteInt)
    (f g : Fin L → ℝ) :
    rowAverage ℝ L s z (fun i => f i + g i) =
      rowAverage ℝ L s z f + rowAverage ℝ L s z g := by
  simp only [rowAverage, Finset.sum_add_distrib, mul_add]

private def fill (S : Set Nat.Primes) (x : (p : S) → PrimeIntegers p.val) : ProfiniteInt := by
  classical
  exact fun p => if h : p ∈ S then x ⟨p,h⟩ else 0

private theorem measurable_fill (S : Set Nat.Primes) : Measurable (fill S) := by
  classical
  apply measurable_pi_iff.mpr
  intro p
  by_cases h : p ∈ S
  · simpa [fill, h] using measurable_pi_apply (⟨p,h⟩ : S)
  · simp [fill, h]

/-- A row event uses only prime coordinates dividing its step. -/
private theorem independent_hit_cutoff {S : Finset Nat.Primes} (w : CodingWeightSpec.Cutoff S)
    (s : ℕ) [NeZero s] (hs : ∀ p ∈ S, ¬p.val ∣ s) (i : ℕ) :
    IndepFun (hit s i) (fun z => 1 - w.toFun (z + (i : ProfiniteInt))) ProfiniteInt.haar := by
  classical
  let A : Set Nat.Primes := {p | p.val ∣ s}
  let B : Set Nat.Primes := ↑S
  have hAB : Disjoint A B := Set.disjoint_left.mpr fun p hp hq => hs p hq hp
  have hind : iIndepFun (fun (p : Nat.Primes) (z : ProfiniteInt) => z p) ProfiniteInt.haar :=
    iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  have hi := hind.indepFun_set A B hAB (fun p => measurable_pi_apply p)
  let f := hit s i ∘ fill A
  let g := (fun z : ProfiniteInt => 1 - w.toFun (z + (i : ProfiniteInt))) ∘ fill B
  have hf : Measurable f := (hit_measurable s i).comp (measurable_fill A)
  have hg : Measurable g :=
    (measurable_const.sub (w.measurable.comp (measurable_id.add measurable_const))).comp (measurable_fill B)
  have he₁ (z : ProfiniteInt) :
      f (fun p : A => z p.val) = hit s i z := by
    have he : ProfiniteInt.residue s (fill A (fun p : A => z p.val)) =
        ProfiniteInt.residue s z := by
      apply (ProfiniteInt.crt s).injective
      funext p
      rw [ProfiniteInt.crt_apply, ProfiniteInt.crt_apply,
        ProfiniteInt.residue_primePower, ProfiniteInt.residue_primePower]
      have hp : ProfiniteInt.primeIndex p ∈ A :=
        (Nat.mem_primeFactors.mp p.property).2.1
      simp only [fill, dite_eq_left hp]
      rfl
    simp only [f, Function.comp_apply, hit, Set.indicator, Set.mem_ofPred_eq,
      ProfiniteInt.Divides, map_add, he]
  have he₂ (z : ProfiniteInt) :
      g (fun p : B => z p.val) = 1 - w.toFun (z + (i : ProfiniteInt)) := by
    change 1 - w.toFun (fill B (fun p : B => z p.val) + (i : ProfiniteInt)) = _
    congr 1
    apply w.dependsOn
    intro p hp
    have hp' : p ∈ B := hp
    simp [CodingWeightSpec.valuation, fill, hp', Pi.add_apply]
  simpa only [Function.comp_def, he₁, he₂] using hi.comp hf hg

private theorem missing_mass {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {z : X → ProfiniteInt} (hz : MeasurePreserving z μ ProfiniteInt.haar)
    {S : Finset Nat.Primes} (w : CodingWeightSpec.Cutoff S)
    (L s : ℕ) [NeZero L] [NeZero s] (hs : ∀ p ∈ S, ¬p.val ∣ s) :
    (∫ x, rowAverage ℝ L s (z x)
      (fun i => 1 - w.toFun (z x + (i.val : ProfiniteInt))) ∂μ) =
        1 - ∫ t, w.toFun t ∂ProfiniteInt.haar := by
  letI := ProfiniteInt.haar_probability
  haveI : IsProbabilityMeasure μ := ⟨by
    have h := Measure.map_apply (μ := μ) hz.measurable (MeasurableSet.univ : MeasurableSet (univ : Set ProfiniteInt))
    simpa [hz.map_eq] using h.symm⟩
  let m := 1 - ∫ t, w.toFun t ∂ProfiniteInt.haar
  let F (i : Fin L) (t : ProfiniteInt) := 1 - w.toFun (t + (i.val : ProfiniteInt))
  have hm (i : Fin L) : Measurable (F i) :=
    measurable_const.sub (w.measurable.comp (measurable_id.add measurable_const))
  have hFm (i : Fin L) : (∫ t, F i t ∂ProfiniteInt.haar) = m := by
    have ht : MeasurePreserving (fun t : ProfiniteInt => t + (i.val : ProfiniteInt))
        ProfiniteInt.haar ProfiniteInt.haar := ⟨measurable_id.add measurable_const, by
      simpa only [add_comm] using ProfiniteInt.haar_translation (i.val : ProfiniteInt)⟩
    have hi : Integrable w.toFun ProfiniteInt.haar :=
      .of_bound w.measurable.aestronglyMeasurable 1
        (ae_of_all _ fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (w.bounds t).1]; exact (w.bounds t).2)
    unfold F m
    have hi' : Integrable (fun t : ProfiniteInt => w.toFun (t + (i.val : ProfiniteInt)))
        ProfiniteInt.haar := ht.integrable_comp_of_integrable hi
    rw [integral_sub (integrable_const _) hi', integral_const]
    have he := integral_map (μ := ProfiniteInt.haar) ht.measurable.aemeasurable (w.measurable.aestronglyMeasurable (μ := Measure.map _ _))
    rw [ht.map_eq] at he
    rw [← he]
    simp
  have hI (i : Fin L) : Integrable (fun x => hit s i.val (z x) * F i (z x)) μ := by
    apply Integrable.of_bound
      ((((hit_measurable s i.val).mul (hm i)).comp hz.measurable).aestronglyMeasurable) 1
    refine ae_of_all _ fun x => ?_
    have hw := w.bounds (z x + (i.val : ProfiniteInt))
    change ‖hit s i.val (z x) * F i (z x)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hit_bounds s i.val (z x)).1,
      abs_of_nonneg (sub_nonneg.mpr hw.2)]
    exact (mul_le_mul_of_nonneg_right (hit_bounds s i.val (z x)).2
      (sub_nonneg.mpr hw.2)).trans (by rw [one_mul]; linarith [hw.1])
  simp_rw [row_eq_sum]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hI i)]
  have he (i : Fin L) :
      (∫ x, hit s i.val (z x) * F i (z x) ∂μ) = (s : ℝ)⁻¹ * m := by
    have hmap := integral_map hz.measurable.aemeasurable
      (((hit_measurable s i.val).mul (hm i)).aestronglyMeasurable (μ := Measure.map z μ))
    rw [hz.map_eq] at hmap
    change (∫ x, ((hit s i.val) * F i) (z x) ∂μ) = _
    rw [← hmap]
    calc
      _ = (∫ t, hit s i.val t ∂ProfiniteInt.haar) * ∫ t, F i t ∂ProfiniteInt.haar :=
        (independent_hit_cutoff w s hs i.val).integral_mul_eq_mul_integral
          (hit_measurable s i.val).aestronglyMeasurable (hm i).aestronglyMeasurable
      _ = _ := by rw [integral_hit, hFm]
  simp_rw [he]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change (s : ℝ) / L * (L * ((s : ℝ)⁻¹ * m)) = m
  field_simp [Nat.cast_ne_zero.mpr (NeZero.ne L), Nat.cast_ne_zero.mpr (NeZero.ne s)]

private theorem integral_tagged (b : Table κ N.val) (π : CodingWeightSpec.DivisorLaw)
    (μ : Measure Ω) [IsFiniteMeasure μ] (f : Auxiliary b π × Ω → ℝ)
    (hJ : ∀ a ∈ π.mass.support, 0 < segmentCount b a)
    (hf : ∀ t, Integrable (fun x => f (t,x)) μ) :
    (∫ x, f x ∂(auxiliaryLaw b π).prod μ) =
      ∑ t : Auxiliary b π, (tagWeight b π t).toReal * ∫ x, f (t,x) ∂μ := by
  classical
  rw [taggedLaw, integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro t _
    rw [integral_smul_measure, (measurableEmbedding_prodMk_left t).integral_map]
    rfl
  · intro t _
    exact ((measurableEmbedding_prodMk_left t).integrable_map_iff.mpr (hf t)).smul_measure
      (by
        have ha : t.1.val.val ≠ 0 := t.1.val.property.ne'
        have hj := (hJ _ t.1.property).ne'
        simp [tagWeight, ENNReal.mul_ne_top, ha, hj])

private theorem tagWeight_real (b : Table κ N.val) (π : CodingWeightSpec.DivisorLaw)
    (t : Auxiliary b π) :
    (tagWeight b π t).toReal =
      π.mass t.1.val * (t.1.val.val : ℝ)⁻¹ * (segmentCount b t.1.val : ℝ)⁻¹ := by
  simp [tagWeight, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal, π.nonneg]

private theorem admissible_sum_tags (b : Table κ N.val) (π : CodingWeightSpec.DivisorLaw)
    (hJ : ∀ a ∈ π.mass.support, 0 < segmentCount b a) :
    ∑ t : Auxiliary b π, (tagWeight b π t).toReal = 1 := by
  classical
  rw [Fintype.sum_sigma]
  calc
    _ = ∑ a : ↥π.mass.support, π.mass a.val := by
      apply Finset.sum_congr rfl
      intro a _
      have ha : (a.val.val : ℝ) ≠ 0 := by exact_mod_cast a.val.property.ne'
      have hj : (segmentCount b a.val : ℝ) ≠ 0 := by exact_mod_cast (hJ a.val a.property).ne'
      rw [Fintype.sum_prod_type]
      simp only [tagWeight_real, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    _ = 1 := by
      rw [Finset.univ_eq_attach π.mass.support, Finset.sum_attach]
      exact π.total

private theorem readable_ae (V : Observable M) (b : Table κ N.val)
    (hκ : 0 < κ) {g : Ω → LongWord b}
    (hg : M.toPrefixData.Readable (information V b hκ) g) :
    AEMeasurable g M.toPrefixData.reference := by
  apply NullMeasurable.aemeasurable
  intro s hs
  obtain ⟨t, ht, he⟩ := hg hs
  have ht' : NullMeasurableSet t M.toPrefixData.reference :=
    CodingBackground.informationLeCompleted V b hκ t ht
  exact ht'.congr he.symm

private theorem lift_qmp_of_prefix (b : Table κ N.val) (a : ℕ+) (α j : ℕ)
    (t : Cutoff) :
    QuasiMeasurePreserving (liftedSample M b a α j) (M.M t) M.toPrefixData.reference :=
  ⟨(lift_nonsingular b a α j (M := M)).measurable,
    ((CodingModel.prefix_absolutelyContinuous M.toPrefixData t).map
      (lift_nonsingular b a α j (M := M)).measurable).trans
      (lift_nonsingular b a α j (M := M)).absolutelyContinuous⟩

private def residueError (D : Block M N) (V : Observable M) (b : Table κ N.val)
    (g : Ω → LongWord b) (t : Auxiliary b D.law) (x : Ω) (n : Fin (starredLength (scale b) N.val)) :=
  D.w₀.toFun (M.z x + (n.val : ProfiniteInt)) *
    |word V (starredLength (scale b) N.val) x n -
      V.χ t.1.val * g (sample M b D.law (t,x)) (position b D.law t n)|

private def longError (D : Block M N) (V : Observable M) (b : Table κ N.val)
    (g : Ω → LongWord b) (a : ℕ+) (y : Ω) (i : Fin (N.val * scale b)) :=
  D.w₀.toFun (CodingWeightSpec.quotient a (M.z y + (i.val : ProfiniteInt))) *
    |word V (N.val * scale b) y i - g y i|

private theorem longError_nonneg (D : Block M N) (V : Observable M) (b : Table κ N.val)
    (g : Ω → LongWord b) (a : ℕ+) (y : Ω) (i : Fin (N.val * scale b)) :
    0 ≤ longError D V b g a y i :=
  mul_nonneg (D.w₀.bounds _).1 (abs_nonneg _)

private theorem abs_sub_le_two {v w : ℝ} (hv : |v| ≤ 1) (hw : |w| ≤ 1) : |v - w| ≤ 2 :=
  (abs_sub _ _).trans (by linarith)

private theorem longError_le (D : Block M N) (V : Observable M) (b : Table κ N.val)
    (g : Ω → LongWord b) (hg : ∀ y i, |g y i| ≤ 1) (a : ℕ+) (y : Ω)
    (i : Fin (N.val * scale b)) : longError D V b g a y i ≤ 2 := by
  unfold longError
  exact (mul_le_mul_of_nonneg_right (D.w₀.bounds _).2 (abs_nonneg _)).trans
    (by
      simpa only [one_mul] using (abs_sub_le_two
        (show |word V (N.val * scale b) y i| ≤ 1 from V.abs_le_one _) (hg y i)))

private theorem ae_word_ref (V : Observable M) (L : ℕ) (i : Fin L) :
    AEMeasurable (fun x => word V L x i) M.toPrefixData.reference :=
  (CodingObservable.letter_properties V (i.val : ℤ)).1.aemeasurable

private theorem ae_longError (D : Block M N) (V : Observable M) (b : Table κ N.val)
    (g : Ω → LongWord b) (hg : AEMeasurable g M.toPrefixData.reference) (a : ℕ+)
    (i : Fin (N.val * scale b)) :
    AEMeasurable (fun y => longError D V b g a y i) M.toPrefixData.reference :=
  (D.w₀.measurable.comp ((CodingWeight.measurable_quotient a).comp
    (M.measurable_z.add measurable_const))).aemeasurable.mul
      (continuous_abs.measurable.comp_aemeasurable
        ((ae_word_ref V _ i).sub ((measurable_pi_apply i).comp_aemeasurable hg)))

private theorem short_error_split {v g c w : ℝ} (hv : |v| ≤ 1) (hw : w ∈ Icc (0 : ℝ) 1) :
    |v - w * c * g| ≤ (1 - w) + w * |v - c * g| := by
  rw [show v - w * c * g = (1-w)*v + w*(v-c*g) by ring]
  exact (abs_add_le _ _).trans (by
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hw.2), abs_of_nonneg hw.1]
    linarith [mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hw.2)])

private theorem lift_error (D : Block M N) (V : Observable M) (b : Table κ N.val)
    (g : Ω → LongWord b) (t : Auxiliary b D.law) :
    ∀ᵐ x ∂M.M (shortCutoff b), ∀ n,
      residueError D V b g t x n =
        longError D V b g t.1.val (sample M b D.law (t,x)) (position b D.law t n) := by
  filter_upwards [CodingLift.letters V b t.1.val] with x hx n
  obtain ⟨_, _, _, hq⟩ := CodingLift.coordinates M b t.1.val t.2.1 t.2.2.val n.val x
  have he := hx t.2.1 t.2.2.val n.val
  unfold residueError longError
  change _ = D.w₀.toFun (CodingWeightSpec.quotient t.1.val
    (M.z (sample M b D.law (t,x)) + (position b D.law t n).val)) * _
  have hq' : CodingWeightSpec.quotient t.1.val
      (M.z (sample M b D.law (t,x)) + ((position b D.law t n).val : ProfiniteInt)) = _ := hq
  rw [hq']
  congr 1
  change |letter V (n.val : ℤ) x - V.χ t.1.val * _| =
    |letter V ((liftedIndex b t.1.val t.2.1.val t.2.2.val n.val : ℕ) : ℤ)
      (sample M b D.law (t,x)) - _|
  have he' : letter V ((liftedIndex b t.1.val t.2.1.val t.2.2.val n.val : ℕ) : ℤ)
      (sample M b D.law (t,x)) = _ := he
  rw [he']
  rcases V.sign t.1.val with h | h
  · rw [h]
    rw [show -1 * letter V (n.val : ℤ) x - g (sample M b D.law (t,x)) (position b D.law t n) =
      -(letter V (n.val : ℤ) x - -1 * g (sample M b D.law (t,x)) (position b D.law t n)) by ring, abs_neg]
  · simp [h]

open private divides_mul_iff from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRowLaws

private theorem lift_hit (D : Block M N) (b : Table κ N.val) (s : ℕ+)
    (t : Auxiliary b D.law) (cop : t.1.val.val.Coprime s.val) (x : Ω)
    (n : Fin (starredLength (scale b) N.val)) :
    letI : NeZero s.val := ⟨s.property.ne'⟩
    letI : NeZero t.1.val.val := ⟨t.1.val.property.ne'⟩
    hit s.val n.val (M.z x) = hit (t.1.val.val * s.val)
      (position b D.law t n).val (M.z (sample M b D.law (t,x))) := by
  classical
  letI : NeZero s.val := ⟨s.property.ne'⟩
  letI : NeZero t.1.val.val := ⟨t.1.val.property.ne'⟩
  have hrow := CodingLift.row M b t.1.val s t.2.1 t.2.2.val n.val x cop
  obtain ⟨_, _, hz, _⟩ := CodingLift.coordinates M b t.1.val t.2.1 t.2.2.val n.val x
  have ha : ProfiniteInt.Divides t.1.val.val
      (M.z (sample M b D.law (t,x)) + ((position b D.law t n).val : ProfiniteInt)) :=
    (CodingWeight.divides_iff _ _).mpr ⟨M.z x + (n.val : ProfiniteInt), hz.symm⟩
  simp only [hit, Set.indicator, Set.mem_ofPred_eq, divides_mul_iff _ _ cop, ha, true_and]
  have hrow' : ProfiniteInt.Divides s.val
      (M.z (sample M b D.law (t,x)) + ((position b D.law t n).val : ProfiniteInt)) ↔ _ := hrow
  simp [hrow']

private def segmentSum (D : Block M N) (V : Observable M) (b : Table κ N.val)
    (g : Ω → LongWord b) (s : ℕ+) (a : ↥D.law.mass.support)
    (j : Fin (segmentCount b a.val)) (y : Ω) : ℝ :=
  letI : NeZero (a.val.val * s.val) :=
    ⟨Nat.mul_ne_zero a.val.property.ne' s.property.ne'⟩
  ∑ n : Fin (starredLength (scale b) N.val),
    let i := position b D.law ⟨a, samplePhase M.toPrefixData a.val y, j⟩ n
    hit (a.val.val * s.val) i.val (M.z y) * longError D V b g a.val y i

private theorem segment_integrable (D : Block M N) (V : Observable M) (b : Table κ N.val)
    (g : Ω → LongWord b) (hgm : AEMeasurable g M.toPrefixData.reference)
    (hg : ∀ y i, |g y i| ≤ 1) (s : ℕ+) (a : ↥D.law.mass.support)
    (j : Fin (segmentCount b a.val)) {μ : Measure Ω} [IsFiniteMeasure μ]
    (hμ : μ ≪ M.toPrefixData.reference) :
    Integrable (segmentSum D V b g s a j) μ := by
  classical
  letI : NeZero (a.val.val * s.val) := ⟨Nat.mul_ne_zero a.val.property.ne' s.property.ne'⟩
  unfold segmentSum
  apply integrable_finsetSum
  intro n _
  let term (α : Fin a.val.val) (y : Ω) :=
    let i := position b D.law ⟨a,α,j⟩ n
    hit (a.val.val * s.val) i.val (M.z y) * longError D V b g a.val y i
  have ht (α : Fin a.val.val) : Integrable (term α) μ := by
    apply Integrable.of_bound
      (((hit_measurable _ _).comp M.measurable_z).aestronglyMeasurable.mul
        ((ae_longError D V b g hgm a.val (position b D.law ⟨a,α,j⟩ n)).mono_ac hμ).aestronglyMeasurable) 2
    refine ae_of_all _ fun y => ?_
    let i := position b D.law ⟨a,α,j⟩ n
    change |hit (a.val.val * s.val) i.val (M.z y) * longError D V b g a.val y i| ≤ 2
    rw [abs_of_nonneg (mul_nonneg (hit_bounds _ _ _).1 (longError_nonneg D V b g _ _ _))]
    exact (mul_le_mul_of_nonneg_right (hit_bounds _ _ _).2 (longError_nonneg D V b g _ _ _)).trans
      (by simpa using longError_le D V b g hg a.val y i)
  have hm : Measurable (samplePhase M.toPrefixData a.val) := by
    letI : NeZero a.val.val := ⟨a.val.property.ne'⟩
    let q (r : ZMod a.val.val) : Fin a.val.val := ⟨(-r).val, ZMod.val_lt _⟩
    exact (measurable_of_countable q).comp
      ((ProfiniteInt.continuous_residue a.val.val).measurable.comp M.measurable_z)
  have h : Integrable (fun y => ∑ α : Fin a.val.val,
      {x | samplePhase M.toPrefixData a.val x = α}.indicator (term α) y) μ :=
    integrable_finsetSum _ fun α _ => (ht α).indicator (hm (measurableSet_singleton α))
  convert h using 1
  funext y
  simp [Set.indicator, term]

private theorem position_injective (D : Block M N) (b : Table κ N.val)
    (a : ↥D.law.mass.support) (α : Fin a.val.val) :
    Function.Injective (fun p : Fin (segmentCount b a.val) × Fin (starredLength (scale b) N.val) =>
      position b D.law ⟨a, α, p.1⟩ p.2) := by
  rintro ⟨j,n⟩ ⟨k,m⟩ he
  have he' : α.val + a.val.val * (j.val * starredLength (scale b) N.val + n.val) =
      α.val + a.val.val * (k.val * starredLength (scale b) N.val + m.val) :=
    congrArg Fin.val he
  have he'' := Nat.eq_of_mul_eq_mul_left a.val.property (Nat.add_left_cancel he')
  have hn := congrArg (fun i => i % starredLength (scale b) N.val) he''
  simp only [Nat.mul_comm j.val, Nat.mul_comm k.val, Nat.mul_add_mod,
    Nat.mod_eq_of_lt n.isLt, Nat.mod_eq_of_lt m.isLt] at hn
  have hnm : n = m := Fin.ext hn
  subst m
  have pos : 0 < starredLength (scale b) N.val := Nat.zero_lt_of_lt n.isLt
  have hj := Nat.eq_of_mul_eq_mul_right pos (Nat.add_right_cancel he'')
  exact Prod.ext (Fin.ext hj) rfl

/-- The disjoint sampled segments give a subsum of the full row. -/
private theorem sum_segments_le (D : Block M N) (V : Observable M) (b : Table κ N.val)
    (g : Ω → LongWord b) (s : ℕ+) (a : ↥D.law.mass.support) (y : Ω) :
    letI : NeZero (a.val.val * s.val) := ⟨Nat.mul_ne_zero a.val.property.ne' s.property.ne'⟩
    (∑ j : Fin (segmentCount b a.val), segmentSum D V b g s a j y) ≤
      ∑ i : Fin (N.val * scale b), hit (a.val.val * s.val) i.val (M.z y) *
        longError D V b g a.val y i := by
  classical
  letI : NeZero (a.val.val * s.val) := ⟨Nat.mul_ne_zero a.val.property.ne' s.property.ne'⟩
  let f (i : Fin (N.val * scale b)) :=
    hit (a.val.val * s.val) i.val (M.z y) * longError D V b g a.val y i
  let e : Fin (segmentCount b a.val) × Fin (starredLength (scale b) N.val) ↪
      Fin (N.val * scale b) :=
    ⟨_, position_injective D b a (samplePhase M.toPrefixData a.val y)⟩
  change (∑ j, ∑ n, f (e (j,n))) ≤ ∑ i, f i
  rw [← Fintype.sum_prod_type (fun p => f (e p)), ← Finset.sum_map]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
    mul_nonneg (hit_bounds _ _ _).1 (longError_nonneg D V b g _ _ _)

private theorem integral_fixed (b : Table κ N.val) (a : ℕ+) (j : ℕ)
    (f : Ω → ℝ)
    (hf : ∀ α : Fin a.val, Integrable f
      ((M.M (shortCutoff b)).map (liftedSample M b a α.val j))) :
    (∑ α : Fin a.val, (a.val : ℝ)⁻¹ * ∫ x, f (liftedSample M b a α.val j x)
      ∂M.M (shortCutoff b)) = ∫ y, f y ∂M.M (scaleCutoff a (shortCutoff b)) := by
  classical
  rw [← CodingLift.sampleLaw M b a j, fixedIndexLaw, integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro α _
    rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
      integral_map (lift_nonsingular b a α.val j (M := M)).measurable.aemeasurable
        (hf α).aestronglyMeasurable]
  · intro α _
    exact (hf α).smul_measure (by simp)

/-- Averaging the row with step `a * s` over the divisor law inserts the coding weight on the `s` row. -/
private theorem weighted_rows (D : Block M N) (V : Observable M) (b : Table κ N.val)
    (g : Ω → LongWord b) (s : ℕ+) (hc : ∀ a ∈ D.law.mass.support, a.val.Coprime s.val)
    (y : Ω) :
    letI : NeZero (N.val * scale b) := ⟨Nat.mul_ne_zero N.property.ne' (by unfold scale; positivity)⟩
    letI : NeZero s.val := ⟨s.property.ne'⟩
    (∑ a : ↥D.law.mass.support, D.law.mass a.val *
      (letI : NeZero (a.val.val * s.val) := ⟨Nat.mul_ne_zero a.val.property.ne' s.property.ne'⟩
       rowAverage ℝ (N.val * scale b) (a.val.val * s.val) (M.z y) (longError D V b g a.val y))) =
      rowAverage ℝ (N.val * scale b) s.val (M.z y)
        (fun i => blockWeight D (M.z y + (i.val : ProfiniteInt)) *
          |word V (N.val * scale b) y i - g y i|) := by
  classical
  letI : NeZero (N.val * scale b) := ⟨Nat.mul_ne_zero N.property.ne' (by unfold scale; positivity)⟩
  letI : NeZero s.val := ⟨s.property.ne'⟩
  have he (a : ↥D.law.mass.support) :
      (letI : NeZero (a.val.val * s.val) := ⟨Nat.mul_ne_zero a.val.property.ne' s.property.ne'⟩
       rowAverage ℝ (N.val * scale b) (a.val.val * s.val) (M.z y)
         (longError D V b g a.val y)) =
      (letI : NeZero a.val.val := ⟨a.val.property.ne'⟩
       rowAverage ℝ (N.val * scale b) s.val (M.z y)
         (fun i => divisibilityWeight ℝ a.val.val (M.z y) i.val * longError D V b g a.val y i)) := by
    letI : NeZero a.val.val := ⟨a.val.property.ne'⟩
    have hr := CodingRowLaws.rowIntersection ℝ (N.val * scale b) s.val a.val.val
      (hc _ a.property).symm (M.z y) (longError D V b g a.val y)
    simpa only [Nat.mul_comm s.val a.val.val] using hr
  let c : ℝ := (s.val : ℝ) / (N.val * scale b : ℕ)
  let I := rowIndices (N.val * scale b) s.val (M.z y)
  let f (a : ↥D.law.mass.support) (i : Fin (N.val * scale b)) :=
    letI : NeZero a.val.val := ⟨a.val.property.ne'⟩
    divisibilityWeight ℝ a.val.val (M.z y) i.val * longError D V b g a.val y i
  simp_rw [he]
  change (∑ a : ↥D.law.mass.support, D.law.mass a.val * (c * ∑ i ∈ I, f a i)) =
    c * ∑ i ∈ I, blockWeight D (M.z y + (i.val : ProfiniteInt)) * |word V _ y i - g y i|
  have hadd (a : ↥D.law.mass.support) :
      D.law.mass a.val * (c * ∑ i ∈ I, f a i) = c * ∑ i ∈ I, D.law.mass a.val * f a i := by
    rw [← Finset.mul_sum, mul_left_comm]
  simp_rw [hadd]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [blockWeight, CodingWeightSpec.weight, Finset.sum_mul]
  rw [Finset.univ_eq_attach D.law.mass.support, ← Finset.sum_attach D.law.mass.support]
  apply Finset.sum_congr rfl
  intro a _
  letI : NeZero a.val.val := ⟨a.val.property.ne'⟩
  by_cases h : ProfiniteInt.Divides a.val.val (M.z y + (i.val : ProfiniteInt))
  · simp only [f, divisibilityWeight, ite_eq_left h, longError]
    ring
  · simp [f, divisibilityWeight, h]

private theorem row_long_integrable (D : Block M N) (V : Observable M) (b : Table κ N.val)
    (g : Ω → LongWord b) (hgm : AEMeasurable g M.toPrefixData.reference)
    (hg : ∀ y i, |g y i| ≤ 1) (s : ℕ) [NeZero s] (a : ℕ+) {μ : Measure Ω}
    [IsFiniteMeasure μ] (hμ : μ ≪ M.toPrefixData.reference) :
    letI : NeZero (N.val * scale b) := ⟨Nat.mul_ne_zero N.property.ne' (by unfold scale; positivity)⟩
    Integrable (fun y => rowAverage ℝ (N.val * scale b) s (M.z y)
      (longError D V b g a y)) μ := by
  letI : NeZero (N.val * scale b) := ⟨Nat.mul_ne_zero N.property.ne' (by unfold scale; positivity)⟩
  apply row_integrable M.measurable_z
    (fun i => ((ae_longError D V b g hgm a i).mono_ac hμ).aestronglyMeasurable) (C := 2)
  intro y i
  rw [abs_of_nonneg (longError_nonneg D V b g a y i)]
  exact longError_le D V b g hg a y i

set_option maxHeartbeats 1600000 in
theorem errorBound : errorBoundStatement := by
  classical
  intro Ω _ M κ N D V b hκ g s hread hg hs hc hcoverage
  let L := starredLength (scale b) N.val
  let H := N.val * scale b
  let μ := M.M (shortCutoff b)
  let ν := M.M (longCutoff b D.T)
  let R := M.toPrefixData.reference
  letI : NeZero L := ⟨Nat.mul_ne_zero (by unfold scale; positivity)
    (Nat.sqrt_pos.mpr N.property).ne'⟩
  letI : NeZero H := ⟨Nat.mul_ne_zero N.property.ne' (by unfold scale; positivity)⟩
  letI : NeZero s.val := ⟨s.property.ne'⟩
  haveI : IsProbabilityMeasure μ := M.probability _
  haveI : IsProbabilityMeasure ν := M.probability _
  let τ := Auxiliary b D.law
  let e (t : τ) (x : Ω) := rowAverage ℝ L s.val (M.z x)
    (fun n => |word V L x n - prediction D V b g (t,x) n|)
  let miss (x : Ω) := rowAverage ℝ L s.val (M.z x)
    (fun n => 1 - D.w₀.toFun (M.z x + (n.val : ProfiniteInt)))
  let r (t : τ) (x : Ω) := rowAverage ℝ L s.val (M.z x) (residueError D V b g t x)
  let m := 1 - cutoffMass D
  let c := (s.val : ℝ) / L
  let F (a : ↥D.law.mass.support) (y : Ω) :=
    letI : NeZero (a.val.val * s.val) := ⟨Nat.mul_ne_zero a.val.property.ne' s.property.ne'⟩
    rowAverage ℝ H (a.val.val * s.val) (M.z y) (longError D V b g a.val y)
  have hgm := readable_ae V b hκ hread
  have hμ : μ ≪ R := CodingModel.prefix_absolutelyContinuous _ _
  have hν : ν ≪ R := CodingModel.prefix_absolutelyContinuous _ _
  have hJ (a) (ha : a ∈ D.law.mass.support) := (hcoverage a ha).1
  have hF (a) : Integrable (F a) ν := by
    letI : NeZero (a.val.val * s.val) := ⟨Nat.mul_ne_zero a.val.property.ne' s.property.ne'⟩
    exact row_long_integrable D V b g hgm hg _ a.val hν
  have hmiss : Integrable miss μ := by
    apply row_integrable M.measurable_z (C := 1)
    · intro n
      exact (measurable_const.sub (D.w₀.measurable.comp
        (M.measurable_z.add measurable_const))).aestronglyMeasurable
    · intro x n
      have h := D.w₀.bounds (M.z x + (n.val : ProfiniteInt))
      rw [abs_of_nonneg (sub_nonneg.mpr h.2)]
      linarith [h.1]
  have hmiss_eq : ∫ x, miss x ∂μ = m := missing_mass (z_preserving M _) D.w₀ L s.val hs
  have hword (n : Fin L) : AEMeasurable (fun x => word V L x n) μ :=
    (ae_word_ref V L n).mono_ac hμ
  have hg_lift (t : τ) (n : Fin L) :
      AEMeasurable (fun x => g (sample M b D.law (t,x)) (position b D.law t n)) μ :=
    (measurable_pi_apply _).comp_aemeasurable
      (hgm.comp_quasiMeasurePreserving (lift_qmp_of_prefix b t.1.val t.2.1.val t.2.2.val (shortCutoff b) (M := M)))
  have hcut (n : Fin L) : Measurable (fun x => D.w₀.toFun (M.z x + (n.val : ProfiniteInt))) :=
    D.w₀.measurable.comp (M.measurable_z.add measurable_const)
  have he (t : τ) : Integrable (e t) μ := by
    apply row_integrable M.measurable_z (C := 2)
    · intro n
      exact (continuous_abs.measurable.comp_aemeasurable ((hword n).sub
        (((hcut n).aemeasurable.mul_const (V.χ t.1.val)).mul (hg_lift t n)))).aestronglyMeasurable
    · intro x n
      rw [abs_abs]
      exact abs_sub_le_two (V.abs_le_one _) (bounded D V b g hg _ _)
  have hr (t : τ) : Integrable (r t) μ := by
    apply row_integrable M.measurable_z (C := 2)
    · intro n
      exact ((hcut n).aemeasurable.mul (continuous_abs.measurable.comp_aemeasurable
        ((hword n).sub ((hg_lift t n).const_mul _)))).aestronglyMeasurable
    · intro x n
      unfold residueError
      rw [abs_mul, abs_of_nonneg (D.w₀.bounds _).1, abs_abs]
      refine (mul_le_mul_of_nonneg_right (D.w₀.bounds _).2 (abs_nonneg _)).trans ?_
      rw [one_mul]
      apply abs_sub_le_two (V.abs_le_one _)
      rw [abs_mul, abs_sign, one_mul]
      exact hg _ _
  have hsplit (t : τ) : ∫ x, e t x ∂μ ≤ m + ∫ x, r t x ∂μ := by
    rw [← hmiss_eq, ← integral_add hmiss (hr t)]
    apply integral_mono (he t) (hmiss.add (hr t))
    intro x
    change e t x ≤ miss x + r t x
    unfold miss r
    rw [← row_add]
    exact row_mono _ (fun n => short_error_split (V.abs_le_one _) (D.w₀.bounds _))
  have hseg (t : τ) :
      ∀ᵐ x ∂μ, r t x = c * segmentSum D V b g s t.1 t.2.2 (sample M b D.law (t,x)) := by
    filter_upwards [lift_error D V b g t] with x hx
    obtain ⟨hp, _, _, _⟩ := CodingLift.coordinates M b t.1.val t.2.1 t.2.2.val 0 x
    have hp' : samplePhase M.toPrefixData t.1.val (sample M b D.law (t,x)) = t.2.1 := hp
    unfold r segmentSum
    rw [row_eq_sum, hp']
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    rw [hx n, lift_hit D b s t (hc _ t.1.property)]
  have hremain (a : ↥D.law.mass.support) :
      (∑ j : Fin (segmentCount b a.val), ∑ α : Fin a.val.val,
        (a.val.val : ℝ)⁻¹ * (∫ x, r ⟨a,α,j⟩ x ∂μ)) *
          (segmentCount b a.val : ℝ)⁻¹ ≤ 4 * ∫ y, F a y ∂ν := by
    let η := M.M (scaleCutoff a.val (shortCutoff b))
    haveI : IsProbabilityMeasure η := M.probability _
    have hη : η ≪ R := CodingModel.prefix_absolutelyContinuous _ _
    let seg := segmentSum D V b g s a
    have hI (j) := segment_integrable D V b g hgm hg s a j hη
    have hconv (j) :
        ∑ α : Fin a.val.val, (a.val.val : ℝ)⁻¹ * (∫ x, r ⟨a,α,j⟩ x ∂μ) =
          c * ∫ y, seg j y ∂η := by
      rw [← integral_fixed b a.val j.val (seg j) (fun α => by
        let f := liftedSample M b a.val α.val j.val
        have hf := lift_qmp_of_prefix b a.val α.val j.val (shortCutoff b) (M := M)
        letI : IsFiniteMeasure (μ.map f) := inferInstance
        exact segment_integrable D V b g hgm hg s a j hf.absolutelyContinuous)]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro α _
      rw [integral_congr_ae (hseg ⟨a,α,j⟩), integral_const_mul]
      change (a.val.val : ℝ)⁻¹ * (c * _) = c * ((a.val.val : ℝ)⁻¹ * _)
      exact mul_left_comm _ _ _
    simp_rw [hconv]
    rw [← Finset.mul_sum, ← integral_finsetSum _ (fun j _ => hI j)]
    letI : NeZero (a.val.val * s.val) := ⟨Nat.mul_ne_zero a.val.property.ne' s.property.ne'⟩
    let k := (H : ℝ) / ((a.val.val * s.val : ℕ) : ℝ)
    have hk : 0 ≤ k := by dsimp [k]; positivity
    have hne : ∀ y, 0 ≤ F a y := fun y =>
      row_mono _ (fun i => longError_nonneg D V b g a.val y i) |>.trans' (by simp [rowAverage])
    have hηF : Integrable (F a) η := row_long_integrable D V b g hgm hg _ a.val hη
    have hdom : ∫ y, F a y ∂η ≤ 2 * ∫ y, F a y ∂ν := by
      have hi := integral_mono_measure (CodingLift.domination D b a.val a.property)
        (ae_of_all _ hne) ((hF a).smul_measure (by simp))
      simpa using hi
    have hcompare : ∫ y, ∑ j, seg j y ∂η ≤ k * ∫ y, F a y ∂η := by
      rw [← integral_const_mul]
      refine integral_mono (integrable_finsetSum _ fun j _ => hI j) (hηF.const_mul _) fun y => ?_
      refine (sum_segments_le D V b g s a y).trans_eq ?_
      change _ = k * rowAverage ℝ H (a.val.val * s.val) (M.z y) (longError D V b g a.val y)
      rw [row_eq_sum, ← mul_assoc]
      dsimp [k]
      have hs' : ((a.val.val * s.val : ℕ) : ℝ) ≠ 0 := by positivity
      have hH' : (H : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne H)
      field_simp
      rfl
    have hnorm : c * k * (segmentCount b a.val : ℝ)⁻¹ ≤ 2 := by
      have hd : (0 : ℝ) < (a.val.val : ℝ) * (segmentCount b a.val : ℝ) * L := by
        have := hJ a.val a.property
        have := Nat.pos_of_ne_zero (NeZero.ne L)
        positivity
      have hcover : (H : ℝ) ≤ 2 * ((a.val.val : ℝ) * (segmentCount b a.val : ℝ) * L) := by
        exact_mod_cast (hcoverage a.val a.property).2
      have hh : c * k * (segmentCount b a.val : ℝ)⁻¹ =
          (H : ℝ) / ((a.val.val : ℝ) * (segmentCount b a.val : ℝ) * L) := by
        dsimp [c, k]
        push_cast
        have := hJ a.val a.property
        have := Nat.pos_of_ne_zero (NeZero.ne L)
        field_simp
      rw [hh]
      exact (div_le_iff₀ hd).mpr hcover
    have hc' : 0 ≤ c := by dsimp [c]; positivity
    have hj' : 0 ≤ (segmentCount b a.val : ℝ)⁻¹ := by positivity
    calc
      _ ≤ c * (k * ∫ y, F a y ∂η) * (segmentCount b a.val : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcompare hc') hj'
      _ = (c * k * (segmentCount b a.val : ℝ)⁻¹) * ∫ y, F a y ∂η := by ring
      _ ≤ 2 * ∫ y, F a y ∂η :=
        mul_le_mul_of_nonneg_right hnorm (integral_nonneg hne)
      _ ≤ _ := by linarith
  change (∫ x : τ × Ω, e x.1 x.2 ∂(auxiliaryLaw b D.law).prod μ) ≤
    m + 4 * longRowError D V b g s
  rw [integral_tagged b D.law μ _ hJ he]
  calc
    _ ≤ ∑ t : τ, (tagWeight b D.law t).toReal * (m + ∫ x, r t x ∂μ) :=
      Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hsplit t) ENNReal.toReal_nonneg
    _ = m + ∑ t : τ, (tagWeight b D.law t).toReal * ∫ x, r t x ∂μ := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      rw [admissible_sum_tags b D.law hJ, one_mul]
    _ ≤ m + ∑ a : ↥D.law.mass.support, D.law.mass a.val * (4 * ∫ y, F a y ∂ν) := by
      gcongr
      rw [Fintype.sum_sigma]
      apply Finset.sum_le_sum
      intro a _
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      calc
        _ = D.law.mass a.val * ((∑ j : Fin (segmentCount b a.val), ∑ α : Fin a.val.val,
                (a.val.val : ℝ)⁻¹ * (∫ x, r ⟨a,α,j⟩ x ∂μ)) *
                (segmentCount b a.val : ℝ)⁻¹) := by
          simp only [Finset.mul_sum, Finset.sum_mul, tagWeight_real]
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro α _
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hremain a) (D.law.nonneg a.val)
    _ = _ := by
      have hi (a : ↥D.law.mass.support) := (hF a).const_mul (D.law.mass a.val)
      have he : (fun y => ∑ a : ↥D.law.mass.support, D.law.mass a.val * F a y) =
          (fun y => rowAverage ℝ H s.val (M.z y)
            (fun i => blockWeight D (M.z y + (i.val : ProfiniteInt)) *
              |word V H y i - g y i|)) := funext (weighted_rows D V b g s hc)
      congr 1
      rw [← show (∫ y, (∑ a : ↥D.law.mass.support, D.law.mass a.val * F a y) ∂ν) =
        longRowError D V b g s by exact congrArg (fun f : Ω → ℝ => ∫ y, f y ∂ν) he]
      rw [integral_finsetSum _ (fun a _ => hi a), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [integral_const_mul]
      ring

theorem testErrorBound : testErrorBoundStatement := by
  intro Ω _ M κ hκ hκ₁ B hB E hE length D hD
  let K := ∑ d ∈ E, d
  have hsep := hD.1.eventually (CodingFamilies.separation κ hκ hκ₁ B hB)
  filter_upwards [hsep, hD.2.1 K, CodingLift.coprime κ hκ hκ₁ B hB E hE D hD,
    CodingLift.segmentCoverage κ D hD.1] with l hsep hmin hcop hcov b V g hread hg F d hd v hv s he
  apply errorBound (D l) V b hκ g s hread hg _ (fun a ha => he ▸ hcop b a ha F d hd v hv) (hcov b)
  intro p hp hdiv
  rw [he] at hdiv
  rcases p.property.dvd_mul.mp hdiv with hpd | hpv
  · have hdK : d ≤ max 1 K := by
      cases F with
      | q => exact (Finset.mem_singleton.mp hd).le.trans (le_max_left _ _)
      | r => exact (Finset.single_le_sum (f := fun n : ℕ => n) (fun _ _ => Nat.zero_le _)
          (show d ∈ E from hd)).trans (le_max_right _ _)
      | tst => exact (Finset.mem_singleton.mp hd).le.trans (le_max_left _ _)
    have hdpos : 0 < d := by
      cases F with
      | q => rw [Finset.mem_singleton.mp hd]; decide
      | r => exact hE.2 d hd
      | tst => rw [Finset.mem_singleton.mp hd]; decide
    have hle := (Nat.le_of_dvd hdpos hpd).trans hdK
    have hlt := hmin p hp
    have h₂ := p.property.two_le
    omega
  · have hpv' := (Nat.prime_dvd_prime_iff_eq p.property v.property).mp hpv
    have hbig := (hsep b).2 (.inr (.inr F)) v hv
    have hn : (length l).val ≤ (2 * (length l).val)^3 :=
      (show (length l).val ≤ 2 * (length l).val by omega).trans (Nat.le_self_pow (by decide) _)
    have hsmall := (D l).primes_le p hp
    omega

end
end OrdinaryV89.CodingRemoveWeight
