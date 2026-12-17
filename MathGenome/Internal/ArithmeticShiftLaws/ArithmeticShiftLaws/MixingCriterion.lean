import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.MixingCriterion
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.Dynamics.Ergodic.Function
import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.ActualRoots
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Observer
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueBasics
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.QuotientRotation
open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology symmDiff
open ShiftLimits.ProcessSpec ComplexShiftLimits.EntropySpec
open ArithmeticShiftLaws.MixingCriterionSpec ArithmeticShiftLaws.QuotientRotationSpec

namespace ArithmeticShiftLaws.MixingCriterion

noncomputable section

open private infinitePi_split from MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.ActualRoots

private theorem shift_iterate_site {E : Type*} (x : Path E) (n : ℕ) (i : ℤ) :
    (shift^[n]) x i = x (i + n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change (shift^[n]) x (i + 1) = _
    rw [ih]
    congr 1
    omega

private theorem cylinders_independent_eventually {E : Type*} [MeasurableSpace E]
    (ν : ProbabilityMeasure E) {A B : Set (Path E)}
    (hA : A ∈ measurableCylinders (fun _ : ℤ => E))
    (hB : B ∈ measurableCylinders (fun _ : ℤ => E)) :
    let μ := (iid ν : Measure (Path E))
    ∀ᶠ n : ℕ in atTop, μ (A ∩ (shift^[n]) ⁻¹' B) = μ A * μ ((shift^[n]) ⁻¹' B) := by
  classical
  obtain ⟨I, U, hU, rfl⟩ := (mem_measurableCylinders A).mp hA
  obtain ⟨J, V, hV, rfl⟩ := (mem_measurableCylinders B).mp hB
  let W := (I ×ˢ J).image (fun p : ℤ × ℤ => (p.1 - p.2).natAbs)
  filter_upwards [eventually_ge_atTop (W.sup id + 1)] with n hn
  let e := (Equiv.addRight (n : ℤ)).toEmbedding
  have hd : Disjoint I (J.map e) := by
    refine Finset.disjoint_left.mpr fun i hi hji => ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hji
    have hw : ((e j) - j).natAbs ∈ W :=
      Finset.mem_image.mpr ⟨(e j, j), Finset.mem_product.mpr ⟨hi, hj⟩, rfl⟩
    have he : (e j) - j = (n : ℤ) := by change j + (n : ℤ) - j = _; omega
    rw [he, Int.natAbs_natCast] at hw
    have := Finset.le_sup (f := id) hw
    exact (Nat.not_succ_le_self n) (le_trans (Nat.succ_le_succ this) hn)
  let r : (J.map e → E) → (J → E) :=
    fun y j => y ⟨e j, Finset.mem_map.mpr ⟨j, j.2, rfl⟩⟩
  have hr : Measurable r := measurable_pi_iff.mpr fun j => measurable_pi_apply _
  have hrewrite : (shift^[n]) ⁻¹' cylinder J V = cylinder (J.map e) (r ⁻¹' V) := by
    ext x
    change (fun j : J => (shift^[n]) x j) ∈ V ↔ (fun j : J => x (e j)) ∈ V
    simp only [shift_iterate_site]
    rfl
  have hi : iIndepFun (fun (i : ℤ) (x : Path E) => x i) (iid ν : Measure (Path E)) :=
    iIndepFun_infinitePi (X := fun _ => id) fun _ => measurable_id
  rw [hrewrite]
  exact IndepFun.measure_inter_preimage_eq_mul
    (hi.indepFun_finset I (J.map e) hd (fun i => measurable_pi_apply i)) U (r ⁻¹' V) hU (hr hV)

/-- Mixing on a family dense in measure extends to all measurable events. -/
private theorem mixing_of_approximation {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω}
    (hT : MeasurePreserving T μ μ) {C : Set (Set Ω)}
    (hm : ∀ A ∈ C, MeasurableSet A)
    (ha : ∀ A, MeasurableSet A → ∀ ε : ℝ≥0∞, 0 < ε → ∃ B ∈ C, μ (B ∆ A) < ε)
    (hi : ∀ A ∈ C, ∀ B ∈ C, ∀ᶠ n : ℕ in atTop, μ (A ∩ (T^[n]) ⁻¹' B) = μ A * μ B) :
    Mixing T μ := by
  refine ⟨hT, fun A B hA hB => ?_⟩
  have hp : ∀ S : Set Ω, μ.real S ≤ 1 := fun S => by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top
      (prob_le_one (μ := μ) (s := S))
  have habs {S U : Set Ω} (hS : MeasurableSet S) (hU : MeasurableSet U) :
      |μ.real S - μ.real U| ≤ μ.real (S ∆ U) :=
    abs_measureReal_sub_le_measureReal_symmDiff hS.nullMeasurableSet hU.nullMeasurableSet
  have hlim : Tendsto (fun n : ℕ => μ.real (A ∩ (T^[n]) ⁻¹' B)) atTop
      (nhds (μ.real A * μ.real B)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨U, hUC, hUA⟩ := ha A hA (ENNReal.ofReal (ε / 5)) (by positivity)
    obtain ⟨V, hVC, hVB⟩ := ha B hB (ENNReal.ofReal (ε / 5)) (by positivity)
    have hu : μ.real (U ∆ A) < ε / 5 := by
      simpa [measureReal_def, ENNReal.toReal_ofReal (by positivity : 0 ≤ ε / 5)] using
        (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 hUA
    have hv : μ.real (V ∆ B) < ε / 5 := by
      simpa [measureReal_def, ENNReal.toReal_ofReal (by positivity : 0 ≤ ε / 5)] using
        (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 hVB
    have hU := hm U hUC
    have hV := hm V hVC
    filter_upwards [hi U hUC V hVC] with n hn
    let S := T^[n]
    have hS := hT.iterate n
    have h1 : |μ.real (A ∩ S ⁻¹' B) - μ.real (U ∩ S ⁻¹' B)| < ε / 5 := by
      refine (habs (hA.inter (hS.measurable hB)) (hU.inter (hS.measurable hB))).trans_lt ?_
      rw [← inter_symmDiff_distrib_right, symmDiff_comm A U]
      exact (measureReal_mono inter_subset_left).trans_lt hu
    have h2 : |μ.real (U ∩ S ⁻¹' B) - μ.real (U ∩ S ⁻¹' V)| < ε / 5 := by
      refine (habs (hU.inter (hS.measurable hB)) (hU.inter (hS.measurable hV))).trans_lt ?_
      rw [← inter_symmDiff_distrib_left, ← preimage_symmDiff, symmDiff_comm B V]
      refine (measureReal_mono inter_subset_right).trans_lt ?_
      rwa [measureReal_def, hS.measure_preimage (hV.symmDiff hB).nullMeasurableSet, ← measureReal_def]
    have h3 : |μ.real U * μ.real V - μ.real A * μ.real B| < 2 * (ε / 5) := by
      have hUV : μ.real U * μ.real V - μ.real A * μ.real B =
          (μ.real U - μ.real A) * μ.real V + μ.real A * (μ.real V - μ.real B) := by ring
      rw [hUV]
      refine (abs_add_le _ _).trans_lt ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ μ.real V),
        abs_of_nonneg (by positivity : 0 ≤ μ.real A)]
      have hleft := mul_le_of_le_one_right (abs_nonneg (μ.real U - μ.real A)) (hp V)
      have hright := mul_le_of_le_one_left (abs_nonneg (μ.real V - μ.real B)) (hp A)
      linarith [habs hU hA, habs hV hB]
    have he : μ.real (U ∩ S ⁻¹' V) = μ.real U * μ.real V := by
      simp only [measureReal_def, ← ENNReal.toReal_mul]
      exact congrArg ENNReal.toReal hn
    rw [Real.dist_eq]
    have hsum : μ.real (A ∩ S ⁻¹' B) - μ.real A * μ.real B =
        (μ.real (A ∩ S ⁻¹' B) - μ.real (U ∩ S ⁻¹' B)) +
        ((μ.real (U ∩ S ⁻¹' B) - μ.real (U ∩ S ⁻¹' V)) +
        (μ.real U * μ.real V - μ.real A * μ.real B)) := by rw [he]; ring
    change |μ.real (A ∩ S ⁻¹' B) - μ.real A * μ.real B| < ε
    rw [hsum]
    linarith [abs_add_le (μ.real (A ∩ S ⁻¹' B) - μ.real (U ∩ S ⁻¹' B))
      ((μ.real (U ∩ S ⁻¹' B) - μ.real (U ∩ S ⁻¹' V)) +
        (μ.real U * μ.real V - μ.real A * μ.real B)),
      abs_add_le (μ.real (U ∩ S ⁻¹' B) - μ.real (U ∩ S ⁻¹' V))
        (μ.real U * μ.real V - μ.real A * μ.real B)]
  simpa [Function.comp_def, measureReal_def, ← ENNReal.toReal_mul, ENNReal.ofReal_toReal,
    measure_ne_top, ENNReal.mul_ne_top] using
      (ENNReal.continuous_ofReal.tendsto _).comp hlim

private theorem iid_shift_mixing {E : Type*} [MeasurableSpace E]
    (ν : ProbabilityMeasure E) : Mixing shift (iid ν : Measure (Path E)) := by
  let μ := (iid ν : Measure (Path E))
  have hT : MeasurePreserving shift μ μ :=
    ⟨ShiftLimits.measurable_shift, congrArg ProbabilityMeasure.toMeasure (ShiftLimits.stationary_iid ν)⟩
  let C := measurableCylinders (fun _ : ℤ => E)
  refine mixing_of_approximation hT (C := C) (fun _ h => MeasurableSet.of_mem_measurableCylinders h)
    ?_ ?_
  · intro A hA ε hε
    have hC : IsSetRing C := ⟨empty_mem_measurableCylinders _, fun {_ _} hs ht => union_mem_measurableCylinders hs ht,
      fun {_ _} hs ht => sdiff_mem_measurableCylinders hs ht⟩
    refine exists_measure_symmDiff_lt_of_generateFrom_isSetRing hC
      ⟨{univ}, countable_singleton _, ?_, by simp⟩ generateFrom_measurableCylinders.symm hA hε
    simpa only [singleton_subset_iff] using univ_mem_measurableCylinders (fun _ : ℤ => E)
  · intro A hA B hB
    filter_upwards [cylinders_independent_eventually ν hA hB] with n hn
    rwa [(hT.iterate n).measure_preimage (MeasurableSet.of_mem_measurableCylinders hB).nullMeasurableSet] at hn

theorem iidMixing_conditional.{u} : iidMixingStatement.{u} := by
  intro E mE ν
  refine ⟨iid_shift_mixing ν, ?_⟩
  let α := (⟨(ν : Measure E).prod (ν : Measure E), inferInstance⟩ : ProbabilityMeasure (E × E))
  let f : Path (E × E) → Path E × Path E := fun x => (fun i => (x i).1, fun i => (x i).2)
  let μ := (iid α : Measure (Path (E × E)))
  let ρ := (iid ν : Measure (Path E)).prod (iid ν : Measure (Path E))
  let T : Path E × Path E → Path E × Path E := fun p => (shift p.1, shift p.2)
  have hf : MeasurePreserving f μ ρ :=
    ⟨by dsimp [f]; fun_prop, infinitePi_split (fun _ : ℤ => (ν : Measure E)) (fun _ : ℤ => (ν : Measure E))⟩
  have hcomm : Semiconj f shift T := fun _ => rfl
  obtain ⟨hμ, hmix⟩ := iid_shift_mixing α
  have hT : Measurable T := ShiftLimits.measurable_shift.prodMap ShiftLimits.measurable_shift
  refine ⟨hf.of_semiconj hμ hcomm hT, fun A B hA hB => ?_⟩
  have hl := hmix (f ⁻¹' A) (f ⁻¹' B) (hf.measurable hA) (hf.measurable hB)
  rw [hf.measure_preimage hA.nullMeasurableSet, hf.measure_preimage hB.nullMeasurableSet] at hl
  convert hl using 1
  ext n
  rw [← hf.measure_preimage (hA.inter (hT.iterate n hB)).nullMeasurableSet]
  congr 1
  ext x
  simp only [mem_preimage, mem_inter_iff]
  rw [← (hcomm.iterate_right n) x]


private theorem ergodic_iterate_of_mixing {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω}
    (h : Mixing T μ) (d : ℕ) (hd : 0 < d) : Ergodic (T^[d]) μ := by
  refine Ergodic.of_preimage_eq (h.1.iterate d) fun A hA hinv => ?_
  have he (j : ℕ) : (T^[d * j]) ⁻¹' A = A := by
    rw [Function.iterate_mul]
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ, preimage_comp, ih, hinv]
  have hsub : Tendsto (fun j : ℕ => d * j) atTop atTop := by
    refine tendsto_atTop_mono (fun j => ?_) tendsto_id
    exact Nat.le_mul_of_pos_left j hd
  have hlim := (h.2 A A hA hA).comp hsub
  simp only [Function.comp_def, he, inter_self] at hlim
  have heq := tendsto_nhds_unique hlim (tendsto_const_nhds (x := μ A))
  have hr := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_mul] at hr
  have hor : (μ A).toReal = 0 ∨ (μ A).toReal = 1 := by
    apply mul_eq_zero.mp (show (μ A).toReal * ((μ A).toReal - 1) = 0 by nlinarith)
      |>.imp_right
    exact fun he => sub_eq_zero.mp he
  rw [eventuallyEmptyOrUniv_iff']
  rcases hor with hz | ho
  · left
    simpa [ENNReal.toReal_eq_zero_iff, measure_ne_top] using hz
  · right
    have h1 : μ A = 1 := (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.one_ne_top).mp
      (by simpa using ho)
    have h0 := (prob_compl_eq_zero_iff₀ hA.nullMeasurableSet).mpr h1
    simpa using h0

private theorem finite_order_obstructions {E : Type*} [MeasurableSpace E]
    (law : ProcessLaw E) (hstat : MeasurePreserving shift (law : Measure (Path E)) law)
    (g : Path E → Circle) (hg : Measurable g) (eigenvalue : Circle) (heigen : eigenvalue ≠ 1)
    (hev : ∀ᵐ x ∂(law : Measure (Path E)), g (shift x) = eigenvalue * g x)
    (n : ℕ) (hn : 0 < n) (hpow : eigenvalue ^ n = 1) :
    ¬ ConditionalLawSpec.isTotallyErgodicValue law ∧ ¬ ConditionalLawSpec.isWeaklyMixingValue law := by
  let μ := (law : Measure (Path E))
  have hnc : ¬ ∃ c : Circle, g =ᵐ[μ] Function.const _ c := by
    rintro ⟨c, hc⟩
    have he := hstat.quasiMeasurePreserving.ae_eq_comp hc
    obtain ⟨x, hx, hl, hr⟩ := (hev.and (he.and hc)).exists
    apply heigen
    change g (shift x) = c at hl
    change g x = c at hr
    have hcanc : eigenvalue * c = 1 * c := calc
      eigenvalue * c = g (shift x) := by rw [hx, hr]
      _ = 1 * c := by rw [hl, one_mul]
    exact mul_right_cancel hcanc
  constructor
  · intro h
    have hi (j : ℕ) : ∀ᵐ x ∂μ, g ((shift^[j]) x) = eigenvalue ^ j * g x := by
      induction j with
      | zero => simp
      | succ j ih =>
        filter_upwards [(hstat.iterate j).quasiMeasurePreserving.ae hev, ih] with x h₁ h₂
        rw [Function.iterate_succ_apply', h₁, h₂, pow_succ', mul_assoc]
    apply hnc
    apply (h ⟨n, hn⟩).ae_eq_const_of_ae_eq_comp₀ hg.nullMeasurable
    change ∀ᵐ x ∂μ, g ((shift^[n]) x) = g x
    simpa only [hpow, one_mul] using hi n
  · intro h
    let G : Path E × Path E → Circle := fun p => g p.1 / g p.2
    have hG : Measurable G := (hg.comp measurable_fst).div (hg.comp measurable_snd)
    have hinv : ∀ᵐ p ∂μ.prod μ, G (shift p.1, shift p.2) = G p := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hev, Measure.quasiMeasurePreserving_snd.ae hev]
        with p hp hq
      dsimp [G]
      rw [hp, hq, mul_div_mul_left_eq_div]
    obtain ⟨c, hc⟩ := h.ae_eq_const_of_ae_eq_comp₀ hG.nullMeasurable hinv
    obtain ⟨x, hx⟩ := (Measure.ae_ae_of_ae_prod hc).exists
    apply hnc
    refine ⟨c⁻¹ * g x, ?_⟩
    filter_upwards [hx] with y hy
    change g x / g y = c at hy
    change g y = c⁻¹ * g x
    calc
      g y = c⁻¹ * (c * g y) := by simp
      _ = c⁻¹ * g x := by rw [← hy, div_mul_cancel]

open private ae_probability_ext from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Observer
open private translate_preserving from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueBasics

local notation "R" => OrdinaryV89.ProfiniteInt
local notation "mR" => ResidueSpecs.haarValue

private theorem measure_preserving_residue_translate (h : ℤ) :
    MeasurePreserving (ResidueSpecs.translateValue h) mR mR := translate_preserving h

private theorem kernel_constant_of_trivial_field {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] (k : R → ProbabilityMeasure E)
    (hfield : completedField mR
      (MeasurableSpace.comap (fun z : R => fun h : ℤ => k (ResidueSpecs.translateValue h z))
        inferInstance) = completedField mR ⊥) :
    ∃ ν : ProbabilityMeasure E, k =ᵐ[mR] Function.const _ ν := by
  have hzero (z : R) : ResidueSpecs.translateValue 0 z = z := by
    change z + ResidueSpecs.diagonalValue 0 = z
    rw [show ResidueSpecs.diagonalValue 0 = 0 from rfl, add_zero]
  have hk : Measurable[completedField mR ⊥] k := by
    rw [← hfield]
    let K : R → Path (ProbabilityMeasure E) := fun z h => k (ResidueSpecs.translateValue h z)
    have hK : Measurable[MeasurableSpace.comap K inferInstance] K :=
      Measurable.of_comap_le le_rfl
    have h0 : Measurable[completedField mR (MeasurableSpace.comap K inferInstance)]
        (fun z => K z 0) :=
      ((measurable_pi_apply (0 : ℤ)).comp hK).mono le_eventuallyMeasurableSpace le_rfl
    simpa only [K, hzero] using h0
  have hconst (U : Set E) (hU : MeasurableSet U) :
      ∃ a : ℝ≥0∞, ∀ᵐ z ∂mR, (k z : Measure E) U = a := by
    apply exists_eventuallyEq_const_of_forall_separating MeasurableSet
    intro V hV
    let f : R → ℝ≥0∞ := fun z => (k z : Measure E) U
    have hf : Measurable[completedField mR ⊥] f :=
      ((Measure.measurable_coe hU).comp measurable_subtype_coe).comp hk
    obtain ⟨W, hW, he⟩ := hf hV
    have hc : EventuallyEmptyOrUniv (f ⁻¹' V) (ae mR) := by
      rw [eventuallyEmptyOrUniv_iff']
      rcases MeasurableSpace.measurableSet_bot_iff.mp hW with h | h
      · exact Or.inl (he.trans h.eventuallyEq)
      · exact Or.inr (he.trans h.eventuallyEq)
    exact eventuallyEmptyOrUniv_iff.mp hc
  have hpair : (fun p : R × R => k p.1) =ᵐ[(mR).prod mR] fun p => k p.2 := by
    apply ae_probability_ext
    intro U hU
    obtain ⟨a, ha⟩ := hconst U hU
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha, Measure.quasiMeasurePreserving_snd.ae ha]
      with p hp hq using hp.trans hq.symm
  obtain ⟨z, hz⟩ := (Measure.ae_ae_of_ae_prod hpair).exists
  exact ⟨k z, EventuallyEq.symm hz⟩

private theorem iid_of_ae_constant_kernel {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]
    {k : R → ProbabilityMeasure E} {joint : ProbabilityMeasure (R × Path E)}
    (hj : ModelSpec.isResidueModelJoint k joint) {ν : ProbabilityMeasure E}
    (hk : k =ᵐ[mR] Function.const _ ν) :
    ModelSpec.observationLaw joint = iid ν := by
  let P := (joint : Measure (R × Path E))
  have hfst : MeasurePreserving Prod.fst P mR := ⟨measurable_fst, hj.2.1⟩
  apply Subtype.ext
  apply Measure.eq_infinitePi (fun _ : ℤ => (ν : Measure E))
  intro J U hU
  let D : Set (J → E) := univ.pi (fun i : J => U i)
  have hD : MeasurableSet D := MeasurableSet.univ_pi (fun i => hU i)
  have hpre : (fun x : R × Path E => J.restrict x.2) ⁻¹' D = Prod.snd ⁻¹' Set.pi (↑J) U := by
    ext x
    simp [D, Set.mem_pi]
  have hps : MeasurableSet (Set.pi (↑J) U) :=
    MeasurableSet.pi J.countable_toSet fun i _ => hU i
  have htest := (hj.2.2 J).2 D hD univ MeasurableSet.univ
  change (∫⁻ x in univ, (finiteKernelProduct
      ((fun z h => k (ResidueSpecs.translateValue h z)) ∘ Prod.fst) J x : Measure (J → E))
      D ∂P.completion) = P.completion (univ ∩ (fun x : R × Path E => J.restrict x.2) ⁻¹' D) at htest
  rw [Measure.restrict_univ, univ_inter] at htest
  change _ = P ((fun x : R × Path E => J.restrict x.2) ⁻¹' D) at htest
  rw [hpre] at htest
  change (joint.map Prod.snd : Measure (Path E)) (Set.pi (↑J) U) = _
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply measurable_snd hps, ← htest]
  have hall : ∀ᵐ x ∂P, ∀ i : J, k (ResidueSpecs.translateValue i x.1) = ν := by
    rw [ae_all_iff]
    intro i
    exact ((measure_preserving_residue_translate i).comp hfst).quasiMeasurePreserving.ae hk
  calc
    _ = ∫⁻ _ : NullMeasurableSpace (R × Path E) P,
          (Measure.pi (fun _ : J => (ν : Measure E))) D ∂P.completion := by
      apply lintegral_congr_ae
      filter_upwards [hall] with x hx
      change Measure.pi (fun i : J => (k (ResidueSpecs.translateValue i x.1) : Measure E)) D = _
      exact congrArg (fun f : J → ProbabilityMeasure E =>
        Measure.pi (fun i => (f i : Measure E)) D) (funext hx)
    _ = ∏ i ∈ J, (ν : Measure E) (U i) := by
      have hmass : P.completion univ = 1 := (measure_univ (μ := P))
      rw [lintegral_const, hmass, mul_one]
      dsimp only [D]
      rw [Measure.pi_pi]
      exact Finset.prod_attach J (fun i => (ν : Measure E) (U i))

theorem mixingCriterion_conditional.{u,v}
    (hPinsker : modelPinskerStatement.{u,v}) (hFourier : residueFourierBasisStatement) :
    mixingCriterionStatement.{u,v} := by
  intro E mE bE law hm he
  rcases hPinsker law hm he with ⟨k, joint, H, F, hj, hlaw, hH, hF, _, hFe, _, _, hfield⟩
  have hforward :
      (ConditionalLawSpec.isTotallyErgodicValue law ∨ ConditionalLawSpec.isWeaklyMixingValue law) →
        ∃ ν : ProbabilityMeasure E, law = iid ν := by
    intro h
    have htriv : ∀ χ : H, χ.val = 1 := by
      intro χ
      by_contra hn
      obtain ⟨_, _, hinj, horder⟩ := hFourier
      let c : {χ : Character // Continuous χ} := ⟨χ.val, hH χ⟩
      let one : {χ : Character // Continuous χ} := ⟨1, continuous_const⟩
      let eigenvalue := χ.val (ResidueSpecs.diagonalValue 1)
      have heigen : eigenvalue ≠ 1 := by
        intro hz
        apply hn
        have hc : c = one := hinj (by simpa [c, one] using hz)
        exact congrArg Subtype.val hc
      obtain ⟨n, hnpos, hnroot⟩ := horder c
      let g : Path E → Circle := fun x => F x χ
      have hg : Measurable g := (measurable_pi_apply χ).comp hF
      have hgew : ∀ᵐ x ∂(law : Measure (Path E)), g (shift x) = eigenvalue * g x :=
        hFe.mono fun x hx => congrFun hx χ
      obtain ⟨ht, hw⟩ := finite_order_obstructions law he.toMeasurePreserving g hg eigenvalue heigen
        hgew n hnpos hnroot
      exact h.elim ht hw
    have hmap : characterMap H = fun _ : R => fun _ : H => (1 : Circle) := by
      funext z χ
      change χ.val z = _
      rw [htriv χ, AddChar.one_apply]
    rw [hmap, MeasurableSpace.comap_const] at hfield
    obtain ⟨ν, hν⟩ := kernel_constant_of_trivial_field k hfield
    exact ⟨ν, hlaw.symm.trans (iid_of_ae_constant_kernel hj hν)⟩
  refine ⟨⟨fun ht => hforward (Or.inl ht), ?_⟩, ⟨fun hw => hforward (Or.inr hw), ?_⟩⟩
  · rintro ⟨ν, rfl⟩ n
    exact ergodic_iterate_of_mixing (iidMixing_conditional ν).1 n n.pos
  · rintro ⟨ν, rfl⟩
    simpa [ConditionalLawSpec.isWeaklyMixingValue] using
      ergodic_iterate_of_mixing (iidMixing_conditional ν).2 1 Nat.one_pos

end

end ArithmeticShiftLaws.MixingCriterion

universe v8_closure_b3703efa925de272_u0 v8_closure_b3703efa925de272_u1
theorem _root_.«ArithmeticShiftLaws».«MixingCriterion».«iidMixing» : _root_.«ArithmeticShiftLaws».«MixingCriterionSpec».«iidMixingStatement».{v8_closure_b3703efa925de272_u0} :=
  @_root_.«ArithmeticShiftLaws».«MixingCriterion».«iidMixing_conditional».{v8_closure_b3703efa925de272_u0}
theorem _root_.«ArithmeticShiftLaws».«MixingCriterion».«mixingCriterion» : _root_.«ArithmeticShiftLaws».«MixingCriterionSpec».«mixingCriterionStatement».{v8_closure_b3703efa925de272_u0, v8_closure_b3703efa925de272_u1} :=
  @_root_.«ArithmeticShiftLaws».«MixingCriterion».«mixingCriterion_conditional».{v8_closure_b3703efa925de272_u0, v8_closure_b3703efa925de272_u1} (@_root_.«ArithmeticShiftLaws».«QuotientRotation».«modelPinsker».{v8_closure_b3703efa925de272_u0, v8_closure_b3703efa925de272_u1}) (@_root_.«ArithmeticShiftLaws».«QuotientRotation».«residueFourierBasis»)
