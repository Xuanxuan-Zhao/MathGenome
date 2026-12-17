import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.DilationErgodic
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RealUnitInvariance
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.UnitValuations
import Mathlib.Probability.Independence.ZeroOne
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Measure.Typeclasses.ZeroOne

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace ArithmeticShiftLaws.DilationErgodic

open ResidueSpecs PartialDilationsSpec RealUnitInvarianceSpec DilationErgodicSpec

noncomputable section

private abbrev window (C : ℝ) : Set Space := univ ×ˢ Ioo 0 C
private abbrev law (C : ℝ) : Measure Space := ambientMeasure.restrict (window C)
private abbrev position (C : ℝ) : Measure ℝ := volume.restrict (Ioo 0 C)

private theorem law_eq_prod (C : ℝ) : law C = haarValue.prod (position C) := by
  unfold law ambientMeasure window position
  simpa only [Measure.restrict_univ] using
    (Measure.prod_restrict (μ := haarValue) (ν := (volume : Measure ℝ)) univ (Ioo 0 C)).symm

private theorem position_ne_zero {C : ℝ} (hC : 0 < C) : position C ≠ 0 := by
  intro h
  have he := congrArg (fun μ : Measure ℝ => μ univ) h
  simp [position, Real.volume_Ioo, hC.not_ge] at he

private def scale (C : ℝ) (x : Space) : Space := (x.1, C * x.2)

private theorem measurable_scale (C : ℝ) : Measurable (scale C) :=
  measurable_fst.prodMk (measurable_const.mul measurable_snd)

private theorem qmp_scale {C : ℝ} (hC : C ≠ 0) :
    QuasiMeasurePreserving (scale C) ambientMeasure ambientMeasure :=
  (MeasurePreserving.id haarValue).quasiMeasurePreserving.prodMap
    (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hC)

private theorem unit_domain {l : ℝ} (hl : 0 < l) (u : ℝ) :
    u ∈ Ioo 0 (min 1 l⁻¹) ↔ u ∈ Ioo (0 : ℝ) 1 ∧ l * u ∈ Ioo (0 : ℝ) 1 := by
  have h : l * u < 1 ↔ u < l⁻¹ := by
    have he := mul_lt_mul_iff_right₀ hl (b := u) (c := l⁻¹)
    rw [mul_inv_cancel₀ hl.ne'] at he
    exact he
  simp only [mem_Ioo, lt_min_iff, h]
  exact ⟨fun hu => ⟨⟨hu.1, hu.2.1⟩, mul_pos hl hu.1, hu.2.2⟩,
    fun hu => ⟨hu.1.1, hu.1.2, hu.2.2⟩⟩

private theorem factor_at_one (f : Space → ℝ) (hf : Measurable f)
    (hb : ∃ M : ℝ, ∀ x : Space, x.2 ∈ Ioo (0 : ℝ) 1 → ‖f x‖ ≤ M)
    (hi : ∀ (c d : ℕ) [NeZero c] [NeZero d], c.Coprime d →
      f =ᵐ[ambientMeasure.restrict (domain c d 1)] f ∘ dilation c d) :
    ∃ g : (Nat.Primes → ℕ) → ℝ, Measurable g ∧
      ∀ᵐ x ∂law 1, f x = g (fun p => valuationValue p x.1) := by
  rw [law_eq_prod]
  refine UnitValuations.factorsThroughValuations 1 one_pos f hf.aemeasurable ?_ ?_
  · intro l hl
    rw [← law_eq_prod]
    have he := ArithmeticShiftLaws.realUnitInvariance f hf hb hi 1 l hl
    have hsub : window (min 1 l⁻¹) ⊆ window 1 :=
      fun x hx => ⟨hx.1, hx.2.1, hx.2.2.trans_le (min_le_left _ _)⟩
    have hmeas : MeasurableSet (window (min 1 l⁻¹)) := MeasurableSet.univ.prod measurableSet_Ioo
    have he' : ∀ᵐ x ∂law 1, x ∈ window (min 1 l⁻¹) →
        f x = (f ∘ unitDilation 1 l) x := by
      apply (ae_restrict_iff' hmeas).mp
      rwa [Measure.restrict_restrict hmeas, inter_eq_left.mpr hsub]
    filter_upwards [he', ae_restrict_mem (μ := ambientMeasure)
      (MeasurableSet.univ.prod measurableSet_Ioo : MeasurableSet (window 1))] with x hx hx1 hxl
    have hm : x ∈ window (min 1 l⁻¹) :=
      ⟨mem_univ _, (unit_domain hl x.2).mpr ⟨hx1.2, hxl⟩⟩
    simpa [unitDilation] using hx hm
  · intro a
    rw [← law_eq_prod]
    simpa [unitDilation, Filter.EventuallyEq, Function.comp_def] using
      ArithmeticShiftLaws.realUnitInvariance f hf hb hi a 1 one_pos

private abbrev V := Nat.Primes → ℕ
private abbrev valuations (z : profiniteIntValue) : V := fun p => valuationValue p z
private theorem measurable_valuations : Measurable valuations :=
  Measurable.of_eval ComplexShiftLimits.measurableValuation

private abbrev ν : Measure V := haarValue.map valuations

private def increase (p : Nat.Primes) (v : V) : V := Function.update v p (v p + 1)

private theorem measurable_increase (p : Nat.Primes) : Measurable (increase p) :=
  measurable_update'.comp (measurable_id.prodMk
    ((measurable_pi_apply p).add_const 1))

private theorem prime_domain (p : Nat.Primes) [NeZero p.val] :
    domain p.val 1 1 = window (p.val : ℝ)⁻¹ := by
  have hp : (1 : ℝ) ≤ p.val := by exact_mod_cast p.prop.one_lt.le
  have hp0 : (0 : ℝ) < p.val := zero_lt_one.trans_le hp
  ext x
  change (residueValue 1 x.1 = 0 ∧ (0 < x.2 ∧ x.2 < 1 ∧ ratio p.val 1 * x.2 < 1)) ↔
    x ∈ window (p.val : ℝ)⁻¹
  have h : (p.val : ℝ) * x.2 < 1 ↔ x.2 < (p.val : ℝ)⁻¹ := by
    have he := mul_lt_mul_iff_right₀ hp0 (b := x.2) (c := (p.val : ℝ)⁻¹)
    rw [mul_inv_cancel₀ hp0.ne'] at he
    exact he
  simp only [Subsingleton.elim (residueValue 1 x.1) 0, true_and, ratio, Nat.cast_one,
    div_one, h, window, mem_prod, mem_univ, mem_Ioo]
  exact ⟨fun hx => ⟨hx.1, hx.2.2⟩,
    fun hx => ⟨hx.1, hx.2.trans_le (inv_le_one_of_one_le₀ hp), hx.2⟩⟩

private theorem valuations_prime_dilation (p : Nat.Primes) [NeZero p.val] (x : Space)
    (hx : ∀ q, x.1 q ≠ 0) :
    valuations (dilation p.val 1 x).1 = increase p (valuations x.1) := by
  classical
  have hd : dividesValue 1 x.1 := Subsingleton.elim _ _
  funext q
  have hv := ResidueQuotient.rescaleValuation p.val 1 ⟨x.1, hd⟩ q (hx q)
  have he : (dilation p.val 1 x).1 = ResidueQuotientSpec.rescale p.val 1 ⟨x.1, hd⟩ := by
    simp [dilation, hd]
  rw [he]
  rw [p.prop.factorization] at hv
  by_cases h : q = p
  · subst q
    simp [increase, valuations, Nat.factorization_one] at hv ⊢
    omega
  · have hne : p.val ≠ q.val := fun h' => h (Subtype.ext h'.symm)
    simp [increase, valuations, h, hne, Nat.factorization_one] at hv ⊢
    omega

private theorem factor_invariant (f : Space → ℝ)
    (hi : ∀ (c d : ℕ) [NeZero c] [NeZero d], c.Coprime d →
      f =ᵐ[ambientMeasure.restrict (domain c d 1)] f ∘ dilation c d)
    {g : V → ℝ} (hg : Measurable g)
    (hfg : ∀ᵐ x ∂law 1, f x = g (valuations x.1)) (p : Nat.Primes) :
    ∀ᵐ v ∂ν, g v = g (increase p v) := by
  let : NeZero p.val := ⟨p.prop.ne_zero⟩
  let D := domain p.val 1 1
  have hDom : D ⊆ window 1 := fun x hx => ⟨mem_univ _, hx.2.1, hx.2.2.1⟩
  have hRange : range p.val 1 1 ⊆ window 1 :=
    fun x hx => ⟨mem_univ _, hx.2.1, hx.2.2.1⟩
  have h₁ := ae_mono (Measure.restrict_mono hDom le_rfl) hfg
  have h₂ := (PartialDilations.finiteDilation p.val 1 1 one_pos).2.2.quasiMeasurePreserving.ae
    (ae_mono (Measure.restrict_mono hRange le_rfl) hfg)
  have h₃ := hi p.val 1 (Nat.coprime_one_right _)
  have hn : ∀ᵐ x ∂ambientMeasure.restrict D, ∀ q, x.1 q ≠ 0 := by
    rw [show ambientMeasure.restrict D = law (p.val : ℝ)⁻¹ from
      congrArg (ambientMeasure.restrict) (prime_domain p), law_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae ResidueQuotient.coordinatesNonzero
  have he : ∀ᵐ x ∂ambientMeasure.restrict D,
      g (valuations x.1) = g (increase p (valuations x.1)) := by
    filter_upwards [h₁, h₂, h₃, hn] with x hx hy hz hx0
    rw [← valuations_prime_dilation p x hx0]
    exact hx.symm.trans (hz.trans hy)
  rw [show ambientMeasure.restrict D = law (p.val : ℝ)⁻¹ from
    congrArg (ambientMeasure.restrict) (prime_domain p), law_eq_prod] at he
  have hr : (0 : ℝ) < (p.val : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast p.prop.pos)
  let : NeZero (position (p.val : ℝ)⁻¹) := ⟨position_ne_zero hr⟩
  apply (ae_map_iff measurable_valuations.aemeasurable
    (measurableSet_eq_fun hg (hg.comp (measurable_increase p)))).mpr
  exact (Measure.ae_ae_of_ae_prod he).mono (fun _ hx => hx.exists.choose_spec)

private abbrev coordLaw (p : Nat.Primes) : Measure ℕ := haarValue.map (valuationValue p)

private local instance (p : Nat.Primes) : IsProbabilityMeasure (coordLaw p) :=
  (Measure.isProbabilityMeasure_map_iff (ComplexShiftLimits.measurableValuation p).aemeasurable).mpr inferInstance

private theorem valuation_product : ν = Measure.infinitePi coordLaw :=
  UnitValuations.valuationLaw.1.map_fun_eq_infinitePi_map ComplexShiftLimits.measurableValuation

private local instance : IsProbabilityMeasure ν := by
  rw [valuation_product]
  infer_instance

private theorem independent_coordinates : iIndepFun (fun (p : Nat.Primes) (v : V) => v p) ν := by
  rw [valuation_product]
  exact iIndepFun_infinitePi (X := fun _ (k : ℕ) => k) (fun _ => measurable_id)

private theorem coordLaw_pos (p : Nat.Primes) (k : ℕ) : coordLaw p {k} ≠ 0 := by
  rw [UnitValuations.valuationLaw.2]
  have hp : (1 : ℝ≥0∞) < p.val := by exact_mod_cast p.prop.one_lt
  have hfin : (p.val : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  exact mul_ne_zero (ne_of_gt (tsub_pos_iff_lt.mpr (by simpa using ENNReal.inv_lt_inv.mpr hp)))
    (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr hfin))

private def coordinatesOutside (s : Set Nat.Primes) (v : V) (q : ↥(sᶜ)) : ℕ := v q

private theorem measurable_outside (s : Set Nat.Primes) : Measurable (coordinatesOutside s) :=
  Measurable.of_eval fun q => measurable_pi_apply q.val

/-- A prescribed valuation has positive mass, so fixing one coordinate preserves null sets
under inverse image. -/
private theorem update_quasiMeasurePreserving (p : Nat.Primes) (k : ℕ) :
    QuasiMeasurePreserving (fun v : V => Function.update v p k) ν ν := by
  classical
  let rest := coordinatesOutside ({p} : Set Nat.Primes)
  let split (v : V) := (rest v, v p)
  have hmrest : Measurable rest := measurable_outside _
  have hms : Measurable split := hmrest.prodMk (measurable_pi_apply p)
  have hi : IndepFun rest (fun v : V => v p) ν := by
    have h := iIndepFun.indepFun_set ({p} : Set Nat.Primes) ({p} : Set Nat.Primes)ᶜ
      disjoint_compl_right independent_coordinates (fun q => measurable_pi_apply q)
    exact h.symm.comp measurable_id (measurable_pi_apply ⟨p, mem_singleton p⟩)
  have hlaw : ν.map split = (ν.map rest).prod (coordLaw p) := by
    rw [hi.map_prod_eq_prod_map_map hmrest.aemeasurable (measurable_pi_apply p).aemeasurable,
      valuation_product, Measure.infinitePi_map_eval]
  let assemble (w : ↥(({p} : Set Nat.Primes)ᶜ) → ℕ) (j : ℕ) (q : Nat.Primes) :=
    if h : q ∈ ({p} : Set Nat.Primes)ᶜ then w ⟨q, h⟩ else j
  have hma : Measurable (fun x : (↥(({p} : Set Nat.Primes)ᶜ) → ℕ) × ℕ => assemble x.1 x.2) := by
    apply Measurable.of_eval
    intro q
    change Measurable (fun x : (↥(({p} : Set Nat.Primes)ᶜ) → ℕ) × ℕ =>
      if h : q ∈ ({p} : Set Nat.Primes)ᶜ then x.1 ⟨q, h⟩ else x.2)
    split_ifs with h
    · exact (measurable_pi_apply (⟨q, h⟩ : ↥(({p} : Set Nat.Primes)ᶜ))).comp measurable_fst
    · exact measurable_snd
  have hassemble (v : V) (j : ℕ) : assemble (rest v) j = Function.update v p j := by
    funext q
    by_cases h : q = p
    · subst q
      simp [assemble]
    · simp [assemble, rest, coordinatesOutside, h, Function.update_of_ne]
  refine ⟨measurable_update_left, Measure.AbsolutelyContinuous.mk ?_⟩
  intro A hA hAz
  rw [Measure.map_apply measurable_update_left hA]
  change ν ( (fun v : V => Function.update v p k) ⁻¹' A) = 0
  have he : ∀ᵐ v ∂ν, v ∉ A := by simpa [ae_iff] using hAz
  have hprod : ∀ᵐ x ∂(ν.map rest).prod (coordLaw p), assemble x.1 x.2 ∉ A := by
    rw [← hlaw]
    apply (ae_map_iff hms.aemeasurable (hA.preimage hma).compl).mpr
    simpa [split, hassemble, Function.update_eq_self] using he
  have hk : ∀ᵐ w ∂ν.map rest, assemble w k ∉ A :=
    (Measure.ae_ae_of_ae_prod hprod).mono (fun _ hx =>
      (ae_iff_of_countable.mp hx) k (coordLaw_pos p k))
  have h := (ae_map_iff hmrest.aemeasurable
    (hA.preimage (hma.comp (measurable_id.prodMk measurable_const))).compl).mp hk
  have h' : ∀ᵐ v ∂ν, Function.update v p k ∉ A := by
    exact h.mono fun v hv => by
      change assemble (rest v) k ∉ A at hv
      rwa [hassemble] at hv
  simpa [ae_iff, Set.preimage] using h'

private theorem reset_coordinate {g : V → ℝ}
    (hi : ∀ p, ∀ᵐ v ∂ν, g v = g (increase p v)) (p : Nat.Primes) :
    ∀ᵐ v ∂ν, g (Function.update v p 0) = g v := by
  classical
  have he (k : ℕ) : ∀ᵐ v ∂ν, g (Function.update v p k) =
      g (Function.update v p (k + 1)) := by
    filter_upwards [(update_quasiMeasurePreserving p k).ae (hi p)] with v hv
    simpa [increase] using hv
  filter_upwards [ae_all_iff.mpr he] with v hv
  have h (k : ℕ) : g (Function.update v p 0) = g (Function.update v p k) := by
    induction k with
    | zero => rfl
    | succ k ih => exact ih.trans (hv k)
  simpa using h (v p)

private def reset (s : Finset Nat.Primes) (v : V) (q : Nat.Primes) : ℕ :=
  if q ∈ s then 0 else v q

private theorem reset_finite {g : V → ℝ}
    (hi : ∀ p, ∀ᵐ v ∂ν, g v = g (increase p v)) (s : Finset Nat.Primes) :
    ∀ᵐ v ∂ν, g (reset s v) = g v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he (v : V) : reset ∅ v = v := by
      funext q
      simp [reset]
    exact ae_of_all _ fun v => congrArg g (he v)
  | @insert p s hp ih =>
    have he (v : V) : reset (insert p s) v = reset s (Function.update v p 0) := by
      funext q
      by_cases h : q = p
      · subst q
        simp [reset]
      · simp [reset, h, Function.update_of_ne]
    filter_upwards [(update_quasiMeasurePreserving p 0).ae ih,
      reset_coordinate hi p] with v hv h0
    rw [he]
    exact hv.trans h0

/-- Finite-coordinate independence extends to the full product sigma algebra. -/
private theorem valuation_constant {g : V → ℝ} (hg : Measurable g)
    (hi : ∀ p, ∀ᵐ v ∂ν, g v = g (increase p v)) :
    ∃ y : ℝ, ∀ᵐ v ∂ν, g v = y := by
  classical
  let m (p : Nat.Primes) : MeasurableSpace V := MeasurableSpace.comap (fun v : V => v p) inferInstance
  let finite (s : Finset Nat.Primes) := ⨆ p ∈ s, m p
  have hiFin (s : Finset Nat.Primes) :
      Indep (finite s) (MeasurableSpace.comap g inferInstance) ν := by
    let S : Set Nat.Primes := s
    let fill (w : ↥(Sᶜ) → ℕ) (q : Nat.Primes) := if h : q ∈ Sᶜ then w ⟨q, h⟩ else 0
    have hm : Measurable fill := by
      apply Measurable.of_eval
      intro q
      change Measurable (fun w : ↥(Sᶜ) → ℕ => if h : q ∈ Sᶜ then w ⟨q, h⟩ else 0)
      split_ifs with h
      · exact measurable_pi_apply (⟨q, h⟩ : ↥(Sᶜ))
      · exact measurable_const
    have hfill (v : V) : fill (coordinatesOutside S v) = reset s v := by
      funext q
      by_cases h : q ∈ s <;> simp [fill, S, reset, coordinatesOutside, h]
    have h := iIndepFun.indepFun_set S Sᶜ disjoint_compl_right independent_coordinates
      (fun q => measurable_pi_apply q)
    have heq : (fun v => g (fill (coordinatesOutside S v))) =ᵐ[ν] g :=
      (reset_finite hi s).mono (fun v hv => by simpa [hfill] using hv)
    have he := (h.comp measurable_id (hg.comp hm)).congr Filter.EventuallyEq.rfl heq
    rw [IndepFun_iff_Indep] at he
    apply indep_of_indep_of_le_left he
    apply iSup₂_le
    intro p hp
    let eval (w : S → ℕ) := w ⟨p, hp⟩
    have hEval : Measurable eval := measurable_pi_apply _
    change MeasurableSpace.comap (eval ∘ (fun (v : V) (q : S) => v q)) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hEval.comap_le
  have hm (p : Nat.Primes) : m p ≤ (inferInstance : MeasurableSpace V) :=
    Measurable.comap_le (show Measurable (fun v : V => v p) from measurable_pi_apply p)
  have hdir : Directed (· ≤ ·) finite := by
    intro s t
    refine ⟨s ∪ t, ?_, ?_⟩
    · exact iSup₂_le fun p hp =>
        le_iSup₂ (f := fun q (_ : q ∈ s ∪ t) => m q) p (Finset.mem_union_left t hp)
    · exact iSup₂_le fun p hp =>
        le_iSup₂ (f := fun q (_ : q ∈ s ∪ t) => m q) p (Finset.mem_union_right s hp)
  have hind := indep_iSup_of_directed_le hiFin (fun s => iSup₂_le fun p _ => hm p)
    hg.comap_le hdir
  rw [← iSup_eq_iSup_finset m] at hind
  have hind' : Indep (MeasurableSpace.comap g inferInstance)
      (MeasurableSpace.comap g inferInstance) ν :=
    indep_of_indep_of_le_left hind hg.comap_le
  let : IsZeroOneMeasure (ν.map g) := ⟨fun A hA => by
    rw [Measure.map_apply hg hA]
    exact measure_eq_zero_or_one_of_indep_self hind' ⟨A, hA, rfl⟩⟩
  let : IsProbabilityMeasure (ν.map g) := (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  let : NeZero (ν.map g) := ⟨IsProbabilityMeasure.ne_zero _⟩
  obtain ⟨y, hy⟩ := IsZeroOneMeasure.exists_eq_dirac (μ := ν.map g)
  refine ⟨y, (ae_map_iff hg.aemeasurable (measurableSet_singleton y)).mp ?_⟩
  rw [hy]
  exact (ae_dirac_iff (measurableSet_singleton y)).mpr rfl

private theorem scalar_at_one (f : Space → ℝ) (hf : Measurable f)
    (hb : ∃ M : ℝ, ∀ x : Space, x.2 ∈ Ioo (0 : ℝ) 1 → ‖f x‖ ≤ M)
    (hi : ∀ (c d : ℕ) [NeZero c] [NeZero d], c.Coprime d →
      f =ᵐ[ambientMeasure.restrict (domain c d 1)] f ∘ dilation c d) :
    ∃ y : ℝ, f =ᵐ[law 1] fun _ => y := by
  obtain ⟨g, hg, hfg⟩ := factor_at_one f hf hb hi
  obtain ⟨y, hy⟩ := valuation_constant hg (factor_invariant f hi hg hfg)
  have hval : ∀ᵐ z ∂haarValue, g (valuations z) = y :=
    (ae_map_iff measurable_valuations.aemeasurable
      (measurableSet_eq_fun hg measurable_const)).mp hy
  have he : ∀ᵐ x ∂law 1, g (valuations x.1) = y := by
    rw [law_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae hval
  refine ⟨y, ?_⟩
  filter_upwards [hfg, he] with x hx hy
  exact hx.trans hy

private theorem scale_domain (c d : ℕ) [NeZero d] {C : ℝ} (hC : 0 < C) :
    MapsTo (scale C) (domain c d 1) (domain c d C) := by
  intro x hx
  refine ⟨hx.1, mul_pos hC hx.2.1, ?_, ?_⟩
  · simpa [scale] using mul_lt_mul_of_pos_left hx.2.2.1 hC
  · simpa [scale, mul_left_comm (ratio c d) C] using mul_lt_mul_of_pos_left hx.2.2.2 hC

private theorem scale_dilation (c d : ℕ) [NeZero d] (C : ℝ) (x : Space) :
    dilation c d (scale C x) = scale C (dilation c d x) := by
  apply Prod.ext
  · rfl
  · exact mul_left_comm _ _ _

theorem scalarErgodicity : scalarErgodicityStatement := by
  intro C hC f hf hb hi
  let F := f ∘ scale C
  have hF : Measurable F := hf.comp (measurable_scale C)
  have hB : ∃ M : ℝ, ∀ x : Space, x.2 ∈ Ioo (0 : ℝ) 1 → ‖F x‖ ≤ M := by
    obtain ⟨M, hM⟩ := hb
    refine ⟨M, fun x hx => hM (scale C x) ⟨mul_pos hC hx.1, ?_⟩⟩
    simpa [scale] using mul_lt_mul_of_pos_left hx.2 hC
  have hI (c d : ℕ) [NeZero c] [NeZero d] (hcd : c.Coprime d) :
      F =ᵐ[ambientMeasure.restrict (domain c d 1)] F ∘ dilation c d := by
    have hp := (qmp_scale hC.ne').restrict (scale_domain c d hC)
    filter_upwards [hp.ae (hi c d hcd)] with x hx
    exact hx.trans (congrArg f (scale_dilation c d C x))
  obtain ⟨y, hy⟩ := scalar_at_one F hF hB hI
  have hmaps : MapsTo (scale C⁻¹) (window C) (window 1) := by
    intro x hx
    refine ⟨mem_univ _, mul_pos (inv_pos.mpr hC) hx.2.1, ?_⟩
    simpa [scale, hC.ne'] using mul_lt_mul_of_pos_left hx.2.2 (inv_pos.mpr hC)
  have h := ((qmp_scale (inv_ne_zero hC.ne')).restrict hmaps).ae hy
  exact ⟨y, by simpa [window, Filter.EventuallyEq, F, Function.comp_def, scale, ← mul_assoc, hC.ne'] using h⟩

theorem standardBorelErgodicity : standardBorelErgodicityStatement := by
  classical
  intro S _ _ C hC f hf hi
  obtain ⟨A, hA, hsep⟩ := exists_seq_separating (α := S) MeasurableSet.univ univ
  have htest (n : ℕ) : ∃ t : ℝ, ∀ᵐ x ∂law C,
      (A n).indicator (fun _ => (1 : ℝ)) (f x) = t := by
    let obs := (A n).indicator (fun _ => (1 : ℝ))
    have ho : Measurable obs := measurable_const.indicator (hA n)
    have hb : ∃ M : ℝ, ∀ x : Space, x.2 ∈ Ioo (0 : ℝ) C → ‖obs (f x)‖ ≤ M := by
      refine ⟨1, fun x _ => ?_⟩
      by_cases hx : f x ∈ A n <;> simp [obs, hx]
    apply scalarErgodicity C hC (obs ∘ f) (ho.comp hf) hb
    intro c d hc hd hcd
    exact (hi c d hcd).mono fun x hx => congrArg obs hx
  choose t ht using htest
  have h : ∀ᵐ x ∂law C, ∀ n, (A n).indicator (fun _ => (1 : ℝ)) (f x) = t n :=
    ae_all_iff.mpr ht
  have hm : law C ≠ 0 := by
    intro hzero
    have he := congrArg (fun μ : Measure Space => μ univ) hzero
    rw [law_eq_prod, ← univ_prod_univ, Measure.prod_prod, measure_univ, one_mul,
      Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero] at he
    exact (ENNReal.ofReal_pos.mpr hC).ne' (by simpa using he)
  let : NeBot (ae (law C)) := ae_neBot.mpr hm
  obtain ⟨x₀, hx₀⟩ := h.exists
  refine ⟨f x₀, h.mono fun x hx => hsep (f x) (mem_univ _) (f x₀) (mem_univ _) (fun n => ?_)⟩
  have he := (hx n).trans (hx₀ n).symm
  by_cases hxn : f x ∈ A n <;> by_cases h₀n : f x₀ ∈ A n <;> simp_all

end
end ArithmeticShiftLaws.DilationErgodic
