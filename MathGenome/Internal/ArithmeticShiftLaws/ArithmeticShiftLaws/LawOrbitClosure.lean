import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.LawOrbitClosure
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

open Filter MeasureTheory Set Topology
open ArithmeticShiftLaws.LawOrbitSpec (translate Generates Commutes GeneratingLaw)

namespace ArithmeticShiftLaws.LawOrbitClosure

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S]
  [MeasurableSpace S] [BorelSpace S]
  (D : Subalgebra ℂ (S →L[ℂ] S))

private theorem tendsto_map_parameter
    {A X Y I : Type*} [MetricSpace A] [MetricSpace X] [TopologicalSpace Y]
    [SecondCountableTopology A] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {l : Filter I} {a : I → A} {a₀ : A} {μ : I → ProbabilityMeasure X}
    {μ₀ : ProbabilityMeasure X} (ha : Tendsto a l (𝓝 a₀))
    (hμ : Tendsto μ l (𝓝 μ₀)) {f : A × X → Y} (hf : Continuous f) :
    Tendsto (fun i ↦ (μ i).map (fun x ↦ f (a i, x))) l
      (𝓝 (μ₀.map (fun x ↦ f (a₀, x)))) := by
  let : MeasurableSpace A := borel A
  let : BorelSpace A := ⟨rfl⟩
  have map_prod (b : A) (ν : ProbabilityMeasure X) :
      ((diracProba b).prod ν).map f = ν.map (fun x ↦ f (b, x)) := by
    apply Subtype.ext
    simp only [ProbabilityMeasure.val_eq_to_measure, ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_prod]
    change ((Measure.dirac b).prod (ν : Measure X)).map f = _
    rw [Measure.dirac_prod, Measure.map_map hf.measurable (by fun_prop)]
    rfl
  have hp := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    ((continuous_diracProba.continuousAt.tendsto.comp ha).prodMk_nhds hμ)
  simpa only [Function.comp_def, map_prod] using
    (ProbabilityMeasure.continuous_map hf).continuousAt.tendsto.comp hp

omit [MeasurableSpace S] [BorelSpace S] in
private theorem continuous_eval :
    Continuous (fun p : D × S ↦ p.1.val p.2) :=
  (continuous_subtype_val.comp continuous_fst).clm_apply continuous_snd

private noncomputable local instance subalgebraNormedSpace : NormedSpace ℂ D :=
  inferInstanceAs (NormedSpace ℂ D.toSubmodule)

private local instance subalgebraProper [FiniteDimensional ℂ S] : ProperSpace D :=
  FiniteDimensional.proper ℂ D

private theorem translate_tendsto [FiniteDimensional ℂ S]
    {I : Type*} {l : Filter I} {a : I → D} {a₀ : D}
    (ν : ProbabilityMeasure S) (ha : Tendsto a l (𝓝 a₀)) :
    Tendsto (fun i ↦ translate D ν (a i)) l (𝓝 (translate D ν a₀)) := by
  have : ProperSpace S := FiniteDimensional.proper ℂ S
  exact tendsto_map_parameter ha tendsto_const_nhds (continuous_eval D)

private theorem translates_comp (ν : ProbabilityMeasure S) (a b : D) :
    translate D (translate D ν a) b = translate D ν (b * a) := by
  apply Subtype.ext
  simp only [translate, ProbabilityMeasure.val_eq_to_measure, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map b.val.continuous.measurable a.val.continuous.measurable]
  rfl

omit [BorelSpace S] in
@[simp] theorem translate_one (ν : ProbabilityMeasure S) :
    translate D ν 1 = ν := by
  apply Subtype.ext
  simp [translate]

private theorem translate_eq_dirac_zero_imp (ν : ProbabilityMeasure S) (a : D)
    (h : translate D ν a = diracProba 0) (x : S) (hx : x ∈ (ν : Measure S).support) :
    a.val x = 0 := by
  have hmeas : MeasurableSet ({0} : Set S)ᶜ := (measurableSet_singleton (0 : S)).compl
  have he := ProbabilityMeasure.map_apply' ν a.val.continuous.measurable.aemeasurable hmeas
  change (translate D ν a : Measure S) _ = _ at he
  rw [h] at he
  have hnull : (ν : Measure S) ((a.val : S → S) ⁻¹' ({0} : Set S)ᶜ) = 0 := by
    rw [← he]
    simp [diracProba]
  have hp : (a.val : S → S) ⁻¹' ({0} : Set S) ∈ ae (ν : Measure S) := by
    rw [mem_ae_iff, ← preimage_compl, hnull]
  exact Measure.support_subset_of_isClosed
    (isClosed_singleton.preimage a.val.continuous) hp hx

omit [BorelSpace S] in
private theorem annihilator_eq_zero (hc : Commutes D) (ν : ProbabilityMeasure S)
    (hν : Generates D ν) (a : D)
    (ha : ∀ x ∈ (ν : Measure S).support, a.val x = 0) : a = 0 := by
  have hk : Submodule.span ℂ {y | ∃ b : D, ∃ x ∈ (ν : Measure S).support, b.val x = y} ≤
      LinearMap.ker a.val.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b, x, hx, rfl⟩
    change a.val (b.val x) = 0
    calc
      a.val (b.val x) = b.val (a.val x) := congrArg (fun t : D ↦ t.val x) (hc a b)
      _ = 0 := by rw [ha x hx, map_zero]
  rw [show Submodule.span ℂ _ = ⊤ from hν] at hk
  apply Subtype.ext
  ext x
  exact hk (Submodule.mem_top (R := ℂ))


private theorem norm_subseq_atTop (v : ℕ → ℝ) (h : ¬ ∃ R, ∀ n, v n ≤ R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (v ∘ φ) atTop atTop := by
  have hf (n : ℕ) : ∃ᶠ k in atTop, (n + 1 : ℝ) < v k := by
    by_contra hn
    have hb : Filter.IsBoundedUnder (· ≤ ·) atTop v :=
      ⟨n + 1, by simpa [Filter.eventually_map, not_lt] using hn⟩
    obtain ⟨R, hR⟩ := hb.bddAbove_range
    exact h ⟨R, fun k ↦ hR (mem_range_self k)⟩
  obtain ⟨φ, hφ, hv⟩ := extraction_forall_of_frequently hf
  exact ⟨φ, hφ, tendsto_atTop_mono (fun n ↦ by dsimp; linarith [hv n])
    tendsto_natCast_atTop_atTop⟩

theorem boundedOperators : LawOrbitSpec.boundedOperators D := by
  intro _ _ hc ν hν g μ hμ
  have : ProperSpace S := FiniteDimensional.proper ℂ S
  by_contra hb
  obtain ⟨φ, hφ, hlarge⟩ := norm_subseq_atTop (fun n ↦ ‖(g n : D).val‖) hb
  let a (n : ℕ) : D := (g (φ n) : D)
  let c (n : ℕ) : ℂ := (‖(a n).val‖⁻¹ : ℝ)
  let b (n : ℕ) : D := c n • a n
  have hc₀ : Tendsto c atTop (𝓝 0) := by
    simpa [c, a, Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero.comp hlarge)
  have ha₀ (n : ℕ) : ‖(a n).val‖ ≠ 0 := by
    apply ne_of_gt
    apply norm_pos_iff.mpr
    intro e
    exact (Units.ne_zero (g (φ n))) (Subtype.ext e)
  have hball (n : ℕ) : b n ∈ Metric.sphere (0 : D) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul]
    change ‖(c n)‖ * ‖(a n).val‖ = 1
    rw [show ‖c n‖ = ‖(a n).val‖⁻¹ by simp [c]]
    exact inv_mul_cancel₀ (ha₀ n)
  obtain ⟨T, hT, ψ, hψ, hlim⟩ :=
    (isCompact_sphere (0 : D) 1).tendsto_subseq hball
  have hlim₁ := translate_tendsto D ν hlim
  have hlim₂ := tendsto_map_parameter (hc₀.comp hψ.tendsto_atTop)
    ((hμ.comp hφ.tendsto_atTop).comp hψ.tendsto_atTop)
    (show Continuous (fun p : ℂ × S ↦ p.1 • p.2) from continuous_fst.smul continuous_snd)
  have hscaled (n : ℕ) :
      (translate D ν (a n)).map (fun x ↦ c n • x) = translate D ν (b n) := by
    apply Subtype.ext
    simp only [translate, ProbabilityMeasure.val_eq_to_measure, ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map (by fun_prop) (a n).val.continuous.measurable]
    rfl
  have hzero : μ.map (fun x : S ↦ (0 : ℂ) • x) = diracProba 0 := by
    apply Subtype.ext
    simp [diracProba, Measure.map_const]
  have hlim₃ : Tendsto (fun n ↦ translate D ν (b (ψ n))) atTop (𝓝 (diracProba 0)) := by
    simpa only [Function.comp_def, ← hscaled, ← hzero] using hlim₂
  have hdirac := tendsto_nhds_unique hlim₁ hlim₃
  have hTzero := annihilator_eq_zero D hc ν hν T
    (translate_eq_dirac_zero_imp D ν T hdirac)
  simp [hTzero] at hT


private theorem isUnit_of_generating_translate [FiniteDimensional ℂ S]
    (hc : Commutes D) (ν : ProbabilityMeasure S) (a : D)
    (hμ : Generates D (translate D ν a)) : IsUnit a := by
  let W := a.val.toLinearMap.range
  have hclosed : IsClosed (W : Set S) := W.closed_of_finiteDimensional
  have hae : (W : Set S) ∈ ae (translate D ν a : Measure S) := by
    rw [mem_ae_iff]
    have he := ProbabilityMeasure.map_apply' ν a.val.continuous.measurable.aemeasurable
      hclosed.measurableSet.compl
    change (translate D ν a : Measure S) _ = _ at he
    rw [he]
    have hempty : (a.val : S → S) ⁻¹' (W : Set S)ᶜ = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ hx ⟨x, rfl⟩
    rw [hempty, measure_empty]
  have hs := Measure.support_subset_of_isClosed hclosed hae
  have hW : ⊤ ≤ W := by
    rw [← hμ]
    apply Submodule.span_le.mpr
    rintro _ ⟨b, x, hx, rfl⟩
    obtain ⟨y, hy⟩ := hs hx
    refine ⟨b.val y, ?_⟩
    change a.val (b.val y) = b.val x
    rw [← show a.val y = x from hy]
    exact congrArg (fun t : D ↦ t.val y) (hc a b)
  have hsurj : Function.Surjective a.val := LinearMap.range_eq_top.mp (top_le_iff.mp hW)
  have hmul : Function.Injective (LinearMap.mulLeft ℂ a) := by
    intro b c h
    apply Subtype.ext
    ext x
    obtain ⟨y, rfl⟩ := hsurj x
    exact congrArg (fun t : D ↦ t.val y) ((hc b a).trans (h.trans (hc a c)))
  obtain ⟨b, hb⟩ := LinearMap.injective_iff_surjective.mp hmul 1
  exact ⟨⟨a, b, hb, (hc b a).trans hb⟩, rfl⟩

theorem convergentSubsequence : LawOrbitSpec.convergentSubsequence D := by
  intro hfin hnon hc ν hν g μ hgen hμ
  have : ProperSpace S := FiniteDimensional.proper ℂ S
  obtain ⟨R, hR⟩ := boundedOperators D hfin hnon hc ν hν g μ hμ
  let a (n : ℕ) : D := (g n : D)
  obtain ⟨a₀, -, φ, hφ, ha⟩ := (isCompact_closedBall (0 : D) R).tendsto_subseq
    (fun n ↦ mem_closedBall_zero_iff.mpr (hR n) : ∀ n, a n ∈ _)
  have he := tendsto_nhds_unique (translate_tendsto D ν ha) (hμ.comp hφ.tendsto_atTop)
  obtain ⟨g₀, rfl⟩ := isUnit_of_generating_translate D hc ν a₀ (he ▸ hgen)
  refine ⟨g₀, φ, hφ, ?_, he⟩
  exact (Units.isOpenEmbedding_val (R := D)).isInducing.tendsto_nhds_iff.mpr ha

omit [MeasurableSpace S] [BorelSpace S] in
private theorem unit_surjective (g : Dˣ) : Function.Surjective (g : D).val := by
  intro x
  exact ⟨(↑g⁻¹ : D).val x, congrArg (fun t : D ↦ t.val x) (Units.mul_inv g)⟩

theorem generates_translate (hc : Commutes D) (ν : ProbabilityMeasure S)
    (hν : Generates D ν) (g : Dˣ) : Generates D (translate D ν (g : D)) := by
  let a : D := g
  let W := Submodule.span ℂ
    {y | ∃ b : D, ∃ x ∈ (translate D ν a : Measure S).support, b.val x = y}
  have hs (x : S) (hx : x ∈ (ν : Measure S).support) :
      a.val x ∈ (translate D ν a : Measure S).support := by
    rw [Measure.mem_support_iff_forall]
    intro V hV
    obtain ⟨U, hUV, hU, hmem⟩ := mem_nhds_iff.mp hV
    apply lt_of_lt_of_le _ (measure_mono hUV)
    have hpre := a.val.continuous.continuousAt.preimage_mem_nhds
      (hU.mem_nhds hmem)
    have hpos := (Measure.mem_support_iff_forall x).mp hx _ hpre
    change 0 < (ν.map (a.val : S → S) : Measure S) U
    rwa [ProbabilityMeasure.map_apply' ν a.val.continuous.measurable.aemeasurable hU.measurableSet]
  have hw : ⊤ ≤ W.comap a.val.toLinearMap := by
    rw [← hν]
    apply Submodule.span_le.mpr
    rintro _ ⟨b, x, hx, rfl⟩
    change a.val (b.val x) ∈ W
    apply Submodule.subset_span
    exact ⟨b, a.val x, hs x hx, congrArg (fun t : D ↦ t.val x) (hc b a)⟩
  change W = ⊤
  apply top_unique
  intro x _
  obtain ⟨y, rfl⟩ := unit_surjective D g x
  exact hw (Submodule.mem_top (R := ℂ) (x := y))


private theorem closed_image_of_generating_limits [FiniteDimensional ℂ S] [Nontrivial S]
    (hc : Commutes D) (ν : ProbabilityMeasure S) (hν : Generates D ν)
    {A : Set (ProbabilityMeasure S)} (hA : ∀ μ ∈ A, Generates D μ)
    {C : Set Dˣ} (hC : IsClosed C) :
    IsClosed {μ : A | ∃ g ∈ C, translate D ν (g : D) = μ.val} := by
  have : ProperSpace S := FiniteDimensional.proper ℂ S
  apply IsSeqClosed.isClosed
  intro u μ hu hlim
  choose g hg hgu using hu
  have hweak : Tendsto (fun n ↦ translate D ν (g n : D)) atTop (𝓝 μ.val) := by
    simpa only [hgu, Function.comp_def] using continuous_subtype_val.continuousAt.tendsto.comp hlim
  obtain ⟨g₀, φ, -, hφ, hμ⟩ :=
    convergentSubsequence D inferInstance inferInstance hc ν hν g μ.val (hA _ μ.property) hweak
  exact ⟨g₀, hC.mem_of_tendsto hφ (Eventually.of_forall fun n ↦ hg (φ n)), hμ⟩

theorem closedOrbit : LawOrbitSpec.closedOrbit D := by
  intro _ _ hc ν hν
  change IsClosed {μ : ↥{μ : ProbabilityMeasure S | Generates D μ} |
    ∃ g : Dˣ, translate D ν (g : D) = μ.val}
  simpa only [mem_univ, true_and] using closed_image_of_generating_limits D hc ν hν
    (A := {μ | Generates D μ}) (fun _ h ↦ h) (C := univ) isClosed_univ

/-- The group of units preserving the law under pushforward. -/
noncomputable def stabilizer (ν : ProbabilityMeasure S) : Subgroup Dˣ where
  carrier := {g | translate D ν (g : D) = ν}
  one_mem' := translate_one D ν
  mul_mem' := by
    intro g h hg hh
    change translate D ν ((g : D) * (h : D)) = ν
    rw [← translates_comp, show translate D ν (h : D) = ν from hh]
    exact hg
  inv_mem' := by
    intro g hg
    change translate D ν (↑g⁻¹ : D) = ν
    calc
      translate D ν (↑g⁻¹ : D) = translate D (translate D ν (g : D)) (↑g⁻¹ : D) :=
        congrArg (fun μ ↦ translate D μ (↑g⁻¹ : D)) hg.symm
      _ = ν := by rw [translates_comp, Units.inv_mul, translate_one]

@[simp] theorem mem_stabilizer (ν : ProbabilityMeasure S) (g : Dˣ) :
    g ∈ stabilizer D ν ↔ translate D ν (g : D) = ν := Iff.rfl

private theorem translate_units_mul (ν : ProbabilityMeasure S) (g h : Dˣ) :
    translate D (translate D ν (g : D)) (h : D) =
      translate D ν (↑(h * g) : D) := translates_comp D ν g h

private theorem translate_cancel (ν : ProbabilityMeasure S) (g : Dˣ) :
    translate D (translate D ν (g : D)) (↑g⁻¹ : D) = ν := by
  rw [translate_units_mul, inv_mul_cancel, Units.val_one, translate_one]

private theorem translate_comm (hc : Commutes D) (ν : ProbabilityMeasure S) (g h : Dˣ) :
    translate D (translate D ν (g : D)) (h : D) =
      translate D (translate D ν (h : D)) (g : D) := by
  rw [translates_comp, translates_comp, hc (h : D) (g : D)]

private theorem mem_stabilizer_iff_same_translate (ν : ProbabilityMeasure S)
    (g h : Dˣ) :
    g⁻¹ * h ∈ stabilizer D ν ↔ translate D ν (g : D) = translate D ν (h : D) := by
  rw [mem_stabilizer, ← translate_units_mul]
  constructor
  · intro he
    have he' := congrArg (fun μ ↦ translate D μ (g : D)) he
    rw [translate_units_mul D (translate D ν (h : D)) g⁻¹ g, mul_inv_cancel,
      Units.val_one, translate_one] at he'
    exact he'.symm
  · intro he
    rw [← he, translate_cancel]

private theorem stabilizer_of_translate (hc : Commutes D) (ν : ProbabilityMeasure S)
    (h g : Dˣ) :
    g ∈ stabilizer D ν ↔
      translate D (translate D ν (h : D)) (g : D) = translate D ν (h : D) := by
  rw [mem_stabilizer, translate_comm D hc ν h g]
  constructor
  · exact congrArg (fun μ ↦ translate D μ (h : D))
  · intro he
    have he' := congrArg (fun μ ↦ translate D μ (↑h⁻¹ : D)) he
    simpa only [translate_cancel] using he'

private theorem compact_stabilizer [FiniteDimensional ℂ S] [Nontrivial S]
    (hc : Commutes D) (ν : ProbabilityMeasure S) (hν : Generates D ν) :
    IsCompact (stabilizer D ν : Set Dˣ) := by
  have : TopologicalSpace.PseudoMetrizableSpace Dˣ := (Units.isOpenEmbedding_val (R := D)).isInducing.pseudoMetrizableSpace
  apply IsSeqCompact.isCompact
  intro g hg
  have ht : Tendsto (fun n ↦ translate D ν (g n : D)) atTop (𝓝 ν) := by
    simpa only [show ∀ n, translate D ν (g n : D) = ν from hg] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ν) atTop (𝓝 ν))
  obtain ⟨g₀, φ, hφ, hlim, he⟩ :=
    convergentSubsequence D inferInstance inferInstance hc ν hν g ν hν ht
  exact ⟨g₀, he, φ, hφ, hlim⟩


private noncomputable def orbitMap (ν : ProbabilityMeasure S) (g : Dˣ) :
    Set.range (fun g : Dˣ ↦ translate D ν (g : D)) :=
  ⟨translate D ν (g : D), mem_range_self g⟩

private theorem continuous_orbitMap [FiniteDimensional ℂ S] (ν : ProbabilityMeasure S) :
    Continuous (orbitMap D ν) := by
  apply Continuous.subtype_mk
  exact continuous_iff_continuousAt.mpr fun g ↦
    translate_tendsto D ν (Units.continuous_val.continuousAt (x := g))

private theorem isClosedMap_orbitMap [FiniteDimensional ℂ S] [Nontrivial S]
    (hc : Commutes D) (ν : ProbabilityMeasure S) (hν : Generates D ν) :
    IsClosedMap (orbitMap D ν) := by
  intro C hC
  have hA : ∀ μ ∈ Set.range (fun g : Dˣ ↦ translate D ν (g : D)), Generates D μ := by
    rintro _ ⟨g, rfl⟩
    exact generates_translate D hc ν hν g
  convert closed_image_of_generating_limits D hc ν hν hA hC using 1
  ext μ
  simp only [mem_image, mem_ofPred_eq, orbitMap, Subtype.ext_iff]

private noncomputable def cosetOrbitEquiv (ν : ProbabilityMeasure S) :
    Dˣ ⧸ stabilizer D ν ≃ Set.range (fun g : Dˣ ↦ translate D ν (g : D)) :=
  Equiv.ofBijective
    (Quotient.lift (orbitMap D ν) (fun g h hh ↦
      Subtype.ext ((mem_stabilizer_iff_same_translate D ν g h).mp
        (QuotientGroup.leftRel_apply.mp hh)))) (by
    constructor
    · intro x y hxy
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective y
      exact Quotient.sound (QuotientGroup.leftRel_apply.mpr
        ((mem_stabilizer_iff_same_translate D ν g h).mpr (congrArg Subtype.val hxy)))
    · rintro ⟨_, g, rfl⟩
      exact ⟨QuotientGroup.mk g, rfl⟩)

private theorem cosetOrbitEquiv_mk (ν : ProbabilityMeasure S) (g : Dˣ) :
    cosetOrbitEquiv D ν (QuotientGroup.mk g) = orbitMap D ν g := rfl

/-- The orbit, with its weak subspace topology, is homeomorphic to the space of cosets. -/
noncomputable def orbitHomeomorph [FiniteDimensional ℂ S] [Nontrivial S]
    (hc : Commutes D) (ν : ProbabilityMeasure S) (hν : Generates D ν) :
    Dˣ ⧸ stabilizer D ν ≃ₜ Set.range (fun g : Dˣ ↦ translate D ν (g : D)) where
  toEquiv := cosetOrbitEquiv D ν
  continuous_toFun := by
    apply QuotientGroup.isOpenQuotientMap_mk.continuous_comp_iff.mp
    exact continuous_orbitMap D ν
  continuous_invFun := by
    apply continuous_iff_isClosed.mpr
    intro C hC
    have he : (cosetOrbitEquiv D ν).symm ⁻¹' C =
        orbitMap D ν '' (QuotientGroup.mk ⁻¹' C) := by
      ext μ
      constructor
      · intro hμ
        obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective ((cosetOrbitEquiv D ν).symm μ)
        refine ⟨g, ?_, ?_⟩
        · change QuotientGroup.mk g ∈ C
          rw [hg]
          exact hμ
        · rw [← cosetOrbitEquiv_mk, hg, Equiv.apply_symm_apply]
      · rintro ⟨g, hg, rfl⟩
        change (cosetOrbitEquiv D ν).symm (orbitMap D ν g) ∈ C
        rwa [← cosetOrbitEquiv_mk, Equiv.symm_apply_apply]
    change IsClosed ((cosetOrbitEquiv D ν).symm ⁻¹' C)
    rw [he]
    exact isClosedMap_orbitMap D hc ν hν _ (hC.preimage QuotientGroup.continuous_mk)

theorem compactStabilizerAndOrbitHomeomorph : LawOrbitSpec.compactStabilizerAndOrbitHomeomorph D := by
  intro _ _ hc ν hν
  exact ⟨stabilizer D ν, mem_stabilizer D ν, compact_stabilizer D hc ν hν,
    stabilizer_of_translate D hc ν, orbitHomeomorph D hc ν hν, fun _ ↦ rfl⟩

end ArithmeticShiftLaws.LawOrbitClosure
