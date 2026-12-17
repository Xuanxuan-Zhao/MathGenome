import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Noise

open Filter MeasureTheory
open scoped BigOperators Topology

namespace ComplexShiftLimits

noncomputable section

abbrev PartSize := NoiseSpec.PartSize
abbrev Torus := NoiseSpec.Torus
abbrev poissonDirichletOne := NoiseSpec.poissonDirichletOne
abbrev IsIntervalStepMark := @NoiseSpec.IsIntervalStepMark
abbrev extendMark := @NoiseSpec.extendMark
abbrev stepProduct := @NoiseSpec.stepProduct
abbrev stepNoiseLaw := @NoiseSpec.stepNoiseLaw
abbrev noiseClass := @NoiseSpec.noiseClass
abbrev circleNoise := NoiseSpec.circleNoise
abbrev torusNoise := NoiseSpec.torusNoise
abbrev fourierMoment := NoiseSpec.fourierMoment
abbrev torusCharacter := @NoiseSpec.torusCharacter
abbrev torusFourierMoment := @NoiseSpec.torusFourierMoment
abbrev rotateLaw := NoiseSpec.rotateLaw
abbrev rotateTorusLaw := @NoiseSpec.rotateTorusLaw
abbrev stabilizer := NoiseSpec.stabilizer
abbrev torusStabilizer := @NoiseSpec.torusStabilizer
abbrev rootKernel := NoiseSpec.rootKernel
abbrev rootProcessKernel := NoiseSpec.rootProcessKernel
abbrev liftLaw := NoiseSpec.liftLaw
abbrev liftProcessLaw := NoiseSpec.liftProcessLaw

theorem finiteStepSupport : NoiseSpec.finiteStepSupportStatement := by
  intro E _ K hK a
  obtain ⟨δ, hδ, hKδ⟩ := hK.2
  have hlim : Tendsto (fun i : ℕ => a i) atTop (𝓝 0) := by
    rw [← Nat.cofinite_eq_atTop]
    exact (Memℓp.summable_of_one a.property).tendsto_cofinite_zero
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually_lt_const hδ)
  apply (Finset.range N).finite_toSet.subset
  intro i hi
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra! hNi
  apply hi
  change extendMark K (a i) = 1
  unfold extendMark NoiseSpec.extendMark
  split
  · exact hKδ _ (hN i hNi).le
  · rfl

theorem measurableExtendMark : NoiseSpec.measurableExtendMarkStatement := by
  classical
  intro E _ _ K hK
  obtain ⟨cuts, hcuts⟩ := hK.1
  let code (x : PartSize) (t : ↥cuts) : Bool × Bool :=
    (decide ((x : ℝ) < (t : ℝ)), decide ((t : ℝ) < (x : ℝ)))
  have hcode : Measurable code := by
    apply Measurable.of_eval
    intro t
    apply Measurable.prodMk
    · apply measurable_to_bool
      simpa [code, Set.preimage] using
        (measurableSet_lt measurable_subtype_coe measurable_const :
          MeasurableSet {x : PartSize | (x : ℝ) < (t : ℝ)})
    · apply measurable_to_bool
      simpa [code, Set.preimage] using
        (measurableSet_lt measurable_const measurable_subtype_coe :
          MeasurableSet {x : PartSize | (t : ℝ) < (x : ℝ)})
  let read (c : ↥cuts → Bool × Bool) : E :=
    if hc : ∃ x, code x = c then K hc.choose else 1
  have hK_eq : ∀ x, read (code x) = K x := by
    intro x
    have hx : ∃ y, code y = code x := ⟨x, rfl⟩
    dsimp only [read]
    rw [dite_eq_left hx]
    apply hcuts
    intro t ht
    have h := congrFun hx.choose_spec (⟨t, ht⟩ : ↥cuts)
    constructor
    · simpa [code] using congrArg Prod.fst h
    · simpa [code] using congrArg Prod.snd h
  have hKmeas : Measurable K := by
    have heq : read ∘ code = K := funext hK_eq
    rw [← heq]
    exact (measurable_of_countable read).comp hcode
  exact hKmeas.dite measurable_const measurableSet_Ioc

theorem measurableStepProduct : NoiseSpec.measurableStepProductStatement := by
  intro E _ _ _ _ _ K hK
  let partialProduct (n : ℕ) (a : ShiftLimits.ListsSpec.LengthSequence) :=
    ∏ i ∈ Finset.range n, extendMark K (a i)
  apply measurable_of_tendsto_metrizable (f := partialProduct)
  · intro n
    exact (Finset.range n).measurable_fun_prod fun i _ =>
      (measurableExtendMark hK).comp (lp.lipschitzWith_one_eval 1 i).continuous.measurable
  · rw [tendsto_pi_nhds]
    intro a
    apply tendsto_const_nhds.congr'
    have hfin := finiteStepSupport hK a
    obtain ⟨N, hN⟩ := hfin.bddAbove
    filter_upwards [eventually_ge_atTop (N + 1)] with n hn
    apply finprod_eq_prod_of_mulSupport_subset
    intro i hi
    exact Finset.mem_range.mpr (lt_of_le_of_lt (hN hi) (by omega))

theorem torusNoiseZero : NoiseSpec.torusNoiseZeroStatement := by
  classical
  let point : ProbabilityMeasure (Torus 0) := ⟨Measure.dirac 1, inferInstance⟩
  have heq (ν : ProbabilityMeasure (Torus 0)) : ν = point := by
    apply Subtype.ext
    apply Measure.ext
    intro s hs
    by_cases h : (1 : Torus 0) ∈ s
    · have hsu : s = Set.univ := Set.eq_univ_of_forall fun z => by
        rwa [Subsingleton.elim z (1 : Torus 0)]
      subst s
      simp
    · have hse : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z => by
        rwa [Subsingleton.elim z (1 : Torus 0)]
      subst s
      simp
  change closure {ρ | ∃ K : PartSize → Torus 0, IsIntervalStepMark K ∧ stepNoiseLaw K = ρ} =
    {point}
  suffices h : {ρ | ∃ K : PartSize → Torus 0, IsIntervalStepMark K ∧ stepNoiseLaw K = ρ} =
      {point} by rw [h, closure_singleton]
  ext ν
  rw [heq ν]
  refine ⟨fun _ => Set.mem_singleton _, fun _ => ?_⟩
  exact ⟨fun _ => 1, ⟨⟨∅, fun _ _ _ => rfl⟩, ⟨1, zero_lt_one, fun _ _ => rfl⟩⟩, heq _⟩

end

end ComplexShiftLimits
