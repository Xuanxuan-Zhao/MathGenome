import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RealizationInput
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.LocalPA
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.UniformBits
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.BackgroundEntropy
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped Topology

namespace ArithmeticShiftLaws

noncomputable section

open RealizationInputSpec (UnitInterval Input clip)
open ShiftLawSpec (Path ProcessLaw)
open ShiftLimits.ProcessSpec (iid)

abbrev realizationInput := @RealizationInputSpec.realizationInput
abbrev realizationInputLaw := @RealizationInputSpec.realizationInputLaw

open private pa_continuous_of_separatesPoints from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PAClosure
open private markedExpansionAlong from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Extract
open private circlePolish backgroundMarked from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.TaylorPaths
open private empirical_letterMap from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.UniformBits

local instance : PolishSpace Circle := circlePolish
local instance : SecondCountableTopology Circle :=
  inferInstanceAs (SecondCountableTopology (Metric.sphere (0 : ℂ) 1))
local instance : PolishSpace UnitInterval := isClosed_Icc.polishSpace

private theorem clip_of_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    clip x = ⟨x, hx⟩ := by
  apply Subtype.ext
  exact (congrArg (max 0) (min_eq_right hx.2)).trans (max_eq_right hx.1)

private theorem continuous_clip : Continuous clip :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

private def localReading {I : Type} :
    C(Input I, ResidueSpecs.profiniteIntValue × UnitInterval) :=
  ⟨fun x => (x.1, x.2.1), continuous_fst.prodMk continuous_snd.fst⟩

private def frequencyReading {I : Type} (i : I) : C(Input I, ℂ) :=
  ⟨fun x => (x.2.2.1 i : ℂ),
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd.snd.fst)⟩

private def noiseReading {I : Type} : C(Input I, ℂ) :=
  ⟨fun x => ((x.2.2.2 : ℝ) : ℂ),
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd.snd.snd)⟩

private theorem frequency_phaseApproximable (N : ℕ → ℕ) (s : ℕ → ℝ) :
    IsPhaseApproximable N (fun j n => (Circle.exp (s j * Real.log (n : ℝ)) : ℂ)) := by
  refine ⟨⟨1, fun _ _ _ => (Circle.norm_coe _).le⟩, fun ε hε => ?_⟩
  refine ⟨1, fun _ _ => 1, fun j _ n => Circle.exp (s j * Real.log (n : ℝ)), by simp,
    fun j _ => ⟨by simp, ?_⟩, ?_⟩
  · intro m n hm hn _
    dsimp only
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hm.ne') (by exact_mod_cast hn.ne'),
      mul_add, Circle.exp_add]
  · simpa [prefixAverage, CoreSpec.prefixAverage] using hε

theorem realizationInputPA : RealizationInputSpec.realizationInputPAStatement := by
  intro I _ N J t hN hJ f
  let M : ℕ → ℕ := fun j => (N j : ℕ)
  have hM : IsCutoffSequence M := ⟨fun j => (N j).pos, hN⟩
  let Y : ℕ → ℕ → Input I := fun j n => realizationInput (N j) (J j) (t j) n
  let G : Set C(Input I, ℂ) :=
    {g | (∃ f : C(ResidueSpecs.profiniteIntValue × UnitInterval, ℂ),
      g = f.comp localReading) ∨ (∃ i, g = frequencyReading i) ∨ g = noiseReading}
  suffices h : IsPhaseApproximable M (fun j n => f (Y j n)) from h
  apply pa_continuous_of_separatesPoints M hM Y G _ _ f
  · rintro g (⟨f, rfl⟩ | ⟨i, rfl⟩ | rfl)
    · convert residuePositionPhaseApproximation M hM f using 1
      funext j n
      have hx : (0 : ℝ) ≤ min 1 ((n : ℝ) / (M j : ℝ)) :=
        le_min zero_le_one (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      apply congrArg (fun z : UnitInterval => f ((n : ResidueSpecs.profiniteIntValue), z))
      apply Subtype.ext
      exact max_eq_right hx
    · exact frequency_phaseApproximable M (fun j => t j i)
    · let g : C(UnitInterval, ℂ) :=
        ⟨fun x => ((x : ℝ) : ℂ), Complex.continuous_ofReal.comp continuous_subtype_val⟩
      have h j n := binaryRow_mem_Icc (M j) (J j) n
      convert binaryRowPA M J hM hJ g h using 1
      funext j n
      change g (clip (BitDataSpec.binaryRow (M j) (J j) n)) = g ⟨_, h j n⟩
      rw [clip_of_mem (h j n)]
  · intro x y hxy
    by_cases hr : (localReading x : ResidueSpecs.profiniteIntValue × UnitInterval) =
        localReading y
    · by_cases hf : x.2.2.1 = y.2.2.1
      · refine ⟨noiseReading, Or.inr (Or.inr rfl), fun hn => hxy ?_⟩
        have hz : x.1 = y.1 := congrArg
          (fun p : ResidueSpecs.profiniteIntValue × UnitInterval => p.1) hr
        have hu : x.2.1 = y.2.1 := congrArg
          (fun p : ResidueSpecs.profiniteIntValue × UnitInterval => p.2) hr
        exact Prod.ext hz (Prod.ext hu
          (Prod.ext hf (Subtype.ext (Complex.ofReal_injective hn))))
      · obtain ⟨i, hi⟩ := Function.ne_iff.mp hf
        exact ⟨frequencyReading i, Or.inr (Or.inl ⟨i, rfl⟩),
          fun h => hi (Subtype.ext h)⟩
    · obtain ⟨g, hg₀, hg₁, _⟩ := exists_continuous_zero_one_of_isClosed
          isClosed_singleton isClosed_singleton (Set.disjoint_singleton.mpr hr)
      let f : C(ResidueSpecs.profiniteIntValue × UnitInterval, ℂ) :=
        ⟨fun p => (g p : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
      refine ⟨f.comp localReading, Or.inl ⟨f, rfl⟩, ?_⟩
      have hx : g (localReading x) = 0 := hg₀ (Set.mem_singleton _)
      have hy : g (localReading y) = 1 := hg₁ (Set.mem_singleton _)
      change (g (localReading x) : ℂ) ≠ (g (localReading y) : ℂ)
      simp [hx, hy]

/-- Replace the centre position by the actual shifted position before clipping.
The vanishing slope is handled by the marked expansion theorem. -/
private theorem ordinaryBackgroundLimit {I : Type} [Countable I]
    (N : ℕ → ℕ+) (t : ℕ → I → ℝ) (μ : BackgroundSpec.Law I)
    (h : BackgroundSpec.IsBackgroundLimitAlong N t μ) (a : BackgroundSpec.Site I) :
    ShiftLawSpec.IsOrdinaryShiftLimitAlong a
      (fun j n => ((n : ResidueSpecs.profiniteIntValue), (n : ℝ) / (N j : ℕ),
        fun i => Circle.exp (t j i * Real.log (n : ℝ)))) N
      (BackgroundSpec.expandedBackgroundLaw μ) := by
  let v (j : ℕ) (n : ℕ) (i : I) := Circle.exp (t j i * Real.log (n : ℝ))
  have heq (j : ℕ) : (fun z i => BackgroundSpec.frequencyPhase (t j i) z) =
      CoreSpec.signedExtension (1 : I → Circle) (v j) := by
    funext z i
    by_cases hz : 0 < z
    · have hc : (z.toNat : ℝ) = (z : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hz.le
      simp [BackgroundSpec.frequencyPhase, CoreSpec.signedExtension, hz, v, hc]
    · simp [BackgroundSpec.frequencyPhase, CoreSpec.signedExtension, hz]
  have hm : Tendsto (fun j => ShiftLawSpec.markedEmpiricalLaw (1 : I → Circle) (v j) (N j))
      atTop (𝓝 μ) := by
    simpa only [ShiftLawSpec.markedEmpiricalLaw, BackgroundSpec.backgroundEmpiricalLaw, heq]
      using h.2.2
  have hE := markedExpansionAlong (1 : I → Circle) v N μ h.2.1 hm
  apply (ComplexShiftLimits.ShiftLaws.nonpositiveConvention
    (fun j z => (ResidueSpecs.diagonalValue z, (z : ℝ) / (N j : ℕ),
      CoreSpec.signedExtension (1 : I → Circle) (v j) z))
    (fun j => CoreSpec.signedExtension a
      (fun n => ((n : ResidueSpecs.profiniteIntValue), (n : ℝ) / (N j : ℕ), v j n)))
    N (BackgroundSpec.expandedBackgroundLaw μ) ?_).mp ⟨h.2.1, hE⟩
  intro j z hz
  have hn : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz.le
  have hzR : (z.toNat : ℝ) = (z : ℝ) := by exact_mod_cast hn
  have hzZ : (z.toNat : ResidueSpecs.profiniteIntValue) =
      ResidueSpecs.diagonalValue z := by
    rw [ResidueSpecs.diagonalValue, ← Int.cast_natCast, hn]
  simp only [CoreSpec.signedExtension, ite_eq_left hz, hzR, hzZ]

private def packInput {I : Type} (x : ℝ × BackgroundSpec.Site I) : Input I :=
  (x.2.1, clip x.2.2.1, x.2.2.2, clip x.1)

private theorem continuous_packInput {I : Type} : Continuous (packInput (I := I)) :=
  continuous_snd.fst.prodMk ((continuous_clip.comp continuous_snd.snd.fst).prodMk
    (continuous_snd.snd.snd.prodMk (continuous_clip.comp continuous_fst)))

theorem realizationInputLimit : RealizationInputSpec.realizationInputLimitStatement := by
  intro I _ N J t μ d hμ hJ
  let A := BackgroundSpec.Site I
  let a : A := (d.1, (d.2.1 : ℝ), d.2.2.1)
  let r : ℕ → ℕ → A := fun j n =>
    ((n : ResidueSpecs.profiniteIntValue), (n : ℝ) / (N j : ℕ),
      fun i => Circle.exp (t j i * Real.log (n : ℝ)))
  let ρ := BackgroundSpec.expandedBackgroundLaw μ
  have hρ : ShiftLawSpec.IsOrdinaryShiftLimitAlong a r N ρ :=
    ordinaryBackgroundLimit N t μ hμ a
  have hz : ComplexShiftLimits.EntropySpec.processEntropy ρ = 0 :=
    BackgroundEntropy.entropyZero μ ⟨N, t, hμ⟩
  obtain ⟨ν, hν, _, _, hprod⟩ := binaryRowJointLimit N J (d.2.2.2 : ℝ) a r ρ hJ hρ hz
  let P : Path (ℝ × A) → Path (Input I) := fun x h => packInput (x h)
  have hP : Continuous P := continuous_pi fun h => continuous_packInput.comp (continuous_apply h)
  let e : Path (ℝ × A) → Path ℝ × Path A :=
    fun x => ((fun h => (x h).1), (fun h => (x h).2))
  let q : Path A × Path ℝ → Path (Input I) := fun x h => packInput (x.2 h, x.1 h)
  have he : Measurable e := by fun_prop
  have hq : Measurable q :=
    Measurable.of_eval fun h => continuous_packInput.measurable.comp
      (((measurable_pi_apply h).comp measurable_snd).prodMk
        ((measurable_pi_apply h).comp measurable_fst))
  have hlim : ν.map P = realizationInputLaw μ := by
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map P (ν : Measure (Path (ℝ × A))) =
      Measure.map q ((ρ : Measure (Path A)).prod
        (iid UniformBitsSpec.uniformLetter : Measure (Path ℝ)))
    change (ν : Measure (Path (ℝ × A))).map e = _ at hprod
    rw [show P = (q ∘ Prod.swap) ∘ e from rfl,
      ← Measure.map_map (hq.comp measurable_swap) he, hprod,
      ← Measure.map_map hq measurable_swap, Measure.prod_swap]
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hν.2 hP
  rw [hlim] at ht
  refine ⟨hν.1, ht.congr fun j => ?_⟩
  change (ShiftLawSpec.ordinaryEmpiricalLaw ((d.2.2.2 : ℝ), a)
      (fun n => (BitDataSpec.binaryRow (N j) (J j) n, r j n)) (N j)).map P =
    ShiftLawSpec.ordinaryEmpiricalLaw d (realizationInput (N j) (J j) (t j)) (N j)
  rw [empirical_letterMap packInput continuous_packInput.measurable]
  congr 1
  exact Prod.ext rfl (Prod.ext (clip_of_mem d.2.1.property)
    (Prod.ext rfl (clip_of_mem d.2.2.2.property)))

theorem realizationInputLawProduct :
    RealizationInputSpec.realizationInputLawProductStatement := by
  intro I _ μ hμ
  let A := BackgroundSpec.Site I
  let ρ := BackgroundSpec.expandedBackgroundLaw μ
  let υ := iid UniformBitsSpec.uniformLetter
  let p := (ρ : Measure (Path A)).prod (υ : Measure (Path ℝ))
  let pack : Path A × Path ℝ → Path (Input I) :=
    fun x h => packInput (x.2 h, x.1 h)
  let unpack : Path (Input I) → Path A × Path ℝ := fun x =>
    ((fun h => ((x h).1, ((x h).2.1 : ℝ), (x h).2.2.1)),
      (fun h => ((x h).2.2.2 : ℝ)))
  have hp : Measurable pack :=
    Measurable.of_eval fun h => continuous_packInput.measurable.comp
      (((measurable_pi_apply h).comp measurable_snd).prodMk
        ((measurable_pi_apply h).comp measurable_fst))
  have hu : Measurable unpack := by fun_prop
  have hpos : ∀ᵐ x ∂(μ : Measure (BackgroundSpec.Point I)), x.2.1 ∈ UnitInterval := by
    obtain ⟨N, t, h⟩ := hμ
    let m : BackgroundSpec.Point I → ResidueSpecs.profiniteIntValue × ℝ :=
      fun x => (x.1, x.2.1)
    have hm := Extract.markedBaseLaw _ _ _ _ (backgroundMarked N t μ h.2)
    change μ.map m = _ at hm
    have hmeas : Measurable m := measurable_fst.prodMk measurable_snd.fst
    apply ae_of_ae_map hmeas.aemeasurable (p := fun x => x.2 ∈ UnitInterval)
    change ∀ᵐ x ∂(μ.map m).toMeasure, x.2 ∈ UnitInterval
    rw [hm]
    change ∀ᵐ x ∂(ResidueSpecs.haarValue.prod ResidueSpecs.positionMeasureValue),
      x.2 ∈ UnitInterval
    exact Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
  have hρ : ∀ᵐ x ∂(ρ : Measure (Path A)), ∀ h, (x h).2.1 ∈ UnitInterval := by
    refine ae_all_iff.2 fun h => ?_
    change ∀ᵐ x ∂(μ : Measure (BackgroundSpec.Point I)).map BackgroundSpec.expandBackground,
      (x h).2.1 ∈ UnitInterval
    exact (ae_map_iff measurableExpandBackground.aemeasurable
      (((measurable_pi_apply h).snd.fst) measurableSet_Icc)).2 hpos
  have hυ : ∀ᵐ x ∂(υ : Measure (Path ℝ)), ∀ h, x h ∈ UnitInterval := by
    refine ae_all_iff.2 fun h => ?_
    have heval : Measurable (fun x : Path ℝ => x h) := measurable_pi_apply h
    apply ae_of_ae_map heval.aemeasurable (p := fun x : ℝ => x ∈ UnitInterval)
    change ∀ᵐ x ∂(ShiftLimits.ProcessSpec.marginal h υ : Measure ℝ), x ∈ UnitInterval
    have hm : ShiftLimits.ProcessSpec.marginal h υ = UniformBitsSpec.uniformLetter :=
      ShiftLimits.marginal_iid UniformBitsSpec.uniformLetter h
    rw [hm]
    exact (ae_restrict_mem measurableSet_Ico).mono fun x hx => ⟨hx.1, hx.2.le⟩
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map unpack (Measure.map pack p) = p
  rw [Measure.map_map hu hp]
  refine (Measure.map_congr ?_).trans Measure.map_id
  have hb : ∀ᵐ x ∂p, ∀ h, (x.1 h).2.1 ∈ UnitInterval :=
    Measure.quasiMeasurePreserving_fst.ae hρ
  have hn : ∀ᵐ x ∂p, ∀ h, x.2 h ∈ UnitInterval :=
    Measure.quasiMeasurePreserving_snd.ae hυ
  filter_upwards [hb, hn] with x hx hy
  refine Prod.ext (funext fun h => ?_) (funext fun h => ?_)
  · change ((x.1 h).1, (clip (x.1 h).2.1 : ℝ), (x.1 h).2.2) = x.1 h
    rw [clip_of_mem (hx h)]
  · change (clip (x.2 h) : ℝ) = x.2 h
    rw [clip_of_mem (hy h)]

end
end ArithmeticShiftLaws
