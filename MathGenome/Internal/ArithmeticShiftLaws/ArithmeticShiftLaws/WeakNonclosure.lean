import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.WeakNonclosure
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.EntropyRates
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.BadConvolution
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Erasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.DiracProba

open Filter MeasureTheory Set
open scoped Topology
open ShiftLimits.ProcessSpec
open ComplexShiftLimits.EntropySpec

namespace ArithmeticShiftLaws.WeakNonclosure

open WeakNonclosureSpec
noncomputable section

private theorem map_comp {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : ProbabilityMeasure A) {f : A → B} {g : B → C}
    (hf : Measurable f) (hg : Measurable g) :
    (μ.map f).map g = μ.map (g ∘ f) :=
  Subtype.ext (Measure.map_map hg hf)

private theorem representative_eq (n : ℕ) (j : ℤ) (hl : -(n : ℤ) ≤ j) (hu : j ≤ n) :
    representative n j = j := by
  unfold representative
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

private theorem representative_periodic (n : ℕ) (j : ℤ) :
    representative n (j + (2 * (n : ℤ) + 1)) = representative n j := by
  unfold representative
  rw [show j + (2 * (n : ℤ) + 1) + n = (j + n) + (2 * (n : ℤ) + 1) by ring,
    Int.add_emod_right]

/-- Advance one step inside the centered residue interval and fix its exterior. -/
private def cycle (n : ℕ) : ℤ ≃ ℤ where
  toFun j := if j = n then -(n : ℤ) else if -(n : ℤ) ≤ j ∧ j < n then j + 1 else j
  invFun j := if j = -(n : ℤ) then n else if -(n : ℤ) < j ∧ j ≤ n then j - 1 else j
  left_inv j := by dsimp; split_ifs <;> omega
  right_inv j := by dsimp; split_ifs <;> omega

private theorem cycle_representative (n : ℕ) (j : ℤ) :
    cycle n (representative n j) = representative n (j + 1) := by
  have hp : 0 < 2 * (n : ℤ) + 1 := by omega
  have hlo := Int.emod_nonneg (j + n) hp.ne'
  have hhi := Int.emod_lt_of_pos (j + n) hp
  have hstep : ((j + 1 + n) % (2 * (n : ℤ) + 1)) =
      (((j + n) % (2 * (n : ℤ) + 1)) + 1) % (2 * (n : ℤ) + 1) := by
    rw [show j + 1 + n = (j + n) + 1 by ring, Int.emod_add_emod]
  simp only [cycle, Equiv.coe_fn_mk, representative, hstep]
  split_ifs with h h'
  · rw [show (j + n) % (2 * (n : ℤ) + 1) + 1 = 2 * (n : ℤ) + 1 by omega,
      Int.emod_self]
    omega
  · rw [Int.emod_eq_of_lt (a := (j + n) % (2 * (n : ℤ) + 1) + 1)
      (by omega) (by omega)]
    omega
  · omega

private theorem reindex_law {I : Type*} [Countable I] {E : Type*} [MeasurableSpace E]
    (μ : ProbabilityMeasure E) (e : I ≃ I) :
    (Measure.infinitePi (fun _ : I => (μ : Measure E))).map (fun x i => x (e i)) =
    Measure.infinitePi (fun _ : I => (μ : Measure E)) := by
  have he : (MeasurableEquiv.piCongrLeft (fun _ : I => E) e.symm) =
      (fun (x : I → E) i => x (e i)) := by
    funext x i
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    rfl
  rw [← he]
  exact Measure.infinitePi_map_piCongrLeft (fun _ : I => (μ : Measure E)) e.symm

private theorem background_continuous : Continuous background := by
  apply continuous_pi
  intro j
  apply continuous_pi
  intro n
  exact (continuous_apply (representative n j)).comp (continuous_apply (some n))

private theorem pairCode_continuous : Continuous BadConvolutionSpec.pairCode := by
  apply continuous_pi
  intro j
  exact (continuous_of_discreteTopology (f := Function.uncurry BadConvolutionSpec.letter)).comp
    (((continuous_apply (j + 1)).prodMk (continuous_apply j)) :
      Continuous (fun x : Path Bool => (x (j + 1), x j)))

private theorem approximatingPath_continuous (n : ℕ) : Continuous (approximatingPath n) := by
  apply continuous_pi
  intro j
  exact ((continuous_apply j).comp background_continuous).prodMk
    ((continuous_apply j).comp (pairCode_continuous.comp
      (continuous_pi fun i => (continuous_apply n).comp
        ((continuous_apply i).comp background_continuous))))

private theorem limitingPath_continuous : Continuous limitingPath := by
  apply continuous_pi
  intro j
  exact ((continuous_apply j).comp background_continuous).prodMk
    ((continuous_apply j).comp (pairCode_continuous.comp (continuous_apply none)))

private theorem measurable_shift {E : Type*} [MeasurableSpace E] :
    Measurable (shift : Path E → Path E) :=
  Measurable.of_eval fun j => measurable_pi_apply (j + 1)

private def advance : Samples → Samples :=
  fun x i j => x i (i.elim (j + 1) (fun n => cycle n j))

private theorem advance_measurable : Measurable advance :=
  Measurable.of_eval fun i =>
    Measurable.of_eval fun j =>
      (measurable_pi_apply (i.elim (j + 1) (fun n => cycle n j))).comp (measurable_pi_apply i)

private theorem advance_preserves : sampleLaw.map advance = sampleLaw := by
  apply Subtype.ext
  change (Measure.infinitePi (fun _ : Option ℕ => (BadConvolutionSpec.bitLaw : Measure (Path Bool)))).map
    (fun x i => (fun (z : Path Bool) (j : ℤ) => z (i.elim (j + 1)
    (fun n => cycle n j))) (x i)) = _
  have hm (i : Option ℕ) : Measurable (fun (z : Path Bool) (j : ℤ) =>
      z (i.elim (j + 1) (fun n => cycle n j))) :=
    Measurable.of_eval fun j => measurable_pi_apply (i.elim (j + 1) (fun n => cycle n j))
  rw [Measure.infinitePi_map_pi _ hm]
  congr 1
  funext i
  cases i with
  | none =>
    exact reindex_law BadConvolutionSpec.fairBit (Equiv.addRight (1 : ℤ))
  | some n =>
    exact reindex_law BadConvolutionSpec.fairBit (cycle n)

private theorem background_advance (x : Samples) :
    background (advance x) = shift (background x) := by
  funext j n
  exact congrArg (x (some n)) (cycle_representative n j)

private theorem stationary_from_advance {E : Type*} [MeasurableSpace E]
    {f : Samples → Path E} (hf : Measurable f)
    (he : ∀ x, f (advance x) = shift (f x)) : Stationary (sampleLaw.map f) := by
  unfold Stationary
  rw [map_comp _ hf measurable_shift,
    show shift ∘ f = f ∘ advance from funext fun x => (he x).symm,
    ← map_comp _ advance_measurable hf, advance_preserves]

private theorem background_stationary : Stationary (sampleLaw.map background) :=
  stationary_from_advance background_continuous.measurable background_advance

private theorem approximating_advance (n : ℕ) (x : Samples) :
    approximatingPath n (advance x) = shift (approximatingPath n x) := by
  unfold approximatingPath
  rw [background_advance]
  rfl

private theorem limiting_advance (x : Samples) :
    limitingPath (advance x) = shift (limitingPath x) := by
  unfold limitingPath
  rw [background_advance]
  rfl

private theorem approximating_stationary (n : ℕ) : Stationary (approximatingLaw n) :=
  stationary_from_advance (approximatingPath_continuous n).measurable (approximating_advance n)

private theorem limiting_stationary : Stationary limitingLaw :=
  stationary_from_advance limitingPath_continuous.measurable limiting_advance

private theorem simultaneous_stationary : Stationary (sampleLaw.map simultaneousPath) := by
  apply stationary_from_advance
  · apply Measurable.of_eval
    intro j
    apply Measurable.prodMk ((measurable_pi_apply j).comp background_continuous.measurable)
    apply Measurable.of_eval
    intro i
    cases i with
    | none => exact ((measurable_pi_apply j).comp limitingPath_continuous.measurable).snd
    | some n =>
      exact ((measurable_pi_apply j).comp (approximatingPath_continuous n).measurable).snd
  · intro x
    funext j
    apply Prod.ext
    · exact congrFun (background_advance x) j
    · funext i
      cases i with
      | none => exact congrArg Prod.snd (congrFun (limiting_advance x) j)
      | some n => exact congrArg Prod.snd (congrFun (approximating_advance n x) j)

private theorem background_entropy : processEntropy (sampleLaw.map background) = 0 := by
  apply EntropyRates.joiningRateZero (E := fun _ : ℕ => Bool) _ background_stationary
  intro n
  let π : Path Alphabet → Path Bool := fun a j => a j n
  have hπ : Measurable π := Measurable.of_eval fun j =>
    (measurable_pi_apply n).comp (measurable_pi_apply j)
  change processEntropy ((sampleLaw.map background).map π) = 0
  rw [map_comp _ background_continuous.measurable hπ]
  apply EntropyRates.periodicRateZero _ ?_ ⟨2 * n + 1, by omega⟩
  · rw [ProbabilityMeasure.toMeasure_map,
      ae_map_iff (hπ.comp background_continuous.measurable).aemeasurable]
    · exact Eventually.of_forall fun x j => by
        change background x (j + ((2 * n + 1 : ℕ) : ℤ)) n = background x j n
        push_cast
        exact congrArg (x (some n)) (representative_periodic n j)
    · have hp (j : ℤ) : MeasurableSet {x : Path Bool | x (j + ((2 * n + 1 : ℕ) : ℤ)) = x j} :=
        measurableSet_eq_fun
          (measurable_pi_apply (j + ((2 * n + 1 : ℕ) : ℤ))) (measurable_pi_apply j)
      change MeasurableSet {x : Path Bool | ∀ j : ℤ, x (j + ((2 * n + 1 : ℕ) : ℤ)) = x j}
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter hp
  · apply stationary_from_advance (hπ.comp background_continuous.measurable)
    intro x
    exact congrArg π (background_advance x)

private abbrev Joint := Path (Alphabet × Fin 4)

private def readBackground (n : ℕ) (z : Joint) : Path (Fin 4) :=
  BadConvolutionSpec.pairCode (fun j => (z j).1 n)

@[instance_reducible] private def G (μ : ProbabilityMeasure Joint) : MeasurableSpace Joint :=
  observedField (μ : Measure Joint) (fun x i => (x i).1) univ

private theorem readBackground_measurable (μ : ProbabilityMeasure Joint) (n : ℕ) :
    Measurable[G μ] (readBackground n) := by
  let Y := fun (x : Joint) (i : (univ : Set ℤ)) => (x i).1
  let M := MeasurableSpace.comap Y inferInstance
  have hY : @Measurable Joint _ M _ Y := Measurable.of_comap_le le_rfl
  have hr : @Measurable Joint _ M _ (readBackground n) := by
    let sample (a : (↑(univ : Set ℤ)) → Alphabet) (j : ℤ) := a ⟨j, mem_univ j⟩ n
    have hm : Measurable sample := Measurable.of_eval fun j =>
      (measurable_pi_apply n).comp (measurable_pi_apply (⟨j, mem_univ j⟩ : ↑(univ : Set ℤ)))
    exact (pairCode_continuous.measurable.comp hm).comp hY
  exact hr.eventuallyMeasurable

private theorem G_le_completion (μ : ProbabilityMeasure Joint) :
    G μ ≤ @NullMeasurableSpace.instMeasurableSpace Joint MeasurableSpace.pi (μ : Measure _) := by
  have hY : Measurable (fun (x : Joint) (j : (univ : Set ℤ)) => (x j).1) :=
    Measurable.of_eval fun j => (measurable_pi_apply j.val).fst
  intro s hs
  obtain ⟨t, ht, he⟩ := hs
  exact ⟨t, hY.comap_le t ht, he⟩

private theorem conditional_dirac {Ω E : Type*} [m : MeasurableSpace Ω] [mE : MeasurableSpace E]
    [Countable E] [MeasurableSingletonClass E]
    (μ : Measure Ω) {H : MeasurableSpace Ω}
    (hH : H ≤ @NullMeasurableSpace.instMeasurableSpace Ω _ μ)
    {Y Z : Ω → E} (hZ : @Measurable Ω E H mE Z) (hYZ : Y =ᵐ[μ] Z) :
    @IsConditionalLaw Ω E m mE μ H Y (fun x => diracProba (Z x)) := by
  refine ⟨(measurable_of_countable (diracProba (X := E))).comp hZ, ?_⟩
  intro s hs t ht
  have hset : @MeasurableSet _ (@NullMeasurableSpace.instMeasurableSpace Ω _ μ)
      (Z ⁻¹' s) := hH _ (hZ hs)
  have he : t ∩ Y ⁻¹' s =ᵐ[μ] t ∩ Z ⁻¹' s := by
    filter_upwards [hYZ] with x hx
    change (x ∈ t ∧ Y x ∈ s) = (x ∈ t ∧ Z x ∈ s)
    rw [hx]
  simp only [diracProba, ProbabilityMeasure.coe_mk, Measure.dirac_apply' _ hs]
  change (∫⁻ x in (t : Set (@NullMeasurableSpace Ω m μ)),
      (Z ⁻¹' s : Set (@NullMeasurableSpace Ω m μ)).indicator 1 x ∂(@Measure.completion Ω m μ)) = μ (t ∩ Y ⁻¹' s)
  calc
    _ = μ (t ∩ Z ⁻¹' s) := by
      rw [lintegral_indicator_one hset]
      exact (Measure.restrict_apply (μ := @Measure.completion Ω m μ)
        (s := (t : Set (@NullMeasurableSpace Ω m μ))) hset).trans
        (congrArg (fun a : Set Ω => μ a) (inter_comm _ _))
    _ = _ := measure_congr he.symm

private theorem finiteKernelProduct_dirac (J : Finset ℤ) (z : Path (Fin 4)) :
    finiteKernelProduct (fun (_ : Unit) j => diracProba (z j)) J () =
      diracProba (fun j : J => z j) := by
  apply Subtype.ext
  change Measure.pi (fun j : J => Measure.dirac (z j)) = Measure.dirac (fun j : J => z j)
  rw [← Measure.infinitePi_eq_pi, Measure.infinitePi_dirac]

private theorem first_approximating (n : ℕ) :
    firstProcessMarginal (approximatingLaw n) = sampleLaw.map background := by
  unfold firstProcessMarginal approximatingLaw
  rw [map_comp _ (approximatingPath_continuous n).measurable
    (Measurable.of_eval fun j => (measurable_pi_apply j).fst)]
  rfl

private theorem first_limiting :
    firstProcessMarginal limitingLaw = sampleLaw.map background := by
  unfold firstProcessMarginal limitingLaw
  rw [map_comp _ limitingPath_continuous.measurable
    (Measurable.of_eval fun j => (measurable_pi_apply j).fst)]
  rfl

private theorem approximating_product (n : ℕ) :
    ∃ K, ConditionalLawSpec.isConditionalProductJoiningValue (approximatingLaw n) K := by
  let μ := approximatingLaw n
  let K (z : Joint) (j : ℤ) := diracProba (readBackground n z j)
  have hread : (fun z : Joint => fun j => (z j).2) =ᵐ[(μ : Measure Joint)] readBackground n := by
    change ∀ᵐ z ∂((sampleLaw.map (approximatingPath n)) : Measure Joint),
      (fun j => (z j).2) = readBackground n z
    rw [ProbabilityMeasure.toMeasure_map,
      ae_map_iff (approximatingPath_continuous n).measurable.aemeasurable]
    · exact Eventually.of_forall fun _ => rfl
    · exact measurableSet_eq_fun (Measurable.of_eval fun j => (measurable_pi_apply j).snd)
        (pairCode_continuous.measurable.comp
          (Measurable.of_eval fun j => (measurable_pi_apply n).comp (measurable_pi_apply j).fst))
  refine ⟨K, approximating_stationary n, (first_approximating n).symm ▸ background_entropy, ?_, ?_⟩
  · intro j
    exact conditional_dirac _ (G_le_completion μ)
      ((measurable_pi_apply j).comp (readBackground_measurable μ n))
      (hread.mono fun _ h => congrFun h j)
  · intro J
    have hK : finiteKernelProduct K J =
        fun z => diracProba (fun j : J => readBackground n z j) :=
      funext fun z => finiteKernelProduct_dirac J (readBackground n z)
    rw [hK]
    have hm : @Measurable Joint (J → Fin 4) (G μ) _
        (fun z j => readBackground n z j.val) := by
      let : MeasurableSpace Joint := G μ
      exact Measurable.of_eval fun j =>
        (measurable_pi_apply j.val).comp (readBackground_measurable μ n)
    exact conditional_dirac _ (G_le_completion μ) hm
      (hread.mono fun _ h => funext fun j => congrFun h j.val)

private def swapRow (n : ℕ) (x : Samples) : Samples :=
  fun i => x (Equiv.swap none (some n) i)

private theorem swapRow_continuous (n : ℕ) : Continuous (swapRow n) :=
  continuous_pi fun _ => continuous_apply _

private theorem swapRow_preserves (n : ℕ) : sampleLaw.map (swapRow n) = sampleLaw :=
  Subtype.ext (reindex_law BadConvolutionSpec.bitLaw (Equiv.swap none (some n)))

/-- The nth row can be coupled with the new iid path on every fixed window.
Its swap with that path affects only one background coordinate at a time. -/
private theorem coupled_tendsto (x : Samples) :
    Tendsto (fun n => approximatingPath n (swapRow n x)) atTop (𝓝 (limitingPath x)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  apply Tendsto.prodMk_nhds
  · apply tendsto_pi_nhds.mpr
    intro k
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop k] with n hn
    symm
    change x (Equiv.swap none (some n) (some k)) (representative k j) = _
    rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using (ne_of_lt hn))]
    rfl
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (j.natAbs + 1)] with n hn

    have hlow := Int.le_natAbs (a := -j)
    rw [Int.natAbs_neg] at hlow
    have hupp := Int.le_natAbs (a := j)
    symm
    change BadConvolutionSpec.letter
      (x (Equiv.swap none (some n) (some n)) (representative n (j + 1)))
      (x (Equiv.swap none (some n) (some n)) (representative n j)) =
      BadConvolutionSpec.letter (x none (j + 1)) (x none j)
    rw [Equiv.swap_apply_right, representative_eq n j (by omega) (by omega),
      representative_eq n (j + 1) (by omega) (by omega)]

private theorem joint_tendsto : Tendsto approximatingLaw atTop (𝓝 limitingLaw) := by
  have hmap (n : ℕ) : approximatingLaw n =
      sampleLaw.map (approximatingPath n ∘ swapRow n) := by
    rw [← map_comp _ (swapRow_continuous n).measurable
      (approximatingPath_continuous n).measurable, swapRow_preserves]
    rfl
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have hc n := (approximatingPath_continuous n).comp (swapRow_continuous n)
  have hi n : (∫ z, f z ∂(approximatingLaw n : Measure Joint)) =
      ∫ x, f (approximatingPath n (swapRow n x)) ∂(sampleLaw : Measure Samples) := by
    rw [hmap, ProbabilityMeasure.toMeasure_map,
      integral_map (hc n).measurable.aemeasurable f.continuous.aestronglyMeasurable]
    rfl
  simp only [hi, limitingLaw, ProbabilityMeasure.toMeasure_map]
  rw [integral_map limitingPath_continuous.measurable.aemeasurable
    f.continuous.aestronglyMeasurable]
  exact tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    (fun n => (f.continuous.comp (hc n)).aestronglyMeasurable)
    (integrable_const _) (fun _ => Eventually.of_forall fun _ => f.norm_coe_le_norm _)
    (Eventually.of_forall fun x => f.continuous.continuousAt.tendsto.comp (coupled_tendsto x))

private theorem second_limiting : secondProcessMarginal limitingLaw = BadConvolutionSpec.pairLaw := by
  have hnone : sampleLaw.map (fun x => x none) = BadConvolutionSpec.bitLaw :=
    Subtype.ext (Measure.infinitePi_map_eval _ none)
  unfold secondProcessMarginal limitingLaw BadConvolutionSpec.pairLaw
  rw [map_comp _ limitingPath_continuous.measurable
    (Measurable.of_eval fun j => (measurable_pi_apply j).snd)]
  change sampleLaw.map (BadConvolutionSpec.pairCode ∘ fun x => x none) = _
  rw [← map_comp _ (measurable_pi_apply none) pairCode_continuous.measurable, hnone]

theorem weakNonclosure.{v} : Statement.{v} := by
  refine ⟨simultaneous_stationary, fun n => ⟨first_approximating n, approximating_product n⟩,
    limiting_stationary, first_limiting, joint_tendsto, ?_, second_limiting, ?_⟩
  · exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ joint_tendsto
      (continuous_pi fun j => (continuous_apply j).snd)
  · rw [second_limiting]
    intro h
    have he := Erasure.necessary.{0,v} BadConvolutionSpec.pairLaw h
    change BadConvolutionSpec.prediction BadConvolutionSpec.pairLaw =
      BadConvolutionSpec.erasure BadConvolutionSpec.pairLaw at he
    rw [pairEntropies.2.1, pairEntropies.2.2] at he
    exact one_ne_zero he

end
end ArithmeticShiftLaws.WeakNonclosure
