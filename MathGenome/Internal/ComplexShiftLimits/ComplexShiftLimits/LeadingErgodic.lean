import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LeadingErgodic
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CharacterOrbits
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.IidErgodicProduct
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskStationary
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.WrappedTop
import Batteries.Tactic.OpenPrivate

open MeasureTheory ProbabilityTheory Function Set
open ShiftLimits.ProcessSpec (circleHaar iid)

namespace ComplexShiftLimits.LeadingErgodic

open LeadingErgodicSpec ShiftSpec ResidueSpec MaskStationarySpec CharacterOrbitsSpec
open AbstractMaskSpec (maskInnovation)
open TopLawSpec (PhaseModel)
noncomputable section

open private sampleKernel sampleKernel_markov measurable_maskedSite measurable_scaleMasked
  from MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AbstractMask
open private sampleKernel_apply from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.AbstractMask
open private maskedSite_step scaleMasked_step measurable_backgroundStep
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskStationary
open private haar_null_singletons from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.WrappedTop

private abbrev fullDepth : ResidueFourierSpec.Depth := fun _ => none

private theorem measurable_translateOne : Measurable (translate 1) :=
  (continuous_id.add continuous_const).measurable

theorem lowerErgodic : lowerErgodicStatement := by
  intro k t ht
  obtain ⟨e, _, _, he, hproj⟩ := ResidueFourier.profiniteModel
  let index : LowerIndex (fun _ : Fin 1 => k) ≃ Fin k :=
    { toFun := fun j => j.2
      invFun := fun j => ⟨0, j⟩
      left_inv := fun ⟨i, j⟩ => by rw [Subsingleton.elim i (0 : Fin 1)]
      right_inv := fun _ => rfl }
  let q := MeasurableEquiv.piCongrLeft (fun _ : Fin k => Circle) index
  have hq := measurePreserving_piCongrLeft (fun _ : Fin k => (circleHaar : Measure Circle)) index
  have hp : MeasurePreserving (Prod.map e q)
      (backgroundMeasure fullDepth (fun _ : Fin 1 => k)) (lowerLaw k) := he.prod hq
  have htop : IndependentTops (fun _ : Fin 1 => k) (fun _ => t) :=
    ht.elim (fun hk => CharacterOrbits.independentTops_of_zero_degrees _ (fun _ => hk))
      (CharacterOrbits.independentTops_single k t)
  have hE := CharacterOrbits.ergodic fullDepth 1 (fun _ => k) (fun _ => t) htop
  refine hp.ergodic_of_ergodic_semiconj hE
    (measurable_translateOne.prodMap (maskLowerUpdate k t).1.measurable) ?_
  intro x
  apply Prod.ext
  · change e (x.1 + ResidueFourierSpec.allOnes fullDepth) = e x.1 + diagonal 1
    rw [map_add, ResidueFourierSpec.allOnes, hproj]
  · have hcoeff (i : Fin (k + 1)) :
        coefficients (fun _ : Fin 1 => t) x.2 0 i =
          Fin.snoc (α := fun _ => Circle) (q x.2) t i := by
      induction i using Fin.lastCases with
      | last => simp [coefficients]
      | cast i =>
        simp only [coefficients, Fin.val_castSucc, i.isLt, dite_true, Fin.snoc_castSucc]
        exact (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Circle) index x.2 ⟨0, i⟩).symm
    funext j
    change x.2 ⟨0, j⟩ * coefficients (fun _ : Fin 1 => t) x.2 0 j.succ =
      x.2 ⟨0, j⟩ * Fin.snoc (α := fun _ => Circle) (q x.2) t j.succ
    rw [hcoeff]

private instance (k : ℕ) : IsProbabilityMeasure (lowerLaw k) :=
  inferInstanceAs (IsProbabilityMeasure
    (residueHaar.prod (Measure.pi fun _ : Fin k => (circleHaar : Measure Circle))))

theorem residueErgodic : residueErgodicStatement := by
  have h : MeasurePreserving (Prod.fst : ProfiniteInt × (Fin 0 → Circle) → ProfiniteInt)
      (lowerLaw 0) residueHaar := measurePreserving_fst
  exact h.ergodic_of_ergodic_semiconj (lowerErgodic 0 1 (Or.inl rfl))
    measurable_translateOne (fun _ => rfl)

theorem rawErgodic : rawErgodicStatement := by
  intro I _ ν k t ht
  exact IidErgodicProduct.ergodicProduct (ν := (ν : Measure I)) (lowerErgodic k t ht)

private theorem frozenBackgroundErgodic (k : ℕ) (t : Circle) (ht : AdmissibleTop k t) :
    Ergodic backgroundStep (maskBackgroundKernel k t) := by
  have hP := (measurable_maskedPolynomial k).comp (measurable_const.prodMk measurable_snd :
    Measurable (fun p : ProfiniteInt × (Fin k → Circle) => (t, p.2)))
  have hp : MeasurePreserving (fun p : ProfiniteInt × (Fin k → Circle) =>
      (p.1, maskedPolynomial t p.2)) (lowerLaw k) (maskBackgroundKernel k t) :=
    ⟨measurable_fst.prodMk hP, (maskBackgroundKernelApply k t).symm⟩
  exact hp.ergodic_of_ergodic_semiconj (lowerErgodic k t ht) measurable_backgroundStep
    (fun p => Prod.ext rfl ((maskLowerUpdate k t).2 p.2))

/-- The joint law obtained by retaining the base alongside an observation of
the base and independent innovations. -/
private theorem map_pair_eq_compProd {B I Y : Type*}
    [MeasurableSpace B] [MeasurableSpace I] [MeasurableSpace Y]
    (μ : Measure B) [SFinite μ] (ν : ProbabilityMeasure I)
    {f : B × I → Y} (hf : Measurable f) :
    (μ.prod (ν : Measure I)).map (fun x => (x.1, f x)) = μ ⊗ₘ sampleKernel ν f := by
  let : IsMarkovKernel (sampleKernel ν f) := sampleKernel_markov ν hf
  have hp : Measurable (fun x : B × I => (x.1, f x)) := measurable_fst.prodMk hf
  ext s hs
  rw [Measure.map_apply hp hs, Measure.prod_apply (hp hs), Measure.compProd_apply hs]
  apply lintegral_congr
  intro b
  rw [sampleKernel_apply ν hf]
  have hfb : Measurable (fun v => f (b, v)) := hf.comp measurable_prodMk_left
  rw [Measure.map_apply hfb (measurable_prodMk_left hs)]
  rfl

set_option maxHeartbeats 850000 in
theorem frozenErgodic : frozenErgodicStatement := by
  intro M r ρ k t ht
  let ν := maskInnovation r ρ
  let f (p : MaskBackground × Path (Circle × Circle)) : Path ℂ :=
    fun h => maskedSite M r h p.1 (p.2 h).1 (p.2 h).2
  have hf : Measurable f := Measurable.of_eval fun h =>
    (measurable_maskedSite M r h).comp
      (measurable_fst.prodMk ((measurable_pi_apply h).comp measurable_snd))
  have hmap : MeasurePreserving (fun p => (p.1, f p))
      (IidErgodicProduct.Specs.law (maskBackgroundKernel k t) (ν : Measure _))
      (frozenMaskJointKernel M r ρ k t) := by
    refine ⟨measurable_fst.prodMk hf, ?_⟩
    rw [(maskDisintegration M r ρ k).1 t |>.1]
    exact map_pair_eq_compProd (maskBackgroundKernel k t) (iid ν) hf
  have hV : Measurable jointStep := measurable_backgroundStep.prodMap ShiftLimits.measurable_shift
  have hraw := IidErgodicProduct.ergodicProduct (ν := (ν : Measure (Circle × Circle)))
    (frozenBackgroundErgodic k t ht)
  have hE : Ergodic jointStep (frozenMaskJointKernel M r ρ k t) :=
    hmap.ergodic_of_ergodic_semiconj hraw hV (fun p => Prod.ext rfl
      (funext fun h => maskedSite_step M r h p.1 (p.2 (h + 1)).1 (p.2 (h + 1)).2))
  have hm : MeasurePreserving (Prod.snd : MaskBackground × Path ℂ → Path ℂ)
      (frozenMaskJointKernel M r ρ k t) (frozenMaskLaw M r ρ k t : Measure (Path ℂ)) :=
    ⟨measurable_snd, congrArg (fun κ : Kernel Circle (Path ℂ) => κ t)
      (frozenMaskJointKernel_snd M r ρ k)⟩
  exact ⟨hE, hm.ergodic_of_ergodic_semiconj hE ShiftLimits.measurable_shift (fun _ => rfl)⟩

set_option maxHeartbeats 850000 in
theorem haarErgodic : haarErgodicStatement := by
  intro M
  let f (x : ProfiniteInt × Path Circle) : Path ℂ := fun h => scaleMasked M h x.1 (x.2 h)
  have hf : Measurable f := Measurable.of_eval fun h =>
    (measurable_scaleMasked M h).comp
      (measurable_fst.prodMk ((measurable_pi_apply h).comp measurable_snd))
  have hmap : MeasurePreserving (fun x => (x.1, f x))
      (IidErgodicProduct.Specs.law residueHaar (circleHaar : Measure Circle))
      (haarMaskJointLaw M : Measure (ProfiniteInt × Path ℂ)) :=
    ⟨measurable_fst.prodMk hf, map_pair_eq_compProd residueHaar (iid circleHaar) hf⟩
  have hraw := IidErgodicProduct.ergodicProduct (ν := (circleHaar : Measure Circle)) residueErgodic
  have hV : Measurable haarJointStep :=
    measurable_translateOne.prodMap ShiftLimits.measurable_shift
  have hE : Ergodic haarJointStep (haarMaskJointLaw M : Measure _) :=
    hmap.ergodic_of_ergodic_semiconj hraw hV (fun x => Prod.ext rfl
      (funext fun h => scaleMasked_step M h x.1 (x.2 (h + 1))))
  have hm : MeasurePreserving (Prod.snd : ProfiniteInt × Path ℂ → Path ℂ)
      (haarMaskJointLaw M : Measure _) (haarMaskLaw M : Measure (Path ℂ)) :=
    ⟨measurable_snd, haarMaskJointLaw_observed M⟩
  exact ⟨hE, hm.ergodic_of_ergodic_semiconj hE ShiftLimits.measurable_shift (fun _ => rfl)⟩

private theorem countable_torsion : {t : Circle | IsOfFinOrder t}.Countable := by
  apply (countable_range (fun p : ℤ × ℕ => Circle.exp (p.1 * (2 * Real.pi) / p.2))).mono
  intro t ht
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp ht
  have hexp : Circle.exp ((n : ℝ) * Complex.arg (t : ℂ)) = 1 := by
    rw [Circle.exp_natCast_mul, Circle.exp_arg, hpow]
  obtain ⟨j, hj⟩ := Circle.exp_eq_one.mp hexp
  refine ⟨(j, n), ?_⟩
  have harg : (j : ℝ) * (2 * Real.pi) / n = Complex.arg (t : ℂ) :=
    (div_eq_iff (by exact_mod_cast hn.ne')).mpr (by rw [mul_comm _ (n : ℝ), hj])
  change Circle.exp ((j : ℝ) * (2 * Real.pi) / n) = t
  rw [harg, Circle.exp_arg]

private theorem ae_infiniteOrder (μ : Measure Circle) [NullSingletonClass μ] :
    ∀ᵐ t ∂μ, ¬ IsOfFinOrder t :=
  ae_iff.mpr (by simpa only [not_not] using countable_torsion.measure_zero μ)

theorem modelErgodic : modelErgodicStatement := by
  intro m M r ρ
  suffices ht : ∀ᵐ t ∂modelTopLaw m, AdmissibleTop m.degree t by
    exact ht.mono (fun t h => frozenErgodic M r ρ m.degree t h)
  cases m with
  | fixed s η => exact Filter.Eventually.of_forall (fun _ => Or.inl rfl)
  | moving d β =>
    by_cases hβ : β = 0
    · subst β
      have hμ : modelTopLaw (.moving d 0) = (circleHaar : Measure Circle) := by
        unfold modelTopLaw
        simp only [PhaseModel.sampleTop, ite_true]
        rw [Measure.map_snd_prod, measure_univ, one_smul]
      rw [hμ]
      let : NullSingletonClass (circleHaar : Measure Circle) := haar_null_singletons
      exact (ae_infiniteOrder (circleHaar : Measure Circle)).mono (fun _ => Or.inr)
    · let b : ℝ := (-1 : ℝ) ^ ((d : ℕ) - 1) * (((d : ℕ) - 1).factorial : ℝ) * β
      let f : ℝ → Circle := fun u => Circle.exp (b / u ^ (d : ℕ))
      have hf : Measurable f := Circle.exp.continuous.measurable.comp
        (measurable_const.div (measurable_id.pow_const _))
      have hμ : modelTopLaw (.moving d β) = WrappedDensitySpec.wrappedLaw d b := by
        unfold modelTopLaw
        simp only [PhaseModel.sampleTop, ite_eq_right hβ]
        change Measure.map (f ∘ Prod.fst) _ = _
        rw [← Measure.map_map hf measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
        rfl
      rw [hμ]
      have hb : b ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
        (by exact_mod_cast (Nat.factorial_ne_zero ((d : ℕ) - 1)))) hβ
      let := (wrappedTopIdentification d b d.property hb).2.2.1
      exact (ae_infiniteOrder (WrappedDensitySpec.wrappedLaw d b)).mono (fun _ => Or.inr)

theorem zeroErgodic : zeroErgodicStatement := by
  let z : Path ℂ := fun _ => 0
  change Ergodic shift (Measure.dirac z)
  refine ⟨⟨ShiftLimits.measurable_shift, ?_⟩, ⟨?_⟩⟩
  · rw [Measure.map_dirac' ShiftLimits.measurable_shift]
    rfl
  · intro s _ _
    rw [ae_dirac_eq]
    exact (Filter.eventuallyConst_iff_exists_eventuallyEq).mpr ⟨z ∈ s, Filter.eventually_pure.mpr rfl⟩

end
end ComplexShiftLimits.LeadingErgodic
