import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.Lifting
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.LiftProperties
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal

namespace ShiftLimits

noncomputable section

theorem measurable_rootKernel (r : ℕ+) :
    Measurable (rootKernel r : Circle → Measure Circle) :=
  Kernel.measurable _

private theorem rootOfUnity_pow (r : ℕ+) (j : Fin (r : ℕ)) :
    rootOfUnity r j ^ (r : ℕ) = 1 := by
  have h : rootOfUnity r j ∈ Set.range (rootOfUnity r) := ⟨j, rfl⟩
  rwa [range_rootOfUnity] at h

theorem rootFiber (r : ℕ+) (s : Circle) :
    Function.Injective (fun j => s * rootOfUnity r j) ∧
    Set.range (fun j => s * rootOfUnity r j) = {w | w ^ (r : ℕ) = s ^ (r : ℕ)} := by
  refine ⟨fun i j h => rootOfUnity_injective r (mul_left_cancel h), ?_⟩
  ext w
  constructor
  · rintro ⟨j, rfl⟩
    change (s * rootOfUnity r j) ^ (r : ℕ) = s ^ (r : ℕ)
    rw [mul_pow, rootOfUnity_pow, mul_one]
  · intro hw
    have hq : s⁻¹ * w ∈ Set.range (rootOfUnity r) := by
      rw [range_rootOfUnity]
      change (s⁻¹ * w) ^ (r : ℕ) = 1
      rw [mul_pow, inv_pow, show w ^ (r : ℕ) = s ^ (r : ℕ) from hw, inv_mul_cancel]
    obtain ⟨j, hj⟩ := hq
    exact ⟨j, by dsimp only; rw [hj, mul_inv_cancel_left]⟩

private theorem rootFiber_sum_eq {E : Type*} [AddCommMonoid E] (r : ℕ+) {s t : Circle}
    (h : s ^ (r : ℕ) = t ^ (r : ℕ)) (f : Circle → E) :
    ∑ j : Fin (r : ℕ), f (s * rootOfUnity r j) =
      ∑ j : Fin (r : ℕ), f (t * rootOfUnity r j) := by
  classical
  have hmem (j : Fin (r : ℕ)) : s * rootOfUnity r j ∈
      Set.range (fun i => t * rootOfUnity r i) := by
    rw [(rootFiber r t).2]
    change (s * rootOfUnity r j) ^ (r : ℕ) = t ^ (r : ℕ)
    rw [mul_pow, rootOfUnity_pow, mul_one, h]
  let p (j : Fin (r : ℕ)) := Classical.choose (hmem j)
  have hp (j : Fin (r : ℕ)) : t * rootOfUnity r (p j) = s * rootOfUnity r j :=
    Classical.choose_spec (hmem j)
  have hi : Function.Injective p := by
    intro i j hij
    apply (rootFiber r s).1
    change s * rootOfUnity r i = s * rootOfUnity r j
    rw [← hp i, ← hp j, hij]
  let e := Equiv.ofBijective p ⟨hi, Finite.surjective_of_injective hi⟩
  calc
    _ = ∑ j : Fin (r : ℕ), f (t * rootOfUnity r (e j)) := by simp only [show ∀ j, e j = p j from fun _ => rfl, hp]
    _ = _ := e.sum_comp (fun j => f (t * rootOfUnity r j))

private theorem uniformOn_fin_eq (n : ℕ) :
    uniformOn (Set.univ : Set (Fin n)) =
      (n : ℝ≥0∞)⁻¹ • ∑ j : Fin n, Measure.dirac j := by
  ext A hA
  rw [uniformOn_univ, div_eq_mul_inv, mul_comm, Fintype.card_fin]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.count, Measure.sum_fintype]

private theorem rootKernel_uniform_section (r : ℕ+) (z : Circle) :
    rootKernel r z =
      ((r : ℕ) : ℝ≥0∞)⁻¹ • ∑ j : Fin (r : ℕ),
        Measure.dirac (rootSection r z * rootOfUnity r j) := by
  have hrot : Measurable (fun w : Circle => rootSection r z * w) :=
    measurable_const.mul measurable_id
  have hru : Measurable (rootOfUnity r) := Measurable.of_discrete
  rw [rootKernel_apply, rotateLaw, ProcessSpec.rotateLaw, ProbabilityMeasure.toMeasure_map]
  change ((uniformOn (Set.univ : Set (Fin (r : ℕ)))).map (rootOfUnity r)).map _ = _
  rw [Measure.map_map hrot hru, uniformOn_fin_eq, Measure.map_smul _ (hrot.comp hru).aemeasurable,
    Measure.map_finset_sum (hrot.comp hru).aemeasurable]
  simp only [Measure.map_dirac' (hrot.comp hru), Function.comp_apply]

theorem rootKernel_uniform (r : ℕ+) (z s : Circle) (hs : s ^ (r : ℕ) = z) :
    rootKernel r z =
      ((r : ℕ) : ℝ≥0∞)⁻¹ • ∑ j : Fin (r : ℕ), Measure.dirac (s * rootOfUnity r j) := by
  rw [rootKernel_uniform_section]
  rw [rootFiber_sum_eq r ((rootSection_pow r z).trans hs.symm) Measure.dirac]

private theorem map_rootKernel_power (r : ℕ+) (z : Circle) :
    (rootKernel r z).map (fun w => w ^ (r : ℕ)) = Measure.dirac z := by
  have hm : Measurable (fun w : Circle => w ^ (r : ℕ)) := measurable_id.pow_const _
  rw [rootKernel_uniform_section, Measure.map_smul _ hm.aemeasurable, Measure.map_finset_sum hm.aemeasurable]
  simp only [Measure.map_dirac' hm, mul_pow, rootSection_pow, rootOfUnity_pow, mul_one]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ≥0∞,
    smul_smul, ENNReal.inv_mul_cancel (by exact_mod_cast r.ne_zero) (by simp), one_smul]

theorem map_power_liftLaw (r : ℕ+) (ρ : ProbabilityMeasure Circle) :
    (liftLaw r ρ).map (fun w => w ^ (r : ℕ)) = ρ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  change Measure.map _ ((ρ : Measure Circle).bind (rootKernel r)) = _
  have hm : Measurable (fun w : Circle => w ^ (r : ℕ)) := measurable_id.pow_const _
  rw [Measure.map_bind (measurable_rootKernel r).aemeasurable hm.aemeasurable]
  simp only [map_rootKernel_power, Measure.bind_dirac]

theorem liftLaw_map_power (r : ℕ+) (μ : ProbabilityMeasure Circle) :
    (liftLaw r (μ.map (fun w => w ^ (r : ℕ))) : Measure Circle) =
      ((r : ℕ) : ℝ≥0∞)⁻¹ • ∑ j : Fin (r : ℕ), (rotateLaw (rootOfUnity r j) μ : Measure Circle) := by
  have hm : Measurable (fun w : Circle => w ^ (r : ℕ)) := measurable_id.pow_const _
  have hrot (j : Fin (r : ℕ)) : Measurable (fun w : Circle => rootOfUnity r j * w) :=
    measurable_const.mul measurable_id
  change ((μ.map (fun w : Circle => w ^ (r : ℕ))) : Measure Circle).bind (rootKernel r) = _
  rw [ProbabilityMeasure.toMeasure_map,
    Measure.bind_map hm.aemeasurable (measurable_rootKernel r).aemeasurable]
  ext A hA
  have hcomp : Measurable (fun w : Circle => rootKernel r (w ^ (r : ℕ))) :=
    (measurable_rootKernel r).comp hm
  rw [Measure.bind_apply hA hcomp.aemeasurable]
  have hK (w : Circle) := rootKernel_uniform r (w ^ (r : ℕ)) w rfl
  simp_rw [hK, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
  have hmeas (j : Fin (r : ℕ)) : Measurable (fun w : Circle => Measure.dirac (w * rootOfUnity r j) A) :=
    ((Measure.measurable_coe hA).comp Measure.measurable_dirac).comp (measurable_id.mul measurable_const)
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun j _ => hmeas j),
    lintegral_finsetSum _ (fun j _ => hmeas j)]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [rotateLaw, ProcessSpec.rotateLaw, ProbabilityMeasure.toMeasure_map, Measure.map_apply (hrot j) hA]
  simp_rw [mul_comm _ (rootOfUnity r j), Measure.dirac_apply' _ hA,
    ← Set.indicator_comp_right]
  exact lintegral_indicator_one (hrot j hA)

theorem rotate_liftLaw (r : ℕ+) (ρ : ProbabilityMeasure Circle) (ω : Circle)
    (hω : ω ^ (r : ℕ) = 1) : rotateLaw ω (liftLaw r ρ) = liftLaw r ρ := by
  have hm : Measurable (fun w : Circle => ω * w) := measurable_const.mul measurable_id
  apply ProbabilityMeasure.toMeasure_injective
  rw [rotateLaw, ProcessSpec.rotateLaw, ProbabilityMeasure.toMeasure_map]
  change Measure.map _ ((ρ : Measure Circle).bind (rootKernel r)) = _
  rw [Measure.map_bind (measurable_rootKernel r).aemeasurable hm.aemeasurable]
  congr 1
  funext z
  have hz : (ω * rootSection r z) ^ (r : ℕ) = z := by
    rw [mul_pow, hω, one_mul, rootSection_pow]
  conv_lhs => rw [rootKernel_uniform_section]
  rw [Measure.map_smul _ hm.aemeasurable, Measure.map_finset_sum hm.aemeasurable, rootKernel_uniform r z _ hz]
  simp only [Measure.map_dirac' hm, mul_assoc]

private theorem continuous_circleCharacter (a : ℤ) : Continuous (fun z : Circle => (z : ℂ) ^ a) := by
  simp only [← Circle.coe_zpow]
  exact continuous_subtype_val.comp (continuous_id.zpow a)

private theorem fourierMoment_map (μ : ProbabilityMeasure Circle) {f : Circle → Circle}
    (hf : Measurable f) (a : ℤ) :
    fourierMoment (μ.map f) a = ∫ z, (f z : ℂ) ^ a ∂(μ : Measure Circle) := by
  unfold fourierMoment MomentsSpec.fourierMoment
  rw [ProbabilityMeasure.toMeasure_map]
  exact integral_map hf.aemeasurable (continuous_circleCharacter a).aestronglyMeasurable

open private circlePrimitiveRoot from MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.Lifting

theorem fourierMoment_liftLaw (r : ℕ+) (ρ : ProbabilityMeasure Circle) (a : ℤ) :
    fourierMoment (liftLaw r ρ) a =
      if (r : ℤ) ∣ a then fourierMoment ρ (a / (r : ℤ)) else 0 := by
  split_ifs with ha
  · have hm : Measurable (fun w : Circle => w ^ (r : ℕ)) := measurable_id.pow_const _
    symm
    calc
      fourierMoment ρ (a / (r : ℤ)) =
          fourierMoment ((liftLaw r ρ).map (fun w : Circle => w ^ (r : ℕ))) (a / (r : ℤ)) := by
        rw [map_power_liftLaw]
      _ = fourierMoment (liftLaw r ρ) a := by
        rw [fourierMoment_map _ hm]
        change (∫ z : Circle, ((z : ℂ) ^ (r : ℕ)) ^ (a / (r : ℤ))
          ∂(liftLaw r ρ : Measure Circle)) = _
        simp only [← zpow_natCast, ← zpow_mul, Int.mul_ediv_cancel_of_dvd ha]
        rfl
  · let ω : Circle := Circle.exp (2 * Real.pi / (r : ℕ))
    have hprim : IsPrimitiveRoot (ω : ℂ) (r : ℕ) := circlePrimitiveRoot r
    have hω : ω ^ (r : ℕ) = 1 := Subtype.ext hprim.pow_eq_one
    have hneq : (ω : ℂ) ^ a ≠ 1 := fun h => ha ((hprim.zpow_eq_one_iff_dvd a).mp h)
    have hm : Measurable (fun w : Circle => ω * w) := measurable_const.mul measurable_id
    have h := congrArg (fun ν => fourierMoment ν a) (rotate_liftLaw r ρ ω hω)
    change fourierMoment ((liftLaw r ρ).map (fun w => ω * w)) a = _ at h
    rw [fourierMoment_map _ hm] at h
    simp only [Circle.coe_mul, mul_zpow] at h
    rw [integral_const_mul] at h
    change (ω : ℂ) ^ a * fourierMoment (liftLaw r ρ) a = fourierMoment (liftLaw r ρ) a at h
    by_contra hzero
    exact hneq ((mul_eq_right₀ hzero).mp h)

private theorem integral_rootKernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    (r : ℕ+) (f : Circle → E) (s : Circle) :
    (∫ w, f w ∂rootKernel r (s ^ (r : ℕ))) =
      ((r : ℕ) : ℝ)⁻¹ • ∑ j : Fin (r : ℕ), f (s * rootOfUnity r j) := by
  rw [rootKernel_uniform r _ s rfl, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_natCast,
    integral_finsetSum_measure (fun _ _ => integrable_dirac (by simp))]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => integral_dirac f (s * rootOfUnity r j))

theorem continuous_rootAverage {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (r : ℕ+) (f : Circle → E) (hf : Continuous f) :
    Continuous (fun z => ∫ w, f w ∂rootKernel r z) := by
  have hp : Continuous (fun w : Circle => w ^ (r : ℕ)) := continuous_id.pow _
  have hq := hp.isClosedMap.isQuotientMap hp (fun z => ⟨rootSection r z, rootSection_pow r z⟩)
  rw [hq.continuous_iff]
  change Continuous (fun s : Circle => ∫ w, f w ∂rootKernel r (s ^ (r : ℕ)))
  simp_rw [integral_rootKernel r f]
  exact (continuous_finsetSum _ fun j _ => hf.comp (continuous_id.mul continuous_const)).const_smul _

private theorem integral_liftLaw (r : ℕ+) (ρ : ProbabilityMeasure Circle)
    (f : BoundedContinuousFunction Circle ℝ) :
    (∫ x, f x ∂(liftLaw r ρ : Measure Circle)) =
      ∫ z, ∫ w, f w ∂rootKernel r z ∂(ρ : Measure Circle) := by
  have hf : Integrable f (liftLaw r ρ : Measure Circle) := f.integrable (liftLaw r ρ : Measure Circle)
  change Integrable f (rootKernel r ∘ₘ (ρ : Measure Circle)) at hf
  change (∫ x, f x ∂(rootKernel r ∘ₘ (ρ : Measure Circle))) = _
  rw [Measure.comp_eq_comp_const_apply]
  rw [Measure.comp_eq_comp_const_apply] at hf
  simpa only [Kernel.const_apply] using Kernel.integral_comp hf

theorem continuous_liftLaw (r : ℕ+) : Continuous (liftLaw r) := by
  rw [continuous_iff_continuousAt]
  intro ρ
  apply (weakConverges_iff (𝓝 ρ) (liftLaw r) (liftLaw r ρ)).2
  intro f
  let g : BoundedContinuousFunction Circle ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨_, continuous_rootAverage r f f.continuous⟩
  have hg := (weakConverges_iff (𝓝 ρ) id ρ).1 tendsto_id g
  simpa only [integral_liftLaw, id_eq, g, BoundedContinuousFunction.mkOfCompact_apply,
    ContinuousMap.coe_mk] using hg

theorem squareLift_oppositeExponents (ρ : ProbabilityMeasure Circle)
    (Y : ProcessLaw Circle) (i j : ℤ) (hij : i ≠ j) :
    (1 : ℤ) + (-1) = 0 ∧
    fourierMoment (liftLaw 2 ρ) 1 = 0 ∧
    fourierMoment (liftLaw 2 ρ) (-1) = 0 ∧
    (∫ p : Path Circle × Path Circle, ((p.1 i * p.2 i : Circle) : ℂ) ^ (1 : ℤ) *
      ((p.1 j * p.2 j : Circle) : ℂ) ^ (-1 : ℤ)
      ∂(Y : Measure (Path Circle)).prod (iid (liftLaw 2 ρ) : Measure (Path Circle))) = 0 := by
  have hp : fourierMoment (liftLaw 2 ρ) 1 = 0 := by
    rw [fourierMoment_liftLaw]
    split_ifs with h
    · exact (by decide : ¬ (2 : ℤ) ∣ 1) (by exact h) |>.elim
    · rfl
  have hn : fourierMoment (liftLaw 2 ρ) (-1) = 0 := by
    rw [fourierMoment_liftLaw]
    split_ifs with h
    · exact (by decide : ¬ (2 : ℤ) ∣ -1) (by exact h) |>.elim
    · rfl
  refine ⟨by decide, hp, hn, ?_⟩
  let ξ := iid (liftLaw 2 ρ)
  let g (x : Path Circle) := (x i : ℂ) ^ (1 : ℤ) * (x j : ℂ) ^ (-1 : ℤ)
  have hξ : (∫ x, g x ∂(ξ : Measure (Path Circle))) = 0 := by
    let μ : Measure Circle := liftLaw 2 ρ
    let e (x : Path Circle) := (x i, x j)
    let F (p : Circle × Circle) := (p.1 : ℂ) ^ (1 : ℤ) * (p.2 : ℂ) ^ (-1 : ℤ)
    have : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (liftLaw 2 ρ : Measure Circle))
    have he : Measurable e := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    have hF : Continuous F := ((continuous_circleCharacter 1).comp continuous_fst).mul
      ((continuous_circleCharacter (-1)).comp continuous_snd)
    change (∫ x, F (e x) ∂Measure.infinitePi (fun _ : ℤ => μ)) = 0
    rw [← integral_map he.aemeasurable hF.aestronglyMeasurable, Measure.infinitePi_map_eval_prod hij]
    change (∫ p : Circle × Circle, (p.1 : ℂ) ^ (1 : ℤ) * (p.2 : ℂ) ^ (-1 : ℤ) ∂μ.prod μ) = 0
    exact (integral_prod_mul (μ := μ) (ν := μ)
      (fun w : Circle => (w : ℂ) ^ (1 : ℤ)) (fun w : Circle => (w : ℂ) ^ (-1 : ℤ))).trans
      (mul_eq_zero.mpr (Or.inl hp))
  calc
    _ = ∫ p : Path Circle × Path Circle, g p.1 * g p.2
          ∂(Y : Measure (Path Circle)).prod (ξ : Measure (Path Circle)) := by
      apply integral_congr_ae
      filter_upwards [] with p
      dsimp only [g]
      rw [Circle.coe_mul, Circle.coe_mul, mul_zpow, mul_zpow, mul_mul_mul_comm]
    _ = (∫ x, g x ∂(Y : Measure (Path Circle))) * ∫ x, g x ∂(ξ : Measure (Path Circle)) :=
      integral_prod_mul g g
    _ = 0 := by rw [hξ, mul_zero]

end

end ShiftLimits
