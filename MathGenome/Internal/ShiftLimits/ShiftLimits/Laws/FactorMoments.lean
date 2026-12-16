import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.Moments
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.Structure
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.FactorMoments
import Mathlib.Probability.Independence.Integration

open MeasureTheory ProbabilityTheory

namespace ShiftLimits

noncomputable section

private theorem continuous_circleCharacter (a : ℤ) :
    Continuous (fun z : Circle => (z : ℂ) ^ a) := by
  simp only [← Circle.coe_zpow]
  exact continuous_subtype_val.comp (continuous_zpow a)

theorem continuous_circleMonomial (H : Finset ℤ) (a : ℤ → ℤ) :
    Continuous (circleMonomial H a) := by
  change Continuous (fun x : Path Circle => ∏ i ∈ H, (x i : ℂ) ^ a i)
  exact continuous_finsetProd _ fun i _ =>
    (continuous_circleCharacter (a i)).comp (continuous_apply i)

private theorem iid_eval_hasLaw (ν : ProbabilityMeasure Circle) (i : ℤ) :
    HasLaw (fun x : Path Circle => x i) (ν : Measure Circle) (iid ν : Measure _) :=
  (measurePreserving_eval_infinitePi (fun _ : ℤ => (ν : Measure Circle)) i).hasLaw

theorem productRealization_laws (Y : ProcessLaw Circle) (ν : ProbabilityMeasure Circle) :
    let μ : Measure (Path Circle × Path Circle) := productRealization Y ν
    HasLaw Prod.fst (Y : Measure (Path Circle)) μ ∧
      HasLaw Prod.snd (iid ν : Measure (Path Circle)) μ ∧
      IndepFun Prod.fst Prod.snd μ ∧
      iIndepFun (fun i (p : Path Circle × Path Circle) => p.2 i) μ ∧
      ∀ i : ℤ, HasLaw (fun p : Path Circle × Path Circle => p.2 i) (ν : Measure Circle) μ := by
  dsimp only
  have hfst := (measurePreserving_fst (μ := (Y : Measure (Path Circle)))
    (ν := (iid ν : Measure (Path Circle)))).hasLaw
  have hsnd := (measurePreserving_snd (μ := (Y : Measure (Path Circle)))
    (ν := (iid ν : Measure (Path Circle)))).hasLaw
  have hsite (i : ℤ) := (iid_eval_hasLaw ν i).fun_comp hsnd
  have hindep := indepFun_prod (μ := (Y : Measure (Path Circle)))
    (ν := (iid ν : Measure (Path Circle))) (X := id) (Y := id) measurable_id measurable_id
  exact ⟨hfst, hsnd, hindep,
    (iIndepFun_iff_hasLaw_Pi_infinitePi hsite hsnd.aemeasurable).mpr hsnd, hsite⟩

theorem processMoment_iid (ν : ProbabilityMeasure Circle) (H : Finset ℤ) (a : ℤ → ℤ) :
    processMoment (iid ν) H a = ∏ i ∈ H, fourierMoment ν (a i) := by
  have hindep : iIndepFun (fun i (x : Path Circle) => x i) (iid ν : Measure _) :=
    iIndepFun_infinitePi (X := fun (_ : ℤ) => id) (fun _ => measurable_id)
  have hH : iIndepFun (fun (i : H) (x : Path Circle) => x i) (iid ν : Measure _) :=
    hindep.precomp Subtype.val_injective
  calc
    processMoment (iid ν) H a =
        ∫ x : Path Circle, ∏ i : H, (x i : ℂ) ^ a i ∂(iid ν : Measure _) := by
      change (∫ x : Path Circle, ∏ i ∈ H, (x i : ℂ) ^ a i ∂(iid ν : Measure _)) = _
      congr 1
      funext x
      exact (Finset.prod_coe_sort H (fun i : ℤ => (x i : ℂ) ^ a i)).symm
    _ = ∏ i : H, ∫ x : Path Circle, (x i : ℂ) ^ a i ∂(iid ν : Measure _) :=
      hH.integral_fun_prod_comp (fun i => (measurable_pi_apply i.val).aemeasurable)
        (fun i => (continuous_circleCharacter (a i)).aestronglyMeasurable)
    _ = ∏ i : H, fourierMoment ν (a i) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      exact (iid_eval_hasLaw ν i).integral_comp
        (continuous_circleCharacter (a i)).aestronglyMeasurable
    _ = ∏ i ∈ H, fourierMoment ν (a i) :=
      Finset.prod_coe_sort H (fun i : ℤ => fourierMoment ν (a i))

private theorem circleMonomial_multiplyPaths (H : Finset ℤ) (a : ℤ → ℤ)
    (p : Path Circle × Path Circle) :
    circleMonomial H a (multiplyPaths p) = circleMonomial H a p.1 * circleMonomial H a p.2 := by
  simp only [circleMonomial, MomentsSpec.circleMonomial, multiplyPaths,
    StructureSpec.multiplyPaths, Circle.coe_mul, mul_zpow, Finset.prod_mul_distrib]

theorem processMoment_representedLaw (Y : ProcessLaw Circle) (ν : ProbabilityMeasure Circle)
    (H : Finset ℤ) (a : ℤ → ℤ) :
    processMoment (representedLaw Y ν) H a =
      processMoment Y H a * ∏ i ∈ H, fourierMoment ν (a i) := by
  change (∫ x, circleMonomial H a x
    ∂((productRealization Y ν : Measure _).map multiplyPaths)) = _
  rw [integral_map measurable_multiplyPaths.aemeasurable
    (continuous_circleMonomial H a).aestronglyMeasurable]
  simp_rw [circleMonomial_multiplyPaths]
  change (∫ p, circleMonomial H a p.1 * circleMonomial H a p.2
    ∂((Y : Measure (Path Circle)).prod (iid ν : Measure (Path Circle)))) = _
  rw [integral_prod_mul]
  change processMoment Y H a * processMoment (iid ν) H a = _
  rw [processMoment_iid]

theorem noiseProduct_hasLaw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y ξ : Ω → Path Circle} {backgroundLaw : ProcessLaw Circle}
    {ν : ProbabilityMeasure Circle}
    (hjoint : HasLaw (fun ω => (Y ω, ξ ω)) (productRealization backgroundLaw ν : Measure _) μ)
    (hX : X =ᵐ[μ] fun ω i => Y ω i * ξ ω i) :
    HasLaw X (representedLaw backgroundLaw ν : Measure _) μ :=
  ((hasLaw_map measurable_multiplyPaths.aemeasurable).fun_comp hjoint).congr hX

theorem integral_circleMonomial_noiseProduct {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y ξ : Ω → Path Circle} {backgroundLaw : ProcessLaw Circle}
    {ν : ProbabilityMeasure Circle}
    (hjoint : HasLaw (fun ω => (Y ω, ξ ω)) (productRealization backgroundLaw ν : Measure _) μ)
    (hX : X =ᵐ[μ] fun ω i => Y ω i * ξ ω i) (H : Finset ℤ) (a : ℤ → ℤ) :
    (∫ ω, circleMonomial H a (X ω) ∂μ) =
      (∫ ω, circleMonomial H a (Y ω) ∂μ) * ∏ i ∈ H, fourierMoment ν (a i) := by
  have hf := (continuous_circleMonomial H a).stronglyMeasurable
  have hY := (productRealization_laws backgroundLaw ν).1.fun_comp hjoint
  calc
    (∫ ω, circleMonomial H a (X ω) ∂μ) = processMoment (representedLaw backgroundLaw ν) H a :=
      (noiseProduct_hasLaw hjoint hX).integral_comp hf.aestronglyMeasurable
    _ = processMoment backgroundLaw H a * ∏ i ∈ H, fourierMoment ν (a i) :=
      processMoment_representedLaw backgroundLaw ν H a
    _ = _ := congrArg (· * ∏ i ∈ H, fourierMoment ν (a i))
      (hY.integral_comp hf.aestronglyMeasurable).symm

theorem processMoment_eq_zero_of_fourierMoment_eq_zero {X Y : ProcessLaw Circle}
    {ν : ProbabilityMeasure Circle} {H : Finset ℤ} {a : ℤ → ℤ} {i : ℤ}
    (hX : X = representedLaw Y ν) (hi : i ∈ H) (hzero : fourierMoment ν (a i) = 0) :
    processMoment X H a = 0 := by
  rw [hX, processMoment_representedLaw, Finset.prod_eq_zero hi hzero, mul_zero]

theorem IsNoiseRepresentation.of_eq {X X' Y : ProcessLaw Circle} {ν : ProbabilityMeasure Circle}
    (h : IsNoiseRepresentation X Y ν) (heq : X' = X) : IsNoiseRepresentation X' Y ν :=
  heq.symm ▸ h

end

end ShiftLimits
