import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MixedResidual
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PhaseRows
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.TorusTests
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseAverage
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseRules
import Mathlib.Algebra.Order.Chebyshev
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ShiftLimits
open scoped BigOperators Topology

namespace ComplexShiftLimits.PhaseRows

noncomputable section

open PhaseRowsSpec ProcessSpec

private theorem phase_prod_eval {ι : Type*} (S : Finset ι) (a : ι → Phase) (n : ℕ) :
    (∏ i ∈ S, a i) n = ∏ i ∈ S, a i n := by
  let ev : Phase →* Circle := { toFun := fun f => f n, map_one' := rfl, map_mul' := fun _ _ => rfl }
  exact map_prod ev a S

private theorem norm_one_sub_prod {ι : Type*} (S : Finset ι) (a : ι → Circle) :
    ‖(1 : ℂ) - ↑(∏ i ∈ S, a i)‖ ≤ ∑ i ∈ S, ‖(1 : ℂ) - ↑(a i)‖ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Circle.coe_mul]
    calc
      _ = ‖(1 - (a i : ℂ)) + (a i : ℂ) * (1 - ↑(∏ l ∈ S, a l))‖ := by
        congr 1
        ring
      _ ≤ _ := by
        apply (norm_add_le _ _).trans
        rw [norm_mul, Circle.norm_coe, one_mul]
        exact add_le_add_right ih _

theorem productDistance : productDistanceStatement := by
  intro s N a e
  classical
  let S := (Finset.Icc 1 N).filter Nat.Prime
  let d (i : Fin s) (p : ℕ) := (e i).natAbs * ‖(1 : ℂ) - (a i p : ℂ)‖
  have hnorm (p : ℕ) :
      ‖((∏ i, a i ^ e i : Phase) p : ℂ) - 1‖ ^ 2 ≤
        (s : ℝ) * ∑ i, (d i p) ^ 2 := by
    rw [norm_sub_rev, phase_prod_eval]
    simp only [Phase.zpow_eval]
    have hb : ‖(1 : ℂ) - ↑(∏ i, a i p ^ e i)‖ ≤ ∑ i, d i p :=
      (norm_one_sub_prod Finset.univ _).trans <|
        Finset.sum_le_sum fun i _ => Phase.norm_one_sub_zpow (a i p) (e i)
    exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans
      (by simpa using (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin s)))
        (f := fun i => d i p)))
  change (∑ p ∈ S, ‖((∏ i, a i ^ e i : Phase) p : ℂ) - 1‖ ^ 2 / (p : ℝ)) ≤ _
  unfold Phase.delta
  simp only [Phase.one_eval, Circle.coe_one]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin s)))]
  apply Finset.sum_le_sum
  intro p _
  calc
    _ ≤ ((s : ℝ) * ∑ i, d i p ^ 2) / (p : ℝ) :=
      div_le_div_of_nonneg_right (hnorm p) (Nat.cast_nonneg _)
    _ = _ := by
      rw [Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [d]
      rw [norm_sub_rev (1 : ℂ)]
      ring

theorem factorization : factorizationStatement := by
  intro s k a N h e hN hinj hp hd
  classical
  let b (j : ℕ) (t : Fin k) : Phase := ∏ i, a j i ^ e t i
  have hb (j : ℕ) (t : Fin k) (n : ℕ) :
      (b j t n : ℂ) = ∏ i, ((a j i n ^ e t i : Circle) : ℂ) := by
    dsimp only [b]
    rw [phase_prod_eval]
    simp only [Phase.zpow_eval]
    exact map_prod Circle.coeHom (fun i : Fin s => a j i n ^ e t i) Finset.univ
  have hbp (t : Fin k) : Phase.PrimeConvergence (fun j => b j t) := by
    intro p hprime
    simpa only [b, phase_prod_eval, Phase.zpow_eval, Finset.prod_const_one, one_zpow] using
      (tendsto_finsetProd (Finset.univ : Finset (Fin s))
        (fun i _ => (hp i p hprime).zpow (e t i)))
  have hbd (t : Fin k) : Phase.BoundedPrimeDistance (fun j => (N j : ℕ)) (fun j => b j t) := by
    choose C hC using hd
    refine ⟨(s : ℝ) * ∑ i, (e t i).natAbs ^ (2 : ℕ) * C i, fun j => ?_⟩
    refine (productDistance (N j : ℕ) (a j) (e t)).trans ?_
    gcongr with i _
    exact hC i j
  simpa only [Phase.mean, Phase.circleExtend, hb] using
    MixedResidual.factorization (fun j => (N j : ℕ)) b h (fun j => (N j).pos) hN hinj hbp hbd

open private integral_uniformPrefix from
  MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseAverage

private def character {s : ℕ} (e : Fin s → ℤ) (x : Fin s → Circle) : ℂ :=
  ∏ i, ((x i ^ e i : Circle) : ℂ)

private theorem continuous_character {s : ℕ} (e : Fin s → ℤ) : Continuous (character e) :=
  continuous_finsetProd _ fun i _ => continuous_subtype_val.comp ((continuous_apply i).zpow (e i))

private def windowCharacter {s : ℕ} (H : Finset ℤ) (e : ℤ → Fin s → ℤ)
    (x : Path (Fin s → Circle)) : ℂ :=
  ∏ t ∈ H, character (e t) (x t)

private theorem continuous_windowCharacter {s : ℕ} (H : Finset ℤ) (e : ℤ → Fin s → ℤ) :
    Continuous (windowCharacter H e) :=
  continuous_finsetProd _ fun t _ => (continuous_character (e t)).comp (continuous_apply t)

private theorem iid_windowCharacter {s : ℕ} (ν : ProbabilityMeasure (Fin s → Circle))
    (H : Finset ℤ) (e : ℤ → Fin s → ℤ) :
    (∫ x, windowCharacter H e x ∂(ProcessSpec.iid ν : Measure (Path (Fin s → Circle)))) =
      ∏ t ∈ H, ∫ y, character (e t) y ∂(ν : Measure (Fin s → Circle)) := by
  classical
  let f (x : H → Fin s → Circle) := ∏ t : H, character (e t) (x t)
  have hf : Continuous f :=
    continuous_finsetProd _ fun t _ => (continuous_character (e t)).comp (continuous_apply t)
  have heq (x : Path (Fin s → Circle)) : windowCharacter H e x = f (fun t : H => x t) :=
    (Finset.prod_coe_sort H (fun t => character (e t) (x t))).symm
  simp_rw [heq]
  let m (_ : ℤ) : Measure (Fin s → Circle) := ν
  let (t : ℤ) : IsProbabilityMeasure (m t) :=
    inferInstanceAs (IsProbabilityMeasure (ν : Measure (Fin s → Circle)))
  refine (integral_restrict_infinitePi (X := fun _ : ℤ => Fin s → Circle)
    m (s := H) (f := f) hf.aestronglyMeasurable).trans ?_
  unfold f
  rw [integral_fintype_prod_eq_prod]
  exact Finset.prod_coe_sort H (fun t => ∫ y, character (e t) y ∂(ν : Measure (Fin s → Circle)))

private theorem empirical_integral {E : Type*} [MeasurableSpace E]
    [TopologicalSpace E] [OpensMeasurableSpace (Path E)] (a : Path E) (N : ℕ+)
    (f : Path E → ℂ) (hf : Continuous f) :
    (∫ x, f x ∂(empiricalLaw a N : Measure (Path E))) =
      Phase.mean N (fun n => f (ProcessSpec.shiftedRow a n)) := by
  change (∫ x, f x ∂((uniformPrefix N : Measure ℕ).map (ProcessSpec.shiftedRow a))) = _
  rw [integral_map (Measurable.of_discrete (f := ProcessSpec.shiftedRow a)).aemeasurable
    hf.aestronglyMeasurable, integral_uniformPrefix]
  simp [Phase.mean, Complex.real_smul, div_eq_mul_inv, mul_comm]

private theorem jointRow_eval {s : ℕ} (a : Fin s → Phase) (t : ℤ) (i : Fin s) :
    ShiftSpec.jointRow (fun l n => a l (n : ℕ)) t i = (a i).circleExtend t := by
  change ShiftSpec.extend (fun n => a i (n : ℕ)) t = _
  exact congrFun (ComplexShiftLimits.phaseExtension (a i)) t

private theorem window_factorization {s : ℕ} (a : ℕ → Fin s → Phase) (N : ℕ → ℕ+)
    (H : Finset ℤ) (e : ℤ → Fin s → ℤ)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hp : ∀ i, Phase.PrimeConvergence (fun j => a j i))
    (hd : ∀ i, Phase.BoundedPrimeDistance (fun j => (N j : ℕ)) (fun j => a j i)) :
    Tendsto (fun j =>
      Phase.mean (N j : ℕ) (fun n => ∏ t ∈ H, character (e t)
        (fun i => (a j i).circleExtend ((n : ℤ) + t))) -
      ∏ t ∈ H, Phase.mean (N j : ℕ) (fun n => character (e t) (fun i => a j i n))) atTop
      (𝓝 0) := by
  classical
  let T := H.equivFin.symm
  have h := factorization a N (fun t => (T t : ℤ)) (fun t => e (T t)) hN
    (Subtype.val_injective.comp T.injective) hp hd
  have prod_eq (g : ℤ → ℂ) : (∏ t, g (T t)) = ∏ t ∈ H, g t :=
    (Fintype.prod_equiv T _ _ fun _ => rfl).trans (Finset.prod_coe_sort H g)
  simpa only [character, ← prod_eq] using h

private theorem character_marginal_empirical {s : ℕ} (a : Fin s → Phase) (N : ℕ+)
    (e : Fin s → ℤ) :
    (∫ y, character e y ∂(ProcessSpec.marginal 0
      (empiricalLaw (ShiftSpec.jointRow (fun i n => a i (n : ℕ))) N) :
        Measure (Fin s → Circle))) =
      Phase.mean N (fun n => character e (fun i => a i n)) := by
  change (∫ y, character e y ∂((↑(empiricalLaw (ShiftSpec.jointRow (fun i n => a i (n : ℕ))) N) :
    Measure (Path (Fin s → Circle))).map
    (fun x => x (0 : ℤ)))) = _
  rw [integral_map (measurable_pi_apply _).aemeasurable
      (continuous_character e).aestronglyMeasurable,
    empirical_integral _ _ (fun x => character e (x (0 : ℤ)))
      ((continuous_character e).comp (continuous_apply _))]
  congr 1
  funext n
  simp only [ProcessSpec.shiftedRow, add_zero]
  congr 1
  funext i
  rw [jointRow_eval]
  simp [Phase.circleExtend]

private theorem window_convergence {s : ℕ} (a : ℕ → Fin s → Phase) (N : ℕ → ℕ+)
    (ν : ProbabilityMeasure (Fin s → Circle)) (H : Finset ℤ) (e : ℤ → Fin s → ℤ)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hp : ∀ i, Phase.PrimeConvergence (fun j => a j i))
    (hd : ∀ i, Phase.BoundedPrimeDistance (fun j => (N j : ℕ)) (fun j => a j i))
    (hν : Tendsto (fun j => ProcessSpec.marginal 0
      (empiricalLaw (ShiftSpec.jointRow (fun i n => a j i (n : ℕ))) (N j))) atTop (𝓝 ν)) :
    Tendsto (fun j => ∫ x, windowCharacter H e x ∂(empiricalLaw
      (ShiftSpec.jointRow (fun i n => a j i (n : ℕ))) (N j) : Measure (Path (Fin s → Circle))))
      atTop (𝓝 (∫ x, windowCharacter H e x ∂(ProcessSpec.iid ν : Measure (Path (Fin s → Circle))))) := by
  have hm (t : ℤ) :
      Tendsto (fun j => Phase.mean (N j : ℕ) (fun n => character (e t) (fun i => a j i n)))
        atTop (𝓝 (∫ y, character (e t) y ∂(ν : Measure (Fin s → Circle)))) := by
    simpa only [BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk,
      character_marginal_empirical] using
      (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hν
        (BoundedContinuousFunction.mkOfCompact ⟨character (e t), continuous_character _⟩)
  have hf := window_factorization a N H e hN hp hd
  have ht := hf.add (tendsto_finsetProd H fun t _ => hm t)
  simp only [iid_windowCharacter, empirical_integral _ _ (windowCharacter H e)
    (continuous_windowCharacter H e)]
  simpa only [sub_add_cancel, zero_add, windowCharacter, character, ProcessSpec.shiftedRow, jointRow_eval] using ht

private def flatten {s : ℕ} (x : Path (Fin s → Circle)) (i : ℤ × Fin s) : Circle :=
  x i.1 i.2

private theorem continuous_flatten {s : ℕ} : Continuous (flatten (s := s)) :=
  continuous_pi fun i => (continuous_apply i.2).comp (continuous_apply i.1)

private theorem continuous_unflatten {s : ℕ} :
    Continuous (fun (x : ℤ × Fin s → Circle) (t : ℤ) (i : Fin s) => x (t, i)) :=
  continuous_pi fun t => continuous_pi fun i => continuous_apply (t, i)

private theorem flattened_monomial {s : ℕ} (H : Finset (ℤ × Fin s))
    (e : ℤ × Fin s → ℤ) (x : Path (Fin s → Circle)) :
    MomentsSpec.circleMonomial H e (flatten x) =
      windowCharacter (H.image Prod.fst) (fun t i => if (t, i) ∈ H then e (t, i) else 0) x := by
  classical
  unfold MomentsSpec.circleMonomial windowCharacter character
  simp only [Circle.coe_zpow, flatten]
  rw [← Finset.prod_product']
  symm
  refine (Finset.prod_subset (s₁ := H) (s₂ := H.image Prod.fst ×ˢ Finset.univ)
    (fun p hp => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_univ _⟩)
    (fun p _ hp => by simp [hp])).symm.trans ?_
  exact Finset.prod_congr rfl fun p hp => by simp [hp]

theorem shiftLimitOfMarginal : shiftLimitOfMarginalStatement := by
  classical
  intro s a N ν hN hp hd hν
  let laws (j : ℕ) := empiricalLaw (ShiftSpec.jointRow (fun i n => a j i (n : ℕ))) (N j)
  have hc : Tendsto (fun j => (laws j).map flatten) atTop (𝓝 ((ProcessSpec.iid ν).map flatten)) := by
    apply (torusLaw_weakConverges_iff_moments _ _).mpr
    intro H e
    have hm (μ : ProcessLaw (Fin s → Circle)) :
        torusMoment (μ.map flatten) H e =
          ∫ x, windowCharacter (H.image Prod.fst)
            (fun t i => if (t, i) ∈ H then e (t, i) else 0) x ∂(μ : Measure _) := by
      have hcont : Continuous (MomentsSpec.circleMonomial H e) := by
        unfold MomentsSpec.circleMonomial
        simp_rw [← Circle.coe_zpow]
        exact continuous_finsetProd _ fun i _ =>
          continuous_subtype_val.comp ((continuous_apply i).zpow (e i))
      change (∫ x, MomentsSpec.circleMonomial H e x ∂((μ : Measure _).map flatten)) = _
      rw [integral_map continuous_flatten.measurable.aemeasurable hcont.aestronglyMeasurable]
      simp_rw [flattened_monomial]
    simp only [hm]
    exact window_convergence a N ν _ _ hN hp hd hν
  refine ⟨hN, ?_⟩
  have hmap (μ : ProcessLaw (Fin s → Circle)) :
      (μ.map flatten).map (fun x t i => x (t, i)) = μ := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((μ : Measure (Path (Fin s → Circle))).map flatten).map (fun x t i => x (t, i)) =
        (μ : Measure (Path (Fin s → Circle)))
    rw [Measure.map_map continuous_unflatten.measurable continuous_flatten.measurable]
    exact Measure.map_id
  change Tendsto laws atTop (𝓝 (ProcessSpec.iid ν))
  simpa only [hmap] using ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    _ _ hc continuous_unflatten

theorem shiftLimitIid : shiftLimitIidStatement := by
  intro s a N μ hp hd hμ
  have hν := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ.2
    (continuous_apply (0 : ℤ))
  exact tendsto_nhds_unique hμ.2
    (shiftLimitOfMarginal a N (ProcessSpec.marginal 0 μ) hμ.1 hp hd hν).2

end
end ComplexShiftLimits.PhaseRows
