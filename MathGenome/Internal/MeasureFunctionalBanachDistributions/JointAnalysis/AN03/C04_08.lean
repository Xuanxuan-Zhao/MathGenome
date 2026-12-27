import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C04_08
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.FiniteBlocks

open MeasureTheory ProbabilityTheory ProbabilityFoundations.Ch04 Set
open scoped ENNReal

universe u v

namespace JointAnalysis.AN03.C04_08

theorem sigmaFiniteDisintegration :
    Specs.JointAnalysis.AN03.C04_08.sigmaFiniteDisintegration.{u,v} := by
  intro S T mS mT hne hT M hμ μ represents
  let B := disjointed (spanningSets μ)
  have mb : ∀ n, MeasurableSet (B n) :=
    MeasurableSet.disjointed (measurableSet_spanningSets μ)
  let D := fun n => (Prod.fst : S × T → S) ⁻¹' B n
  have md : ∀ n, MeasurableSet (D n) := fun n => measurable_fst (mb n)
  let P := fun n => M.restrict (D n)
  have fin (n : ℕ) : IsFiniteMeasure (P n) := by
    apply isFiniteMeasure_restrict.mpr
    rw [show M (D n) = μ (B n) from (Measure.map_apply measurable_fst (mb n)).symm]
    exact ((measure_mono (disjointed_subset _ _)).trans_lt
      (measure_spanningSets_lt_top μ n)).ne
  have marginal (n : ℕ) : (P n).map Prod.fst = μ.restrict (B n) :=
    (Measure.restrict_map measurable_fst (mb n)).symm
  constructor
  · have localK (n : ℕ) := (FiniteBlocks.finiteDisintegration hT (P n)).1
    choose K hK eK using localK
    let F : S → Measure T := fun x => K (spanningSetsIndex μ x) x
    have mf : Measurable F := by
      have h : Measurable (fun p : S × ℕ => K p.2 p.1) :=
        measurable_from_prod_countable_left fun n => (K n).measurable
      exact h.comp (measurable_id.prodMk (measurableSet_spanningSetsIndex μ))
    let L : Kernel S T := ⟨F, mf⟩
    refine ⟨L, ⟨fun x => ?_⟩, ?_⟩
    · change IsProbabilityMeasure (K (spanningSetsIndex μ x) x)
      infer_instance
    intro C hC
    have sumP : Measure.sum P = M := by
      have hd : Pairwise (Function.onFun Disjoint D) :=
        fun _ _ hij => (disjoint_disjointed (spanningSets μ) hij).preimage _
      unfold P
      rw [← Measure.restrict_iUnion hd md]
      simp only [D, ← preimage_iUnion, B, iUnion_disjointed, iUnion_spanningSets,
        preimage_univ, Measure.restrict_univ]
    have sumμ : Measure.sum (fun n => μ.restrict (B n)) = μ :=
      sum_restrict_disjointed_spanningSets μ μ
    rw [← sumP, Measure.sum_apply _ hC, ← sumμ, lintegral_sum_measure]
    apply tsum_congr
    intro n
    rw [eK n C hC, marginal n]
    apply setLIntegral_congr_fun (mb n)
    intro x hx
    change K n x _ = K (spanningSetsIndex μ x) x _
    rw [(spanningSetsIndex_eq_iff μ).mpr hx]
  · intro K L hK hL eK eL
    have localRep (n : ℕ) (R : Kernel S T) (eR : represents R)
        (C : Set (S × T)) (hC : MeasurableSet C) :
        P n C = ∫⁻ x, R x {y | (x,y) ∈ C} ∂((P n).map Prod.fst) := by
      rw [marginal n, ← lintegral_indicator (mb n)]
      unfold P
      rw [Measure.restrict_apply hC, eR _ (hC.inter (md n))]
      apply lintegral_congr
      intro x
      by_cases hx : x ∈ B n
      · simp [D, hx]
      · simp [D, hx]
    have localEq (n : ℕ) := (FiniteBlocks.finiteDisintegration hT (P n)).2
      K L (localRep n K eK) (localRep n L eL)
    choose N mN zN eqN using localEq
    refine ⟨⋃ n, N n ∩ B n, MeasurableSet.iUnion (fun n => (mN n).inter (mb n)),
      measure_iUnion_null ?_, ?_⟩
    · intro n
      rw [← Measure.restrict_apply (mN n), ← marginal n]
      exact zN n
    · intro x hx
      apply eqN (spanningSetsIndex μ x) x
      exact fun h => hx (mem_iUnion.mpr ⟨_, h, mem_disjointed_spanningSetsIndex μ x⟩)

end JointAnalysis.AN03.C04_08
