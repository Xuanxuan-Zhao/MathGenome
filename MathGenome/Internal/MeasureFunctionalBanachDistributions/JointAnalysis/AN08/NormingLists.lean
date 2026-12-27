import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.NormingLists
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.D03_05
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.NormingSet
import Mathlib.Analysis.MeanInequalities

namespace JointAnalysis.AN08.NormingLists
open Summing
open scoped NNReal
universe u
variable {𝕜 : Type} [RCLike 𝕜] {p : ℝ} {m : ℕ}

private theorem align (z : Fin m → 𝕜) (g : Fin m → ℝ) (hg : ∀ i, 0 ≤ g i) :
    ∃ a : Fin m → 𝕜, (∀ i, ‖a i‖ = g i) ∧
      ‖∑ i, a i * z i‖ = ∑ i, ‖z i‖ * g i := by
  classical
  let a := fun i => if z i = 0 then (g i : 𝕜) else ((‖z i‖ * g i : ℝ) : 𝕜) / z i
  refine ⟨a, ?_, ?_⟩
  · intro i
    by_cases h : z i = 0
    · simp [a, h, abs_of_nonneg (hg i)]
    · rw [show a i = _ from ite_eq_right h, norm_div, RCLike.norm_ofReal,
        abs_of_nonneg (mul_nonneg (norm_nonneg _) (hg i)), mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr h)]
  · have he : ∀ i, a i * z i = ((‖z i‖ * g i : ℝ) : 𝕜) := by
      intro i
      by_cases h : z i = 0
      · simp [h]
      · simp [a, h]
    simp_rw [he]
    rw [← RCLike.ofReal_sum, RCLike.norm_ofReal, abs_of_nonneg
      (Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (hg i))]

theorem scalarDuality (hp : 1 ≤ p) {m : ℕ} (z : Fin m → 𝕜) :
    IsGreatest {r : ℝ | ∃ a : Fin m → 𝕜, Spec.dualBall p a ∧ ‖∑ i, a i * z i‖ = r}
      (listNorm p z) := by
  rcases hp.eq_or_lt with h | h
  · subst p
    simp only [Spec.dualBall, ↓reduceIte, listNorm, div_one, Real.rpow_one]
    constructor
    · obtain ⟨a, ha, he⟩ := align z (fun _ => 1) (fun _ => zero_le_one)
      exact ⟨a, fun i => (ha i).le, by simpa using he⟩
    · rintro _ ⟨a, ha, rfl⟩
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (ha i)
  let q := p / (p - 1)
  have hpq : p.HolderConjugate q := .conjExponent h
  have H := NNReal.isGreatest_Lp Finset.univ (fun i => ‖z i‖₊) hpq
  simp only [Spec.dualBall, h.ne', ↓reduceIte]
  constructor
  · obtain ⟨g, hg, he⟩ := H.1
    change ∑ i, g i ^ q ≤ 1 at hg
    obtain ⟨a, ha, hsum⟩ := align z (fun i => g i) (fun i => (g i).2)
    refine ⟨a, ?_, hsum.trans ?_⟩
    · simp_rw [ha]
      simpa only [NNReal.coe_sum, NNReal.coe_rpow, NNReal.coe_one] using
        (NNReal.coe_le_coe.mpr hg)
    · simpa only [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_rpow, coe_nnnorm, listNorm]
        using congrArg NNReal.toReal he
  · rintro _ ⟨a, ha, rfl⟩
    have hb : ∑ i, ‖a i‖₊ ^ q ≤ 1 := by
      apply NNReal.coe_le_coe.mp
      simpa only [NNReal.coe_sum, NNReal.coe_rpow, NNReal.coe_one, coe_nnnorm] using ha
    have hu := H.2 ⟨fun i => ‖a i‖₊, hb, rfl⟩
    refine (norm_sum_le _ _).trans ?_
    simp_rw [norm_mul, mul_comm ‖a _‖]
    simpa only [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_rpow, coe_nnnorm, listNorm]
      using NNReal.coe_le_coe.mpr hu

theorem weakNorm_eq_iSup {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {K : Set (WeakDual 𝕜 X)} (hK : NormingSet.IsNorming K)
    {p : ℝ} (hp : 1 ≤ p) {m : ℕ} (x : Fin m → X) :
    weakNorm 𝕜 p x = ⨆ φ : K, listNorm p (φ.val ∘ x) := by
  have : Nonempty K := hK.1.to_subtype
  have lub := (weakNorm_bounds 𝕜 hp x).2.2.1
  have upper (φ : K) : listNorm p (φ.val ∘ x) ≤ weakNorm 𝕜 p x :=
    lub.1 ⟨φ.val.toStrongDual, hK.2.2.1 _ φ.property, rfl⟩
  have hb : BddAbove (Set.range fun φ : K => listNorm p (φ.val ∘ x)) :=
    ⟨_, by rintro _ ⟨φ, rfl⟩; exact upper φ⟩
  refine le_antisymm (lub.2 ?_) (ciSup_le upper)
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨a, ha, he⟩ := (scalarDuality hp (f ∘ x)).1
  let y := ∑ i, a i • x i
  have hy : ‖f y‖ = listNorm p (f ∘ x) := by
    simpa only [y, map_sum, map_smul, smul_eq_mul, Function.comp_apply] using he
  rw [← hy]
  refine (f.le_opNorm y).trans ((mul_le_of_le_one_left (norm_nonneg y) hf).trans ?_)
  rw [hK.2.2.2 y]
  apply ciSup_le
  intro φ
  refine le_trans ?_ (le_ciSup hb φ)
  have bound : ‖∑ i, a i * (φ.val ∘ x) i‖ ≤ listNorm p (φ.val ∘ x) :=
    (scalarDuality hp (φ.val ∘ x)).2 ⟨a, ha, rfl⟩
  simpa only [y, map_sum, map_smul, smul_eq_mul, Function.comp_apply] using bound

end JointAnalysis.AN08.NormingLists
