import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.LogClassical
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.LogProduct
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ProductCycle
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Arith

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.OrdinaryClassical
open Filter
open scoped BigOperators Topology

namespace OrdinaryV89.LogClassical

universe v

open private punit_zeroEntropy from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ProductCycle

private theorem affineProduct_bounded {k : ℕ} (L : Fin k → AffineForm)
    (b : Fin k → ArithmeticSequence) (hb : ∀ i, OneBounded (b i)) :
    OneBounded (fun n => affineProduct L b (n : ℤ)) := by
  intro n _
  change ‖∏ i, zeroExtend (b i) ((L i).eval (n : ℤ))‖ ≤ 1
  rw [Complex.norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ =>
    zeroExtend_mem_K (b i) (hb i) _

/-- Put the factor with the six conditions first, and then apply (E) → (J)
and the logarithmic consequence of (M). -/
theorem affine_conditional : LogClassicalSpec.affineStatement.{v} := by
  intro k L b j hL hb hm hsix
  have hk : 0 < k := Nat.zero_lt_of_lt j.isLt
  let σ : Equiv.Perm (Fin k) := Equiv.swap ⟨0, hk⟩ j
  let F : MixedAffineFamily (b j) k :=
    { arity_pos := hk
      forms := L ∘ σ
      factors := b ∘ σ
      first_factor := by simp [σ]
      oneBounded := fun i => hb (σ i)
      multiplicative := fun i => hm (σ i)
      distinct_ratios := hL.comp σ.injective }
  have hM : M.{v} (fun n => affineProduct F.forms F.factors (n : ℤ)) :=
    e_to_j.{v} (b j) hsix.2.2.2.2.2 k F
  have hreindex (n : ℕ) :
      affineProduct F.forms F.factors (n : ℤ) = affineProduct L b (n : ℤ) := by
    exact Equiv.prod_comp σ (fun i => zeroExtend (b i) ((L i).eval (n : ℤ)))
  rw [show (fun n : ℕ => affineProduct F.forms F.factors (n : ℤ)) =
    (fun n : ℕ => affineProduct L b (n : ℤ)) from funext hreindex] at hM
  exact log_product_of_M.{v} _ (affineProduct_bounded L b hb) hM

private theorem classical_bounded {f : ArithmeticSequence}
    (hf : f = liouville ∨ f = moebius) : OneBounded f := by
  rcases hf with rfl | rfl
  · exact LocalUniformity.Arith.liouville_one_bounded
  · exact LocalUniformity.Arith.moebius_one_bounded

private theorem classical_pow_bounded {f : ArithmeticSequence}
    (hf : f = liouville ∨ f = moebius) (e : ℕ) :
    OneBounded (fun n => f n ^ e) := by
  intro n hn
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (classical_bounded hf n hn)

private theorem logChowla_of_M {B : ArithmeticSequence} (hb : OneBounded B) (hM : M.{0} B)
    (a : ArithmeticSequence) (ha : BoundedPeriodic a) :
    UniformLogConvergence (fun n => a n * B n) 0 := by
  have h := log_product_of_M.{0} B hb hM PUnit id continuous_id punit_zeroEntropy
    (ContinuousMap.const _ (1 : ℂ)) a ha
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [ciSup_unique, ContinuousMap.const_apply, mul_one, mul_comm] using h

theorem affinePowers_conditional (h : OrdinaryClassicalSpec.affinePowersStatement.{0}) :
    LogClassicalSpec.affinePowersStatement := by
  intro k hk L f e hL hf he hodd a ha
  have hM := (h k hk L f e hL hf he hodd).2
  exact logChowla_of_M (affineProduct_bounded L _ (fun i => classical_pow_bounded (hf i) (e i)))
    hM a ha

theorem mixedAffinePowers_conditional (h : OrdinaryClassicalSpec.mixedAffinePowersStatement.{0}) :
    LogClassicalSpec.mixedAffinePowersStatement := by
  intro k L g j f e hL hf he hodd hj hb hm a ha
  have hM := (h k L g j f e hL hf he hodd hj hb hm).2
  refine logChowla_of_M (affineProduct_bounded L g ?_) hM a ha
  intro i
  by_cases hi : i = j
  · subst i
    rw [hj]
    exact classical_pow_bounded hf e
  · exact hb i hi

theorem uniformSarnak_conditional (h : OrdinaryClassicalSpec.classicalConditionsStatement.{v}) :
    LogClassicalSpec.uniformSarnakStatement.{v} := by
  intro b hb
  have hM : M.{v} b := by
    rcases hb with rfl | rfl
    · exact h.1.2.2.2.2.1
    · exact h.2.2.2.2.2.1
  exact log_product_of_M.{v} b (classical_bounded hb) hM

end OrdinaryV89.LogClassical

universe v8_closure_6d36ab3819c42df2_u0
theorem _root_.«OrdinaryV89».«LogClassical».«affine» : _root_.«OrdinaryV89».«LogClassicalSpec».«affineStatement».{v8_closure_6d36ab3819c42df2_u0} :=
  @_root_.«OrdinaryV89».«LogClassical».«affine_conditional».{v8_closure_6d36ab3819c42df2_u0}
theorem _root_.«OrdinaryV89».«LogClassical».«affinePowers» : _root_.«OrdinaryV89».«LogClassicalSpec».«affinePowersStatement» :=
  @_root_.«OrdinaryV89».«LogClassical».«affinePowers_conditional» (@_root_.«OrdinaryV89».«OrdinaryClassical».«affinePowers».{0})
theorem _root_.«OrdinaryV89».«LogClassical».«mixedAffinePowers» : _root_.«OrdinaryV89».«LogClassicalSpec».«mixedAffinePowersStatement» :=
  @_root_.«OrdinaryV89».«LogClassical».«mixedAffinePowers_conditional» (@_root_.«OrdinaryV89».«OrdinaryClassical».«mixedAffinePowers».{0})
theorem _root_.«OrdinaryV89».«LogClassical».«uniformSarnak» : _root_.«OrdinaryV89».«LogClassicalSpec».«uniformSarnakStatement».{v8_closure_6d36ab3819c42df2_u0} :=
  @_root_.«OrdinaryV89».«LogClassical».«uniformSarnak_conditional».{v8_closure_6d36ab3819c42df2_u0} (@_root_.«OrdinaryV89».«OrdinaryClassical».«classicalConditions».{v8_closure_6d36ab3819c42df2_u0})
