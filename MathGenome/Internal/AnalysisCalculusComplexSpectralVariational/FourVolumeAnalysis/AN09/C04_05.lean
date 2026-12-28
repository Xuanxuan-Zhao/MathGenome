import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C04_05
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C04_02
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C04_04

open ExpandedFA.Unbounded Filter Topology
namespace FourVolumeAnalysis.AN09.WeightedSum
noncomputable section

def c00 : Submodule ℂ H where
  carrier := {x | (Function.support x).Finite}
  zero_mem' := by simp [Function.support]
  add_mem' := by
    intro x y (hx : (Function.support x).Finite) (hy : (Function.support y).Finite)
    exact (hx.union hy).subset (Function.support_add (⇑x) (⇑y))
  smul_mem' := by
    intro a x (hx : (Function.support x).Finite)
    exact hx.subset (Function.support_const_smul_subset a (⇑x))

private theorem summable_weight (x : c00) :
    Summable (fun n : ℕ => (n + 1 : ℂ) * (x : H) n) := by
  have hx : (Function.support (x : H)).Finite := x.property
  refine summable_of_hasFiniteSupport (hx.subset ?_)
  intro n hn h
  exact hn (mul_eq_zero_of_right _ h)

def A : Operator ℂ H ℂ where
  domain := c00
  toFun :=
    { toFun := fun x => ∑' n : ℕ, (n + 1 : ℂ) * (x : H) n
      map_add' := by
        intro x y
        rw [← (summable_weight x).tsum_add (summable_weight y)]
        exact tsum_congr fun n => mul_add _ _ _
      map_smul' := by
        intro a x
        change (∑' n : ℕ, (n + 1 : ℂ) * (a * (x : H) n)) =
          a * ∑' n : ℕ, (n + 1 : ℂ) * (x : H) n
        rw [← tsum_mul_left]
        exact tsum_congr fun n => mul_left_comm _ _ _ }

private theorem single_mem (n : ℕ) (a : ℂ) :
    lp.single (E := fun _ : ℕ => ℂ) 2 n a ∈ A.domain := by
  refine (Set.finite_singleton n).subset ?_
  intro m hm
  by_contra h
  exact hm (lp.single_apply_ne _ _ _ h)

theorem dense_domain : Dense (A.domain : Set H) := by
  intro x
  apply mem_closure_of_tendsto (lp.hasSum_single (by simp) x)
  exact Eventually.of_forall fun s => A.domain.sum_mem fun i _ => single_mem i (x i)

private def test (n : ℕ) : A.domain :=
  ⟨lp.single 2 n (1 / (n + 1 : ℂ)), single_mem _ _⟩

private theorem test_image (n : ℕ) : A (test n) = 1 := by
  change (∑' m : ℕ, (m + 1 : ℂ) * (test n : H) m) = 1
  rw [tsum_eq_single n]
  · simp only [test, lp.single_apply_self, one_div]
    exact mul_inv_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n)
  · intro m h
    simp only [test, lp.single_apply_ne _ _ _ h, mul_zero]

private theorem test_limit : Tendsto (fun n => (test n : H)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [test, lp.norm_single (by norm_num : (0 : ENNReal) < 2)]
  exact tendsto_zero_iff_norm_tendsto_zero.mp tendsto_one_div_add_atTop_nhds_zero_nat

theorem no_closed_extension : ¬ ∃ B : Operator ℂ H ℂ, A ≤ B ∧ B.IsClosed := by
  rintro ⟨B, h, hc⟩
  apply (one_ne_zero : (1 : ℂ) ≠ 0)
  exact (closable_iff_sequence A).mp (hc.isClosable.leIsClosable h) test 1 test_limit
    (by simp only [test_image]; exact tendsto_const_nhds)

theorem adjoint_domain : A.adjoint.domain = ⊥ := by
  apply eq_bot_iff.mpr
  intro y hy
  obtain ⟨C, _, hb⟩ := (adjoint_domain_iff_bound A dense_domain y).mp hy
  have ht := (tendsto_zero_iff_norm_tendsto_zero.mp test_limit).const_mul C
  rw [mul_zero] at ht
  have h : ‖inner ℂ y (1 : ℂ)‖ ≤ 0 := by
    apply ge_of_tendsto ht
    exact Eventually.of_forall fun n => by simpa only [test_image] using hb (test n)
  simpa [Submodule.mem_bot, RCLike.inner_apply] using h

theorem denseOperatorExample : exampleStatement :=
  ⟨A, fun _ => Iff.rfl, fun _ => rfl, dense_domain, no_closed_extension, adjoint_domain⟩

end
end FourVolumeAnalysis.AN09.WeightedSum
