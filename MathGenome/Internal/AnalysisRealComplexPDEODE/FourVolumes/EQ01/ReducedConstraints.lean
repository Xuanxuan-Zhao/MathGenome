import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.ReducedConstraints
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Forms
import Mathlib.Analysis.PSeries

noncomputable section
namespace FourVolumes.EQ01.ReducedConstraints
open Forms InnerProductSpace
open Spec (nullSpace reduced SeqSpace)
open scoped InnerProductSpace

theorem closureRange : Spec.closureRange := by
  intro V Q _ _ _ _ _ _ b
  let e := (toDual ℝ Q).toHomeomorph
  let M := b.range.comap (innerSL ℝ (E := Q)).toLinearMap
  have hM : Mᗮ = nullSpace b := by
    ext q
    rw [Submodule.mem_orthogonal]
    constructor
    · intro h
      apply ContinuousLinearMap.ext
      intro v
      obtain ⟨x,hx⟩ := e.surjective (b v)
      change toDual ℝ Q x = b v at hx
      change b v q = 0
      rw [← hx]
      exact h x ⟨v,hx.symm⟩
    · intro h x hx
      obtain ⟨v,hv⟩ := hx
      change b v = toDual ℝ Q x at hv
      change toDual ℝ Q x q = 0
      rw [← hv]
      exact DFunLike.congr_fun (show transpose b q = 0 from h) v
  apply SetLike.ext
  intro f
  obtain ⟨x,rfl⟩ := e.surjective f
  change x ∈ e ⁻¹' closure (Set.range b) ↔ _
  rw [e.preimage_closure]
  change x ∈ M.topologicalClosure ↔ _
  rw [← M.orthogonal_orthogonal_eq_closure, hM, Submodule.mem_orthogonal,
    mem_annihilator]
  exact forall_congr' fun q => forall_congr' fun _ => by rw [real_inner_comm]; rfl

theorem reduction : Spec.reduction := by
  intro V Q _ _ _ _ _ _ b hc
  let N := nullSpace b
  haveI : CompleteSpace N := (transpose b).isClosed_ker.completeSpace_coe
  have hr : b.range = annihilator N := by
    rw [show annihilator N = b.range.topologicalClosure from (closureRange b).symm]
    exact SetLike.coe_injective hc.closure_eq.symm
  refine ⟨hr, ?_, ?_⟩
  · intro f
    have hf : f.comp Nᗮ.orthogonalProjectionOnto ∈ b.range := by
      rw [hr, mem_annihilator]
      intro q hq
      rw [ContinuousLinearMap.comp_apply,
        Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero hq, map_zero]
    obtain ⟨v,hv⟩ := hf
    refine ⟨v, ContinuousLinearMap.ext fun q => ?_⟩
    change b v q = f q
    change b v = f.comp Nᗮ.orthogonalProjectionOnto at hv
    rw [hv, ContinuousLinearMap.comp_apply,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  · apply SetLike.ext
    intro v
    change reduced b v = 0 ↔ b v = 0
    constructor
    · intro hv
      apply ContinuousLinearMap.ext
      intro q
      have hq : q ∈ N ⊔ Nᗮ := by
        rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]
        trivial
      obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp hq
      have h₁ : b v u = 0 := DFunLike.congr_fun (show transpose b u = 0 from hu) v
      have h₂ : b v w = 0 := DFunLike.congr_fun hv (⟨w,hw⟩ : Nᗮ)
      rw [map_add, h₁, h₂, add_zero]
      rfl
    · intro hv
      exact ContinuousLinearMap.ext fun q => DFunLike.congr_fun hv q.val

theorem representatives : Spec.representatives := by
  intro V Q _ _ _ _ _ _ b
  let N := nullSpace b
  haveI : CompleteSpace N := (transpose b).isClosed_ker.completeSpace_coe
  exact ⟨N.quotientEquivOrthogonal, fun x => N.quotientEquivOrthogonal_symm_eq_mk x x.property⟩

private lemma div_bound (a : ℝ) (n : ℕ) :
    ‖a / ((n : ℝ) + 1)‖ ≤ ‖a‖ := by
  rw [norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]
  exact div_le_self (norm_nonneg _) (by simp)

private def diagLinear : SeqSpace →ₗ[ℝ] SeqSpace where
  toFun x := ⟨fun n => x n / ((n : ℝ) + 1),
    (lp.memℓp x).mono' (fun n => div_bound (x n) n)⟩
  map_add' x y := lp.ext <| funext fun n => add_div (x n) (y n) _
  map_smul' a x := lp.ext <| funext fun n => mul_div_assoc a (x n) _

private def diag : SeqSpace →L[ℝ] SeqSpace :=
  diagLinear.mkContinuous 1 fun x => by
    rw [one_mul]
    exact lp.norm_mono (by norm_num) fun n => div_bound (x n) n

private lemma diag_apply (x : SeqSpace) (n : ℕ) :
    diag x n = x n / ((n : ℝ) + 1) := rfl

private lemma dense_diag : DenseRange diag := by
  intro x
  apply mem_closure_of_tendsto (lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) x)
  filter_upwards with s
  change ∑ i ∈ s, lp.single 2 i (x i) ∈ diag.range
  apply Submodule.sum_mem
  intro i _
  refine ⟨lp.single 2 i (x i * ((i : ℝ) + 1)), ?_⟩
  apply lp.ext
  funext j
  change diag _ j = _
  rw [diag_apply, lp.single_apply, lp.single_apply]
  by_cases h : j = i
  · subst j
    simp [mul_div_cancel_right₀, show (i : ℝ) + 1 ≠ 0 by positivity]
  · simp [Pi.single_eq_of_ne h]

theorem diagonalExample : Spec.diagonalExample := by
  have hy : Memℓp (fun n : ℕ => 1 / ((n : ℝ) + 1)) 2 := by
    apply memℓp_gen
    simpa [norm_div, Real.norm_eq_abs, one_div, Real.inv_rpow (abs_nonneg _)] using
      (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)
  let y : SeqSpace := ⟨_,hy⟩
  have hm : y ∉ Set.range diag := by
    rintro ⟨x,hx⟩
    have h : ∀ n, x n = 1 := by
      intro n
      have he : x n / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) :=
        congrArg (fun z : SeqSpace => z n) hx
      exact (div_left_inj' (by positivity : (n : ℝ) + 1 ≠ 0)).mp he
    have hs : Summable (fun _ : ℕ => (1 : ℝ)) := by
      simpa [h] using (lp.memℓp x).summable (by norm_num)
    exact Set.infinite_univ (Set.Finite.of_summable_const zero_lt_one hs)
  refine ⟨diag,y,diag_apply,fun _ => rfl,dense_diag,hm,fun hc => hm ?_⟩
  exact hc.closure_eq ▸ (show y ∈ closure (Set.range diag) from dense_diag y)

end FourVolumes.EQ01.ReducedConstraints
