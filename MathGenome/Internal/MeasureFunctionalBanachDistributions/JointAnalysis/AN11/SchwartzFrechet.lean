import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.Schwartz
import MathGenome.Internal.FourierSobolev.P102.U3.SchwartzFourier
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Batteries.Tactic.OpenPrivate
noncomputable section
open Filter Topology TopologicalSpace SchwartzMap
open scoped ContDiff
namespace JointAnalysis.AN11.Schwartz

section Limits
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private theorem uniformLimit {u : ℕ → SchwartzMap E F} (hu : CauchySeq u) :
    ∃ g : E → F, TendstoUniformly (fun i => ⇑(u i)) g atTop := by
  obtain ⟨g,hg⟩ := cauchySeq_tendsto_of_complete
    ((toBoundedContinuousFunctionCLM ℝ E F).uniformContinuous.comp_cauchySeq hu)
  exact ⟨g, BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hg⟩

private theorem limitJets (n : ℕ) {u : ℕ → SchwartzMap E F} (hu : CauchySeq u)
    {g : E → F} (hg : TendstoUniformly (fun i => ⇑(u i)) g atTop) :
    ContDiff ℝ n g ∧ ∀ x, Tendsto (fun i => iteratedFDeriv ℝ n (u i) x)
      atTop (𝓝 (iteratedFDeriv ℝ n g x)) := by
  induction n generalizing F with
  | zero =>
    refine ⟨by simpa using hg.continuous (Frequently.of_forall fun i => (u i).continuous), ?_⟩
    intro x
    exact ((continuousMultilinearCurryFin0 ℝ E F).symm.continuous.tendsto _).comp
      (hg.tendsto_at x)
  | succ n ih =>
    have hd := (fderivCLM ℝ E F).uniformContinuous.comp_cauchySeq hu
    obtain ⟨g',hg'⟩ := uniformLimit hd
    have h : ∀ x, HasFDerivAt g (g' x) x :=
      hasFDerivAt_of_tendstoUniformly hg'
        (fun i x => ((u i).differentiable x).hasFDerivAt) hg.tendsto_at
    have he : fderiv ℝ g = g' := funext fun x => (h x).fderiv
    subst g'
    obtain ⟨hs, ht⟩ := ih hd hg'
    constructor
    · rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
      exact ⟨fun x => (h x).differentiableAt, by simp, hs⟩
    · intro x
      simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
      exact ((continuousMultilinearCurryRightEquiv' ℝ n E F).symm.continuous.tendsto _).comp
        (ht x)

private theorem countGen (d : ℕ) : (uniformity (Space d)).IsCountablyGenerated := by
  rw [uniformity_eq_comap_nhds_zero]
  infer_instance

omit [CompleteSpace F] in
private theorem jetSub (n : ℕ) (a b : SchwartzMap E F) (x : E) :
    iteratedFDeriv ℝ n (a - b : SchwartzMap E F) x =
    iteratedFDeriv ℝ n a x - iteratedFDeriv ℝ n b x := by
  exact iteratedFDeriv_sub_apply (i := n) (a.smooth n).contDiffAt (b.smooth n).contDiffAt

private theorem weightedTail {u : ℕ → SchwartzMap E F} (hu : CauchySeq u)
    {g : E → F} (hg : TendstoUniformly (fun i => ⇑(u i)) g atTop)
    (k n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ i ≥ N, ∀ x : E,
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (u i) x - iteratedFDeriv ℝ n g x‖ ≤ ε := by
  have ht := (limitJets n hu hg).2
  rw [cauchySeq_iff_tendsto, uniformity_eq_comap_nhds_zero, tendsto_comap_iff] at hu
  obtain ⟨⟨a,b⟩, h⟩ := ((schwartz_withSeminorms ℝ E F).tendsto_nhds_atTop _ _).mp hu (k,n) ε hε
  refine ⟨max a b, fun i hi x => ?_⟩
  apply le_of_tendsto ((tendsto_const_nhds.sub (ht x)).norm.const_mul (‖x‖ ^ k))
  filter_upwards [eventually_ge_atTop a] with j hj
  have bound := h (j,i) ⟨hj,(le_max_right _ _).trans hi⟩
  rw [sub_zero] at bound
  rw [← jetSub]
  exact (le_seminorm ℝ k n (u i - u j) x).trans bound.le

private theorem schwartzComplete (d : ℕ) : CompleteSpace (Space d) := by
  have := countGen d
  apply UniformSpace.complete_of_cauchySeq_tendsto
  intro u hu
  obtain ⟨g,hg⟩ := uniformLimit hu
  have hs : ContDiff ℝ ∞ g := contDiff_infty.mpr fun n => (limitJets n hu hg).1
  have decay : ∀ k n : ℕ, ∃ C : ℝ, ∀ x, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n g x‖ ≤ C := by
    intro k n
    obtain ⟨N,hN⟩ := weightedTail hu hg k n zero_lt_one
    refine ⟨SchwartzMap.seminorm ℝ k n (u N) + 1, fun x => ?_⟩
    have h := hN N le_rfl x
    rw [norm_sub_rev] at h
    exact (mul_le_mul_of_nonneg_left (norm_le_insert' _ (iteratedFDeriv ℝ n (u N) x))
      (by positivity : 0 ≤ ‖x‖ ^ k)).trans (by
        rw [mul_add]
        exact add_le_add (le_seminorm ℝ k n (u N) x) h)
  let v : Space d := ⟨g,hs,decay⟩
  refine ⟨v, ((schwartz_withSeminorms ℝ _ _).tendsto_nhds_atTop u v).mpr ?_⟩
  rintro ⟨k,n⟩ ε hε
  obtain ⟨N,hN⟩ := weightedTail hu hg k n (half_pos hε)
  refine ⟨N, fun i hi => lt_of_le_of_lt (seminorm_le_bound ℝ k n (u i - v)
    (half_pos hε).le ?_) (half_lt_self hε)⟩
  intro x
  rw [jetSub]
  exact hN i hi x

end Limits

open P102.U3
open private P102.U3.seminorm_iSup_le from MathGenome.Internal.FourierSobolev.P102.U3.SchwartzFourier

theorem p_mono {d m N r S : ℕ} (hm : m ≤ r) (hN : N ≤ S) :
    p (d := d) m N ≤ p r S := by
  unfold p manuscriptSeminorm
  apply P102.U3.seminorm_iSup_le
  intro n
  apply P102.U3.seminorm_iSup_le
  intro β
  apply P102.U3.seminorm_iSup_le
  intro x
  let j : Fin (r+1) := ⟨n.val, lt_of_lt_of_le n.isLt (Nat.succ_le_succ hm)⟩
  refine le_trans ?_ (radialPoint_le_manuscript S r j β x)
  intro f
  rw [radialPoint_apply, radialPoint_apply]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by simp) hN) (norm_nonneg _)

theorem frechet (d : ℕ) :
    WithSeminorms (fun i : ℕ × ℕ => p (d := d) i.1 i.2) ∧
    LocallyConvexSpace ℝ (Space d) ∧ T2Space (Space d) ∧
    MetrizableSpace (Space d) ∧ CompleteSpace (Space d) := by
  have := countGen d
  exact ⟨(manuscript_withSeminorms d).congr_equiv (Equiv.prodComm ℕ ℕ),
    inferInstance, inferInstance, UniformSpace.metrizableSpace, schwartzComplete d⟩

theorem diagonal (d : ℕ) :
    Monotone (fun n => p (d := d) n n) ∧
    (∀ m N : ℕ, p (d := d) m N ≤ p (max m N) (max m N)) ∧
    WithSeminorms (fun n => p (d := d) n n) := by
  have h (m N : ℕ) := p_mono (d := d) (le_max_left m N) (le_max_right m N)
  refine ⟨fun _ _ h => p_mono h h, h, ?_⟩
  apply (frechet d).1.congr
  · intro n
    refine ⟨{(n,n)}, 1, ?_⟩
    simp
  · rintro ⟨m,N⟩
    refine ⟨{max m N}, 1, ?_⟩
    simpa only [Finset.sup_singleton, Seminorm.comp_id, one_smul] using h m N

end JointAnalysis.AN11.Schwartz
