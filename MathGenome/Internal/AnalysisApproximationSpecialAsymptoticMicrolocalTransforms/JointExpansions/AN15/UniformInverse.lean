import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.UniformInverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Metric Set Filter
open scoped ContDiff NNReal Topology
namespace JointExpansions.AN15
noncomputable section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

private lemma equivNear [CompleteSpace E] (A : E →L[ℝ] E)
    (h : ‖A - ContinuousLinearMap.id ℝ E‖ ≤ 1/2) :
    ∃ e : E ≃L[ℝ] E, A = e.toContinuousLinearMap := by
  have ht : ‖1 - A‖ < 1 := by
    rw [norm_sub_rev]
    exact lt_of_le_of_lt h (by norm_num)
  have hu := isUnit_one_sub_of_norm_lt_one ht
  rw [sub_sub_cancel] at hu
  obtain ⟨u, rfl⟩ := hu
  exact ⟨ContinuousLinearEquiv.ofUnit u, rfl⟩

private lemma single [CompleteSpace E] {b : ℝ} (hb : 0 < b) (Y : E → E)
    (hz : Y 0 = 0) (hs : ∀ x ∈ closedBall (0 : E) b, ContDiffAt ℝ ∞ Y x)
    (hd : ∀ x ∈ closedBall (0 : E) b, ‖fderiv ℝ Y x - ContinuousLinearMap.id ℝ E‖ ≤ 1/2) :
    InjOn Y (closedBall 0 b) ∧ ∃ Z : E → E, ∀ y ∈ ball (0 : E) (b/2),
      Z y ∈ ball (0 : E) b ∧ Y (Z y) = y ∧ ContDiffAt ℝ ∞ Z y ∧
      ‖fderiv ℝ Z y‖ ≤ 2 ∧ fderiv ℝ Z y = (fderiv ℝ Y (Z y)).inverse := by
  let I := ContinuousLinearEquiv.refl ℝ E
  have ha : ApproximatesLinearOn Y I.toContinuousLinearMap (closedBall 0 b) (1/2) := by
    intro x hx y hy
    simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    exact
      (convex_closedBall (0 : E) b).norm_image_sub_le_of_norm_fderiv_le'
        (fun z hz => (hs z hz).differentiableAt (by simp)) hd hy hx
  have hc : Subsingleton E ∨ (1/2 : ℝ≥0) < ‖I.symm.toContinuousLinearMap‖₊⁻¹ := by
    cases subsingleton_or_nontrivial E with
    | inl h => exact Or.inl h
    | inr h =>
      right
      change (1/2 : ℝ≥0) < ‖ContinuousLinearMap.id ℝ E‖₊⁻¹
      norm_num
  refine ⟨ha.injOn hc, ?_⟩
  have ho := ha.mono_set (ball_subset_closedBall (x := (0 : E)) (ε := b))
  let P := ho.toOpenPartialHomeomorph Y _ hc isOpen_ball
  refine ⟨P.symm, fun y hy => ?_⟩
  have ht : y ∈ P.target := by
    cases subsingleton_or_nontrivial E with
    | inl h =>
      rw [Subsingleton.elim y (P 0)]
      exact P.map_source (mem_ball_self hb)
    | inr h =>
      have hy' := mem_ball.mp hy
      apply ho.closedBall_subset_target hc isOpen_ball (b := 0) (ε := 2 * dist y 0)
        (by positivity) (closedBall_subset_ball (by linarith))
      rw [hz, mem_closedBall]
      have hn : ‖I.symm.toContinuousLinearMap‖₊ = 1 := by
        change ‖ContinuousLinearMap.id ℝ E‖₊ = 1
        simp
      rw [hn]
      norm_num
      linarith
  have hx : P.symm y ∈ ball (0 : E) b := P.map_target ht
  have hx' := ball_subset_closedBall hx
  obtain ⟨e, he⟩ := equivNear _ (hd _ hx')
  have hf : HasFDerivAt P e.toContinuousLinearMap (P.symm y) := by
    rw [← he]
    exact ((hs _ hx').differentiableAt (by simp)).hasFDerivAt
  refine ⟨hx, P.right_inv ht, P.contDiffAt_symm ht hf (hs _ hx'), ?_, ?_⟩
  · rw [(P.hasFDerivAt_symm ht hf).fderiv]
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro v
    have h := hd _ hx'
    rw [he] at h
    have hl := (e.toContinuousLinearMap - ContinuousLinearMap.id ℝ E).le_of_opNorm_le h (e.symm v)
    simp only [sub_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.id_apply, ContinuousLinearEquiv.apply_symm_apply] at hl
    change ‖e.symm v‖ ≤ 2 * ‖v‖
    linarith [norm_sub_norm_le v (e.symm v), norm_sub_norm_le (e.symm v) v,
      norm_sub_rev v (e.symm v)]
  · rw [(P.hasFDerivAt_symm ht hf).fderiv, he, ContinuousLinearMap.inverse_equiv]

private lemma pointComp {f : E → F} {g : F → G} {x : E} {n : ℕ} {C D : ℝ}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g (f x))
    (hC : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hD : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ ≤ D) (hd : 1 ≤ D) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ n.factorial * C * D^n := by
  obtain ⟨u, hu, gu⟩ := hg.contDiffOn (m := n) (by simp) (by simp)
  obtain ⟨v, hv, fv⟩ := hf.contDiffOn (m := n) (by simp) (by simp)
  obtain ⟨t, tu, ot, ht⟩ := _root_.mem_nhds_iff.mp hu
  obtain ⟨s, sv, os, hx⟩ := _root_.mem_nhds_iff.mp
    (inter_mem hv (hf.continuousAt (ot.mem_nhds ht)))
  rw [← iteratedFDerivWithin_of_isOpen n os hx]
  apply norm_iteratedFDerivWithin_comp_le (gu.mono tu)
    (fv.mono (sv.trans inter_subset_left)) le_rfl ot.uniqueDiffOn os.uniqueDiffOn
    (fun _ h => (sv h).2) hx
  · intro i hi
    rw [iteratedFDerivWithin_of_isOpen i ot ht]
    exact hC i hi
  · intro i hi hin
    rw [iteratedFDerivWithin_of_isOpen i os hx]
    exact (hD i hin).trans (by simpa using pow_le_pow_right₀ hd hi)

private lemma collectBounds {α : Type} (a : ℕ → α → ℝ) (n : ℕ)
    (h : ∀ k ≤ n, ∃ C, ∀ x, a k x ≤ C) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k ≤ n, ∀ x, a k x ≤ C := by
  induction n with
  | zero =>
    obtain ⟨C, hc⟩ := h 0 le_rfl
    refine ⟨max 1 C, le_max_left _ _, ?_⟩
    intro k hk x
    rw [Nat.eq_zero_of_le_zero hk]
    exact (hc x).trans (le_max_right _ _)
  | succ n ih =>
    obtain ⟨C, hc, ac⟩ := ih (fun k hk => h k (by omega))
    obtain ⟨D, ad⟩ := h (n+1) le_rfl
    refine ⟨max C D, hc.trans (le_max_left _ _), ?_⟩
    intro k hk x
    rcases Nat.eq_or_lt_of_le hk with rfl | hl
    · exact (ad x).trans (le_max_right _ _)
    · exact (ac k (by omega) x).trans (le_max_left _ _)

private lemma familyComp {α : Type} (f : α → E → F) (g : α → F → G) (x : α → E)
    (hf : ∀ j, ContDiffAt ℝ ∞ (f j) (x j))
    (hg : ∀ j, ContDiffAt ℝ ∞ (g j) (f j (x j))) (n : ℕ)
    (bf : ∀ k ≤ n, ∃ C : ℝ, ∀ j, ‖iteratedFDeriv ℝ k (f j) (x j)‖ ≤ C)
    (bg : ∀ k ≤ n, ∃ C : ℝ, ∀ j, ‖iteratedFDeriv ℝ k (g j) (f j (x j))‖ ≤ C) :
    ∃ C : ℝ, ∀ j, ‖iteratedFDeriv ℝ n (g j ∘ f j) (x j)‖ ≤ C := by
  obtain ⟨D, hd, bd⟩ := collectBounds _ n bf
  obtain ⟨C, _, bc⟩ := collectBounds _ n bg
  exact ⟨_, fun j => pointComp (hf j) (hg j) (fun i h => bc i h j)
    (fun i h => bd i h j) hd⟩

private lemma higher [FiniteDimensional ℝ E] [CompleteSpace E] {α : Type}
    (Z Y : α → E → E) (x : α → E) (hz : ∀ j, ContDiffAt ℝ ∞ (Z j) (x j))
    (hy : ∀ j, ContDiffAt ℝ ∞ (Y j) (Z j (x j)))
    (hd : ∀ j, ‖fderiv ℝ (Y j) (Z j (x j)) - ContinuousLinearMap.id ℝ E‖ ≤ 1/2)
    (he : ∀ j, fderiv ℝ (Z j) =ᶠ[𝓝 (x j)]
      ContinuousLinearMap.inverse ∘ (fderiv ℝ (Y j) ∘ Z j))
    (bz : ∃ C : ℝ, ∀ j, ‖Z j (x j)‖ ≤ C)
    (by' : ∀ n : ℕ, 0 < n → ∃ C : ℝ, ∀ j, ‖iteratedFDeriv ℝ n (Y j) (Z j (x j))‖ ≤ C)
    (n : ℕ) : ∃ C : ℝ, ∀ j, ‖iteratedFDeriv ℝ n (Z j) (x j)‖ ≤ C := by
  let K := closedBall (ContinuousLinearMap.id ℝ E) (1/2)
  let inv : (E →L[ℝ] E) → (E →L[ℝ] E) := ContinuousLinearMap.inverse
  have hi : ∀ A ∈ K, ContDiffAt ℝ ∞ inv A := by
    intro A hA
    obtain ⟨e, rfl⟩ := equivNear A (by simpa [K, dist_eq_norm] using hA)
    exact contDiffAt_map_inverse e
  let D := fun j => fderiv ℝ (Y j)
  have hD : ∀ j, ContDiffAt ℝ ∞ (D j) (Z j (x j)) :=
    fun j => (hy j).fderiv_right (by simp)
  have hm : ∀ j, (D j ∘ Z j) (x j) ∈ K := by
    intro j
    simpa [K, D, dist_eq_norm] using hd j
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [norm_iteratedFDeriv_zero] using bz
    | succ m =>
      have bd : ∀ k ≤ m, ∃ C : ℝ, ∀ j, ‖iteratedFDeriv ℝ k (D j ∘ Z j) (x j)‖ ≤ C := by
        intro k hk
        apply familyComp Z D x hz hD k (fun i hi => ih i (by omega))
        intro i _
        simpa only [D, norm_iteratedFDeriv_fderiv] using by' (i+1) (by omega)
      have bi : ∀ k ≤ m, ∃ C : ℝ, ∀ j,
          ‖iteratedFDeriv ℝ k inv ((D j ∘ Z j) (x j))‖ ≤ C := by
        intro k _
        have hc : ContinuousOn (iteratedFDeriv ℝ k inv) K :=
          fun A hA => ((hi A hA).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
        obtain ⟨C, hC⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hc
        exact ⟨C, fun j => hC _ (hm j)⟩
      obtain ⟨C, hC⟩ := familyComp (fun j => D j ∘ Z j) (fun _ => inv) x
        (fun j => (hD j).comp _ (hz j)) (fun j => hi _ (hm j)) m bd bi
      refine ⟨C, fun j => ?_⟩
      rw [← norm_iteratedFDeriv_fderiv, ((he j).iteratedFDeriv (𝕜 := ℝ) m).eq_of_nhds]
      exact hC j

theorem uniformInverse : UniformInverseSpec := by
  intro d ι b hb V Y h0 hs hd
  have h := fun i => single hb (Y i) (h0 i) (hs i) (hd i)
  choose Z hZ using fun i => (h i).2
  refine ⟨fun i => (h i).1, Z, ?_, ?_⟩
  · intro i y hy
    obtain ⟨hx, he, hc, hn, _⟩ := hZ i y hy
    exact ⟨hx, he, hc, hn⟩
  intro hB n
  let J := ι × ↥(ball (0 : V) (b/2))
  have hx (j : J) : Z j.1 j.2 ∈ closedBall (0 : V) b :=
    ball_subset_closedBall (hZ j.1 _ j.2.property).1
  suffices ∃ C : ℝ, ∀ j : J, ‖iteratedFDeriv ℝ n (Z j.1) j.2.val‖ ≤ C by
    obtain ⟨C, hc⟩ := this
    exact ⟨C, fun i y hy => hc (i, ⟨y, hy⟩)⟩
  apply higher (fun j : J => Z j.1) (fun j => Y j.1) (fun j => j.2.val)
    (fun j => (hZ j.1 _ j.2.property).2.2.1) (fun j => hs _ _ (hx j))
    (fun j => hd _ _ (hx j))
  · intro j
    filter_upwards [isOpen_ball.mem_nhds j.2.property] with y hy
    exact (hZ j.1 y hy).2.2.2.2
  · exact ⟨b, fun j => by simpa using hx j⟩
  · intro k hk
    obtain ⟨C, hc⟩ := hB k hk
    exact ⟨C, fun j => hc _ _ (hx j)⟩

end
end JointExpansions.AN15
