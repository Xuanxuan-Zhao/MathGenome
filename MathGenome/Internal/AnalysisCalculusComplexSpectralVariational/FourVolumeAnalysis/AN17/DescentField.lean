import Mathlib.Analysis.Calculus.ContDiff.Operations
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.DescentField
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith

open Set Filter Metric
open scoped Topology NNReal
namespace FourVolumeAnalysis.AN17
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [NormedSpace ℝ X] in
private lemma series_lip {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (f : ℕ → X → E) (hs : ∀ x, Summable (fun i => f i x))
    (hl : ∀ i x y, ‖f i x - f i y‖ ≤ (1/2 : ℝ)^i * dist x y) :
    LipschitzWith 2 (fun x => ∑' i, f i x) := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_
  rw [dist_eq_norm_sub, ← (hs x).tsum_sub (hs y)]
  have h := summable_geometric_two.mul_right (dist x y)
  have h' := Summable.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => hl i x y) h
  refine (norm_tsum_le_tsum_norm h').trans ((h'.tsum_le_tsum (fun i => hl i x y) h).trans ?_)
  rw [tsum_mul_right, tsum_geometric_two]; simp

private lemma quotient_lip (a : X → ℝ) (b : X → X)
    (ha : LocallyLipschitz a) (hb : LocallyLipschitz b) (hp : ∀ x, 0 < a x) :
    LocallyLipschitz fun x => (a x)⁻¹ • b x := by
  let g := fun p : ℝ × X => p.1⁻¹ • p.2
  have h := ha.prodMk hb
  intro x
  have hg : ContDiffAt ℝ 1 g (a x, b x) :=
    (contDiff_fst.contDiffAt.inv (hp x).ne').smul contDiff_snd.contDiffAt
  obtain ⟨K,t,ht,hg'⟩ := hg.exists_lipschitzOnWith
  obtain ⟨L,s,hs,h'⟩ := h x
  exact ⟨K * L, s ∩ (fun z => (a z,b z)) ⁻¹' t,
    inter_mem hs (h.continuous.continuousAt ht),
    hg'.comp (h'.mono inter_subset_left) (fun _ hz => hz.2)⟩

private lemma balls [TopologicalSpace.SeparableSpace X]
    (J : X → ℝ) (hJ : ContDiff ℝ 1 J) (c δ σ : ℝ) (hd : 0 < δ) (hs : 0 < σ)
    (band : ∀ x, |J x - c| ≤ 2 * δ → σ ≤ ‖fderiv ℝ J x‖) :
    ∃ (z : ℕ → X) (r : ℕ → ℝ) (v : ℕ → X),
      (∀ i, ‖v i‖ ≤ 1) ∧
      (∀ i x, dist x (z i) < r i → |J x - c| < 3 * δ / 2 ∧ σ/2 < fderiv ℝ J x (v i)) ∧
      ∀ x, |J x - c| ≤ δ → ∃ i, dist x (z i) < r i := by
  let S := {x | |J x - c| ≤ δ}
  have hc : Continuous (fun x => |J x - c|) := (hJ.continuous.sub continuous_const).abs
  have aux : ∀ z : X, ∃ (v : X) (r : ℝ), ‖v‖ ≤ 1 ∧ (z ∈ S → 0 < r) ∧
      ∀ x ∈ ball z r, |J x - c| < 3 * δ / 2 ∧ σ/2 < fderiv ℝ J x v := by
    intro z
    by_cases hz : z ∈ S
    · change |J z - c| ≤ δ at hz
      obtain ⟨u,hu,hu'⟩ := (fderiv ℝ J z).exists_lt_apply_of_lt_opNorm
        (show σ/2 < ‖fderiv ℝ J z‖ from lt_of_lt_of_le (by linarith) (band z (by linarith)))
      have ex : ∃ v, ‖v‖ ≤ 1 ∧ σ/2 < fderiv ℝ J z v := by
        rw [Real.norm_eq_abs] at hu'
        rcases lt_abs.mp hu' with h|h
        · exact ⟨u,hu.le,h⟩
        · exact ⟨-u,by simpa using hu.le,by rw [map_neg]; linarith⟩
      obtain ⟨v,hv,hv'⟩ := ex
      have ho := (isOpen_lt hc (continuous_const (y := 3*δ/2))).inter
        (isOpen_lt (continuous_const (y := σ/2))
          ((hJ.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := v))))
      obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp ho z ⟨by change |J z - c| < _; linarith,hv'⟩
      exact ⟨v,r,hv,fun _ => hr,fun _ hx => hr' hx⟩
    · exact ⟨0,0,by simp,fun h => (hz h).elim,by simp⟩
  choose v r hv hr h using aux
  have hS : IsClosed S := isClosed_le hc continuous_const
  obtain ⟨z,hz⟩ := hS.isLindelof.indexed_countable_subcover (fun x => ball x (r x))
    (fun _ => isOpen_ball) (fun x hx => mem_iUnion.mpr ⟨x,mem_ball_self (hr x hx)⟩)
  exact ⟨z,r ∘ z,v ∘ z,fun i => hv _,fun i => h _,fun x hx => mem_iUnion.mp (hz hx)⟩

omit [NormedSpace ℝ X] in
private lemma weights (z : ℕ → X) (r : ℕ → ℝ) :
    ∃ w : ℕ → X → ℝ, (∀ i x, 0 ≤ w i x) ∧
      (∀ i x, 0 < w i x ↔ dist x (z i) < r i) ∧
      (∀ x, Summable (fun i => w i x)) ∧
      ∀ i x y, ‖w i x - w i y‖ ≤ (1/2 : ℝ)^i * dist x y := by
  let b := fun i x => min (max (r i - dist x (z i)) 0) 1
  have hb : ∀ i x, 0 ≤ b i x := fun i x => le_min (le_max_right ..) zero_le_one
  have hp : ∀ i : ℕ, 0 < (1/2 : ℝ)^i := fun _ => by positivity
  refine ⟨fun i x => (1/2 : ℝ)^i * b i x,fun i x => mul_nonneg (hp i).le (hb i x),?_,?_,?_⟩
  · intro i x
    simp [b, lt_min_iff, lt_max_iff, sub_pos]
  · intro x
    exact Summable.of_nonneg_of_le (fun i => mul_nonneg (hp i).le (hb i x))
      (fun i => mul_le_of_le_one_right (hp i).le (min_le_right _ _)) summable_geometric_two
  · intro i x y
    have h : LipschitzWith 1 (fun x => r i - dist x (z i)) := by
      refine lipschitzWith_iff_dist_le_mul.mpr fun a b => ?_
      rw [Real.dist_eq, sub_sub_sub_cancel_left, NNReal.coe_one, one_mul, abs_sub_comm]
      exact abs_dist_sub_le _ _ _
    have H : LipschitzWith 1 (b i) := (h.max_const 0).min_const 1
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg (hp i).le]
    apply mul_le_mul_of_nonneg_left _ (hp i).le
    simpa only [dist_eq_norm_sub, NNReal.coe_one, one_mul] using H.dist_le_mul x y

theorem descentField [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (J : X → ℝ) (hJ : ContDiff ℝ 1 J) (c δ σ : ℝ) (hd : 0 < δ) (hs : 0 < σ)
    (band : ∀ x, |J x - c| ≤ 2 * δ → σ ≤ ‖fderiv ℝ J x‖) :
    ∃ W : X → X, LocallyLipschitz W ∧ ∀ x,
      ‖W x‖ ≤ 1 ∧ (3 * δ / 2 ≤ |J x - c| → W x = 0) ∧
      0 ≤ fderiv ℝ J x (W x) ∧ (|J x - c| ≤ δ → σ / 2 ≤ fderiv ℝ J x (W x)) := by
  obtain ⟨z,r,v,hv,hdir,hcover⟩ := balls J hJ c δ σ hd hs band
  obtain ⟨w,hw,hpos,hsum,hl⟩ := weights z r
  let F := fun i x => w i x • v i
  have hbound : ∀ i x, ‖F i x‖ ≤ w i x := by
    intro i x
    dsimp [F]
    rw [norm_smul, Real.norm_of_nonneg (hw i x)]
    exact mul_le_of_le_one_right (hw i x) (hv i)
  have hn := fun x => Summable.of_nonneg_of_le (fun i => norm_nonneg (F i x))
    (fun i => hbound i x) (hsum x)
  have hf : ∀ x, Summable (fun i => F i x) := fun x => (hn x).of_norm
  let B := fun x => ∑' i, F i x
  let S := fun x => ∑' i, w i x
  have hB : LipschitzWith 2 B := by
    apply series_lip F hf
    intro i x y
    dsimp [F]
    rw [← sub_smul, norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hv i)).trans (hl i x y)
  have hS : LipschitzWith 2 S := series_lip w hsum hl
  have h0 : ∀ x, 0 ≤ S x := fun x => tsum_nonneg (fun i => hw i x)
  -- The extra denominator term leaves the inner band unchanged.
  let A := fun x => S x + max (|J x - c| - δ) 0
  have heq : ∀ x, |J x - c| ≤ δ → A x = S x := by
    intro x hx
    simp [A,max_eq_right (sub_nonpos.mpr hx)]
  have hp : ∀ x, 0 < A x := by
    intro x
    by_cases hx : |J x - c| ≤ δ
    · rw [heq x hx]
      obtain ⟨i,hi⟩ := hcover x hx
      exact (hsum x).tsum_pos (fun j => hw j x) i ((hpos i x).mpr hi)
    · exact add_pos_of_nonneg_of_pos (h0 x)
        (lt_max_of_lt_left (sub_pos.mpr (lt_of_not_ge hx)))
  have hA : LocallyLipschitz A := by
    have h := hJ.locallyLipschitz.sub (LocallyLipschitz.const c)
    have hab : LocallyLipschitz (fun x => |J x - c|) := by
      simp only [abs_eq_max_neg]
      exact h.max h.neg
    exact hS.locallyLipschitz.add ((hab.sub (LocallyLipschitz.const δ)).max_const 0)
  refine ⟨_,quotient_lip A B hA hB.locallyLipschitz hp,?_⟩
  intro x
  have hi := inv_pos.mpr (hp x)
  have hb : S x * (σ/2) ≤ fderiv ℝ J x (B x) := by
    dsimp [B,S]
    rw [← tsum_mul_right, (fderiv ℝ J x).map_tsum (hf x)]
    refine ((hsum x).mul_right _).tsum_le_tsum (fun i => ?_) ((fderiv ℝ J x).summable (hf x))
    dsimp [F]
    rw [map_smul, smul_eq_mul]
    rcases (hw i x).eq_or_lt with h|h
    · simp [← h]
    · exact mul_le_mul_of_nonneg_left (hdir i x ((hpos i x).mp h)).2.le h.le
  refine ⟨?_,?_,?_,?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hi.le, inv_mul_le_iff₀ (hp x), mul_one]
    exact (norm_tsum_le_tsum_norm (hn x)).trans
      (((hn x).tsum_le_tsum (fun i => hbound i x) (hsum x)).trans
        (le_add_of_nonneg_right (le_max_right _ _)))
  · intro hx
    have hz : B x = 0 := by
      unfold B
      suffices h : (fun i => F i x) = (fun _ : ℕ => (0 : X)) by rw [h]; simp
      funext i
      have h : w i x = 0 := (hw i x).eq_of_not_lt
        (fun h => (hdir i x ((hpos i x).mp h)).1.not_ge hx) |>.symm
      simp [F,h]
    rw [hz,smul_zero]
  · rw [map_smul, smul_eq_mul]
    exact mul_nonneg hi.le ((mul_nonneg (h0 x) (half_pos hs).le).trans hb)
  · intro hx
    rw [map_smul, smul_eq_mul, le_inv_mul_iff₀ (hp x), heq x hx]
    exact hb

end FourVolumeAnalysis.AN17
