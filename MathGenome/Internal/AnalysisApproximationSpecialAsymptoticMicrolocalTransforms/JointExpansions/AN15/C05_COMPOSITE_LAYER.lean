import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C05_COMPOSITE_LAYER
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C05_COMPARISON
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.OuterLayer
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.LayerResidual
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointExpansions.AN15
open Set InnerLayer LayerResidual
open private op_linear from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C05_COMPARISON
local notation "J" => Icc (0 : ℝ) 1
private lemma udJ : UniqueDiffOn ℝ J := uniqueDiffOn_Icc zero_lt_one

private lemma opAdd (ε : ℝ) (a b : ℝ → ℝ) {u v : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u J) (hv : ContDiffOn ℝ 2 v J) {x : ℝ} (hx : x ∈ J) :
    scalarOp ε a b (fun t => u t + v t) x =
      scalarOp ε a b u x + scalarOp ε a b v x := by
  simpa using op_linear ε a b hu hv (-1) x hx

private lemma opEval (ε : ℝ) (a b u p q : ℝ → ℝ)
    (h : ∀ t, HasDerivAt u (p t) t) (k : ∀ t, HasDerivAt p (q t) t)
    {x : ℝ} (hx : x ∈ J) :
    scalarOp ε a b u x = ε * q x + a x * p x + b x * u x := by
  have d : EqOn (derivWithin u J) p J :=
    fun t ht => (h t).hasDerivWithinAt.derivWithin (udJ t ht)
  unfold scalarOp
  rw [((k x).hasDerivWithinAt.congr_of_mem d hx).derivWithin (udJ x hx), d hx]

private lemma smoothLayer (a b : ℝ → ℝ) (d : ℕ → ℝ) (N : ℕ) (ε : ℝ) :
    ContDiff ℝ 2 (layerSum a b d N ε) := by
  unfold layerSum
  apply ContDiff.sum
  intro i _
  have hp : ContDiff ℝ 2 (fun x => (poly a b d i).eval x) := by
    simpa using (poly a b d i).contDiff_aeval (𝕜 := ℝ) 2
  have hs : ContDiff ℝ 2 (fun x : ℝ => x / ε) := contDiff_id.div_const _
  exact contDiff_const.mul (((contDiff_const.mul hs).exp).mul (hp.comp hs))

private lemma tailBound {κ ε : ℝ} (hk : 0 < κ) (he : 0 < ε) (n : ℕ) :
    Real.exp (-κ * (1/ε)) ≤ (n.factorial : ℝ) / κ^n * ε^n := by
  rw [neg_mul, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have h := Real.pow_div_factorial_le_exp (κ * (1/ε)) (by positivity) n
  rw [mul_one_div, div_pow] at h
  rw [mul_one_div]
  calc
    1 = (n.factorial : ℝ) / κ^n * ε^n * (κ^n / ε^n / n.factorial) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

private def weight (κ ε : ℝ) (x : ℝ) := Real.exp (-κ * (x/ε))

private lemma barrier (N : ℕ) (a b : ℝ → ℝ) {A κ ε C : ℝ}
    (hk : 0 < κ) (he : 0 < ε) (hc : 0 < C)
    (ha : ∀ x ∈ J, A ≤ a x) (hb : ∀ x ∈ J, b x ≤ 0) :
    let w := fun x => C * ε^(N+1) * (2 - x + weight κ ε x)
    ContDiffOn ℝ 2 w J ∧
    (∀ x ∈ J, C * ε^(N+1) ≤ w x ∧ w x ≤ 3*C * ε^(N+1)) ∧
    ∀ x ∈ J, C*A * ε^(N+1) + C*(κ*(A-κ)) * (ε^N * weight κ ε x) ≤
      -scalarOp ε a b w x := by
  intro w
  have bounds (x) (hx : x ∈ J) :
      C * ε^(N+1) ≤ w x ∧ w x ≤ 3*C * ε^(N+1) := by
    have h0 := hx.1
    have h1 := hx.2
    have ht : weight κ ε x ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) (by positivity))
    have hp : 0 < weight κ ε x := Real.exp_pos _
    unfold w
    constructor
    · exact le_mul_of_one_le_right (by positivity) (by linarith)
    · convert mul_le_mul_of_nonneg_left (show 2-x+weight κ ε x ≤ 3 by linarith)
        (show 0 ≤ C * ε^(N+1) by positivity) using 1
      ring
  refine ⟨?_, bounds, ?_⟩
  · have hw : ContDiff ℝ 2 (weight κ ε) :=
      (contDiff_const.mul (contDiff_id.div_const ε)).exp
    exact (contDiff_const.mul ((contDiff_const.sub contDiff_id).add hw)).contDiffOn
  intro x hx
  let r := -κ * (1/ε)
  have dw (t : ℝ) : HasDerivAt (weight κ ε) (weight κ ε t * r) t :=
    (((hasDerivAt_id' t).div_const ε).const_mul (-κ)).exp
  let p := fun t => C * ε^(N+1) * (-1 + weight κ ε t * r)
  let q := fun t => C * ε^(N+1) * (weight κ ε t * r * r)
  have h (t) : HasDerivAt w (p t) t :=
    (((hasDerivAt_id' t).const_sub 2).add (dw t)).const_mul _
  have k (t) : HasDerivAt p (q t) t :=
    (((dw t).mul_const r).const_add (-1)).const_mul _
  rw [opEval ε a b w p q h k hx]
  have hp : 0 < weight κ ε x := Real.exp_pos _
  have hb' := mul_nonpos_of_nonpos_of_nonneg (hb x hx)
    (le_trans (by positivity) (bounds x hx).1)
  calc
    _ ≤ C*a x * ε^(N+1) + C*(κ*(a x-κ)) * (ε^N * weight κ ε x) := by
      gcongr
      · exact ha x hx
      · exact ha x hx
    _ = -(ε * q x + a x * p x) := by
      unfold q p r
      rw [pow_succ]
      field_simp
      ring
    _ ≤ _ := neg_le_neg (add_le_of_nonpos_right hb')

private lemma comparisonData {A ε : ℝ} {a b : ℝ → ℝ} (he : 0 < ε)
    (hA : 0 < A)
    (ha : ∀ x ∈ J, A ≤ a x) (hb : ∀ x ∈ J, b x ≤ 0) :
    ∃ ψ : ℝ → ℝ, ContDiffOn ℝ 2 ψ J ∧ (∀ x ∈ J, 0 < ψ x) ∧
      (∀ x ∈ J, scalarOp ε a b ψ x < 0) := by
  have pos (x) (hx : x ∈ J) : 0 < 2 - x := by linarith [hx.2]
  refine ⟨fun x => 2-x, contDiffOn_const.sub contDiffOn_id, pos, ?_⟩
  intro x hx
  rw [opEval ε a b _ (fun _ => -1) (fun _ => 0)
    (fun t => (hasDerivAt_id' t).const_sub 2) (fun t => hasDerivAt_const t _) hx]
  linarith [ha x hx, mul_nonpos_of_nonpos_of_nonneg (hb x hx) (pos x hx).le]

set_option maxHeartbeats 1000000 in
theorem compositeLayer : CompositeLayerSpec := by
  intro N a b f A α β ca cb cf hA ha hb
  obtain ⟨v, hv, hβ, h0, hj, hout⟩ := outerLayer N a b f A β ca cb cf hA ha hb
  let d := fun j : ℕ => (if j = 0 then α else 0) - v j 0
  let U := fun j => profile (a 0) (poly a b d j)
  have a0 := ha 0 (left_mem_Icc.mpr zero_le_one)
  obtain ⟨lead, init, _⟩ := layer_correct a b d (hA.trans_le a0)
  refine ⟨v, hv, hβ, h0, hj, lead, ?_, ?_⟩
  · intro j _
    simpa [d] using init (j+1)
  have hv2 (j) (h : j ≤ N) : ContDiffOn ℝ 2 (v j) J := by
    apply (hv j h).of_le
    exact_mod_cast (show 2 ≤ N+2-j by omega)
  have h1 : ContDiffOn ℝ 1 (derivWithin (v N) J) J :=
    (hv2 N le_rfl).derivWithin udJ (by norm_num)
  have h2 : ContDiffOn ℝ 0 (derivWithin (derivWithin (v N) J) J) J :=
    h1.derivWithin udJ (by norm_num)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn h2.continuousOn
  let κ := A/3
  have hk : 0 < κ := by unfold κ; positivity
  have kl : κ < A := by unfold κ; linarith
  obtain ⟨B, hB, hres⟩ := LayerResidual.residual N a b d κ ca cb hk (kl.trans_le a0)
  let T := ((N+1).factorial : ℝ) / κ^(N+1)
  let C := max (B*T) (max (M/A) (B/(κ*(A-κ))))
  have ct : B*T ≤ C := le_max_left _ _
  have hc : 0 < C := lt_of_lt_of_le (by unfold T; positivity) ct
  have cm : M ≤ C*A := (div_le_iff₀ hA).mp ((le_max_left _ _).trans (le_max_right _ _))
  have cn : B ≤ C*(κ*(A-κ)) :=
    (div_le_iff₀ (mul_pos hk (sub_pos.mpr kl))).mp ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨3*C, by positivity, ?_⟩
  intro ε he he1 V
  let u := layerSum a b d N ε
  let g := fun x => ∑ j ∈ Finset.range (N+1), ε^j * v j x
  have splitV : V = fun x => g x + u x := by
    funext x
    simp only [V, g, u, layerSum, U, d, mul_add, Finset.sum_add_distrib]
  have left : V 0 = α := by
    have hz (j) : U j 0 = d j := init j
    change (∑ j ∈ Finset.range (N+1), ε^j * (v j 0 + U j (0/ε))) = α
    simp only [zero_div, hz, d, add_sub_cancel]
    simp
  have right : g 1 = β := by
    unfold g
    rw [Finset.sum_eq_single_of_mem 0 (by simp)]
    · simp [hβ]
    intro j hm hn
    cases j with
    | zero => contradiction
    | succ j =>
      have lt := Finset.mem_range.mp hm
      rw [(hj j (by omega)).1, mul_zero]
  obtain ⟨hr, ht⟩ := hres ε he he1
  have endpt : |V 1 - β| ≤ C * ε^(N+1) := by
    rw [splitV]
    simp only [right, add_sub_cancel_left]
    exact ht.trans ((mul_le_mul_of_nonneg_left (tailBound hk he (N+1)) hB.le).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ct (by positivity)))
  refine ⟨left, endpt.trans (by gcongr; linarith), ?_⟩
  obtain ⟨ψ, cψ, pψ, nψ⟩ := comparisonData he hA ha hb
  obtain ⟨solve, compare⟩ := scalarComparison.2 ε a b ψ he ca.continuousOn cb.continuousOn hb cψ pψ nψ
  obtain ⟨y, cy, eq, yl, yr, uniq⟩ := solve f cf.continuousOn α β
  refine ⟨y, cy, eq, yl, yr, uniq, ?_⟩
  have cg : ContDiffOn ℝ 2 g J := by
    unfold g
    apply ContDiffOn.sum
    intro j hm
    exact contDiffOn_const.mul (hv2 j (Nat.le_of_lt_succ (Finset.mem_range.mp hm)))
  have cu : ContDiff ℝ 2 u := smoothLayer a b d N ε
  have cv : ContDiffOn ℝ 2 V J := splitV.symm ▸ cg.add cu.contDiffOn
  let w := fun x => C * ε^(N+1) * (2 - x + weight κ ε x)
  obtain ⟨cw, bounds, lower⟩ := barrier N a b hk he hc ha hb
  have pw (x) (hx : x ∈ J) : 0 ≤ w x := le_trans (by positivity) (bounds x hx).1
  have interior (x) (hx : x ∈ J) : |scalarOp ε a b V x - f x| ≤ -scalarOp ε a b w x := by
    rw [splitV, opAdd ε a b cg cu.contDiffOn hx, add_sub_right_comm]
    apply (abs_add_le _ _).trans
    apply le_trans _ (lower x hx)
    apply add_le_add
    · have ho : scalarOp ε a b g x - f x = ε^(N+1) * derivWithin (derivWithin (v N) J) J x :=
        hout ε he he1 x hx
      rw [ho, abs_mul, abs_of_pos (pow_pos he _), mul_comm]
      have hm := hM x hx
      rw [Real.norm_eq_abs] at hm
      exact mul_le_mul_of_nonneg_right (hm.trans cm) (by positivity)
    · rw [opEval ε a b u (deriv u) (deriv (deriv u))
        (fun t => (cu.differentiable (by norm_num) t).hasDerivAt)
        (fun t => (cu.differentiable_deriv_two t).hasDerivAt) hx]
      apply (hr x hx).trans
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right cn (mul_nonneg (pow_nonneg he.le _) (Real.exp_pos _).le)
  have bl : |V 0 - y 0| ≤ w 0 := by
    rw [left, yl, sub_self, abs_zero]
    exact pw 0 (left_mem_Icc.mpr zero_le_one)
  have br : |V 1 - y 1| ≤ w 1 := by
    rw [yr]
    exact endpt.trans (bounds 1 (right_mem_Icc.mpr zero_le_one)).1
  intro x hx
  rw [abs_sub_comm]
  exact (compare f y V w cy eq cv cw pw interior bl br x hx).trans (bounds x hx).2

end JointExpansions.AN15
