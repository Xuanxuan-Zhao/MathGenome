import Mathlib.Tactic.Module
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.InteriorLp
import MathGenome.Internal.LinearPDE.P201.Elliptic.LocalW2p
import Mathlib.Topology.MetricSpace.Contracting
import MathGenome.Internal.LinearPDE.P201.Heat.DistributionRegularity

noncomputable section
open MeasureTheory Set P201Specs P201Specs.Elliptic.LocalW2p
open P201Specs.Elliptic.WholeSpaceW2p
open scoped ENNReal ContDiff
namespace IndexGeometry.GEO12.InteriorLp

variable {n r : ℕ} {Ω V U : Domain n}

theorem flatEstimate (hn : 1 ≤ n) (p : ℝ) (hp : 1 < p)
    (hVU : RelativelyCompactIn V U) (hUΩ : RelativelyCompactIn U Ω) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
      simpa using ENNReal.ofReal_le_ofReal hp.le⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u f : Data n r),
      (∀ k, LocallyMemLp Ω (ENNReal.ofReal p) (u k)) →
      (∀ k, LocallyMemLp Ω (ENNReal.ofReal p) (f k)) →
      (∀ k, -distributionLaplacian (regularDistribution Ω (u k)) =
        regularDistribution Ω (f k)) →
      Estimate V U (ENNReal.ofReal p) C u f := by
  obtain ⟨C, hC, h⟩ := P201.Elliptic.LocalW2p.interiorEstimate n hn p hp Ω V U hVU hUΩ
  refine ⟨C, hC, ?_⟩
  intro u f hu hf he
  choose w hw hb using fun k => h _ _ (hu k) (hf k) (he k)
  refine ⟨w, hw, ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => hb i

/-- Successive gap halving, expressed by taking the supremum of the
distance-weighted quantities. The initial bound M can depend on the solution. -/
theorem absorbGaps {H : ℝ → ℝ} {a b A M : ℝ} (hab : a < b)
    (hM : 0 ≤ M) (hb : ∀ t ∈ Ico a b, H t ≤ M)
    (step : ∀ t ∈ Ico a b, ∀ s ∈ Ioo t b,
      H t ≤ A / (s-t)^2 + H s / 8) :
    H a ≤ 8 * A / (b-a)^2 := by
  let F := fun t => (b-t)^2 * H t
  let S := F '' Ico a b
  have bd : BddAbove S := by
    refine ⟨(b-a)^2 * M, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact (mul_le_mul_of_nonneg_left (hb t ht) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr ht.2.le)
        (sub_le_sub_left ht.1 b) 2) hM)
  have ha : F a ∈ S := mem_image_of_mem F (left_mem_Ico.mpr hab)
  have aux : sSup S ≤ 4 * A + sSup S / 2 := by
    apply csSup_le ⟨_, ha⟩
    rintro _ ⟨t, ht, rfl⟩
    let s := (t+b)/2
    have ht' := ht.2
    have hts : t < s := by unfold s; linarith
    have hsb : s < b := by unfold s; linarith
    have hs : F s ≤ sSup S := le_csSup bd (mem_image_of_mem F
      (show s ∈ Ico a b from ⟨ht.1.trans hts.le, hsb⟩))
    have h := (le_div_iff₀ (pow_pos (sub_pos.mpr hts) 2)).mp
      (sub_le_iff_le_add.mpr (step t ht s ⟨hts, hsb⟩))
    unfold F at hs ⊢
    unfold s at hs h
    linarith
  apply (le_div_iff₀ (pow_pos (sub_pos.mpr hab) 2)).mpr
  rw [mul_comm]
  exact (le_csSup bd ha).trans (by linarith)

def principalError (e : Fin n → Fin n → Space n → ℝ) (u : Space n → ℝ) :=
  ∑ i, ∑ j, e i j * HessianEntry u i j

theorem principalError_bound {q : ℝ≥0∞} (hq : 1 ≤ q) {δ : ℝ} (hd : 0 ≤ δ)
    (e : Fin n → Fin n → Space n → ℝ)
    (hm : ∀ i j, AEStronglyMeasurable (e i j) volume)
    (he : ∀ i j x, ‖e i j x‖ ≤ δ)
    (u : Space n → ℝ) (hu : ∀ i j, MemLp (HessianEntry u i j) q volume) :
    MemLp (principalError e u) q volume ∧
    lpNorm (principalError e u) q volume ≤ δ * hessianLpNorm q u := by
  let v := fun i j => e i j * HessianEntry u i j
  have point (i j) (x : Space n) : ‖v i j x‖ ≤ δ * ‖HessianEntry u i j x‖ := by
    simp only [v, Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right (he i j x) (norm_nonneg _)
  have hv (i j) : MemLp (v i j) q volume :=
    (hu i j).of_le_mul ((hm i j).mul (hu i j).aestronglyMeasurable)
      (Filter.Eventually.of_forall (point i j))
  have hrow (i) : MemLp (∑ j, v i j) q volume :=
    memLp_finsetSum' _ fun j _ => hv i j
  refine ⟨memLp_finsetSum' _ fun i _ => hrow i, ?_⟩
  unfold hessianLpNorm
  rw [Finset.mul_sum]
  apply (lpNorm_sum_le (fun i _ => hrow i) hq).trans
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply (lpNorm_sum_le (fun j _ => hv i j) hq).trans
  apply Finset.sum_le_sum
  intro j _
  have h := lpNorm_mono_real ((hu i j).norm.const_smul δ) (point i j)
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hd,
    lpNorm_norm (hu i j).aestronglyMeasurable] at h
  exact h

/-- Uniform compact-support Hessian estimate in coordinates in which the
principal part differs entrywise from the identity by at most δ. -/
theorem nearFlatHessian (hn : 1 ≤ n) (p : ℝ) (hp : 1 < p) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
    ∀ (e : Fin n → Fin n → Space n → ℝ),
      (∀ i j, AEStronglyMeasurable (e i j) volume) →
      (∀ i j x, ‖e i j x‖ ≤ δ) →
      ∀ (u : Space n → ℝ), ContDiff ℝ (⊤ : ℕ∞) u → HasCompactSupport u →
      hessianLpNorm (ENNReal.ofReal p) u ≤
        C * lpNorm (laplacian u + principalError e u) (ENNReal.ofReal p) volume := by
  obtain ⟨K, hK, h⟩ := P201.Elliptic.WholeSpaceW2p.realEstimate n hn p hp
  let δ := (2*(K+1))⁻¹
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ, 2*K, hd, by positivity, ?_⟩
  intro e hm he u hu hc
  let q := ENNReal.ofReal p
  have hq : 1 ≤ q := by simpa [q] using ENNReal.ofReal_le_ofReal hp.le
  obtain ⟨hh, _, hb⟩ := h u hu hc
  obtain ⟨hm', herr⟩ := principalError_bound hq hd.le e hm he u hh
  have ht := (lpNorm_le_add_lpNorm_add (f := laplacian u) hm' hq).trans
    (add_le_add le_rfl herr)
  have hδ : K * δ ≤ 1/2 := by
    unfold δ
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hH : 0 ≤ hessianLpNorm q u := by
    unfold hessianLpNorm
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ENNReal.toReal_nonneg
  change hessianLpNorm q u ≤ K * lpNorm (laplacian u) q volume at hb
  have hh' := hb.trans (mul_le_mul_of_nonneg_left ht hK)
  change hessianLpNorm q u ≤ 2*K * lpNorm (laplacian u + principalError e u) q volume
  linarith [mul_le_mul_of_nonneg_right hδ hH]

theorem JetBound.oscillation {B ρ : ℝ} {g : SmoothCoefficient ℝ Ω}
    (hg : JetBound U B g) (hU : U ≤ Ω) (hB : 0 ≤ B)
    {z x : Space n} (hball : Metric.ball z ρ ⊆ (U : Set (Space n)))
    (hx : x ∈ Metric.ball z ρ) :
    ‖g.val x - g.val z‖ ≤ B * ρ := by
  have hρ : 0 < ρ := (dist_nonneg (x := x) (y := z)).trans_lt hx
  have hdiff : ∀ y ∈ Metric.ball z ρ, DifferentiableAt ℝ g.val y := by
    intro y hy
    exact (g.property.contDiffAt (Ω.isOpen.mem_nhds (hU (hball hy)))).differentiableAt
      (by simp)
  have hd : ∀ y ∈ Metric.ball z ρ, ‖fderiv ℝ g.val y‖ ≤ B := by
    intro y hy
    simpa using hg y (hball hy) 1 (by decide)
  apply ((convex_ball z ρ).norm_image_sub_le_of_norm_fderiv_le hdiff hd
    (Metric.mem_ball_self hρ) hx).trans
  exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact le_of_lt hx) hB

private theorem partialSupport (u : Space n → ℝ) (w : List (Fin n)) :
    tsupport (P102.U4.partialWord u w) ⊆ tsupport u := by
  induction w with
  | nil => exact Subset.rfl
  | cons i w ih => exact (tsupport_fderiv_apply_subset ℝ _).trans ih

def System.principal (L : System Ω r) (u : Space n → ℝ) : Space n → ℝ :=
  principalError (fun i j => (L.a i j).val) u

def System.frozen (L : System Ω r) (z : Space n) (u : Space n → ℝ) : Space n → ℝ :=
  principalError (fun i j _ => (L.a i j).val z) u

theorem System.freezeError {B ρ : ℝ} {L : System Ω r}
    (hL : L.BoundedOn U B) (hU : U ≤ Ω) (hB : 0 ≤ B) (hρ : 0 < ρ)
    {z : Space n} (hball : Metric.ball z ρ ⊆ (U : Set (Space n)))
    {u : Space n → ℝ} (hs : tsupport u ⊆ Metric.ball z ρ)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hu : ∀ i j, MemLp (HessianEntry u i j) q volume) :
    MemLp (L.principal u - L.frozen z u) q volume ∧
    lpNorm (L.principal u - L.frozen z u) q volume ≤ B * ρ * hessianLpNorm q u := by
  classical
  let D := Metric.ball z ρ
  let e := fun i j => D.piecewise (fun x => (L.a i j).val x - (L.a i j).val z) (0 : Space n → ℝ)
  have hm (i j) : AEStronglyMeasurable (e i j) volume := by
    apply Measurable.aestronglyMeasurable
    apply ContinuousOn.measurable_piecewise _ continuous_zero.continuousOn measurableSet_ball
    exact ((L.a i j).property.continuousOn.mono (hball.trans hU)).sub continuousOn_const
  have he (i j x) : ‖e i j x‖ ≤ B * ρ := by
    by_cases hx : x ∈ D
    · rw [show e i j x = _ from Set.piecewise_eq_of_mem _ _ _ hx]
      exact (hL.1 i j).oscillation hU hB hball hx
    · simp [e, hx, mul_nonneg hB hρ.le]
  have eq : L.principal u - L.frozen z u = principalError e u := by
    funext x
    simp only [principal, frozen, principalError, Pi.sub_apply, Finset.sum_apply,
      Pi.mul_apply, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hx : x ∈ D
    · simp [e, hx, sub_mul]
    · have hz : HessianEntry u i j x = 0 := by
        by_contra hn
        exact hx (hs (partialSupport u (({i,j} : MultiIndex n).sort (· ≤ ·))
          (subset_tsupport _ hn)))
      simp [hz]
  rw [eq]
  exact principalError_bound hq (mul_nonneg hB hρ.le) e hm he u hu

/-- Transfer a constant coefficient test estimate to the original coefficients
on any ball small enough for absorption. -/
theorem System.absorbFrozen {B ρ K : ℝ} {L : System Ω r}
    (hL : L.BoundedOn U B) (hU : U ≤ Ω) (hB : 0 ≤ B) (hρ : 0 < ρ)
    {z : Space n} (hball : Metric.ball z ρ ⊆ (U : Set (Space n)))
    {u : Space n → ℝ} (hs : tsupport u ⊆ Metric.ball z ρ)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hu : ∀ i j, MemLp (HessianEntry u i j) q volume)
    (hK : 0 ≤ K) (small : K * (B * ρ) ≤ 1/2)
    (base : hessianLpNorm q u ≤ K * lpNorm (L.frozen z u) q volume) :
    hessianLpNorm q u ≤ 2*K * lpNorm (L.principal u) q volume := by
  obtain ⟨hm, hb⟩ := System.freezeError hL hU hB hρ hball hs hq hu
  have hf := lpNorm_sub_le (g := L.principal u) hm hq
  rw [sub_right_comm, sub_self, zero_sub, lpNorm_neg] at hf
  have hH : 0 ≤ hessianLpNorm q u := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have aux := base.trans (mul_le_mul_of_nonneg_left
    (hf.trans (add_le_add hb le_rfl)) hK)
  linarith [mul_le_mul_of_nonneg_right small hH]

open P102.U4 (coefficientPartial)

/-- Rewrite a nondivergence term with both derivatives outside the product.
No derivative of the input is required in the terms on the right. -/
theorem doubleDivergence (a : SmoothCoefficient ℝ Ω) (T : Distribution ℝ Ω) (i j : Fin n) :
    distributionMultiply a (distributionDerivative {i,j} T) =
      distributionDerivative {i,j} (distributionMultiply a T) -
      distributionDerivative {j} (distributionMultiply (coefficientPartial i a) T) -
      distributionDerivative {i} (distributionMultiply (coefficientPartial j a) T) +
      distributionMultiply (coefficientPartial j (coefficientPartial i a)) T := by
  have hm : ({i,j} : MultiIndex n) = {i} + {j} := rfl
  simp only [hm, distributionDerivative, distributionMultiply,
    P102.U4.derivative_add n ℝ Ω, P102.U4.distributionMultiplier_productRule,
    P102.U4.distributionPartial_add]
  abel

/-- A localized equation solved in a weak space also has the stronger
regularity when its perturbation contracts on both levels. The estimate
only uses the stronger-space contraction constant. -/
theorem liftContraction {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (ι : Y →L[ℝ] X) (P : X →L[ℝ] X) (Q : Y →L[ℝ] Y)
    (compat : ∀ v, P (ι v) = ι (Q v)) (hp : ‖P‖ < 1) (hq : ‖Q‖ ≤ 1/2)
    (x : X) (g : Y) (eq : x = ι g + P x) :
    ∃ y : Y, ι y = x ∧ ‖y‖ ≤ 2 * ‖g‖ := by
  let F := fun v => g + Q v
  have hc : ContractingWith ‖Q‖₊ F := by
    constructor
    · change ‖Q‖ < (1 : ℝ)
      linarith
    · apply LipschitzWith.of_dist_le_mul
      intro u v
      simpa only [F, dist_add_left] using Q.lipschitzWith.dist_le_mul u v
  let y := hc.fixedPoint F
  have hy : g + Q y = y := hc.fixedPoint_isFixedPt
  have hxy : P (ι y - x) = ι y - x := by
    rw [map_sub, compat]
    have h := congrArg ι hy
    rw [map_add] at h
    calc
      _ = (ι g + ι (Q y)) - (ι g + P x) := by abel
      _ = _ := by rw [h, ← eq]
  have hzero : ι y - x = 0 := by
    by_contra h
    have hlt := (P.le_opNorm (ι y - x)).trans_lt
      (show ‖P‖ * ‖ι y - x‖ < ‖ι y - x‖ by
        simpa using mul_lt_mul_of_pos_right hp (norm_pos_iff.mpr h))
    rw [hxy] at hlt
    exact (lt_irrefl _ hlt)
  refine ⟨y, sub_eq_zero.mp hzero, ?_⟩
  have h := norm_add_le g (Q y)
  rw [hy] at h
  linarith [Q.le_opNorm y, mul_le_mul_of_nonneg_right hq (norm_nonneg y)]

theorem coefficientLp {q : ℝ≥0∞} (g : SmoothCoefficient ℝ Ω)
    {u : Space n → ℝ} (hu : MemLp u q (domainMeasure U))
    (hU : U ≤ Ω) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ x ∈ (U : Set (Space n)), ‖g.val x‖ ≤ B) :
    MemLp (g.val * u) q (domainMeasure U) ∧
    lpNorm (g.val * u) q (domainMeasure U) ≤ B * lpNorm u q (domainMeasure U) := by
  have hm : AEStronglyMeasurable g.val (domainMeasure U) :=
    ((g.property.continuousOn.mono hU).aemeasurable U.isOpen.measurableSet).aestronglyMeasurable
  have ht : ∀ᵐ x ∂domainMeasure U, ‖(g.val * u) x‖ ≤ B * ‖u x‖ := by
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right (hb x hx) (norm_nonneg _)
  have hm' := hm.mul hu.aestronglyMeasurable
  refine ⟨hu.of_le_mul hm' ht, ?_⟩
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu.eLpNorm_ne_top)
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm' ht q)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB] at h
  exact h

theorem localProduct {q : ℝ≥0∞} (hq : 1 ≤ q) (g : SmoothCoefficient ℝ Ω)
    {u : Space n → ℝ} (hu : LocallyMemLp Ω q u) :
    LocallyMemLp Ω q (g.val * u) ∧ regularDistribution Ω (g.val * u) =
      distributionMultiply g (regularDistribution Ω u) := by
  have hprod : LocallyMemLp Ω q (g.val * u) := by
    intro D hD
    obtain ⟨B, hb⟩ := hD.1.exists_bound_of_continuousOn (g.property.continuousOn.mono hD.2)
    exact (coefficientLp g (hu D hD) (fun _ hx => hD.2 (subset_closure hx))
      (le_max_left 0 B) (fun x hx => (hb x (subset_closure hx)).trans (le_max_right _ _))).1
  refine ⟨hprod, ?_⟩
  ext φ
  change _ = regularDistribution Ω u (P102.U4.testMultiplier g φ)
  rw [P201.Weyl.regular_apply Ω _ (hprod.locallyIntegrableOn hq),
    P201.Weyl.regular_apply Ω _ (hu.locallyIntegrableOn hq)]
  simp only [Pi.mul_apply, P102.U4.testMultiplier_apply, mul_assoc, mul_left_comm]

def potential (c : Fin r → Fin r → SmoothCoefficient ℝ Ω) (u : Data n r) : Data n r :=
  fun k => ∑ l, (c k l).val * u l

theorem localPotential {q : ℝ≥0∞} (hq : 1 ≤ q)
    (c : Fin r → Fin r → SmoothCoefficient ℝ Ω) {u : Data n r}
    (hu : ∀ k, LocallyMemLp Ω q (u k)) (k : Fin r) :
    LocallyMemLp Ω q (potential c u k) ∧
    regularDistribution Ω (potential c u k) =
      ∑ l, distributionMultiply (c k l) (regularDistribution Ω (u l)) := by
  have ht := fun l => localProduct hq (c k l) (hu l)
  constructor
  · intro D hD
    exact memLp_finsetSum' _ fun l _ => (ht l).1 D hD
  · unfold potential
    refine (P201.Heat.regularDistribution_sum Finset.univ _ (fun l _ => (ht l).1.locallyIntegrableOn hq)).trans ?_
    exact Finset.sum_congr rfl fun l _ => (ht l).2

def dataNorm (U : Domain n) (q : ℝ≥0∞) (u : Data n r) : ℝ :=
  ∑ k, lpNorm (u k) q (domainMeasure U)

theorem potentialBound {q : ℝ≥0∞} (hq : 1 ≤ q)
    (c : Fin r → Fin r → SmoothCoefficient ℝ Ω) {u : Data n r}
    (hu : ∀ k, MemLp (u k) q (domainMeasure U)) (hU : U ≤ Ω)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ k l, JetBound U B (c k l)) :
    dataNorm U q (potential c u) ≤ r * B * dataNorm U q u := by
  have h (k l) := coefficientLp (c k l) (hu l) hU hB (fun x hx => by
    simpa using hb k l x hx 0 (by decide))
  calc
    _ ≤ ∑ _k : Fin r, B * dataNorm U q u := by
      apply Finset.sum_le_sum
      intro k _
      apply (lpNorm_sum_le (fun l _ => (h k l).1) hq).trans
      unfold dataNorm
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun l _ => (h k l).2
    _ = _ := by simp [mul_assoc]

/-- Remove the entire zeroth-order matrix without needing any derivatives
of the original distributional solution. -/
theorem withPotential {q : ℝ≥0∞} [Fact (1 ≤ q)] (hU : RelativelyCompactIn U Ω)
    {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (c : Fin r → Fin r → SmoothCoefficient ℝ Ω) (hb : ∀ k l, JetBound U B (c k l))
    (u f : Data n r) (hu : ∀ k, LocallyMemLp Ω q (u k))
    (hf : ∀ k, LocallyMemLp Ω q (f k))
    (T : Fin r → Distribution ℝ Ω)
    (he : ∀ k, T k + (∑ l, distributionMultiply (c k l) (regularDistribution Ω (u l))) =
      regularDistribution Ω (f k))
    (base : ∀ g : Data n r, (∀ k, LocallyMemLp Ω q (g k)) →
      (∀ k, T k = regularDistribution Ω (g k)) → Estimate V U q C u g) :
    Estimate V U q (C * (1 + r * B)) u f := by
  have hq : 1 ≤ q := Fact.out
  have hv := localPotential hq c hu
  let g := f - potential c u
  have hg (k) : LocallyMemLp Ω q (g k) :=
    fun D hD => (hf k D hD).sub ((hv k).1 D hD)
  have he' (k) : T k = regularDistribution Ω (g k) := by
    refine Eq.trans ?_ (P201.Heat.regularDistribution_sub
      ((hf k).locallyIntegrableOn hq) ((hv k).1.locallyIntegrableOn hq)).symm
    apply eq_sub_iff_add_eq.mpr
    exact (congrArg (T k + ·) (hv k).2).trans (he k)
  obtain ⟨w, hw, hw'⟩ := base g hg he'
  refine ⟨w, hw, hw'.trans ?_⟩
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, mul_assoc C]
  change C * (dataNorm U q g + dataNorm U q u) ≤
    C * ((1 + r * B) * (dataNorm U q f + dataNorm U q u))
  apply mul_le_mul_of_nonneg_left _ hC
  have hfg : dataNorm U q g ≤ dataNorm U q f + dataNorm U q (potential c u) := by
    unfold dataNorm
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ => lpNorm_sub_le (hf k U hU) hq
  have hpot := potentialBound hq c (fun k => hu k U hU)
    (fun _ hx => hU.2 (subset_closure hx)) hB hb
  have hf0 : 0 ≤ dataNorm U q f := Finset.sum_nonneg fun _ _ => lpNorm_nonneg
  linarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hB) hf0]

private theorem multiplier_constant (a : SmoothCoefficient ℝ Ω) (T : Distribution ℝ Ω)
    (d : ℝ) (hd : ∀ x ∈ (Ω : Set (Space n)), a.val x = d) :
    distributionMultiply a T = d • T := by
  ext φ
  change T (P102.U4.testMultiplier a φ) = d * T φ
  have hφ : P102.U4.testMultiplier a φ = d • φ := by
    ext x
    change a.val x * φ x = d * φ x
    by_cases hx : x ∈ (Ω : Set (Space n))
    · rw [hd x hx]
    · have hz : φ x = 0 := by
        by_contra h
        exact hx (φ.tsupport_subset (subset_tsupport _ h))
      simp [hz]
  rw [hφ, map_smul, smul_eq_mul]

def System.FlatPrincipal (L : System Ω r) : Prop :=
  ∀ i j x, x ∈ (Ω : Set (Space n)) → (L.a i j).val x = if i = j then 1 else 0

def System.NoDrift (L : System Ω r) : Prop :=
  ∀ k l i x, x ∈ (Ω : Set (Space n)) → (L.b k l i).val x = 0

theorem System.flatApply {L : System Ω r} (ha : L.FlatPrincipal) (hb : L.NoDrift)
    (T : Fin r → Distribution ℝ Ω) (k : Fin r) :
    L.apply T k = -distributionLaplacian (T k) +
      ∑ l, distributionMultiply (L.c k l) (T l) := by
  have ha' (i j : Fin n) := multiplier_constant (L.a i j)
    (distributionDerivative {i,j} (T k)) _ (ha i j)
  have hb' (l : Fin r) (i : Fin n) := multiplier_constant (L.b k l i)
    (distributionDerivative {i} (T l)) _ (hb k l i)
  simp only [System.apply, ha', hb', ite_smul]
  simp [distributionLaplacian]

set_option maxHeartbeats 800000 in
theorem flatWithPotential (hn : 1 ≤ n) (p : ℝ) (hp : 1 < p)
    (hVU : RelativelyCompactIn V U) (hUΩ : RelativelyCompactIn U Ω)
    {B : ℝ} (hB : 0 ≤ B) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
      simpa using ENNReal.ofReal_le_ofReal hp.le⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : System Ω r), L.FlatPrincipal → L.NoDrift →
      (∀ k l, JetBound U B (L.c k l)) →
      ∀ (u f : Data n r), (∀ k, LocallyMemLp Ω (ENNReal.ofReal p) (u k)) →
      (∀ k, LocallyMemLp Ω (ENNReal.ofReal p) (f k)) →
      (∀ k, L.apply (fun l => regularDistribution Ω (u l)) k = regularDistribution Ω (f k)) →
      Estimate V U (ENNReal.ofReal p) C u f := by
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp.le⟩
  obtain ⟨C, hC, h⟩ := flatEstimate (r := r) hn p hp hVU hUΩ
  refine ⟨C * (1 + r * B), by positivity, ?_⟩
  intro L ha hb hc u f hu hf he
  refine withPotential hUΩ hC hB L.c hc u f hu hf
    (fun k => -distributionLaplacian (regularDistribution Ω (u k))) ?_
    (fun g => h u g hu)
  intro k
  exact (System.flatApply ha hb (fun l => regularDistribution Ω (u l)) k).symm.trans (he k)


def System.derivativePart (L : System Ω r) (u : Fin r → Distribution ℝ Ω) (k : Fin r) :=
  -(∑ i, ∑ j, distributionMultiply (L.a i j) (distributionDerivative {i,j} (u k))) +
    ∑ l, ∑ i, distributionMultiply (L.b k l i) (distributionDerivative {i} (u l))

theorem System.apply_decomposition (L : System Ω r) (u : Fin r → Distribution ℝ Ω) (k : Fin r) :
    L.apply u k = L.derivativePart u k + ∑ l, distributionMultiply (L.c k l) (u l) := by
  unfold System.apply System.derivativePart
  rw [Finset.sum_add_distrib, add_assoc]

set_option maxHeartbeats 800000 in
theorem reduceToDerivativePart
    (h : ∀ (n r : ℕ), 1 ≤ n → ∀ (p : ℝ) (hp : 1 < p),
      letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
        simpa using ENNReal.ofReal_le_ofReal hp.le⟩
      ∀ (Ω V U : Domain n), RelativelyCompactIn V U → RelativelyCompactIn U Ω →
      ∀ lam B : ℝ, 0 < lam → 0 ≤ B →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : System Ω r), L.EllipticOn U lam → L.BoundedOn U B →
      ∀ (u f : Data n r), (∀ k, LocallyMemLp Ω (ENNReal.ofReal p) (u k)) →
        (∀ k, LocallyMemLp Ω (ENNReal.ofReal p) (f k)) →
        (∀ k, L.derivativePart (fun l => regularDistribution Ω (u l)) k =
          regularDistribution Ω (f k)) →
        Estimate V U (ENNReal.ofReal p) C u f) :
    Specs.IndexGeometry.GEO12.InteriorLp.uniformInterior := by
  intro n r hn p hp Ω V U hVU hU lam B hlam hB
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp.le⟩
  obtain ⟨C, hC, bound⟩ := h n r hn p hp Ω V U hVU hU lam B hlam hB
  refine ⟨C * (1 + r * B), by positivity, ?_⟩
  intro L he hb u f hu hf eq
  refine withPotential hU hC hB L.c hb.2.2 u f hu hf
    (L.derivativePart (fun l => regularDistribution Ω (u l))) ?_
    (fun g => bound L he hb u g hu)
  intro k
  exact (L.apply_decomposition (fun l => regularDistribution Ω (u l)) k).symm.trans (eq k)

end IndexGeometry.GEO12.InteriorLp

namespace IndexGeometry.GEO12.InteriorLp
open P201.Elliptic.LocalW2p
variable {n m r : ℕ} {V U Ω : Domain n} {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- Glue a compatible family without differentiating the measurable partition.
The norm estimate uses a sum and so needs no multiplicity hypothesis. -/
theorem patchLp (D : Fin m → Domain n)
    (cover : (V : Set (Space n)) ⊆ ⋃ i, (D i : Set (Space n)))
    (g : Fin m → Space n → ℝ) (hg : ∀ i, MemLp (g i) q (domainMeasure (D i)))
    (agree : ∀ i j, g i =ᵐ[domainMeasure (D i ⊓ D j)] g j) :
    ∃ G : Space n → ℝ, MemLp G q (domainMeasure V) ∧
      (∀ i, G =ᵐ[domainMeasure (V ⊓ D i)] g i) ∧
      lpNorm G q (domainMeasure V) ≤ ∑ i, lpNorm (g i) q (domainMeasure (D i)) := by
  classical
  let S := fun i => (D i : Set (Space n))
  let A := disjointed S
  have hA (i) : MeasurableSet (A i) := by
    rw [show A i = _ from disjointed_eq_inter_compl S i]
    exact (D i).isOpen.measurableSet.inter
      (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        (D j).isOpen.measurableSet.compl)
  let v := fun i => (A i).indicator (g i)
  have hle (i) : (domainMeasure V).restrict (A i) ≤ domainMeasure (D i) :=
    (Measure.restrict_mono (disjointed_subset S i)
      (Measure.restrict_le_self (μ := volume) (s := (V : Set (Space n)))))
  have hv (i) : MemLp (v i) q (domainMeasure V) :=
    (memLp_indicator_iff_restrict (hA i).nullMeasurableSet).mpr ((hg i).mono_measure (hle i))
  refine ⟨∑ i, v i, memLp_finsetSum' _ fun i _ => hv i, ?_, ?_⟩
  · intro i
    have h (j) : ∀ᵐ x ∂volume, x ∈ (D j ⊓ D i : Domain n) → g j x = g i x :=
      (ae_restrict_iff' (D j ⊓ D i : Domain n).isOpen.measurableSet).mp (agree j i)
    apply (ae_restrict_iff' (V ⊓ D i : Domain n).isOpen.measurableSet).mpr
    filter_upwards [ae_all_iff.mpr h] with x hx
    intro hx'
    have hxV : x ∈ (V : Set (Space n)) := hx'.1
    have hxA : x ∈ ⋃ j, A j := by
      unfold A
      rw [iUnion_disjointed]
      exact cover hxV
    obtain ⟨j, hj⟩ := mem_iUnion.mp hxA
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · exact (indicator_of_mem hj (g j)).trans (hx j ⟨disjointed_subset S j hj, hx'.2⟩)
    · intro k _ hkj
      exact indicator_of_notMem (fun hk =>
        Set.disjoint_left.mp (disjoint_disjointed S hkj) hk hj) _
  · apply (lpNorm_sum_le (fun i _ => hv i) Fact.out).trans
    apply Finset.sum_le_sum
    intro i _
    simp only [v, ← toReal_eLpNorm, eLpNorm_indicator_eq_eLpNorm_restrict
      (hA i).nullMeasurableSet]
    exact ENNReal.toReal_mono (hg i).eLpNorm_ne_top (eLpNorm_mono_measure _ (hle i))


private theorem domainLoc {u : Space n → ℝ} (hu : MemLp u q (domainMeasure V)) :
    LocallyIntegrableOn u V volume :=
  locallyIntegrableOn_of_locallyIntegrable_restrict (hu.locallyIntegrable Fact.out)

theorem restrictWeakDerivative {u g : Space n → ℝ} {α : MultiIndex n}
    (h : V ≤ U) (hu : LocallyIntegrableOn u U volume)
    (hg : LocallyIntegrableOn g U volume)
    (he : distributionDerivative α (regularDistribution U u) = regularDistribution U g) :
    distributionDerivative α (regularDistribution V u) = regularDistribution V g := by
  have hr := congrArg (P102.U4.restrictDistribution h) he
  rw [restrict_derivative, P201.Weyl.regular_restriction h u hu,
    P201.Weyl.regular_restriction h g hg] at hr
  exact hr


theorem patchDerivative (D : Fin m → Domain n)
    (cover : (V : Set (Space n)) ⊆ ⋃ i, (D i : Set (Space n)))
    (u : Space n → ℝ) (hu : MemLp u q (domainMeasure V))
    (huD : ∀ i, LocallyIntegrableOn u (D i) volume)
    (α : MultiIndex n) (g : Fin m → Space n → ℝ)
    (hg : ∀ i, MemLp (g i) q (domainMeasure (D i)))
    (he : ∀ i, distributionDerivative α (regularDistribution (D i) u) =
      regularDistribution (D i) (g i)) :
    ∃ G : Space n → ℝ, MemLp G q (domainMeasure V) ∧
      distributionDerivative α (regularDistribution V u) = regularDistribution V G ∧
      lpNorm G q (domainMeasure V) ≤ ∑ i, lpNorm (g i) q (domainMeasure (D i)) := by
  have agree (i j) : g i =ᵐ[domainMeasure (D i ⊓ D j)] g j := by
    apply (P102.U4.regular_injectivity n ℝ (D i ⊓ D j) _ _
      ((domainLoc (hg i)).mono_set inf_le_left)
      ((domainLoc (hg j)).mono_set inf_le_right)).mp
    exact (restrictWeakDerivative inf_le_left (huD i) (domainLoc (hg i)) (he i)).symm.trans
      (restrictWeakDerivative inf_le_right (huD j) (domainLoc (hg j)) (he j))
  obtain ⟨G, hG, hmatch, hb⟩ := patchLp D cover g hg agree
  refine ⟨G, hG, ?_, hb⟩
  let T := distributionDerivative α (regularDistribution V u) - regularDistribution V G
  let W' := fun i => V ⊓ D i
  have hv (i) : P102.U4.VanishesOn T (W' i) := by
    have h : W' i ≤ V := inf_le_left
    have h' : W' i ≤ D i := inf_le_right
    have eq : regularDistribution (W' i) G = regularDistribution (W' i) (g i) :=
      (P102.U4.regular_injectivity n ℝ (W' i) _ _
        ((domainLoc hG).mono_set h) ((domainLoc (hg i)).mono_set h')).mpr (hmatch i)
    have hz : P102.U4.restrictDistribution h T = 0 := by
      unfold T
      rw [show ∀ A B : Distribution ℝ V, P102.U4.restrictDistribution h (A - B) =
        P102.U4.restrictDistribution h A - P102.U4.restrictDistribution h B from
          fun A B => map_sub (P102.U4.distributionRestriction h) A B,
        restrict_derivative, P201.Weyl.regular_restriction h u (domainLoc hu),
        P201.Weyl.regular_restriction h G (domainLoc hG)]
      exact sub_eq_zero.mpr ((restrictWeakDerivative h' (huD i) (domainLoc (hg i)) (he i)).trans eq.symm)
    apply P102.U4.vanishesOn_of_restriction h T (subset_refl _)
    rw [hz]
    exact fun _ _ => rfl
  have hall := P102.U4.vanishesOn_iUnion T (fun i => (W' i : Set (Space n)))
    (fun i => (W' i).isOpen) hv
  ext φ
  apply sub_eq_zero.mp
  apply hall φ
  intro x hx
  have hxV := φ.tsupport_subset hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (cover hxV)
  exact mem_iUnion.mpr ⟨i, hxV, hi⟩

theorem patchSobolev (D : Fin m → Domain n)
    (cover : (V : Set (Space n)) ⊆ ⋃ i, (D i : Set (Space n)))
    (u : Space n → ℝ) (hu : MemLp u q (domainMeasure V))
    (w : ∀ i, W ℝ (D i) 2 q) (hw : ∀ i, RepresentsOn u (w i)) :
    ∃ v : W ℝ V 2 q, RepresentsOn u v ∧ ‖v‖ ≤ ∑ i, ‖w i‖ := by
  have huD (i) : LocallyIntegrableOn u (D i) volume :=
    domainLoc (MemLp.ae_eq (hw i).1 (Lp.memLp _))
  let d := fun (α : P102.U4.SobolevIndex n 2) (i : Fin m) =>
    (P102.U4.sobolevDerivative (w i) α : Space n → ℝ)
  choose G hG he hb using fun α => patchDerivative D cover u hu huD
    (α : P102.U4.SobolevIndex n 2).val (d α) (fun i => Lp.memLp _) (fun i => (hw i).2.2 α)
  obtain ⟨v, hv, hn⟩ := exists_sobolev_of_weak_derivatives V q u hu G hG he
  refine ⟨v, hv, ?_⟩
  rw [hn]
  apply (Finset.sum_le_sum (s := Finset.univ) (fun α _ => hb α)).trans
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  rw [P102.U4.sobolev_norm (D i) 2 q]
  exact le_of_eq (Finset.sum_congr rfl fun α _ => (Lp.norm_def _).symm)


theorem patchEstimate (D : Fin m → Domain n)
    (cover : (V : Set (Space n)) ⊆ ⋃ i, (D i : Set (Space n)))
    (u f : Data n r) (hu : ∀ k, MemLp (u k) q (domainMeasure V))
    (C : Fin m → ℝ) (he : ∀ i, Estimate (D i) U q (C i) u f) :
    Estimate V U q (∑ i, C i) u f := by
  unfold Estimate at he
  choose w hw hb using he
  choose v hv hn using fun k => patchSobolev D cover (u k) (hu k)
    (fun i => w i k) (fun i => hw i k)
  refine ⟨v, hv, (Finset.sum_le_sum (fun k _ => hn k)).trans ?_⟩
  rw [Finset.sum_comm, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => hb i

/-- Pointwise neighborhoods and their constants are chosen before the coefficients
and the data. Compactness selects a single finite set of such choices. -/
theorem compactEstimate {ι : Type*} (hVU : RelativelyCompactIn V U)
    (u f : ι → Data n r) (hu : ∀ t k, MemLp (u t k) q (domainMeasure V))
    (loc : ∀ x ∈ (U : Set (Space n)), ∃ D : Domain n, x ∈ D ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t, Estimate D U q C (u t) (f t)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, Estimate V U q C (u t) (f t) := by
  classical
  let K := closure (V : Set (Space n))
  choose D hd C hc he using fun x : K => loc x (hVU.2 x.property)
  obtain ⟨s, hs⟩ := hVU.1.elim_finite_subcover (fun x => (D x : Set (Space n)))
    (fun x => (D x).isOpen) (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩, hd ⟨x,hx⟩⟩)
  let e := (Fintype.equivFin ↥s).symm
  let A := fun i => D (e i).val
  have cover : (V : Set (Space n)) ⊆ ⋃ i, (A i : Set (Space n)) := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hs (subset_closure hx))
    obtain ⟨i, hi⟩ := e.surjective ⟨y,hy⟩
    apply mem_iUnion.mpr
    refine ⟨i, ?_⟩
    unfold A
    rw [hi]
    exact hxy
  refine ⟨∑ i, C (e i).val, Finset.sum_nonneg (fun i _ => hc _), ?_⟩
  intro t
  exact patchEstimate A cover (u t) (f t) (hu t) _ (fun i => he (e i).val t)


theorem Estimate.shrink {D : Domain n} {C C' : ℝ} {u f : Data n r}
    (h : Estimate D U q C u f) (hVD : V ≤ D) (hC : C ≤ C')
    (hu : ∀ k, MemLp (u k) q (domainMeasure V)) : Estimate V U q C' u f := by
  have cover : (V : Set (Space n)) ⊆ ⋃ _ : Fin 1, (D : Set (Space n)) :=
    fun _ hx => mem_iUnion.mpr ⟨0, hVD hx⟩
  have H := patchEstimate (fun _ : Fin 1 => D) cover u f hu (fun _ => C) (fun _ => h)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul] at H
  obtain ⟨v, hv, hb⟩ := H
  exact ⟨v, hv, hb.trans (mul_le_mul_of_nonneg_right hC
    (Finset.sum_nonneg fun _ _ => add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))⟩

abbrev SymbolMatrix (n : ℕ) := Fin n → Fin n → ℝ

def symbols (n : ℕ) (lam B : ℝ) : Set (SymbolMatrix n) :=
  {A | ∀ i j, ‖A i j‖ ≤ B} ∩ {A | ∀ ξ : Fin n → ℝ,
    lam * (∑ i, ξ i ^ 2) ≤ ∑ i, ∑ j, A i j * ξ i * ξ j}

theorem compactSymbols (n : ℕ) (lam B : ℝ) : IsCompact (symbols n lam B) := by
  apply IsCompact.inter_right
  · apply isCompact_pi_infinite (s := fun _ : Fin n => {a : Fin n → ℝ | ∀ j, ‖a j‖ ≤ B})
    intro i
    apply isCompact_pi_infinite (s := fun _ : Fin n => {x : ℝ | ‖x‖ ≤ B})
    intro j
    simpa only [Metric.closedBall, dist_zero_right] using isCompact_closedBall (0 : ℝ) B
  · rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro ξ
    exact isClosed_le continuous_const (by fun_prop)

def System.atPoint (L : System Ω r) (x : Space n) : SymbolMatrix n :=
  fun i j => (L.a i j).val x

theorem System.atPoint_mem {L : System Ω r} {lam B : ℝ}
    (hell : L.EllipticOn U lam) (hb : L.BoundedOn U B)
    {x : Space n} (hx : x ∈ U) : L.atPoint x ∈ symbols n lam B :=
  ⟨fun i j => by simpa [atPoint] using hb.1 i j x hx 0 (by decide), hell x hx⟩

/-- Compactness in the principal matrix. The output domain is the intersection
of finitely many neighborhoods, so the local radius and constant do not
depend on the actual matrix of the system at x. -/
theorem uniformAtPoint {ι : Type*} {lam B : ℝ} {x : Space n} (hx : x ∈ U)
    (u f : ι → Data n r) (hu : ∀ t k, MemLp (u t k) q (domainMeasure U))
    (A : ι → SymbolMatrix n) (hA : ∀ t, A t ∈ symbols n lam B)
    (loc : ∀ a ∈ symbols n lam B, ∃ ε : ℝ, 0 < ε ∧ ∃ D : Domain n, x ∈ D ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t, dist (A t) a < ε → Estimate D U q C (u t) (f t)) :
    ∃ D : Domain n, x ∈ D ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ t, Estimate D U q C (u t) (f t) := by
  classical
  let K := symbols n lam B
  choose ε hε D hd C hc he using fun a : K => loc a a.property
  obtain ⟨s, hs⟩ := (compactSymbols n lam B).elim_finite_subcover
    (fun a : K => Metric.ball a.val (ε a)) (fun _ => Metric.isOpen_ball)
    (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩, Metric.mem_ball_self (hε _)⟩)
  let W' : Domain n := ⟨(U : Set (Space n)) ∩ ⋂ a ∈ s, (D a : Set (Space n)),
    U.isOpen.inter (isOpen_biInter_finset fun a _ => (D a).isOpen)⟩
  refine ⟨W', ⟨hx, mem_iInter₂.mpr (fun a _ => hd a)⟩, ∑ a ∈ s, C a,
    Finset.sum_nonneg (fun a _ => hc a), ?_⟩
  intro t
  obtain ⟨a, ha, hta⟩ := mem_iUnion₂.mp (hs (hA t))
  have hw : W' ≤ U := fun _ hy => hy.1
  exact (he a t hta).shrink (fun _ hy => mem_iInter₂.mp hy.2 a ha)
    (Finset.single_le_sum (fun b _ => hc b) ha)
    (fun k => (hu t k).mono_measure (Measure.restrict_mono hw le_rfl))


/-- Distributional data after removing the matrix potential. -/
structure LocalProblem (Ω U : Domain n) (r : ℕ) (q : ℝ≥0∞) (lam B : ℝ) where
  L : System Ω r
  ell : L.EllipticOn U lam
  bounds : L.BoundedOn U B
  u : Data n r
  f : Data n r
  hu : ∀ k, LocallyMemLp Ω q (u k)
  hf : ∀ k, LocallyMemLp Ω q (f k)
  eqn : ∀ k, L.derivativePart (fun l => regularDistribution Ω (u l)) k =
    regularDistribution Ω (f k)

theorem chooseFreezeRadius {x : Space n} (hx : x ∈ U) {B δ : ℝ}
    (hB : 0 ≤ B) (hd : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ Metric.ball x ρ ⊆ (U : Set (Space n)) ∧ B * ρ ≤ δ := by
  obtain ⟨R, hr, hR⟩ := Metric.isOpen_iff.mp U.isOpen x hx
  let ρ := min R (min 1 (δ / (B+1)))
  have hp : 0 < ρ := by unfold ρ; positivity
  refine ⟨ρ, hp, le_trans (min_le_right _ _) (min_le_left _ _),
    (Metric.ball_subset_ball (min_le_left _ _)).trans hR, ?_⟩
  have h : ρ ≤ δ / (B+1) := le_trans (min_le_right _ _) (min_le_right _ _)
  linarith [(le_div_iff₀ (show 0 < B+1 by positivity)).mp h]

omit [Fact (1 ≤ q)] in
theorem System.nearSymbol {lam B δ ρ : ℝ} (t : LocalProblem Ω U r q lam B)
    (hU : U ≤ Ω) (hB : 0 ≤ B) {x : Space n} {a : SymbolMatrix n}
    (hball : Metric.ball x ρ ⊆ (U : Set (Space n))) (small : B * ρ ≤ δ/2)
    (h : dist (t.L.atPoint x) a < δ/2) (y : Space n) (hy : y ∈ Metric.ball x ρ)
    (i j : Fin n) : ‖(t.L.a i j).val y - a i j‖ ≤ δ := by
  rw [dist_eq_norm] at h
  have hentry : ‖(t.L.a i j).val x - a i j‖ ≤ δ/2 :=
    ((norm_le_pi_norm ((t.L.atPoint x - a) i) j).trans
      (norm_le_pi_norm (t.L.atPoint x - a) i)).trans h.le
  exact (norm_sub_le_norm_sub_add_norm_sub _ ((t.L.a i j).val x) _).trans
    ((add_le_add (((t.bounds.1 i j).oscillation hU hB hball hy).trans small) hentry).trans
      (by linarith))

/-- The remaining analytic problem involves only one fixed matrix and small
perturbations on a ball. Its smallness threshold may depend on the matrix.
The radius is fixed before the solution and the operator are chosen. -/
def FrozenLocalEstimate : Prop :=
  ∀ (n r : ℕ), 1 ≤ n → ∀ (p : ℝ) (hp : 1 < p),
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
      simpa using ENNReal.ofReal_le_ofReal hp.le⟩
    ∀ (Ω U : Domain n), RelativelyCompactIn U Ω →
    ∀ lam B : ℝ, 0 < lam → 0 ≤ B →
    ∀ x ∈ (U : Set (Space n)), ∀ a ∈ symbols n lam B,
    ∃ δ : ℝ, 0 < δ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      Metric.ball x ρ ⊆ (U : Set (Space n)) → B * ρ ≤ δ/2 →
      ∃ D : Domain n, x ∈ D ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ t : LocalProblem Ω U r (ENNReal.ofReal p) lam B,
      (∀ y ∈ Metric.ball x ρ, ∀ i j, ‖(t.L.a i j).val y - a i j‖ ≤ δ) →
      Estimate D U (ENNReal.ofReal p) C t.u t.f

set_option maxHeartbeats 800000 in
theorem reduceToFrozen (h : FrozenLocalEstimate) :
    Specs.IndexGeometry.GEO12.InteriorLp.uniformInterior := by
  apply reduceToDerivativePart
  intro n r hn p hp Ω V U hVU hU lam B hlam hB
  let q := ENNReal.ofReal p
  let _ : Fact (1 ≤ q) := ⟨by simpa [q] using ENNReal.ofReal_le_ofReal hp.le⟩
  let I := LocalProblem Ω U r q lam B
  have hUΩ : U ≤ Ω := fun _ hx => hU.2 (subset_closure hx)
  have hVΩ : RelativelyCompactIn V Ω := ⟨hVU.1, hVU.2.trans hUΩ⟩
  have loc (x : Space n) (hx : x ∈ U) : ∃ D : Domain n, x ∈ D ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t : I, Estimate D U q C t.u t.f := by
    apply uniformAtPoint hx (fun t : I => t.u) (fun t => t.f)
      (fun t k => t.hu k U hU) (fun t => t.L.atPoint x)
      (fun t => System.atPoint_mem t.ell t.bounds hx)
    intro a ha
    obtain ⟨δ, hd, hh⟩ := h n r hn p hp Ω U hU lam B hlam hB x hx a ha
    obtain ⟨ρ, hr, hr1, hball, small⟩ := chooseFreezeRadius hx hB (half_pos hd)
    obtain ⟨D, hD, C, hC, he⟩ := hh ρ hr hr1 hball small
    exact ⟨δ/2, half_pos hd, D, hD, C, hC, fun t ht =>
      he t (System.nearSymbol t hUΩ hB hball small ht)⟩
  obtain ⟨C, hC, he⟩ := compactEstimate hVU (fun t : I => t.u) (fun t => t.f)
    (fun t k => t.hu k V hVΩ) loc
  exact ⟨C, hC, fun L ell b u f hu hf eq => he ⟨L, ell, b, u, f, hu, hf, eq⟩⟩


/-- The norm of every derivative represented by the canonical tuple is
bounded by the full norm. -/
theorem derivativeNorm (w : W ℝ U 2 q) (α : P102.U4.SobolevIndex n 2) :
    lpNorm (P102.U4.sobolevDerivative w α) q (domainMeasure U) ≤ ‖w‖ := by
  rw [P102.U4.sobolev_norm U 2 q, ← toReal_eLpNorm, ← Lp.norm_def]
  exact Finset.single_le_sum (fun β _ => norm_nonneg
    (P102.U4.sobolevDerivative w β)) (Finset.mem_univ α)

def diffLinear (U : Domain n) (α : MultiIndex n) :
    Distribution ℝ U →ₗ[ℝ] Distribution ℝ U where
  toFun := distributionDerivative α
  map_add' := P102.U4.distributionPartial_add α
  map_smul' := by
    intro c T
    ext φ
    simp [distributionDerivative, P102.U4.distributionPartial, mul_left_comm]

def minusLap (U : Domain n) : Distribution ℝ U →ₗ[ℝ] Distribution ℝ U :=
  -∑ i : Fin n, diffLinear U {i,i}

theorem minusLap_apply (T : Distribution ℝ U) :
    minusLap U T = -distributionLaplacian T := by
  simp only [minusLap, LinearMap.neg_apply, LinearMap.sum_apply]
  rfl

theorem minusLap_commute (T : Distribution ℝ U) (α : MultiIndex n) :
    minusLap U (distributionDerivative α T) = distributionDerivative α (minusLap U T) := by
  change minusLap U (diffLinear U α T) = diffLinear U α (minusLap U T)
  simp only [minusLap, LinearMap.neg_apply, LinearMap.sum_apply, map_neg, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact (P102.U4.derivative_add n ℝ U {i,i} α T).symm.trans
    ((congrArg (fun β => distributionDerivative β T) (add_comm _ _)).trans
      (P102.U4.derivative_add n ℝ U α {i,i} T))

/-- A solution of Poisson's equation with differentiated Lp right hand
side. The strength of the estimate depends on the order of the datum. -/
def WeakBounds (U : Domain n) (q : ℝ≥0∞) (k : ℕ) (M : ℝ) (v : Space n → ℝ) : Prop :=
  MemLp v q (domainMeasure U) ∧ lpNorm v q (domainMeasure U) ≤ M ∧
    ∀ β : MultiIndex n, β.card ≤ k → ∃ g : Space n → ℝ,
      MemLp g q (domainMeasure U) ∧ lpNorm g q (domainMeasure U) ≤ M ∧
      distributionDerivative β (regularDistribution U v) = regularDistribution U g

theorem weakBoundsDerivative {v : Space n → ℝ} {w : W ℝ U 2 q}
    (hw : RepresentsOn v w) (α : P102.U4.SobolevIndex n 2) {k : ℕ} (hk : k + α.val.card ≤ 2)
    {M : ℝ} (hM : ‖w‖ ≤ M) :
    WeakBounds U q k M (P102.U4.sobolevDerivative w α) := by
  refine ⟨Lp.memLp _, (derivativeNorm w α).trans hM, ?_⟩
  intro β hβ
  let γ : P102.U4.SobolevIndex n 2 := ⟨β + α.val, by rw [Multiset.card_add]; omega⟩
  refine ⟨P102.U4.sobolevDerivative w γ, Lp.memLp _, (derivativeNorm w γ).trans hM, ?_⟩
  rw [← hw.2.2 α]
  exact (P102.U4.derivative_add n ℝ U β α.val _).symm.trans (hw.2.2 γ)

set_option maxHeartbeats 600000 in
theorem differentiatedPoisson (hn : 1 ≤ n) (p : ℝ) (hp : 1 < p)
    (hU : IsCompact (closure (U : Set (Space n)))) :
    let q := ENNReal.ofReal p
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Space n → ℝ, MemLp f q (domainMeasure U) →
      ∀ (α : MultiIndex n) (k : ℕ), k + α.card ≤ 2 →
      ∃ v : Space n → ℝ, WeakBounds U q k (C * lpNorm f q (domainMeasure U)) v ∧
        minusLap U (regularDistribution U v) =
          distributionDerivative α (regularDistribution U f) := by
  let q := ENNReal.ofReal p
  have hq : 1 ≤ q := by simpa [q] using ENNReal.ofReal_le_ofReal hp.le
  let _ : Fact (1 ≤ q) := ⟨hq⟩
  let P : P102.U2.CZLpData.Exponent :=
    ⟨q, by simpa [q] using (ENNReal.ofReal_lt_ofReal_iff (by linarith : (0 : ℝ) < p)).mpr hp,
      ENNReal.ofReal_lt_top⟩
  let K : TopologicalSpace.Compacts (Space n) := ⟨closure (U : Set (Space n)), hU⟩
  obtain ⟨C, hC, h⟩ := P201.Elliptic.NewtonLp.potentialEstimate n hn P K U
    (hU.isBounded.subset subset_closure)
  refine ⟨C, hC, ?_⟩
  intro f hf α k hk
  let F := localizedSource U f
  let v := P201Specs.Elliptic.NewtonHessian.holderPotential F
  have hF : MemLp F q volume := localizedSource_memLp U q f hf
  obtain ⟨_, hv, he, w, hw, hb⟩ := h F hF (localizedSource_support U f hU)
  have hrep : RepresentsOn v w := representsOn_of_ae (hv.locallyIntegrableOn _) w hw
  let a : P102.U4.SobolevIndex n 2 := ⟨α, by omega⟩
  have hnorm : ‖w‖ ≤ C * lpNorm f q (domainMeasure U) := by
    simpa only [F, P, localizedSource_norm, toReal_eLpNorm] using hb
  refine ⟨P102.U4.sobolevDerivative w a, weakBoundsDerivative hrep a hk hnorm, ?_⟩
  have hlocal : minusLap U (regularDistribution U v) = regularDistribution U f := by
    rw [minusLap_apply]
    refine (poisson_restrict (show U ≤ (⊤ : Domain n) from le_top)
      (hv.locallyIntegrableOn _) ((hF.locallyIntegrable hq).locallyIntegrableOn _) he).trans ?_
    exact (P102.U4.regular_injectivity n ℝ U F f ((hF.locallyIntegrable hq).locallyIntegrableOn _)
      (domainLoc hf)).mpr ((ae_restrict_mem U.isOpen.measurableSet).mono
        (fun x hx => indicator_of_mem hx f))
  rw [← hrep.2.2 a, minusLap_commute, hlocal]


variable {k : ℕ} {M : ℝ} {v : Space n → ℝ}

theorem WeakBounds.restrict (hv : WeakBounds U q k M v) (h : V ≤ U) :
    WeakBounds V q k M v := by
  have le : domainMeasure V ≤ domainMeasure U := Measure.restrict_mono h le_rfl
  have mono (f : Space n → ℝ) (hf : MemLp f q (domainMeasure U)) :
      lpNorm f q (domainMeasure V) ≤ lpNorm f q (domainMeasure U) :=
    ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure f le)
  refine ⟨hv.1.mono_measure le, (mono v hv.1).trans hv.2.1, ?_⟩
  intro β hβ
  obtain ⟨g, hg, hb, he⟩ := hv.2.2 β hβ
  exact ⟨g, hg.mono_measure le, (mono g hg).trans hb,
    restrictWeakDerivative h (domainLoc hv.1) (domainLoc hg) he⟩

theorem WeakBounds.sum {ι : Type*} [Fintype ι] {g : ι → Space n → ℝ} {A : ι → ℝ}
    (hg : ∀ i, WeakBounds U q k (A i) (g i)) :
    WeakBounds U q k (∑ i, A i) (∑ i, g i) := by
  refine ⟨memLp_finsetSum' _ (fun i _ => (hg i).1),
    (lpNorm_sum_le (fun i _ => (hg i).1) Fact.out).trans
      (Finset.sum_le_sum fun i _ => (hg i).2.1), ?_⟩
  intro β hβ
  choose G hG hb he using fun i => (hg i).2.2 β hβ
  refine ⟨∑ i, G i, memLp_finsetSum' _ (fun i _ => hG i),
    (lpNorm_sum_le (fun i _ => hG i) Fact.out).trans (Finset.sum_le_sum fun i _ => hb i), ?_⟩
  have eq (f : ι → Space n → ℝ) (hf : ∀ i, MemLp (f i) q (domainMeasure U)) :
      regularDistribution U (∑ i, f i) = ∑ i, regularDistribution U (f i) :=
    P201.Heat.regularDistribution_sum _ f (fun i _ => domainLoc (hf i))
  rw [eq g (fun i => (hg i).1), eq G hG]
  exact (map_sum (diffLinear U β) (fun i => regularDistribution U (g i)) Finset.univ).trans
    (Finset.sum_congr rfl fun i _ => he i)

theorem weakBoundsSub {u : Space n → ℝ} {A : ℝ}
    (hu : WeakBounds U q k A u) (hv : WeakBounds U q k M v) :
    WeakBounds U q k (A+M) (u-v) := by
  refine ⟨hu.1.sub hv.1, (lpNorm_sub_le hu.1 Fact.out).trans
    (add_le_add hu.2.1 hv.2.1), ?_⟩
  intro β hβ
  obtain ⟨g, hg, bg, eg⟩ := hu.2.2 β hβ
  obtain ⟨f, hf, bf, ef⟩ := hv.2.2 β hβ
  refine ⟨g-f, hg.sub hf, (lpNorm_sub_le hg Fact.out).trans (add_le_add bg bf), ?_⟩
  have eq : regularDistribution U (u-v) = regularDistribution U u - regularDistribution U v :=
    P201.Heat.regularDistribution_sub (domainLoc hu.1) (domainLoc hv.1)
  rw [eq, show ∀ X Y, distributionDerivative β (X - Y : Distribution ℝ U) =
      distributionDerivative β X - distributionDerivative β Y from
    fun X Y => map_sub (diffLinear U β) X Y, eg, ef]
  exact (P201.Heat.regularDistribution_sub (domainLoc hg) (domainLoc hf)).symm

omit [Fact (1 ≤ q)] in
theorem WeakBounds.mono {A : ℝ} (hv : WeakBounds U q k M v) (h : M ≤ A) :
    WeakBounds U q k A v := by
  refine ⟨hv.1, hv.2.1.trans h, ?_⟩
  intro β hβ
  obtain ⟨g, hg, hb, he⟩ := hv.2.2 β hβ
  exact ⟨g, hg, hb.trans h, he⟩

theorem weakBoundsRepresented {w : W ℝ U 2 q} (hw : RepresentsOn v w)
    (hk : k ≤ 2) : WeakBounds U q k ‖w‖ v := by
  refine ⟨MemLp.ae_eq hw.1 (Lp.memLp _), ?_, ?_⟩
  · rw [← toReal_eLpNorm, ← eLpNorm_congr_ae hw.1, ← Lp.norm_def]
    exact underlying_norm_le w
  intro β hβ
  let α : P102.U4.SobolevIndex n 2 := ⟨β, hβ.trans hk⟩
  exact ⟨P102.U4.sobolevDerivative w α, Lp.memLp _, derivativeNorm w α, hw.2.2 α⟩


theorem harmonicTransfer (hn : 1 ≤ n) (hVU : RelativelyCompactIn V U)
    (hU : IsCompact (closure (U : Set (Space n)))) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (u v : Space n → ℝ) (k : ℕ) (M : ℝ), k ≤ 2 →
      MemLp u q (domainMeasure U) → WeakBounds U q k M v →
      minusLap U (regularDistribution U u) = minusLap U (regularDistribution U v) →
      WeakBounds V q k (M + H * (M + lpNorm u q (domainMeasure U))) u := by
  obtain ⟨H, hH, h⟩ := harmonic_sobolev_lp_estimate hn U V
    (hU.isBounded.subset subset_closure) hVU q
  refine ⟨H, hH, ?_⟩
  intro u v k M hk hu hv he
  have hle : V ≤ U := fun _ hx => hVU.2 (subset_closure hx)
  have hsub := hv.1.sub hu
  have hz : distributionLaplacian (regularDistribution U (v-u)) = 0 := by
    have eq : regularDistribution U (v-u) = regularDistribution U v - regularDistribution U u :=
      P201.Heat.regularDistribution_sub (domainLoc hv.1) (domainLoc hu)
    apply neg_eq_zero.mp
    rw [← minusLap_apply, eq, map_sub, he, sub_self]
  obtain ⟨g, hs, hh, hr, _⟩ := P201.Weyl.weyl hn U (regularDistribution U (v-u)) hz
  have hae := (P102.U4.regular_injectivity n ℝ U g (v-u)
    (hs.continuousOn.locallyIntegrableOn U.isOpen.measurableSet) (domainLoc hsub)).mp hr
  obtain ⟨w, hw, hb⟩ := h g hs hh (MemLp.ae_eq hae.symm hsub)
  have hw' : RepresentsOn (v-u) w := representsOn_of_ae
    ((domainLoc hsub).mono_set hle) w
    (hw.1.trans (ae_mono (Measure.restrict_mono hle le_rfl) hae))
  rw [eLpNorm_congr_ae hae] at hb
  have bound : ‖w‖ ≤ H * (M + lpNorm u q (domainMeasure U)) :=
    hb.trans (mul_le_mul_of_nonneg_left
      ((lpNorm_sub_le hv.1 Fact.out).trans (add_le_add hv.2.1 le_rfl)) hH)
  have hweak := weakBoundsSub (hv.restrict hle) ((weakBoundsRepresented hw' hk).mono bound)
  rwa [sub_sub_cancel] at hweak

/- Interior regularity for the negative flat Laplacian with a sum of
derivatives of Lp functions on the right. For k = 1 this allows a drift
written as a divergence. -/
set_option maxHeartbeats 600000 in
theorem poissonSum (hn : 1 ≤ n) (p : ℝ) (hp : 1 < p)
    (hVU : RelativelyCompactIn V U) (hU : IsCompact (closure (U : Set (Space n)))) :
    let q := ENNReal.ofReal p
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ι : Type) [Fintype ι] (α : ι → MultiIndex n)
      (f : ι → Space n → ℝ) (u : Space n → ℝ) (k : ℕ), k ≤ 2 →
      (∀ i, k + (α i).card ≤ 2) →
      (∀ i, MemLp (f i) q (domainMeasure U)) → MemLp u q (domainMeasure U) →
      minusLap U (regularDistribution U u) =
        ∑ i, distributionDerivative (α i) (regularDistribution U (f i)) →
      WeakBounds V q k (C * (lpNorm u q (domainMeasure U) +
        ∑ i, lpNorm (f i) q (domainMeasure U))) u := by
  let q := ENNReal.ofReal p
  let _ : Fact (1 ≤ q) := ⟨by simpa [q] using ENNReal.ofReal_le_ofReal hp.le⟩
  obtain ⟨A, hA, ha⟩ := differentiatedPoisson hn p hp hU
  obtain ⟨H, hH, hh⟩ := harmonicTransfer hn hVU hU q
  refine ⟨A + H * (A + 1), by positivity, ?_⟩
  intro ι _ α f u k hk hα hf hu he
  choose v hv hvEq using fun i => ha (f i) (hf i) (α i) k (hα i)
  have hsum := WeakBounds.sum hv
  rw [← Finset.mul_sum] at hsum
  have hreg : regularDistribution U (∑ i, v i) = ∑ i, regularDistribution U (v i) :=
    P201.Heat.regularDistribution_sum _ v (fun i _ => domainLoc (hv i).1)
  have eq : minusLap U (regularDistribution U u) =
      minusLap U (regularDistribution U (∑ i, v i)) := by
    rw [hreg, map_sum, he]
    exact Finset.sum_congr rfl fun i _ => (hvEq i).symm
  apply (hh u _ k _ hk hu hsum eq).mono
  let F := ∑ i, lpNorm (f i) q (domainMeasure U)
  let N := lpNorm u q (domainMeasure U)
  have hF : 0 ≤ F := Finset.sum_nonneg fun _ _ => lpNorm_nonneg
  have hN : 0 ≤ N := lpNorm_nonneg
  change A * F + H * (A * F + N) ≤ (A + H * (A + 1)) * (N + F)
  linarith [mul_nonneg hA hN, mul_nonneg hH hF, mul_nonneg (mul_nonneg hH hA) hN]


open P102.U4 (coefficientPartial)
private theorem regNeg {g : Space n → ℝ} (hg : MemLp g q (domainMeasure U)) :
    regularDistribution U (-g) = -regularDistribution U g := by
  ext φ
  rw [P201.Weyl.regular_apply U _ (domainLoc hg.neg), neg_apply,
    P201.Weyl.regular_apply U _ (domainLoc hg)]
  simp [neg_mul, integral_neg]

private theorem regMul (b : SmoothCoefficient ℝ U) {g : Space n → ℝ}
    (hg : MemLp g q (domainMeasure U)) :
    regularDistribution U (b.val * g) = distributionMultiply b (regularDistribution U g) :=
  (localProduct Fact.out b (q := q) (u := g) (fun _ h =>
    hg.mono_measure (Measure.restrict_mono (fun _ hx => h.2 (subset_closure hx)) le_rfl))).2

private theorem regZeroOrder (g : Space n → ℝ) :
    distributionDerivative 0 (regularDistribution U g) = regularDistribution U g :=
  P102.U4.derivative_zero n ℝ U _

private theorem derivativeProduct (b : SmoothCoefficient ℝ U) (i : Fin n)
    {g : Space n → ℝ} (hg : MemLp g q (domainMeasure U))
    (hb : MemLp (b.val * g) q (domainMeasure U)) :
    regularDistribution U ((coefficientPartial i b).val * g) +
      distributionDerivative {i} (regularDistribution U (-(b.val * g))) =
      -distributionMultiply b (distributionDerivative {i} (regularDistribution U g)) := by
  rw [regNeg hb, regMul b hg, regMul _ hg, show ∀ T : Distribution ℝ U,
      distributionDerivative {i} (-T) = -distributionDerivative {i} T from
    fun T => map_neg (diffLinear U {i}) T]
  simp only [distributionDerivative, distributionMultiply, P102.U4.distributionMultiplier_productRule]
  abel

theorem JetBound.partial {B : ℝ} {b : SmoothCoefficient ℝ U} (hb : JetBound U B b)
    (i : Fin n) (x : Space n) (hx : x ∈ U) : ‖(coefficientPartial i b).val x‖ ≤ B := by
  have h : ‖fderiv ℝ b.val x‖ ≤ B := by simpa using hb x hx 1 (by decide)
  apply ((fderiv ℝ b.val x).le_opNorm (P102.U4.coordinateVector n i)).trans
  simpa [P102.U4.coordinateVector] using h

def cutCoeff (h : U ≤ Ω) (b : SmoothCoefficient ℝ Ω) : SmoothCoefficient ℝ U :=
  ⟨b.val, b.property.mono h⟩

theorem restrictProduct (h : U ≤ Ω) (b : SmoothCoefficient ℝ Ω) (T : Distribution ℝ Ω) :
    P102.U4.restrictDistribution h (distributionMultiply b T) =
      distributionMultiply (cutCoeff h b) (P102.U4.restrictDistribution h T) := by
  ext φ
  change T (P102.U4.testMultiplier b (P102.U4.zeroExtension ℝ h φ)) =
    T (P102.U4.zeroExtension ℝ h (P102.U4.testMultiplier (cutCoeff h b) φ))
  congr 1
  ext x
  rw [P102.U4.testMultiplier_apply, (P102.U4.zeroExtensionProperties n ℝ U Ω h φ).1,
    (P102.U4.zeroExtensionProperties n ℝ U Ω h _).1, P102.U4.testMultiplier_apply]
  rfl

variable {J : Type} [Fintype J]

def DriftEquation (U : Domain n) (i : J → Fin n) (b : J → SmoothCoefficient ℝ U)
    (v : J → Space n → ℝ) (u f : Space n → ℝ) : Prop :=
  minusLap U (regularDistribution U u) +
    (∑ j, distributionMultiply (b j)
      (distributionDerivative {i j} (regularDistribution U (v j)))) = regularDistribution U f

theorem DriftEquation.restrict {i : J → Fin n} {b : J → SmoothCoefficient ℝ Ω}
    {v : J → Space n → ℝ} {u f : Space n → ℝ} (he : DriftEquation Ω i b v u f)
    (h : U ≤ Ω) (hu : LocallyIntegrableOn u Ω volume)
    (hf : LocallyIntegrableOn f Ω volume) (hv : ∀ j, LocallyIntegrableOn (v j) Ω volume) :
    DriftEquation U i (fun j => cutCoeff h (b j)) v u f := by
  unfold DriftEquation at he ⊢
  rw [minusLap_apply] at he ⊢
  have eq := congrArg (P102.U4.distributionRestriction h) he
  rw [map_add, map_sum, map_neg] at eq
  have hreg (g : Space n → ℝ) (hg : LocallyIntegrableOn g Ω volume) :
      P102.U4.distributionRestriction h (regularDistribution Ω g) = regularDistribution U g :=
    P201.Weyl.regular_restriction h g hg
  have hl : P102.U4.distributionRestriction h (distributionLaplacian (regularDistribution Ω u)) =
      distributionLaplacian (regularDistribution U u) :=
    (restrict_laplacian h _).trans (congrArg distributionLaplacian (hreg u hu))
  rw [hl, hreg f hf] at eq
  refine Eq.trans ?_ eq
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  symm
  refine (restrictProduct h _ _).trans ?_
  exact congrArg (distributionMultiply (cutCoeff h (b j)))
    ((restrict_derivative h _ _).trans (congrArg (distributionDerivative {i j}) (hreg _ (hv j))))


def LpBound (U : Domain n) (q : ℝ≥0∞) (M : ℝ) (g : Space n → ℝ) :=
  MemLp g q (domainMeasure U) ∧ lpNorm g q (domainMeasure U) ≤ M

omit [Fact (1 ≤ q)] in
private theorem lpBoundMul {B : ℝ} (hB : 0 ≤ B)
    (b : SmoothCoefficient ℝ U) (hb : ∀ x ∈ (U : Set (Space n)), ‖b.val x‖ ≤ B)
    {g : Space n → ℝ} (hg : LpBound U q M g) :
    LpBound U q (B*M) (b.val * g) := by
  obtain ⟨hm, hn⟩ := coefficientLp b hg.1 le_rfl hB hb
  exact ⟨hm, hn.trans (mul_le_mul_of_nonneg_left hg.2 hB)⟩

set_option maxHeartbeats 700000 in
theorem driftFirst (hn : 1 ≤ n) (p : ℝ) (hp : 1 < p)
    (hVU : RelativelyCompactIn V U) (hU : IsCompact (closure (U : Set (Space n))))
    (J : Type) [Fintype J] {B : ℝ} (hB : 0 ≤ B) :
    let q := ENNReal.ofReal p
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : J → Fin n) (b : J → SmoothCoefficient ℝ U)
      (v : J → Space n → ℝ) (u f : Space n → ℝ) (M : ℝ),
      (∀ j, JetBound U B (b j)) → (∀ j, LpBound U q M (v j)) →
      LpBound U q M u → LpBound U q M f → DriftEquation U i b v u f →
      WeakBounds V q 1 (C*M) u := by
  let q := ENNReal.ofReal p
  let _ : Fact (1 ≤ q) := ⟨by simpa [q] using ENNReal.ofReal_le_ofReal hp.le⟩
  obtain ⟨A, hA, h⟩ := poissonSum hn p hp hVU hU
  refine ⟨A * (2 + 2 * Fintype.card J * B), by positivity, ?_⟩
  intro i b v u f M hb hv hu hf eq
  let d := fun j => coefficientPartial (i j) (b j)
  have h1 (j) := lpBoundMul hB (b j)
    (fun x hx => by simpa using hb j x hx 0 (by decide)) (hv j)
  have h2 (j) := lpBoundMul hB (d j) ((hb j).partial (i j)) (hv j)
  let α : Option (J ⊕ J) → MultiIndex n :=
    fun a => a.elim 0 (Sum.elim (fun _ => 0) (fun j => {i j}))
  let g : Option (J ⊕ J) → Space n → ℝ :=
    fun a => a.elim f (Sum.elim (fun j => (d j).val * v j) (fun j => -((b j).val * v j)))
  have ha (a) : 1 + (α a).card ≤ 2 := by
    rcases a with _ | (j | j) <;> simp [α]
  have hg (a) : MemLp (g a) q (domainMeasure U) := by
    rcases a with _ | (j | j)
    · exact hf.1
    · exact (h2 j).1
    · exact (h1 j).1.neg
  have he : minusLap U (regularDistribution U u) =
      ∑ a, distributionDerivative (α a) (regularDistribution U (g a)) := by
    rw [Fintype.sum_option, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    unfold DriftEquation at eq
    rw [eq_sub_iff_add_eq.mpr eq, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · exact (regZeroOrder f).symm
    apply Finset.sum_congr rfl
    intro j _
    change _ = distributionDerivative 0 (regularDistribution U ((d j).val * v j)) + _
    rw [regZeroOrder]
    exact (derivativeProduct (b j) (i j) (hv j).1 (h1 j).1).symm
  apply (h _ α g u 1 (by decide) ha hg hu.1 he).mono
  rw [Fintype.sum_option, Fintype.sum_sum_type, mul_assoc A]
  apply mul_le_mul_of_nonneg_left _ hA
  have hneg (j) : lpNorm (-((b j).val * v j)) q (domainMeasure U) ≤ B*M := by
    rw [lpNorm_neg]
    exact (h1 j).2
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => (h2 j).2)
  have hsum' := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hneg j)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum hsum'
  exact (add_le_add hu.2 (add_le_add hf.2 (add_le_add hsum hsum'))).trans (by ring_nf; exact le_rfl)


theorem WeakBounds.sobolev (hv : WeakBounds U q 2 M v) :
    ∃ w : W ℝ U 2 q, RepresentsOn v w ∧
      ‖w‖ ≤ Fintype.card (P102.U4.SobolevIndex n 2) * M := by
  choose D hD hb he using fun α : P102.U4.SobolevIndex n 2 => hv.2.2 α.val α.property
  obtain ⟨w, hw, hn⟩ := exists_sobolev_of_weak_derivatives U q v hv.1 D hD he
  refine ⟨w, hw, ?_⟩
  rw [hn]
  apply (Finset.sum_le_sum (s := Finset.univ) (fun α _ => hb α)).trans
  simp

set_option maxHeartbeats 600000 in
theorem driftSecond (hn : 1 ≤ n) (p : ℝ) (hp : 1 < p)
    (hVU : RelativelyCompactIn V U) (hU : IsCompact (closure (U : Set (Space n))))
    (J : Type) [Fintype J] {B : ℝ} (hB : 0 ≤ B) :
    let q := ENNReal.ofReal p
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : J → Fin n) (b : J → SmoothCoefficient ℝ U)
      (v : J → Space n → ℝ) (u f : Space n → ℝ) (M R : ℝ),
      (∀ j, JetBound U B (b j)) → (∀ j, WeakBounds U q 1 R (v j)) →
      LpBound U q M u → LpBound U q M f → DriftEquation U i b v u f →
      WeakBounds V q 2 (C * (2*M + Fintype.card J * B * R)) u := by
  let q := ENNReal.ofReal p
  let _ : Fact (1 ≤ q) := ⟨by simpa [q] using ENNReal.ofReal_le_ofReal hp.le⟩
  obtain ⟨A, hA, h⟩ := poissonSum hn p hp hVU hU
  refine ⟨A, hA, ?_⟩
  intro i b v u f M R hb hv hu hf eq
  choose d hd hdB hdE using fun j =>
    (hv j).2.2 ({i j} : MultiIndex n) (by simp)
  have hd' (j) : LpBound U q R (d j) := ⟨hd j, hdB j⟩
  have h1 (j) := lpBoundMul hB (b j)
    (fun x hx => by simpa using hb j x hx 0 (by decide)) (hd' j)
  let g : Option J → Space n → ℝ := fun a => a.elim f (fun j => -((b j).val * d j))
  have hg (a) : MemLp (g a) q (domainMeasure U) := by
    cases a with
    | none => exact hf.1
    | some j => exact (h1 j).1.neg
  have he : minusLap U (regularDistribution U u) =
      ∑ a, distributionDerivative 0 (regularDistribution U (g a)) := by
    simp only [regZeroOrder]
    rw [Fintype.sum_option]
    unfold DriftEquation at eq
    rw [eq_sub_iff_add_eq.mpr eq, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    apply congrArg (regularDistribution U f + ·)
    apply Finset.sum_congr rfl
    intro j _
    change _ = regularDistribution U (-((b j).val * d j))
    rw [hdE j, regNeg (h1 j).1, regMul _ (hd j)]
  apply (h _ (fun _ => 0) g u 2 le_rfl (by simp) hg hu.1 he).mono
  rw [Fintype.sum_option]
  apply mul_le_mul_of_nonneg_left _ hA
  have hneg (j) : lpNorm (g (some j)) q (domainMeasure U) ≤ B*R := by
    change lpNorm (-((b j).val * d j)) _ _ ≤ _
    rw [lpNorm_neg]
    exact (h1 j).2
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hneg j)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  exact (add_le_add hu.2 (add_le_add hf.2 hsum)).trans (by ring_nf; exact le_rfl)

omit [Fact (1 ≤ q)] in
theorem LpBound.restrict {g : Space n → ℝ} (hg : LpBound U q M g) (h : V ≤ U) :
    LpBound V q M g := by
  have le : domainMeasure V ≤ domainMeasure U := Measure.restrict_mono h le_rfl
  exact ⟨hg.1.mono_measure le,
    (ENNReal.toReal_mono hg.1.eLpNorm_ne_top (eLpNorm_mono_measure g le)).trans hg.2⟩

theorem System.flatDriftEquation {L : System Ω r} (ha : L.FlatPrincipal)
    {u f : Data n r} (l : Fin r)
    (he : L.derivativePart (fun j => regularDistribution Ω (u j)) l =
      regularDistribution Ω (f l)) :
    DriftEquation Ω (fun j : Fin r × Fin n => j.2)
      (fun j => L.b l j.1 j.2) (fun j => u j.1) (u l) (f l) := by
  have ha' (i j : Fin n) := multiplier_constant (L.a i j)
    (distributionDerivative {i,j} (regularDistribution Ω (u l))) _ (ha i j)
  simp only [System.derivativePart, ha', ite_smul] at he
  unfold DriftEquation
  rw [minusLap_apply, Fintype.sum_prod_type]
  simpa [distributionLaplacian] using he


def System.onDomain (L : System Ω r) (h : U ≤ Ω) : System U r where
  a i j := cutCoeff h (L.a i j)
  b l j i := cutCoeff h (L.b l j i)
  c l j := cutCoeff h (L.c l j)

theorem System.restrictDerivativePart (L : System Ω r) (h : U ≤ Ω)
    (u : Data n r) (hu : ∀ j, LocallyIntegrableOn (u j) Ω volume) (k : Fin r) :
    P102.U4.restrictDistribution h
      (L.derivativePart (fun l => regularDistribution Ω (u l)) k) =
    (L.onDomain h).derivativePart (fun l => regularDistribution U (u l)) k := by
  have term (a : SmoothCoefficient ℝ Ω) (α : MultiIndex n) (j : Fin r) :
      P102.U4.distributionRestriction h
          (distributionMultiply a (distributionDerivative α (regularDistribution Ω (u j)))) =
        distributionMultiply (cutCoeff h a)
          (distributionDerivative α (regularDistribution U (u j))) := by
    refine (restrictProduct h _ _).trans ?_
    exact congrArg (distributionMultiply (cutCoeff h a))
      ((restrict_derivative h _ _).trans (congrArg (distributionDerivative α)
        (P201.Weyl.regular_restriction h _ (hu j))))
  change P102.U4.distributionRestriction h _ = _
  simp only [derivativePart, map_add, map_neg, map_sum, term, onDomain]

set_option maxHeartbeats 800000 in
theorem flatDriftBound (hn : 1 ≤ n) (p : ℝ) (hp : 1 < p)
    (hVU : RelativelyCompactIn V U) (hU : IsCompact (closure (U : Set (Space n))))
    {B : ℝ} (hB : 0 ≤ B) (r : ℕ) :
    let q := ENNReal.ofReal p
    letI : Fact (1 ≤ q) := ⟨by simpa [q] using ENNReal.ofReal_le_ofReal hp.le⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : System U r), L.FlatPrincipal →
      (∀ k l i, JetBound U B (L.b k l i)) →
      ∀ (u f : Data n r), (∀ k, MemLp (u k) q (domainMeasure U)) →
      (∀ k, MemLp (f k) q (domainMeasure U)) →
      (∀ k, L.derivativePart (fun l => regularDistribution U (u l)) k =
        regularDistribution U (f k)) → Estimate V U q C u f := by
  let q := ENNReal.ofReal p
  have hq : 1 ≤ q := by simpa [q] using ENNReal.ofReal_le_ofReal hp.le
  let _ : Fact (1 ≤ q) := ⟨hq⟩
  let J := Fin r × Fin n
  obtain ⟨D, hDU, hVD⟩ := P102.U4.DifferenceQuotient.exists_relativelyCompact_open hVU.1 hVU.2
  have hle : D ≤ U := fun _ hx => hDU.2 (subset_closure hx)
  obtain ⟨A, hA, h1⟩ := driftFirst hn p hp hDU hU J hB
  obtain ⟨C, hC, h2⟩ := driftSecond hn p hp
    (show RelativelyCompactIn V D from ⟨hVU.1,hVD⟩) hDU.1 J hB
  let K := Fintype.card (P102.U4.SobolevIndex n 2) *
    (C * (2 + Fintype.card J * B * A))
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨r * K, by positivity, ?_⟩
  intro L ha hb u f hu hf he
  let M := ∑ j, (lpNorm (f j) q (domainMeasure U) + lpNorm (u j) q (domainMeasure U))
  have bound (j) : lpNorm (f j) q (domainMeasure U) + lpNorm (u j) q (domainMeasure U) ≤ M :=
    Finset.single_le_sum (f := fun l => lpNorm (f l) q (domainMeasure U) +
      lpNorm (u l) q (domainMeasure U))
      (fun _ _ => add_nonneg lpNorm_nonneg lpNorm_nonneg) (Finset.mem_univ j)
  have bu (j) : LpBound U q M (u j) :=
    ⟨hu j, (le_add_of_nonneg_left lpNorm_nonneg).trans (bound j)⟩
  have bf (j) : LpBound U q M (f j) :=
    ⟨hf j, (le_add_of_nonneg_right lpNorm_nonneg).trans (bound j)⟩
  have eq (l) := System.flatDriftEquation ha (u := u) (f := f) l (he l)
  have first (l) : WeakBounds D q 1 (A*M) (u l) :=
    h1 (fun j => j.2) (fun j => L.b l j.1 j.2) (fun j => u j.1) (u l) (f l) M
      (fun j => hb l j.1 j.2) (fun j => bu j.1) (bu l) (bf l) (eq l)
  have second (l) : WeakBounds V q 2
      (C * (2*M + Fintype.card J * B * (A*M))) (u l) := by
    have eq' := (eq l).restrict hle (domainLoc (hu l)) (domainLoc (hf l))
      (fun j => domainLoc (hu j.1))
    have hb' (j : J) : JetBound D B (cutCoeff hle (L.b l j.1 j.2)) :=
      fun x hx => hb l j.1 j.2 x (hle hx)
    exact h2 (fun j => j.2) (fun j => cutCoeff hle (L.b l j.1 j.2))
      (fun j => u j.1) (u l) (f l) M (A*M) hb'
      (fun j => first j.1) ((bu l).restrict hle) ((bf l).restrict hle) eq'
  choose w hw hn' using fun l => (second l).sobolev
  refine ⟨w, hw, ?_⟩
  change (∑ l, ‖w l‖) ≤ r * K * M
  calc
    _ ≤ ∑ _l : Fin r, K*M := by
      apply Finset.sum_le_sum
      intro l _
      exact (hn' l).trans (le_of_eq (by unfold K; ring))
    _ = _ := by simp [mul_assoc]

set_option maxHeartbeats 800000 in
theorem flatLowerOrder (hn : 1 ≤ n) (p : ℝ) (hp : 1 < p)
    (hVU : RelativelyCompactIn V U) (hU : RelativelyCompactIn U Ω)
    {B : ℝ} (hB : 0 ≤ B) (r : ℕ) :
    let q := ENNReal.ofReal p
    letI : Fact (1 ≤ q) := ⟨by simpa [q] using ENNReal.ofReal_le_ofReal hp.le⟩
    let hle : U ≤ Ω := fun _ hx => hU.2 (subset_closure hx)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : System Ω r), (L.onDomain hle).FlatPrincipal →
      (∀ k l i, JetBound U B (L.b k l i)) → (∀ k l, JetBound U B (L.c k l)) →
      ∀ (u f : Data n r), (∀ k, LocallyMemLp Ω q (u k)) →
      (∀ k, LocallyMemLp Ω q (f k)) →
      (∀ k, L.apply (fun l => regularDistribution Ω (u l)) k =
        regularDistribution Ω (f k)) → Estimate V U q C u f := by
  let q := ENNReal.ofReal p
  have hq : 1 ≤ q := by simpa [q] using ENNReal.ofReal_le_ofReal hp.le
  let _ : Fact (1 ≤ q) := ⟨hq⟩
  let hle : U ≤ Ω := fun _ hx => hU.2 (subset_closure hx)
  obtain ⟨C, hC, h⟩ := flatDriftBound hn p hp hVU hU.1 hB r
  refine ⟨C * (1+r*B), by positivity, ?_⟩
  intro L ha hb hc u f hu hf he
  refine withPotential hU hC hB L.c hc u f hu hf
    (L.derivativePart (fun l => regularDistribution Ω (u l))) ?_ ?_
  · intro k
    exact (L.apply_decomposition (fun l => regularDistribution Ω (u l)) k).symm.trans (he k)
  intro g hg eg
  apply h (L.onDomain hle) ha hb u g (fun k => hu k U hU) (fun k => hg k U hU)
  intro k
  refine (L.restrictDerivativePart hle u (fun l => (hu l).locallyIntegrableOn hq) k).symm.trans ?_
  exact (congrArg (P102.U4.restrictDistribution hle) (eg k)).trans
    (P201.Weyl.regular_restriction hle _ ((hg k).locallyIntegrableOn hq))


open P102.U4.DifferenceQuotient (integral_mul_bound exists_density_of_test_bound)
open scoped NNReal Topology
open Filter

private theorem testPairBound {s : ℝ≥0∞} [Fact (1 ≤ s)] [ENNReal.HolderConjugate q s]
    (hv : MemLp v q (domainMeasure U)) (φ : Test ℝ U) :
    ‖regularDistribution U v φ‖ ≤ lpNorm v q (domainMeasure U) *
      lpNorm φ s (domainMeasure U) := by
  rw [P102.U4.regular_pairing n ℝ U v (domainLoc hv) φ, mul_comm]
  exact integral_mul_bound hv (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport)

private theorem testDerivativeBound {s : ℝ≥0∞} [Fact (1 ≤ s)]
    [ENNReal.HolderConjugate q s] (hv : MemLp v q (domainMeasure U))
    (α : MultiIndex n) (φ : Test ℝ U) :
    ‖distributionDerivative α (regularDistribution U v) φ‖ ≤ lpNorm v q (domainMeasure U) *
      lpNorm (P102.U4.testPartialWord U (α.sort (· ≤ ·)) φ) s (domainMeasure U) := by
  let ψ := P102.U4.testPartialWord U (α.sort (· ≤ ·)) φ
  change ‖(-1 : ℝ)^α.card * regularDistribution U v ψ‖ ≤ _
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact testPairBound (s := s) hv ψ

/- Lp convergence preserves a uniform weak derivative bound, by testing
the limit and using Lp duality. No weakly convergent subsequence is needed. -/
set_option maxHeartbeats 500000 in
theorem closedWeakBounds (hq : 1 < q) (ht : q ≠ ⊤)
    (hv : LpBound U q M v) (hM : 0 ≤ M)
    (err : ℕ → ℝ) (herr : Tendsto err atTop (𝓝 0))
    (app : ∀ j, ∃ w : Space n → ℝ, WeakBounds U q k M w ∧
      lpNorm (v-w) q (domainMeasure U) ≤ err j) :
    WeakBounds U q k M v := by
  obtain ⟨s, hs, hst, hqs⟩ :=
    ExpandedFA.Sobolev.Translation.exists_interior_holder_conjugate hq ht
  let _ : Fact (1 ≤ s) := ⟨hs.le⟩
  let _ : ENNReal.HolderConjugate q s := hqs
  refine ⟨hv.1, hv.2, ?_⟩
  intro α hα
  let T := distributionDerivative α (regularDistribution U v)
  let C : ℝ≥0 := ⟨M, hM⟩
  have bound (φ : Test ℝ U) :
      ‖T φ‖ ≤ C * (eLpNorm φ s (domainMeasure U)).toReal := by
    let P := lpNorm φ s (domainMeasure U)
    let N := lpNorm (P102.U4.testPartialWord U (α.sort (· ≤ ·)) φ) s (domainMeasure U)
    have lim : Tendsto (fun j => err j * N + M * P) atTop (𝓝 (M * P)) := by
      simpa using (herr.mul_const N).add_const (M * P)
    apply ge_of_tendsto' lim
    intro j
    obtain ⟨w, hw, he⟩ := app j
    obtain ⟨g, hg, hb, hder⟩ := hw.2.2 α hα
    have eq : regularDistribution U (v-w) = regularDistribution U v - regularDistribution U w :=
      P201.Heat.regularDistribution_sub (domainLoc hv.1) (domainLoc hw.1)
    have hd : distributionDerivative α (regularDistribution U (v-w)) = T - regularDistribution U g := by
      rw [eq, ← hder]
      exact map_sub (diffLinear U α) _ _
    have h1 := (testDerivativeBound (s := s) (hv.1.sub hw.1) α φ).trans
      (mul_le_mul_of_nonneg_right he lpNorm_nonneg)
    rw [hd, sub_apply] at h1
    have h2 := (testPairBound (s := s) hg φ).trans
      (mul_le_mul_of_nonneg_right hb lpNorm_nonneg)
    exact (norm_le_norm_sub_add (T φ) (regularDistribution U g φ)).trans (add_le_add h1 h2)
  obtain ⟨g, hg, he⟩ := exists_density_of_test_bound U q s hst T C bound
  refine ⟨g, Lp.memLp _, ?_, he⟩
  exact ENNReal.toReal_mono (ENNReal.coe_ne_top (r := C)) hg


/-- An iterative correction only needs to control the error in Lp on U.
The derivative bounds are required on the smaller domain V. -/
theorem weakCorrection (hq : 1 < q) (ht : q ≠ ⊤) (h : V ≤ U)
    (hv : MemLp v q (domainMeasure U)) (hM : lpNorm v q (domainMeasure U) ≤ M)
    (step : ∀ w : Space n → ℝ, MemLp w q (domainMeasure U) →
      WeakBounds V q k M w →
      lpNorm (v-w) q (domainMeasure U) ≤ lpNorm v q (domainMeasure U) →
      ∃ z : Space n → ℝ, MemLp z q (domainMeasure U) ∧ WeakBounds V q k M z ∧
        lpNorm (v-z) q (domainMeasure U) ≤ lpNorm (v-w) q (domainMeasure U) / 2) :
    WeakBounds V q k M v := by
  have hM0 : 0 ≤ M := lpNorm_nonneg.trans hM
  let N := lpNorm v q (domainMeasure U)
  let err := fun j : ℕ => (1/2 : ℝ)^j * N
  have lim : Tendsto err atTop (𝓝 0) := by
    simpa [err] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
        (by norm_num : (1 : ℝ)/2 < 1)).mul_const N
  have app (j : ℕ) : ∃ w : Space n → ℝ, MemLp w q (domainMeasure U) ∧
      WeakBounds V q k M w ∧ lpNorm (v-w) q (domainMeasure U) ≤ err j := by
    induction j with
    | zero =>
      refine ⟨0, MemLp.zero, ?_, by simp [err, N]⟩
      have hz : regularDistribution V (0 : Space n → ℝ) = 0 := by
        ext φ
        rw [P201.Weyl.regular_apply V (0 : Space n → ℝ) locallyIntegrableOn_zero]
        simp
      refine ⟨MemLp.zero, by simpa using hM0, ?_⟩
      intro β _
      refine ⟨0, MemLp.zero, by simpa using hM0, ?_⟩
      rw [hz]
      exact map_zero (diffLinear V β)
    | succ j ih =>
      obtain ⟨w, hw, hw', hb⟩ := ih
      have hj : err j ≤ N := mul_le_of_le_one_left lpNorm_nonneg
        (pow_le_one₀ (by norm_num) (by norm_num))
      obtain ⟨z, hz, hz', he⟩ := step w hw hw' (hb.trans hj)
      refine ⟨z, hz, hz', he.trans ?_⟩
      have : err (j+1) = err j / 2 := by simp only [err, pow_succ]; ring
      rw [this]
      exact div_le_div_of_nonneg_right hb (by norm_num)
  have hv' : LpBound U q M v := ⟨hv,hM⟩
  apply closedWeakBounds hq ht (hv'.restrict h) hM0 err lim
  intro j
  obtain ⟨w, hw, hw', hb⟩ := app j
  exact ⟨w, hw', ((show LpBound U q (err j) (v-w) from ⟨hv.sub hw,hb⟩).restrict h).2⟩


theorem supportedProductCongr (h : V ≤ U) (a : SmoothCoefficient ℝ U)
    (hs : tsupport a.val ⊆ (V : Set (Space n))) (S T : Distribution ℝ U)
    (he : P102.U4.restrictDistribution h S = P102.U4.restrictDistribution h T) :
    distributionMultiply a S = distributionMultiply a T := by
  ext φ
  let ψ := P102.U4.testMultiplier a φ
  have hψ : tsupport ψ ⊆ (V : Set (Space n)) := by
    change tsupport (fun x => a.val x * φ x) ⊆ _
    exact tsupport_mul_subset_left.trans hs
  let η : Test ℝ V := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hψ⟩
  have hη : P102.U4.zeroExtension ℝ h η = ψ := by
    ext x
    exact (P102.U4.zeroExtensionProperties n ℝ V U h η).1 x
  change S ψ = T ψ
  rw [← hη]
  exact congrArg (fun R : Distribution ℝ V => R η) he

private theorem regAdd {f g : Space n → ℝ} (hf : MemLp f q (domainMeasure U))
    (hg : MemLp g q (domainMeasure U)) :
    regularDistribution U (f+g) = regularDistribution U f + regularDistribution U g := by
  have h : regularDistribution U (f - -g) =
      regularDistribution U f - regularDistribution U (-g) :=
    P201.Heat.regularDistribution_sub (domainLoc hf) (domainLoc hg.neg)
  rwa [regNeg hg, sub_neg_eq_add, sub_neg_eq_add] at h

/-- The small factor controls the derivative of the iterate. Only its Lp
norm is multiplied by the potentially large derivative of the cutoff. -/
theorem localizedGradientProduct {δ B : ℝ} (h : V ≤ U)
    (a : SmoothCoefficient ℝ U) (hs : tsupport a.val ⊆ (V : Set (Space n)))
    (hd : 0 ≤ δ) (ha : ∀ x ∈ (U : Set (Space n)), ‖a.val x‖ ≤ δ)
    (hB : 0 ≤ B) (hb : JetBound U B a) (i : Fin n)
    (hv : MemLp v q (domainMeasure U)) (hw : WeakBounds V q 1 M v) :
    ∃ g : Space n → ℝ, LpBound U q (B * lpNorm v q (domainMeasure U) + δ*M) g ∧
      distributionDerivative {i} (regularDistribution U (a.val * v)) =
        regularDistribution U g := by
  obtain ⟨d, hdLp, hdn, he⟩ := hw.2.2 {i} (by simp)
  let G := localizedSource V d
  have hG : MemLp G q volume := localizedSource_memLp V q d hdLp
  have hGU : MemLp G q (domainMeasure U) := hG.mono_measure Measure.restrict_le_self
  have hGn : lpNorm G q (domainMeasure U) ≤ M := by
    apply le_trans (b := lpNorm G q volume)
    · exact ENNReal.toReal_mono hG.eLpNorm_ne_top (eLpNorm_mono_measure _ Measure.restrict_le_self)
    simpa only [G, ← toReal_eLpNorm, localizedSource_norm] using hdn
  have eq : distributionMultiply a (distributionDerivative {i} (regularDistribution U v)) =
      distributionMultiply a (regularDistribution U G) := by
    apply supportedProductCongr h a hs
    rw [restrict_derivative, P201.Weyl.regular_restriction h v (domainLoc hv),
      P201.Weyl.regular_restriction h G (domainLoc hGU)]
    refine he.trans ?_
    apply (P102.U4.regular_injectivity n ℝ V d G (domainLoc hdLp)
      ((domainLoc hGU).mono_set h)).mpr
    exact (ae_restrict_mem V.isOpen.measurableSet).mono fun x hx => (indicator_of_mem hx d).symm
  have h1 := coefficientLp (coefficientPartial i a) hv le_rfl hB (hb.partial i)
  have h2 := lpBoundMul hd a ha (show LpBound U q M G from ⟨hGU,hGn⟩)
  refine ⟨_, ⟨h1.1.add h2.1, (lpNorm_add_le h1.1 Fact.out).trans
    (add_le_add h1.2 h2.2)⟩, ?_⟩
  rw [regAdd h1.1 h2.1, regMul _ hv, regMul _ hGU, regMul _ hv, ← eq]
  exact P102.U4.distributionMultiplier_productRule a _ i


variable {I : Type} [Fintype I]

/-- Double divergence perturbation, linear on distributions. -/
def secondSource (i j : I → Fin n) (a : I → SmoothCoefficient ℝ U) :
    Distribution ℝ U →ₗ[ℝ] Distribution ℝ U :=
  ∑ l, (diffLinear U ({i l} + {j l})).comp (P102.U4.distributionMultiplier (a l)).toLinearMap

theorem secondSource_apply (i j : I → Fin n) (a : I → SmoothCoefficient ℝ U)
    (hv : MemLp v q (domainMeasure U)) :
    secondSource i j a (regularDistribution U v) =
      ∑ l, distributionDerivative ({i l} + {j l}) (regularDistribution U ((a l).val * v)) := by
  unfold secondSource
  rw [LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro l _
  rw [regMul (a l) hv]
  rfl

theorem solveSecondSource (hn : 1 ≤ n) (p : ℝ) (hp : 1 < p)
    (hU : IsCompact (closure (U : Set (Space n)))) (I : Type) [Fintype I] :
    let q := ENNReal.ofReal p
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 ≤ δ →
      ∀ (i j : I → Fin n) (a : I → SmoothCoefficient ℝ U),
      (∀ l, ∀ x ∈ (U : Set (Space n)), ‖(a l).val x‖ ≤ δ) →
      ∀ u : Space n → ℝ, MemLp u q (domainMeasure U) →
      ∃ z : Space n → ℝ, LpBound U q (C * δ * lpNorm u q (domainMeasure U)) z ∧
        minusLap U (regularDistribution U z) = secondSource i j a (regularDistribution U u) := by
  let q := ENNReal.ofReal p
  let _ : Fact (1 ≤ q) := ⟨by simpa [q] using ENNReal.ofReal_le_ofReal hp.le⟩
  obtain ⟨C,hC,hs⟩ := differentiatedPoisson hn p hp hU
  refine ⟨Fintype.card I * C, by positivity, ?_⟩
  intro δ hd i j a ha u hu
  have prod (l) := coefficientLp (a l) hu le_rfl hd (ha l)
  choose z hz he using fun l => hs _ (prod l).1 ({i l} + {j l}) 0 (by simp)
  have hsum := WeakBounds.sum hz
  refine ⟨∑ l, z l, ⟨hsum.1, hsum.2.1.trans ?_⟩, ?_⟩
  · apply (Finset.sum_le_sum (s := Finset.univ) fun l _ =>
      mul_le_mul_of_nonneg_left (prod l).2 hC).trans
    simp [mul_assoc]
  · have eq : regularDistribution U (∑ l, z l) = ∑ l, regularDistribution U (z l) :=
      P201.Heat.regularDistribution_sum _ z (fun l _ => domainLoc (hz l).1)
    rw [eq, map_sum, secondSource_apply i j a hu]
    exact Finset.sum_congr rfl fun l _ => he l

def lowSource (U : Domain n) (α : J → MultiIndex n) (f : J → Space n → ℝ) :=
  ∑ l, distributionDerivative (α l) (regularDistribution U (f l))

set_option maxHeartbeats 600000 in
theorem secondSourceGain (hn : 1 ≤ n) (p : ℝ) (hp : 1 < p)
    (hVU : RelativelyCompactIn V U) (hU : IsCompact (closure (U : Set (Space n))))
    (I : Type) [Fintype I] :
    let q := ENNReal.ofReal p
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ B : ℝ, 0 ≤ δ → 0 ≤ B →
      ∀ (i j : I → Fin n) (a : I → SmoothCoefficient ℝ U),
      (∀ l, ∀ x ∈ (U : Set (Space n)), ‖(a l).val x‖ ≤ δ) →
      (∀ l, tsupport (a l).val ⊆ (V : Set (Space n))) → (∀ l, JetBound U B (a l)) →
      ∀ (J : Type) [Fintype J] (α : J → MultiIndex n) (f : J → Space n → ℝ),
      (∀ l, (α l).card ≤ 1) → (∀ l, MemLp (f l) q (domainMeasure U)) →
      ∀ (u w : Space n → ℝ) (M : ℝ), MemLp u q (domainMeasure U) →
      MemLp w q (domainMeasure U) → WeakBounds V q 1 M w →
      minusLap U (regularDistribution U u) =
        secondSource i j a (regularDistribution U w) + lowSource U α f →
      WeakBounds V q 1 (C * (lpNorm u q (domainMeasure U) +
        (Fintype.card I * (B * lpNorm w q (domainMeasure U) + δ*M) +
          ∑ l, lpNorm (f l) q (domainMeasure U)))) u := by
  let q := ENNReal.ofReal p
  let _ : Fact (1 ≤ q) := ⟨by simpa [q] using ENNReal.ofReal_le_ofReal hp.le⟩
  obtain ⟨C,hC,h⟩ := poissonSum hn p hp hVU hU
  refine ⟨C,hC,?_⟩
  intro δ B hd hB i j a ha hs hb J _ α f hα hf u w M hu hw hw' eq
  have hle : V ≤ U := fun _ hx => hVU.2 (subset_closure hx)
  choose g hg he using fun l =>
    localizedGradientProduct hle (a l) (hs l) hd (ha l) hB (hb l) (j l) hw hw'
  let β : I ⊕ J → MultiIndex n := Sum.elim (fun l => {i l}) α
  let F : I ⊕ J → Space n → ℝ := Sum.elim g f
  have hβ (l) : 1 + (β l).card ≤ 2 := by
    cases l with
    | inl l => simp [β]
    | inr l => simpa [β, add_comm] using Nat.add_le_add_right (hα l) 1
  have hF (l) : MemLp (F l) q (domainMeasure U) := by
    cases l with
    | inl l => exact (hg l).1
    | inr l => exact hf l
  have hEq : minusLap U (regularDistribution U u) = lowSource U β F := by
    rw [eq, secondSource_apply i j a hw]
    unfold lowSource
    rw [Fintype.sum_sum_type]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    exact (P102.U4.derivative_add n ℝ U {i l} {j l} _).trans
      (congrArg (distributionDerivative {i l}) (he l))
  apply (h _ β F u 1 (by decide) hβ hF hu hEq).mono
  rw [Fintype.sum_sum_type]
  apply mul_le_mul_of_nonneg_left _ hC
  apply add_le_add le_rfl
  apply add_le_add _ le_rfl
  apply (Finset.sum_le_sum (s := Finset.univ) (fun l _ => (hg l).2)).trans
  simp [mul_add]


private theorem correctionArithmetic {H N B δ R F X Y : ℝ}
    (hH : 0 ≤ H) (hN : 0 ≤ N) (hB : 0 ≤ B) (hR : 0 ≤ R) (hF : 0 ≤ F)
    (small : H*N*δ ≤ 1/2) (hX : X ≤ 2*R) (hY : Y ≤ 2*R) :
    let M := (1 + 2*H*(2 + 2*N*B)) * (R+F)
    H * (X + (N * (B*Y + δ*M) + F)) ≤ M := by
  intro M
  have hM : 0 ≤ M := by unfold M; positivity
  have ha := mul_le_mul_of_nonneg_left hX hH
  have hb := mul_le_mul_of_nonneg_left hY (show 0 ≤ H*N*B by positivity)
  have hc := mul_le_mul_of_nonneg_right small hM
  unfold M at hc ⊢
  linarith [mul_nonneg hH hF, mul_nonneg (show 0 ≤ H*N*B by positivity) hF]

/- Interior gain of one derivative for a double divergence perturbation.
Only the values of the perturbing coefficients must be small. The jet bound
may depend on the cutoff scale, chosen after the threshold. -/
set_option maxHeartbeats 1000000 in
theorem smallDoubleDivergence (hn : 1 ≤ n) (p : ℝ) (hp : 1 < p)
    (hVU : RelativelyCompactIn V U) (hU : IsCompact (closure (U : Set (Space n))))
    (I : Type) [Fintype I] :
    let q := ENNReal.ofReal p
    ∃ δ : ℝ, 0 < δ ∧ ∀ B : ℝ, 0 ≤ B → ∃ K : ℝ, 0 ≤ K ∧
      ∀ (i j : I → Fin n) (a : I → SmoothCoefficient ℝ U),
      (∀ l, ∀ x ∈ (U : Set (Space n)), ‖(a l).val x‖ ≤ δ) →
      (∀ l, tsupport (a l).val ⊆ (V : Set (Space n))) → (∀ l, JetBound U B (a l)) →
      ∀ (J : Type) [Fintype J] (α : J → MultiIndex n) (f : J → Space n → ℝ),
      (∀ l, (α l).card ≤ 1) → (∀ l, MemLp (f l) q (domainMeasure U)) →
      ∀ u : Space n → ℝ, MemLp u q (domainMeasure U) →
      minusLap U (regularDistribution U u) =
        secondSource i j a (regularDistribution U u) + lowSource U α f →
      WeakBounds V q 1 (K * (lpNorm u q (domainMeasure U) +
        ∑ l, lpNorm (f l) q (domainMeasure U))) u := by
  let q := ENNReal.ofReal p
  have hq : 1 < q := by
    simpa [q] using (ENNReal.ofReal_lt_ofReal_iff (by linarith : (0 : ℝ) < p)).mpr hp
  let _ : Fact (1 ≤ q) := ⟨hq.le⟩
  obtain ⟨A, hA, solve⟩ := solveSecondSource hn p hp hU I
  obtain ⟨H, hH, gain⟩ := secondSourceGain hn p hp hVU hU I
  let N : ℝ := Fintype.card I
  have hN : 0 ≤ N := Nat.cast_nonneg _
  let δ := (2*(1 + A + H*N))⁻¹
  have hd : 0 < δ := by unfold δ; positivity
  have hδ : A*δ ≤ 1/2 ∧ H*N*δ ≤ 1/2 := by
    constructor <;> unfold δ <;>
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)] <;>
      linarith [mul_nonneg hH hN]
  refine ⟨δ, hd, ?_⟩
  intro B hB
  let K := 1 + 2*H*(2 + 2*N*B)
  have hk : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  refine ⟨K, zero_le_one.trans hk, ?_⟩
  intro i j a ha hs hb J _ α f hα hf u hu eq
  let R := lpNorm u q (domainMeasure U)
  let F := ∑ l, lpNorm (f l) q (domainMeasure U)
  have hR : 0 ≤ R := lpNorm_nonneg
  have hF : 0 ≤ F := Finset.sum_nonneg fun _ _ => lpNorm_nonneg
  let M := K*(R+F)
  have hm : R ≤ M := (le_add_of_nonneg_right hF).trans
    (le_mul_of_one_le_left (add_nonneg hR hF) hk)
  apply weakCorrection hq ENNReal.ofReal_ne_top (fun _ hx => hVU.2 (subset_closure hx)) hu hm
  intro w hw hw' herr
  obtain ⟨z, hz, he⟩ := solve δ hd.le i j a ha (u-w) (hu.sub hw)
  have hz' : lpNorm z q (domainMeasure U) ≤ lpNorm (u-w) q (domainMeasure U) / 2 := by
    exact hz.2.trans ((mul_le_mul_of_nonneg_right hδ.1 lpNorm_nonneg).trans
      (le_of_eq (by ring)))
  refine ⟨u-z, hu.sub hz.1, ?_, by rwa [sub_sub_cancel]⟩
  have reg (g : Space n → ℝ) (hg : MemLp g q (domainMeasure U)) :
      regularDistribution U (u-g) = regularDistribution U u - regularDistribution U g :=
    P201.Heat.regularDistribution_sub (domainLoc hu) (domainLoc hg)
  have heq : minusLap U (regularDistribution U (u-z)) =
      secondSource i j a (regularDistribution U w) + lowSource U α f := by
    rw [reg z hz.1, map_sub, eq, he, reg w hw, map_sub]
    abel
  apply (gain δ B hd.le hB i j a ha hs hb J α f hα hf (u-z) w M
    (hu.sub hz.1) hw hw' heq).mono
  have hx : lpNorm (u-z) q (domainMeasure U) ≤ 2*R := by
    have h := lpNorm_sub_le (g := z) hu Fact.out
    unfold R
    linarith [lpNorm_nonneg (f := u) (p := q) (μ := domainMeasure U)]
  have hy : lpNorm w q (domainMeasure U) ≤ 2*R := by
    have h := lpNorm_le_lpNorm_add_lpNorm_sub (f := w) hu Fact.out
    unfold R
    linarith
  exact correctionArithmetic hH hN hB hR hF hδ.2 hx hy


theorem JetBound.second {B : ℝ} {b : SmoothCoefficient ℝ U} (hb : JetBound U B b)
    (i j : Fin n) (x : Space n) (hx : x ∈ U) :
    ‖(coefficientPartial i (coefficientPartial j b)).val x‖ ≤ B := by
  have hd : DifferentiableAt ℝ (fderiv ℝ b.val) x :=
    ((b.property.contDiffAt (U.isOpen.mem_nhds hx)).fderiv_right (m := 1)
      (by simp)).differentiableAt one_ne_zero
  have h : ‖fderiv ℝ (fderiv ℝ b.val) x‖ ≤ B := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hb x hx 2 le_rfl
  let e := P102.U4.coordinateVector n
  change ‖fderiv ℝ (fun y => fderiv ℝ b.val y (e j)) x (e i)‖ ≤ B
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  have h1 := (fderiv ℝ (fderiv ℝ b.val) x).le_opNorm (e i)
  have h2 := (fderiv ℝ (fderiv ℝ b.val) x (e i)).le_opNorm (e j)
  simp [e, P102.U4.coordinateVector] at h1 h2 ⊢
  exact h2.trans (h1.trans h)

theorem weakDerivativeProduct {B : ℝ} (hB : 0 ≤ B)
    {b : SmoothCoefficient ℝ U} (hb : JetBound U B b) (i j : Fin n)
    (hv : WeakBounds U q 1 M v) :
    ∃ g : Space n → ℝ, LpBound U q (B*M + B*M) g ∧
      distributionDerivative {i} (distributionMultiply (coefficientPartial j b)
        (regularDistribution U v)) = regularDistribution U g := by
  obtain ⟨w, hw, hw', he⟩ := hv.2.2 {i} (by simp)
  have h1 := lpBoundMul hB (coefficientPartial i (coefficientPartial j b)) (hb.second i j)
    (show LpBound U q M v from ⟨hv.1,hv.2.1⟩)
  have h2 := lpBoundMul hB (coefficientPartial j b) (hb.partial j)
    (show LpBound U q M w from ⟨hw,hw'⟩)
  refine ⟨_, ⟨h1.1.add h2.1, (lpNorm_add_le h1.1 Fact.out).trans
    (add_le_add h1.2 h2.2)⟩, ?_⟩
  rw [regAdd h1.1 h2.1, regMul _ hv.1, regMul _ hw, ← he]
  exact P102.U4.distributionMultiplier_productRule _ _ _

theorem differentiateSecondSource (i j : I → Fin n) (a : I → SmoothCoefficient ℝ U)
    (T : Distribution ℝ U) (d : Fin n) :
    diffLinear U {d} (secondSource i j a T) =
      secondSource i j a (distributionDerivative {d} T) +
      ∑ l, distributionDerivative {i l} (distributionDerivative {j l}
        (distributionMultiply (coefficientPartial d (a l)) T)) := by
  simp only [secondSource, LinearMap.sum_apply, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe, map_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  let β : MultiIndex n := {i l} + {j l}
  have comm (S : Distribution ℝ U) : diffLinear U {d} (diffLinear U β S) =
      diffLinear U β (diffLinear U {d} S) :=
    (P102.U4.derivative_add n ℝ U {d} β S).symm.trans
      ((congrArg (fun γ => distributionDerivative γ S) (add_comm _ _)).trans
        (P102.U4.derivative_add n ℝ U β {d} S))
  have prod : diffLinear U {d} (distributionMultiply (a l) T) =
      distributionMultiply (coefficientPartial d (a l)) T +
      distributionMultiply (a l) (distributionDerivative {d} T) :=
    P102.U4.distributionMultiplier_productRule _ _ _
  refine (comm (distributionMultiply (a l) T)).trans ?_
  rw [prod, map_add, add_comm]
  exact congrArg (_ + ·) (P102.U4.derivative_add n ℝ U {i l} {j l} _)

omit [Fact (1 ≤ q)] in
theorem secondFromFirst (hv : WeakBounds U q 1 M v)
    {A : ℝ} (hM : M ≤ A)
    (hd : ∀ i : Fin n, ∃ d : Space n → ℝ,
      distributionDerivative {i} (regularDistribution U v) = regularDistribution U d ∧
      WeakBounds U q 1 A d) :
    WeakBounds U q 2 A v := by
  refine ⟨hv.1, hv.2.1.trans hM, ?_⟩
  intro α hα
  by_cases h : α.card ≤ 1
  · exact (hv.mono hM).2.2 α h
  obtain ⟨i,j,rfl⟩ := Multiset.card_eq_two.mp (show α.card = 2 by omega)
  obtain ⟨d, he, hd'⟩ := hd j
  obtain ⟨g,hg,hb,he'⟩ := hd'.2.2 {i} (by simp)
  refine ⟨g,hg,hb,?_⟩
  rw [← he] at he'
  exact (P102.U4.derivative_add n ℝ U {i} {j} _).trans he'


set_option maxHeartbeats 800000 in
theorem secondSourceRegularity (hn : 1 ≤ n) (p : ℝ) (hp : 1 < p)
    (hVU : RelativelyCompactIn V U) (hU : IsCompact (closure (U : Set (Space n))))
    (I : Type) [Fintype I] :
    let q := ENNReal.ofReal p
    ∃ δ : ℝ, 0 < δ ∧ ∀ B : ℝ, 0 ≤ B → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (i j : I → Fin n) (a : I → SmoothCoefficient ℝ U),
      (∀ l, ∀ x ∈ (U : Set (Space n)), ‖(a l).val x‖ ≤ δ) →
      (∀ l, tsupport (a l).val ⊆ (V : Set (Space n))) → (∀ l, JetBound U B (a l)) →
      ∀ (u f : Space n → ℝ) (M : ℝ), WeakBounds U q 1 M u → LpBound U q M f →
      minusLap U (regularDistribution U u) =
        secondSource i j a (regularDistribution U u) + regularDistribution U f →
      WeakBounds V q 2 (C * M) u := by
  let q := ENNReal.ofReal p
  let _ : Fact (1 ≤ q) := ⟨by simpa [q] using ENNReal.ofReal_le_ofReal hp.le⟩
  obtain ⟨δ, hd, h⟩ := smallDoubleDivergence hn p hp hVU hU I
  refine ⟨δ,hd,?_⟩
  intro B hB
  obtain ⟨K, hK, he⟩ := h B hB
  let N : ℝ := Fintype.card I
  have hN : 0 ≤ N := Nat.cast_nonneg _
  let C := 1 + K * (2 + N*(B+B))
  have hc : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C,zero_le_one.trans hc,?_⟩
  intro i j a ha hs hb u f M hu hf eq
  have hM : 0 ≤ M := lpNorm_nonneg.trans hf.2
  have hle : V ≤ U := fun _ hx => hVU.2 (subset_closure hx)
  apply secondFromFirst (hu.restrict hle) (le_mul_of_one_le_left hM hc)
  intro d
  obtain ⟨w, hw, hwB, hwE⟩ := hu.2.2 {d} (by simp)
  refine ⟨w, restrictWeakDerivative hle (domainLoc hu.1) (domainLoc hw) hwE, ?_⟩
  choose g hg hgE using fun l => weakDerivativeProduct hB (hb l) (j l) d hu
  let α : Option I → MultiIndex n := fun t => t.elim {d} (fun l => {i l})
  let F : Option I → Space n → ℝ := fun t => t.elim f g
  have hα (t) : (α t).card ≤ 1 := by cases t <;> simp [α]
  have hF (t) : MemLp (F t) q (domainMeasure U) := by
    cases t with
    | none => exact hf.1
    | some l => exact (hg l).1
  have heq : minusLap U (regularDistribution U w) =
      secondSource i j a (regularDistribution U w) + lowSource U α F := by
    have hdiff := congrArg (diffLinear U {d}) eq
    rw [map_add, differentiateSecondSource, hwE] at hdiff
    have hh : minusLap U (regularDistribution U w) =
        diffLinear U {d} (minusLap U (regularDistribution U u)) := by
      rw [← hwE, minusLap_commute]
      rfl
    rw [hh, hdiff, add_assoc, add_comm _ (diffLinear U {d} (regularDistribution U f))]
    unfold lowSource
    rw [Fintype.sum_option]
    congr 2
    apply Finset.sum_congr rfl
    intro l _
    exact congrArg (distributionDerivative {i l}) (hgE l)
  apply (he i j a ha hs hb _ α F hα hF w hw heq).mono
  rw [Fintype.sum_option]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun l _ => (hg l).2
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  apply (mul_le_mul_of_nonneg_left (add_le_add hwB (add_le_add hf.2 hsum)) hK).trans
  change K * (M + (M + N * (B*M+B*M))) ≤ C * M
  unfold C
  linarith


/-- Forces of order at most one, measured by a finite representation.
At the second stage all the summands have order zero. -/
def Force (U : Domain n) (q : ℝ≥0∞) (k : ℕ) (M : ℝ) (T : Distribution ℝ U) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (α : J → MultiIndex n) (f : J → Space n → ℝ),
    (∀ l, k + (α l).card ≤ 2) ∧ (∀ l, MemLp (f l) q (domainMeasure U)) ∧
    (∑ l, lpNorm (f l) q (domainMeasure U)) ≤ M ∧ T = lowSource U α f

namespace Force
variable {T S : Distribution ℝ U} {A : ℝ}

omit [Fact (1 ≤ q)] in
theorem single {g : Space n → ℝ} (hg : LpBound U q M g) (α : MultiIndex n)
    (hk : k + α.card ≤ 2) :
    Force U q k M (distributionDerivative α (regularDistribution U g)) := by
  refine ⟨Unit, inferInstance, fun _ => α, fun _ => g, fun _ => hk, fun _ => hg.1, ?_, ?_⟩
  · simpa using hg.2
  · simp [lowSource]

omit [Fact (1 ≤ q)] in
theorem regular {g : Space n → ℝ} (hg : LpBound U q M g) (hk : k ≤ 2) :
    Force U q k M (regularDistribution U g) := by
  simpa only [regZeroOrder] using single hg 0 (k := k) (by simpa using hk)

omit [Fact (1 ≤ q)] in
theorem add (hT : Force U q k M T) (hS : Force U q k A S) :
    Force U q k (M+A) (T+S) := by
  obtain ⟨I, fi, α, f, ha, hf, hm, rfl⟩ := hT
  obtain ⟨J, fj, β, g, hb, hg, hn, rfl⟩ := hS
  refine ⟨I ⊕ J, inferInstance, Sum.elim α β, Sum.elim f g, ?_, ?_, ?_, ?_⟩
  · exact fun t => Sum.rec ha hb t
  · exact fun t => Sum.rec hf hg t
  · rw [Fintype.sum_sum_type]
    exact add_le_add hm hn
  · unfold lowSource
    rw [Fintype.sum_sum_type]
    rfl

theorem neg (hT : Force U q k M T) : Force U q k M (-T) := by
  obtain ⟨I, _, α, f, ha, hf, hm, rfl⟩ := hT
  refine ⟨I, inferInstance, α, fun i => -f i, ha, fun i => (hf i).neg, ?_, ?_⟩
  · simpa only [lpNorm_neg] using hm
  · unfold lowSource
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [regNeg (hf i)]
    exact (map_neg (diffLinear U (α i)) _).symm

omit [Fact (1 ≤ q)] in
theorem sum {f : I → Distribution ℝ U} (hf : ∀ i, Force U q k M (f i)) :
    Force U q k (Fintype.card I * M) (∑ i, f i) := by
  classical
  suffices ∀ s : Finset I, Force U q k (s.card * M) (∑ i ∈ s, f i) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, nofun, nofun, ?_, ?_⟩ <;>
      simp [lowSource]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_comm]
    exact (hf i).add ih

theorem toRegular (hT : Force U q 2 M T) :
    ∃ g : Space n → ℝ, LpBound U q M g ∧ T = regularDistribution U g := by
  obtain ⟨I, _, α, f, ha, hf, hm, rfl⟩ := hT
  refine ⟨∑ i, f i, ⟨memLp_finsetSum' _ fun i _ => hf i,
    (lpNorm_sum_le (fun i _ => hf i) Fact.out).trans hm⟩, ?_⟩
  refine Eq.trans ?_ (P201.Heat.regularDistribution_sum Finset.univ f
    (fun i _ => domainLoc (hf i))).symm
  unfold lowSource
  apply Finset.sum_congr rfl
  intro i _
  have h := ha i
  have hz : α i = 0 := Multiset.card_eq_zero.mp (by omega)
  rw [hz, regZeroOrder]
end Force


omit [Fact (1 ≤ q)] in
theorem Force.mono {T : Distribution ℝ U} {A : ℝ} (h : Force U q k M T) (le : M ≤ A) :
    Force U q k A T := by
  obtain ⟨I, fi, α, f, ha, hf, hm, eq⟩ := h
  exact ⟨I, fi, α, f, ha, hf, hm.trans le, eq⟩

theorem Force.multiply {B : ℝ} (hB : 0 ≤ B) {b : SmoothCoefficient ℝ U}
    (hb : ∀ x ∈ (U : Set (Space n)), ‖b.val x‖ ≤ B)
    (hv : LpBound U q M v) (hk : k ≤ 2) :
    Force U q k (B*M) (distributionMultiply b (regularDistribution U v)) := by
  rw [← regMul b hv.1]
  exact regular (lpBoundMul hB b hb hv) hk

theorem Force.drift {B : ℝ} (hB : 0 ≤ B) {b : SmoothCoefficient ℝ U}
    (i : Fin n) (hb : ∀ x ∈ (U : Set (Space n)), ‖b.val x‖ ≤ B)
    (hd : ∀ x ∈ (U : Set (Space n)), ‖(coefficientPartial i b).val x‖ ≤ B)
    (hv : WeakBounds U q k M v) (hk : k ≤ 1) :
    Force U q (k+1) (2*B*M) (distributionMultiply b
      (distributionDerivative {i} (regularDistribution U v))) := by
  have hv' : LpBound U q M v := ⟨hv.1,hv.2.1⟩
  have hm : 0 ≤ M := lpNorm_nonneg.trans hv.2.1
  interval_cases k
  · have prod : distributionMultiply b (distributionDerivative {i} (regularDistribution U v)) =
        distributionDerivative {i} (distributionMultiply b (regularDistribution U v)) +
        -distributionMultiply (coefficientPartial i b) (regularDistribution U v) := by
      simp only [distributionDerivative, distributionMultiply, P102.U4.distributionMultiplier_productRule]
      abel
    rw [prod, ← regMul b hv.1]
    exact ((single (lpBoundMul hB b hb hv') {i} (k := 1) (by simp)).add
      (multiply hB hd hv' (by decide)).neg).mono (le_of_eq (by ring))
  · obtain ⟨g,hg,hg',he⟩ := hv.2.2 {i} (by simp)
    rw [he]
    exact (multiply hB hb (show LpBound U q M g from ⟨hg,hg'⟩) (by decide)).mono
      (by linarith [mul_nonneg hB hm])

def commutator (a : SmoothCoefficient ℝ U) (i j : Fin n) (T : Distribution ℝ U) :=
  distributionMultiply a (distributionDerivative {i,j} T) -
    distributionDerivative {i,j} (distributionMultiply a T)

theorem commutatorForce {B : ℝ} (hB : 0 ≤ B) {a : SmoothCoefficient ℝ U}
    (ha : JetBound U B a) (i j : Fin n) (hv : WeakBounds U q k M v) (hk : k ≤ 1) :
    Force U q (k+1) (5*B*M) (commutator a i j (regularDistribution U v)) := by
  let T := regularDistribution U v
  have eq : commutator a i j T =
      -distributionMultiply (coefficientPartial i a) (distributionDerivative {j} T) +
      -distributionMultiply (coefficientPartial j a) (distributionDerivative {i} T) +
      -distributionMultiply (coefficientPartial i (coefficientPartial j a)) T := by
    have hm : ({i,j} : MultiIndex n) = {i} + {j} := rfl
    simp only [commutator,hm,distributionDerivative,distributionMultiply,
      P102.U4.derivative_add n ℝ U, P102.U4.distributionMultiplier_productRule,
      P102.U4.distributionPartial_add]
    abel
  rw [eq]
  have h1 := Force.drift hB j (ha.partial i) (ha.second j i) hv hk
  have h2 := Force.drift hB i (ha.partial j) (ha.second i j) hv hk
  have h3 := Force.multiply hB (ha.second i j)
    (show LpBound U q M v from ⟨hv.1,hv.2.1⟩) (k := k+1) (by omega)
  exact ((h1.neg.add h2.neg).add h3.neg).mono (le_of_eq (by ring))

def mulCoeff (a b : SmoothCoefficient ℝ U) : SmoothCoefficient ℝ U :=
  ⟨fun x => a.val x * b.val x, a.property.mul b.property⟩

theorem mulCoeff_apply (a b : SmoothCoefficient ℝ U) (T : Distribution ℝ U) :
    distributionMultiply a (distributionMultiply b T) = distributionMultiply (mulCoeff a b) T := by
  ext φ
  change T (P102.U4.testMultiplier b (P102.U4.testMultiplier a φ)) =
    T (P102.U4.testMultiplier (mulCoeff a b) φ)
  congr 1
  ext x
  simp only [P102.U4.testMultiplier_apply, mulCoeff]
  ring

theorem JetBound.mul {A B : ℝ} {a b : SmoothCoefficient ℝ U}
    (ha : JetBound U A a) (hb : JetBound U B b) :
    JetBound U (4*A*B) (mulCoeff a b) := by
  intro x hx m hm
  have h := norm_iteratedFDerivWithin_mul_le a.property b.property U.isOpen.uniqueDiffOn hx
    (show (m : ℕ∞ω) ≤ (↑(⊤ : ℕ∞) : ℕ∞ω) by simp)
  simp only [iteratedFDerivWithin_of_isOpen _ U.isOpen hx] at h
  apply h.trans
  apply (Finset.sum_le_sum (s := Finset.range (m+1)) (fun l hl =>
    mul_le_mul (mul_le_mul_of_nonneg_left (ha x hx l (by have := Finset.mem_range.mp hl; omega))
      (Nat.cast_nonneg (α := ℝ) (m.choose l))) (hb x hx (m-l) (by omega))
      (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
        ((norm_nonneg _).trans (ha x hx 0 (by decide)))))).trans
  have hA := (norm_nonneg _).trans (ha x hx 0 (by decide))
  have hB := (norm_nonneg _).trans (hb x hx 0 (by decide))
  interval_cases m <;> norm_num [Finset.sum_range_succ, Nat.choose] <;>
    linarith [mul_nonneg hA hB]


set_option maxHeartbeats 600000 in
theorem perturbationStep (hn : 1 ≤ n) (p : ℝ) (hp : 1 < p)
    (hVU : RelativelyCompactIn V U) (hU : IsCompact (closure (U : Set (Space n))))
    (I : Type) [Fintype I] (k : ℕ) (hk : k ≤ 1) :
    let q := ENNReal.ofReal p
    ∃ δ : ℝ, 0 < δ ∧ ∀ B : ℝ, 0 ≤ B → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (i j : I → Fin n) (a : I → SmoothCoefficient ℝ U),
      (∀ l, ∀ x ∈ (U : Set (Space n)), ‖(a l).val x‖ ≤ δ) →
      (∀ l, tsupport (a l).val ⊆ (V : Set (Space n))) → (∀ l, JetBound U B (a l)) →
      ∀ (u : Space n → ℝ) (T : Distribution ℝ U) (M : ℝ),
      WeakBounds U q k M u → Force U q (k+1) M T →
      minusLap U (regularDistribution U u) =
        secondSource i j a (regularDistribution U u) + T →
      WeakBounds V q (k+1) (C*M) u := by
  let q := ENNReal.ofReal p
  let _ : Fact (1 ≤ q) := ⟨by simpa [q] using ENNReal.ofReal_le_ofReal hp.le⟩
  interval_cases k
  · obtain ⟨δ, hd, h⟩ := smallDoubleDivergence hn p hp hVU hU I
    refine ⟨δ,hd,?_⟩
    intro B hB
    obtain ⟨C,hC,he⟩ := h B hB
    refine ⟨2*C, by positivity, ?_⟩
    intro i j a ha hs hb u T M hu hT eq
    obtain ⟨J, _, α, f, hα, hf, hsum, rfl⟩ := hT
    apply (he i j a ha hs hb J α f (fun l => by have := hα l; omega) hf u hu.1 eq).mono
    exact (mul_le_mul_of_nonneg_left (add_le_add hu.2.1 hsum) hC).trans (le_of_eq (by ring))
  · obtain ⟨δ,hd,h⟩ := secondSourceRegularity hn p hp hVU hU I
    refine ⟨δ,hd,?_⟩
    intro B hB
    obtain ⟨C,hC,he⟩ := h B hB
    refine ⟨C,hC,?_⟩
    intro i j a ha hs hb u T M hu hT eq
    obtain ⟨f,hf,rfl⟩ := Force.toRegular hT
    exact he i j a ha hs hb u f M hu hf eq

theorem WeakBounds.mulCoeff {A : ℝ} {a : SmoothCoefficient ℝ U}
    (hA : 0 ≤ A) (ha : JetBound U A a) (hv : WeakBounds U q k M v) (hk : k ≤ 1) :
    WeakBounds U q k (2*A*M) (a.val * v) := by
  have hM := lpNorm_nonneg.trans hv.2.1
  have h1 := lpBoundMul hA a (fun x hx => by simpa using ha x hx 0 (by decide))
    (show LpBound U q M v from ⟨hv.1,hv.2.1⟩)
  have hle : lpNorm (a.val * v) q (domainMeasure U) ≤ 2*A*M :=
    h1.2.trans (by linarith [mul_nonneg hA hM])
  refine ⟨h1.1, hle, ?_⟩
  intro α hα
  by_cases hz : α.card = 0
  · rw [Multiset.card_eq_zero.mp hz]
    exact ⟨_, h1.1, hle, regZeroOrder _⟩
  obtain ⟨i, rfl⟩ := Multiset.card_eq_one.mp (show α.card = 1 by omega)
  obtain ⟨g,hg,hg',he⟩ := hv.2.2 {i} hα
  have h2 := lpBoundMul hA (coefficientPartial i a) (ha.partial i)
    (show LpBound U q M v from ⟨hv.1,hv.2.1⟩)
  have h3 := lpBoundMul hA a (fun x hx => by simpa using ha x hx 0 (by decide))
    (show LpBound U q M g from ⟨hg,hg'⟩)
  refine ⟨_, h2.1.add h3.1, (lpNorm_add_le h2.1 Fact.out).trans
    ((add_le_add h2.2 h3.2).trans (le_of_eq (by ring))), ?_⟩
  rw [regAdd h2.1 h3.1, regMul _ hg, regMul _ hv.1, regMul _ hv.1, ← he]
  exact P102.U4.distributionMultiplier_productRule _ _ _


def NearEquation (i j : I → Fin n) (e : I → SmoothCoefficient ℝ U)
    (d : J → Fin n) (b : J → SmoothCoefficient ℝ U) (v : J → Space n → ℝ)
    (u f : Space n → ℝ) : Prop :=
  minusLap U (regularDistribution U u) =
    (∑ l, distributionMultiply (e l) (distributionDerivative {i l,j l}
      (regularDistribution U u))) -
    (∑ l, distributionMultiply (b l) (distributionDerivative {d l}
      (regularDistribution U (v l)))) + regularDistribution U f

private theorem cutIdentity (χ η e : SmoothCoefficient ℝ U)
    (he : ∀ x ∈ tsupport χ.val, η.val x = 1) (T : Distribution ℝ U) :
    distributionMultiply (mulCoeff η e) (distributionMultiply χ T) =
      distributionMultiply (mulCoeff χ e) T := by
  rw [mulCoeff_apply]
  suffices h : mulCoeff (mulCoeff η e) χ = mulCoeff χ e by rw [h]
  apply Subtype.ext
  funext x
  change η.val x * e.val x * χ.val x = χ.val x * e.val x
  by_cases hx : x ∈ tsupport χ.val
  · rw [he x hx, one_mul, mul_comm]
  · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, zero_mul]

private theorem lapCut (χ : SmoothCoefficient ℝ U) (T : Distribution ℝ U) :
    minusLap U (distributionMultiply χ T) =
      distributionMultiply χ (minusLap U T) + ∑ l, commutator χ l l T := by
  rw [minusLap_apply, minusLap_apply]
  simp only [distributionLaplacian, commutator, distributionMultiply, map_neg, map_sum,
    Finset.sum_sub_distrib]
  abel

def cutError (i j : I → Fin n) (e : I → SmoothCoefficient ℝ U)
    (d : J → Fin n) (b : J → SmoothCoefficient ℝ U) (v : J → Space n → ℝ)
    (u f : Space n → ℝ) (χ : SmoothCoefficient ℝ U) : Distribution ℝ U :=
  (∑ l, commutator (mulCoeff χ (e l)) (i l) (j l) (regularDistribution U u)) +
    -(∑ l, distributionMultiply (mulCoeff χ (b l)) (distributionDerivative {d l}
      (regularDistribution U (v l)))) +
    distributionMultiply χ (regularDistribution U f) +
    ∑ l, commutator χ l l (regularDistribution U u)

set_option maxHeartbeats 600000 in
theorem localizedEquation {i j : I → Fin n} {e : I → SmoothCoefficient ℝ U}
    {d : J → Fin n} {b : J → SmoothCoefficient ℝ U} {v : J → Space n → ℝ}
    {u f : Space n → ℝ} (hu : MemLp u q (domainMeasure U))
    (eq : NearEquation i j e d b v u f)
    (χ η : SmoothCoefficient ℝ U) (he : ∀ x ∈ tsupport χ.val, η.val x = 1) :
    minusLap U (regularDistribution U (χ.val * u)) =
      secondSource i j (fun l => mulCoeff η (e l)) (regularDistribution U (χ.val * u)) +
      cutError i j e d b v u f χ := by
  let T := regularDistribution U u
  have principal :
      distributionMultiply χ (∑ l, distributionMultiply (e l)
        (distributionDerivative {i l,j l} T)) =
      secondSource i j (fun l => mulCoeff η (e l)) (distributionMultiply χ T) +
      ∑ l, commutator (mulCoeff χ (e l)) (i l) (j l) T := by
    rw [show ∀ F : I → Distribution ℝ U, distributionMultiply χ (∑ l, F l) =
      ∑ l, distributionMultiply χ (F l) from fun F =>
        map_sum (P102.U4.distributionMultiplier χ) F Finset.univ]
    unfold secondSource
    rw [LinearMap.sum_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    rw [mulCoeff_apply]
    change _ = distributionDerivative {i l,j l}
      (distributionMultiply (mulCoeff η (e l)) (distributionMultiply χ T)) + _
    rw [cutIdentity χ η _ he]
    unfold commutator
    abel
  unfold NearEquation at eq
  rw [regMul χ hu, lapCut, eq]
  have mAdd (X Y : Distribution ℝ U) : distributionMultiply χ (X + Y) =
      distributionMultiply χ X + distributionMultiply χ Y := map_add _ _ _
  have mSub (X Y : Distribution ℝ U) : distributionMultiply χ (X - Y) =
      distributionMultiply χ X - distributionMultiply χ Y := map_sub _ _ _
  have mSum (F : J → Distribution ℝ U) : distributionMultiply χ (∑ l, F l) =
      ∑ l, distributionMultiply χ (F l) := map_sum (P102.U4.distributionMultiplier χ) _ _
  rw [mAdd, mSub, principal, mSum]
  unfold cutError
  simp only [mulCoeff_apply, T]
  abel

def errorFactor (n m r : ℕ) (A B : ℝ) :=
  m * (5 * (4*A*B)) + r * (2 * (4*A*B)) + A + n * (5*A)

theorem localizedErrorBound {i j : I → Fin n} {e : I → SmoothCoefficient ℝ U}
    {d : J → Fin n} {b : J → SmoothCoefficient ℝ U} {v : J → Space n → ℝ}
    {u f : Space n → ℝ} {χ : SmoothCoefficient ℝ U} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hk : k ≤ 1)
    (hχ : JetBound U A χ) (he : ∀ l, JetBound U B (e l)) (hb : ∀ l, JetBound U B (b l))
    (hu : WeakBounds U q k M u) (hv : ∀ l, WeakBounds U q k M (v l))
    (hf : LpBound U q M f) :
    Force U q (k+1) (errorFactor n (Fintype.card I) (Fintype.card J) A B * M)
      (cutError i j e d b v u f χ) := by
  have hp : 0 ≤ 4*A*B := by positivity
  have h1 := Force.sum (fun l => commutatorForce hp (hχ.mul (he l)) (i l) (j l) hu hk)
  have h2 := Force.sum (fun l => Force.drift hp (d l) (b := mulCoeff χ (b l))
    (fun x hx => by simpa using hχ.mul (hb l) x hx 0 (by decide))
    ((hχ.mul (hb l)).partial (d l)) (hv l) hk)
  have h3 := Force.multiply hA (b := χ)
    (fun x hx => by simpa using hχ x hx 0 (by decide)) hf (k := k+1) (by omega)
  have h4 := Force.sum (fun l => commutatorForce hA hχ l l hu hk)
  exact (((h1.add h2.neg).add h3).add h4).mono (le_of_eq (by unfold errorFactor; rw [Fintype.card_fin]; ring))


omit [Fact (1 ≤ q)] in
theorem LpBound.weakZero (hv : LpBound U q M v) : WeakBounds U q 0 M v := by
  refine ⟨hv.1, hv.2, ?_⟩
  intro α hα
  rw [Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hα)]
  exact ⟨_,hv.1,hv.2,regZeroOrder _⟩

theorem extendLow {A : ℝ} {θ : SmoothCoefficient ℝ U}
    (h : V ≤ U) (hA : 0 ≤ A) (hθ : JetBound U A θ)
    (hs : tsupport θ.val ⊆ (V : Set (Space n)))
    (hk : k ≤ 1) (hv : LpBound U q M v) (hw : WeakBounds V q k M v) :
    WeakBounds U q k (2*A*M) (θ.val * v) := by
  have hb (x) (hx : x ∈ U) : ‖θ.val x‖ ≤ A := by simpa using hθ x hx 0 (by decide)
  have hM := lpNorm_nonneg.trans hv.2
  have h0 := lpBoundMul hA θ hb hv
  have hle : lpNorm (θ.val * v) q (domainMeasure U) ≤ 2*A*M :=
    h0.2.trans (by linarith [mul_nonneg hA hM])
  refine ⟨h0.1,hle,?_⟩
  intro α hα
  by_cases hz : α.card = 0
  · rw [Multiset.card_eq_zero.mp hz]
    exact ⟨_,h0.1,hle,regZeroOrder _⟩
  obtain ⟨i,rfl⟩ := Multiset.card_eq_one.mp (show α.card = 1 by omega)
  have hk' : k = 1 := by simp at hα; omega
  subst k
  obtain ⟨g,hg,he⟩ := localizedGradientProduct h θ hs hA hb hA hθ i hv.1 hw
  exact ⟨g, hg.1, hg.2.trans (by linarith [mul_le_mul_of_nonneg_left hv.2 hA]), he⟩

theorem supportedDerivativeCongr (h : V ≤ U) (a : SmoothCoefficient ℝ U)
    (hs : tsupport a.val ⊆ (V : Set (Space n))) (S T : Distribution ℝ U)
    (he : P102.U4.restrictDistribution h S = P102.U4.restrictDistribution h T)
    (α : MultiIndex n) :
    distributionMultiply a (distributionDerivative α S) =
      distributionMultiply a (distributionDerivative α T) := by
  apply supportedProductCongr h a hs
  rw [restrict_derivative, restrict_derivative, he]

theorem cutError_congr {D : Domain n} {χ : SmoothCoefficient ℝ U}
    (h : D ≤ U) (hs : tsupport χ.val ⊆ (D : Set (Space n)))
    (i j : I → Fin n) (e : I → SmoothCoefficient ℝ U)
    (d : J → Fin n) (b : J → SmoothCoefficient ℝ U)
    {u u' f : Space n → ℝ} {v v' : J → Space n → ℝ}
    (hu : P102.U4.restrictDistribution h (regularDistribution U u) =
      P102.U4.restrictDistribution h (regularDistribution U u'))
    (hv : ∀ l, P102.U4.restrictDistribution h (regularDistribution U (v l)) =
      P102.U4.restrictDistribution h (regularDistribution U (v' l))) :
    cutError i j e d b v u f χ = cutError i j e d b v' u' f χ := by
  have comm (a : SmoothCoefficient ℝ U) (ha : tsupport a.val ⊆ (D : Set (Space n))) (k l) :
      commutator a k l (regularDistribution U u) =
      commutator a k l (regularDistribution U u') := by
    rw [commutator, commutator, supportedDerivativeCongr h a ha _ _ hu,
      supportedProductCongr h a ha _ _ hu]
  have prod (a : SmoothCoefficient ℝ U) :
      tsupport (mulCoeff χ a).val ⊆ (D : Set (Space n)) :=
    tsupport_mul_subset_left.trans hs
  unfold cutError
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun l _ => comm _ (prod (e l)) _ _)
    (congrArg Neg.neg (Finset.sum_congr rfl fun l _ =>
      supportedDerivativeCongr h _ (prod (b l)) _ _ (hv l) _))) rfl)
    (Finset.sum_congr rfl fun _ _ => comm χ hs _ _)

theorem cutAgrees {D : Domain n} {θ : SmoothCoefficient ℝ U} (h : D ≤ U)
    (hθ : ∀ x ∈ (D : Set (Space n)), θ.val x = 1)
    (hv : MemLp v q (domainMeasure U)) :
    P102.U4.restrictDistribution h (regularDistribution U v) =
      P102.U4.restrictDistribution h (regularDistribution U (θ.val * v)) := by
  rw [regMul θ hv, restrictProduct, multiplier_constant (cutCoeff h θ) _ 1 hθ, one_smul]

theorem WeakBounds.uncut {D : Domain n} {χ : SmoothCoefficient ℝ U}
    (h : D ≤ V) (hχ : ∀ x ∈ (D : Set (Space n)), χ.val x = 1)
    (hw : WeakBounds V q k M (χ.val * v)) :
    WeakBounds D q k M v := by
  have he : χ.val * v =ᵐ[domainMeasure D] v :=
    (ae_restrict_mem D.isOpen.measurableSet).mono (fun x hx => by
      simp only [Pi.mul_apply, hχ x hx, one_mul])
  have h' := hw.restrict h
  have hv := MemLp.ae_eq he h'.1
  have hn := h'.2.1
  rw [← toReal_eLpNorm, eLpNorm_congr_ae he] at hn
  have eq : regularDistribution D (χ.val * v) = regularDistribution D v :=
    (P102.U4.regular_injectivity n ℝ D _ _ (domainLoc h'.1) (domainLoc hv)).mpr he
  refine ⟨hv,hn,?_⟩
  intro α hα
  rw [← eq]
  exact h'.2.2 α hα


theorem localBump (U P : Domain n) (hU : IsCompact (closure (U : Set (Space n))))
    {x : Space n} (hx : x ∈ P) :
    ∃ (D : Domain n) (θ : SmoothCoefficient ℝ U) (A : ℝ),
    x ∈ D ∧ D ≤ P ∧ tsupport θ.val ⊆ (P : Set (Space n)) ∧
    (∀ y ∈ (D : Set (Space n)), θ.val y = 1) ∧
    (∀ y, ‖θ.val y‖ ≤ 1) ∧ 0 ≤ A ∧ JetBound U A θ := by
  obtain ⟨R, hR, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (P.isOpen.mem_nhds hx)
  let ψ : ContDiffBump x := ⟨R/2,R,half_pos hR,half_lt_self hR⟩
  let D : Domain n := ⟨Metric.ball x (R/2), Metric.isOpen_ball⟩
  let θ : SmoothCoefficient ℝ U := ⟨ψ, ψ.contDiff.contDiffOn⟩
  have bound (m : ℕ) : ∃ C : ℝ, ∀ y ∈ closure (U : Set (Space n)),
      ‖iteratedFDeriv ℝ m θ.val y‖ ≤ C := by
    have hc : ContDiff ℝ (⊤ : ℕ∞) θ.val := ψ.contDiff
    exact hU.exists_bound_of_continuousOn
      ((hc.continuous_iteratedFDeriv (m := m) (by simp)).continuousOn)
  choose C hC using bound
  refine ⟨D, θ, max 0 (max (C 0) (max (C 1) (C 2))), Metric.mem_ball_self (half_pos hR),
    (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall
      (half_lt_self hR).le)).trans hball, ?_, ?_, ?_, le_max_left _ _, ?_⟩
  · change tsupport ψ ⊆ _
    rw [ψ.tsupport_eq]
    exact hball
  · exact fun _ hy => ψ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
  · intro y
    change ‖ψ y‖ ≤ 1
    rw [Real.norm_of_nonneg ψ.nonneg]
    exact ψ.le_one
  · intro y hy m hm
    apply (hC m y (subset_closure hy)).trans
    interval_cases m <;> simp

theorem JetBound.mono {A B : ℝ} {a : SmoothCoefficient ℝ U} (ha : JetBound U A a) (h : A ≤ B) :
    JetBound U B a := fun x hx m hm => (ha x hx m hm).trans h

set_option maxHeartbeats 1000000 in
theorem localGain (hn : 1 ≤ n) (p : ℝ) (hp : 1 < p)
    (hVU : RelativelyCompactIn V U) (hU : IsCompact (closure (U : Set (Space n))))
    (I J : Type) [Fintype I] [Fintype J] (k : ℕ) (hk : k ≤ 1) :
    let q := ENNReal.ofReal p
    ∃ δ : ℝ, 0 < δ ∧ ∀ B : ℝ, 0 ≤ B →
      ∀ P : Domain n, P ≤ V → ∀ x ∈ (P : Set (Space n)),
      ∃ X : Domain n, x ∈ X ∧ X ≤ P ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (i j : I → Fin n) (e : I → SmoothCoefficient ℝ U)
        (d : J → Fin n) (b : J → SmoothCoefficient ℝ U),
      (∀ l, ∀ y ∈ (P : Set (Space n)), ‖(e l).val y‖ ≤ δ) →
      (∀ l, JetBound U B (e l)) → (∀ l, JetBound U B (b l)) →
      ∀ (u f : Space n → ℝ) (v : J → Space n → ℝ) (M : ℝ),
      LpBound U q M u → LpBound U q M f → (∀ l, LpBound U q M (v l)) →
      WeakBounds P q k M u → (∀ l, WeakBounds P q k M (v l)) →
      NearEquation i j e d b v u f → WeakBounds X q (k+1) (C*M) u := by
  let q := ENNReal.ofReal p
  let _ : Fact (1 ≤ q) := ⟨by simpa [q] using ENNReal.ofReal_le_ofReal hp.le⟩
  obtain ⟨δ,hd,h⟩ := perturbationStep hn p hp hVU hU I k hk
  refine ⟨δ,hd,?_⟩
  intro B hB P hPV x hx
  obtain ⟨D,θ,A₁,hD,hDP,ht,ht1,htN,hA₁,htB⟩ := localBump U P hU hx
  obtain ⟨X,χ,A₂,hX,hXD,hχ,hχ1,_,hA₂,hχB⟩ := localBump U D hU hD
  let A := max A₁ A₂
  have hA : 0 ≤ A := hA₁.trans (le_max_left _ _)
  have htA : JetBound U A θ := htB.mono (le_max_left _ _)
  have hχA : JetBound U A χ := hχB.mono (le_max_right _ _)
  obtain ⟨C,hC,step⟩ := h (4*A*B) (by positivity)
  let E := errorFactor n (Fintype.card I) (Fintype.card J) A B
  have hE : 0 ≤ E := by unfold E errorFactor; positivity
  let L := 2*A + E*(1 + 2*A)
  have hL : 0 ≤ L := by unfold L; positivity
  have hXP := hXD.trans hDP
  have hPU : P ≤ U := hPV.trans (show V ≤ U from fun _ hy => hVU.2 (subset_closure hy))
  have hDU := hDP.trans hPU
  refine ⟨X,hX,hXP,C*L,mul_nonneg hC hL,?_⟩
  intro i j e d b he heb hb u f v M hu hf hv wu wv eq
  have hM := lpNorm_nonneg.trans hu.2
  have hθ (g : Space n → ℝ) (hg : LpBound U q M g) (wg : WeakBounds P q k M g) :
      WeakBounds U q k ((1+2*A)*M) (θ.val * g) :=
    (extendLow hPU hA htA ht hk hg wg).mono (by linarith)
  have hf' : LpBound U q ((1+2*A)*M) f :=
    ⟨hf.1,hf.2.trans (by linarith [mul_nonneg hA hM])⟩
  have heq := localizedEquation hu.1 eq χ θ (fun y hy => ht1 y (hχ hy))
  have hforce : Force U q (k+1) (L*M) (cutError i j e d b v u f χ) := by
    rw [cutError_congr hDU hχ i j e d b (cutAgrees hDU ht1 hu.1)
      (fun l => cutAgrees hDU ht1 (hv l).1)]
    apply (localizedErrorBound (i := i) (j := j) (d := d) hA hB hk hχA heb hb
      (hθ _ hu wu) (fun l => hθ _ (hv l) (wv l)) hf').mono
    change E*((1+2*A)*M) ≤ L*M
    unfold L
    linarith [mul_nonneg hA hM]
  have hχu : WeakBounds U q k (L*M) (χ.val*u) := by
    apply (extendLow hPU hA hχA (hχ.trans hDP) hk hu wu).mono
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hM
  have small (l : I) (y : Space n) (_hy : y ∈ U) : ‖(mulCoeff θ (e l)).val y‖ ≤ δ := by
    change ‖θ.val y * (e l).val y‖ ≤ δ
    by_cases hy : y ∈ tsupport θ.val
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (htN y)).trans (he l y (ht hy))
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul, norm_zero]
      exact hd.le
  have hs (l : I) : tsupport (mulCoeff θ (e l)).val ⊆ (V : Set (Space n)) :=
    tsupport_mul_subset_left.trans (ht.trans hPV)
  rw [mul_assoc C]
  exact WeakBounds.uncut (hXP.trans hPV) hχ1
    (step i j _ small hs (fun l => htA.mul (heb l)) _ _ _ hχu hforce heq)


set_option maxHeartbeats 1200000 in
theorem normalizedInterior (hn : 1 ≤ n) (p : ℝ) (hp : 1 < p)
    (hVU : RelativelyCompactIn V U) (hU : IsCompact (closure (U : Set (Space n))))
    (I J : Type) [Fintype I] [Fintype J] (r : ℕ) :
    let q := ENNReal.ofReal p
    letI : Fact (1 ≤ q) := ⟨by simpa [q] using ENNReal.ofReal_le_ofReal hp.le⟩
    ∃ δ : ℝ, 0 < δ ∧ ∀ B : ℝ, 0 ≤ B →
      ∀ P : Domain n, P ≤ V → ∀ x ∈ (P : Set (Space n)),
      ∃ X : Domain n, x ∈ X ∧ X ≤ P ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (i j : I → Fin n) (e : I → SmoothCoefficient ℝ U)
        (d : J → Fin n) (b : Fin r → J → SmoothCoefficient ℝ U) (l : J → Fin r),
      (∀ t, ∀ y ∈ (P : Set (Space n)), ‖(e t).val y‖ ≤ δ) →
      (∀ t, JetBound U B (e t)) → (∀ s t, JetBound U B (b s t)) →
      ∀ u f : Data n r, (∀ s, MemLp (u s) q (domainMeasure U)) →
      (∀ s, MemLp (f s) q (domainMeasure U)) →
      (∀ s, NearEquation i j e d (b s) (fun t => u (l t)) (u s) (f s)) →
      Estimate X U q C u f := by
  let q := ENNReal.ofReal p
  let _ : Fact (1 ≤ q) := ⟨by simpa [q] using ENNReal.ofReal_le_ofReal hp.le⟩
  obtain ⟨δ₁,hd₁,gain₁⟩ := localGain hn p hp hVU hU I J 0 (by decide)
  obtain ⟨δ₂,hd₂,gain₂⟩ := localGain hn p hp hVU hU I J 1 le_rfl
  refine ⟨min δ₁ δ₂, lt_min hd₁ hd₂, ?_⟩
  intro B hB P hPV x hx
  obtain ⟨D,hD,hDP,A,hA,h1⟩ := gain₁ B hB P hPV x hx
  obtain ⟨X,hX,hXD,C,hC,h2⟩ := gain₂ B hB D (hDP.trans hPV) x hD
  let K := Fintype.card (P102.U4.SobolevIndex n 2) * (C * (1+A))
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨X,hX,hXD.trans hDP,r*K,by positivity,?_⟩
  intro i j e d b l small heb hb u f hu hf eq
  let M := ∑ s, (lpNorm (f s) q (domainMeasure U) + lpNorm (u s) q (domainMeasure U))
  have bound (s) : lpNorm (f s) q (domainMeasure U) + lpNorm (u s) q (domainMeasure U) ≤ M :=
    Finset.single_le_sum (f := fun t => lpNorm (f t) q (domainMeasure U) +
      lpNorm (u t) q (domainMeasure U))
      (fun _ _ => add_nonneg lpNorm_nonneg lpNorm_nonneg) (Finset.mem_univ s)
  have bu (s) : LpBound U q M (u s) :=
    ⟨hu s, (le_add_of_nonneg_left lpNorm_nonneg).trans (bound s)⟩
  have bf (s) : LpBound U q M (f s) :=
    ⟨hf s, (le_add_of_nonneg_right lpNorm_nonneg).trans (bound s)⟩
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => add_nonneg lpNorm_nonneg lpNorm_nonneg
  have hPU : P ≤ U := hPV.trans (show V ≤ U from fun _ hy => hVU.2 (subset_closure hy))
  have first (s) : WeakBounds D q 1 ((1+A)*M) (u s) := by
    apply (h1 i j e d (b s) (fun t y hy => (small t y hy).trans (min_le_left _ _)) heb
      (hb s) (u s) (f s) (fun t => u (l t)) M (bu s) (bf s) (fun t => bu (l t))
      ((bu s).restrict hPU).weakZero (fun t => ((bu (l t)).restrict hPU).weakZero)
      (eq s)).mono
    linarith
  have hle : M ≤ (1+A)*M := by linarith [mul_nonneg hA hM]
  have bu' (s) : LpBound U q ((1+A)*M) (u s) := ⟨hu s, (bu s).2.trans hle⟩
  have second (s) : WeakBounds X q 2 (C*((1+A)*M)) (u s) :=
    h2 i j e d (b s) (fun t y hy => (small t y (hDP hy)).trans (min_le_right _ _))
      heb (hb s) (u s) (f s) (fun t => u (l t)) ((1+A)*M) (bu' s)
      ⟨hf s,(bf s).2.trans hle⟩ (fun t => bu' (l t)) (first s) (fun t => first (l t)) (eq s)
  choose w hw hb' using fun s => (second s).sobolev
  refine ⟨w, hw, ?_⟩
  change (∑ s, ‖w s‖) ≤ r*K*M
  calc
    _ ≤ ∑ _s : Fin r, K*M := by
      apply Finset.sum_le_sum
      intro s _
      exact (hb' s).trans (le_of_eq (by unfold K; ring))
    _ = _ := by simp [mul_assoc]

def unitMatrix (n : ℕ) : SymbolMatrix n := fun i j => if i = j then 1 else 0

def System.deviation (L : System U r) (t : Fin n × Fin n) : SmoothCoefficient ℝ U :=
  ⟨(L.a t.1 t.2).val - (fun _ => unitMatrix n t.1 t.2),
    (L.a t.1 t.2).property.sub contDiffOn_const⟩

theorem System.deviationJet {B : ℝ} {L : System U r} (hb : L.BoundedOn U B)
    (t : Fin n × Fin n) : JetBound U (B+1) (L.deviation t) := by
  intro x hx m hm
  let a := L.a t.1 t.2
  let c := unitMatrix n t.1 t.2
  have hc : ‖c‖ ≤ 1 := by unfold c unitMatrix; split <;> simp
  have h := hb.1 t.1 t.2 x hx m hm
  change ‖iteratedFDeriv ℝ m (a.val - fun _ => c) x‖ ≤ _
  by_cases hz : m = 0
  · subst m
    simp only [norm_iteratedFDeriv_zero,Pi.sub_apply] at h ⊢
    exact (norm_sub_le _ _).trans (add_le_add h hc)
  have ha : ContDiffAt ℝ m a.val x :=
    (a.property.contDiffAt (U.isOpen.mem_nhds hx)).of_le (by simp)
  rw [iteratedFDeriv_sub_apply ha contDiffAt_const, iteratedFDeriv_const_of_ne hz,
    Pi.zero_apply, sub_zero]
  exact h.trans (le_add_of_nonneg_right zero_le_one)

theorem System.nearEquation {L : System U r} {u f : Data n r}
    (s : Fin r) (eq : L.derivativePart (fun j => regularDistribution U (u j)) s =
      regularDistribution U (f s)) :
    NearEquation Prod.fst Prod.snd L.deviation (fun t : Fin r × Fin n => t.2)
      (fun t => L.b s t.1 t.2) (fun t => u t.1) (u s) (f s) := by
  have mult (i j : Fin n) (T : Distribution ℝ U) :
      distributionMultiply (L.deviation (i,j)) T =
      distributionMultiply (L.a i j) T - unitMatrix n i j • T := by
    ext φ
    change T (P102.U4.testMultiplier (L.deviation (i,j)) φ) =
      T (P102.U4.testMultiplier (L.a i j) φ) - unitMatrix n i j * T φ
    rw [← smul_eq_mul, ← map_smul, ← map_sub]
    congr 1
    ext x
    change ((L.a i j).val x - unitMatrix n i j) * φ x =
      (L.a i j).val x * φ x - unitMatrix n i j * φ x
    ring
  unfold NearEquation
  rw [minusLap_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, ← eq]
  unfold derivativePart
  simp only [mult, Finset.sum_sub_distrib, unitMatrix, ite_smul]
  simp [distributionLaplacian]
  abel


namespace Frame

abbrev Change (n : ℕ) := Space n ≃L[ℝ] Space n

variable {S : Change n} {D : Domain n}

def pre (S : Change n) (U : Domain n) : Domain n :=
  ⟨S ⁻¹' (U : Set (Space n)), U.isOpen.preimage S.continuous⟩

def Matches (S : Change n) (U D : Domain n) :=
  ∀ y, S y ∈ U ↔ y ∈ D

theorem matches_pre (S : Change n) (U : Domain n) : Matches S U (pre S U) :=
  fun _ => Iff.rfl

theorem Matches.symm (h : Matches S U D) : Matches S.symm D U :=
  fun y => by rw [← h, S.apply_symm_apply]

def jac (S : Change n) : ℝ≥0 :=
  ⟨|(LinearMap.det S.toLinearEquiv.toLinearMap)⁻¹|, abs_nonneg _⟩

theorem Matches.mapMeasure (h : Matches S U D) :
    (domainMeasure D).map S = jac S • domainMeasure U := by
  have hd : LinearMap.det S.toLinearEquiv.toLinearMap ≠ 0 :=
    (LinearEquiv.isUnit_det' S.toLinearEquiv).ne_zero
  have he : Measure.map S volume = (jac S : ℝ≥0∞) • (volume : Measure (Space n)) := by
    change Measure.map S.toLinearEquiv.toLinearMap volume = _
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hd]
    change ENNReal.ofReal (jac S : ℝ) • (volume : Measure (Space n)) = _
    rw [ENNReal.ofReal_coe_nnreal]
  have hD : (D : Set (Space n)) = S ⁻¹' (U : Set (Space n)) :=
    Set.ext fun y => (h y).symm
  change (volume.restrict (D : Set (Space n))).map S = _
  rw [hD, ← Measure.restrict_map S.continuous.measurable U.isOpen.measurableSet,
    he, Measure.restrict_smul]
  rfl

def scale (S : Change n) (q : ℝ≥0∞) : ℝ := ↑((jac S) ^ q.toReal⁻¹ : ℝ≥0)

theorem scale_nonneg (S : Change n) (q : ℝ≥0∞) : 0 ≤ scale S q := NNReal.coe_nonneg _

omit [Fact (1 ≤ q)] in
theorem Matches.mem (h : Matches S U D) (hv : MemLp v q (domainMeasure U)) :
    MemLp (v ∘ S) q (domainMeasure D) := by
  have hm : MemLp v q ((domainMeasure D).map S) := by
    rw [h.mapMeasure]
    exact hv.smul_measure_nnreal
  exact hm.comp_of_map S.continuous.measurable.aemeasurable

omit [Fact (1 ≤ q)] in
theorem Matches.norm (h : Matches S U D) (ht : q ≠ ⊤)
    (hv : MemLp v q (domainMeasure U)) :
    lpNorm (v ∘ S) q (domainMeasure D) = scale S q * lpNorm v q (domainMeasure U) := by
  have hm : MemLp v q ((domainMeasure D).map S) := by
    rw [h.mapMeasure]
    exact hv.smul_measure_nnreal
  rw [← toReal_eLpNorm, ← eLpNorm_map_measure hm.aestronglyMeasurable
    S.continuous.measurable.aemeasurable, h.mapMeasure, toReal_eLpNorm,
    lpNorm_smul_measure_of_ne_top ht]
  rfl

def Matches.test (h : Matches S U D) (φ : Test ℝ D) : Test ℝ U :=
  ⟨φ ∘ S.symm, φ.contDiff.comp S.symm.contDiff,
    φ.hasCompactSupport.comp_homeomorph S.symm.toHomeomorph, by
      have he : tsupport (φ ∘ S.symm) = S.symm ⁻¹' tsupport φ := by
        exact (S.symm.isOpenMap.preimage_closure_eq_closure_preimage
          S.symm.continuous (Function.support φ)).symm
      rw [he]
      exact fun x hx => (h.symm x).mp (φ.tsupport_subset hx)⟩

def Related (h : Matches S U D) (T : Distribution ℝ U) (R : Distribution ℝ D) :=
  ∀ φ : Test ℝ D, R φ = (jac S : ℝ) * T (h.test φ)

theorem Matches.reg (h : Matches S U D) (hv : MemLp v q (domainMeasure U)) :
    Related h (regularDistribution U v) (regularDistribution D (v ∘ S)) := by
  intro φ
  rw [P102.U4.regular_pairing n ℝ D _ (domainLoc (h.mem hv)) φ,
    P102.U4.regular_pairing n ℝ U _ (domainLoc hv) (h.test φ)]
  let g : Space n → ℝ := fun x => v x * h.test φ x
  have he : (fun y => (v ∘ S) y * φ y) = g ∘ S := by
    funext y
    change v (S y) * φ y = v (S y) * φ (S.symm (S y))
    rw [S.symm_apply_apply]
  rw [he]
  have hm : MeasurableEmbedding S := S.toHomeomorph.measurableEmbedding
  change (∫ y, g (S y) ∂domainMeasure D) = (jac S : ℝ) * ∫ x, g x ∂domainMeasure U
  rw [← hm.integral_map, h.mapMeasure, integral_smul_nnreal_measure]
  rfl


open P102.U4 (coordinateVector testPartialWord)
variable {h : Matches S U D} {T T' : Distribution ℝ U} {R R' : Distribution ℝ D}

def entry (S : Change n) (k i : Fin n) : ℝ := S (coordinateVector n i) k

def grad (S : Change n) (i : Fin n) (T : Distribution ℝ D) :=
  ∑ k, entry S k i • distributionDerivative {k} T

theorem Related.unique (h₁ : Related h T R) (h₂ : Related h T R') : R = R' := by
  ext φ
  exact (h₁ φ).trans (h₂ φ).symm

theorem Related.add (h₁ : Related h T R) (h₂ : Related h T' R') :
    Related h (T+T') (R+R') := by
  intro φ
  simp only [add_apply, h₁ φ, h₂ φ, mul_add]

theorem Related.neg (h₁ : Related h T R) : Related h (-T) (-R) := by
  intro φ
  simp only [neg_apply, h₁ φ, mul_neg]

theorem Related.sum {F : I → Distribution ℝ U} {G : I → Distribution ℝ D}
    (he : ∀ i, Related h (F i) (G i)) : Related h (∑ i, F i) (∑ i, G i) := by
  intro φ
  rw [sum_apply, sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => he i φ)

def Matches.coeff (h : Matches S U D) (a : SmoothCoefficient ℝ U) :
    SmoothCoefficient ℝ D :=
  ⟨a.val ∘ S, a.property.comp S.contDiff.contDiffOn (fun y hy => (h y).mpr hy)⟩

theorem Related.mul (h₁ : Related h T R) (a : SmoothCoefficient ℝ U) :
    Related h (distributionMultiply a T) (distributionMultiply (h.coeff a) R) := by
  intro φ
  change R (P102.U4.testMultiplier (h.coeff a) φ) =
    (jac S : ℝ) * T (P102.U4.testMultiplier a (h.test φ))
  rw [h₁ _]
  congr 2
  ext x
  change a.val (S (S.symm x)) * φ (S.symm x) = a.val x * φ (S.symm x)
  rw [S.apply_symm_apply]

private def testEval (U : Domain n) (x : Space n) : Test ℝ U →ₗ[ℝ] ℝ where
  toFun φ := φ x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Matches.testGrad (h : Matches S U D) (φ : Test ℝ D) (i : Fin n) :
    testPartialWord U [i] (h.test φ) =
      ∑ k, entry S.symm k i • h.test (testPartialWord D [k] φ) := by
  ext x
  change _ = testEval U x (∑ k, entry S.symm k i • h.test (testPartialWord D [k] φ))
  rw [map_sum, P102.U4.testPartialWord_coe]
  simp only [map_smul]
  change fderiv ℝ (φ ∘ S.symm) x (coordinateVector n i) =
    ∑ k, entry S.symm k i • testPartialWord D [k] φ (S.symm x)
  simp only [P102.U4.testPartialWord_coe, P102.U4.partialWord]
  rw [fderiv_comp x (φ.contDiff.differentiable (by simp) _) (S.symm.differentiable _),
    S.symm.fderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℝ φ (S.symm x) (S.symm (coordinateVector n i)) = _
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (S.symm (coordinateVector n i))]
  simp only [map_sum, map_smul, EuclideanSpace.basisFun_repr, coordinateVector, entry]

theorem derivativeTest (T : Distribution ℝ U) (i : Fin n) (φ : Test ℝ U) :
    distributionDerivative {i} T φ = -T (testPartialWord U [i] φ) := by
  simp [distributionDerivative, P102.U4.distributionPartial]

theorem Related.deriv (h₁ : Related h T R) (i : Fin n) :
    Related h (distributionDerivative {i} T) (grad S.symm i R) := by
  intro φ
  rw [derivativeTest, h.testGrad, map_sum, grad, sum_apply, ← Finset.sum_neg_distrib,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul, smul_apply, derivativeTest, h₁ _]
  simp only [smul_eq_mul]
  ring


theorem Related.left_unique (h₁ : Related h T R) (h₂ : Related h T' R) : T = T' := by
  have hj : (jac S : ℝ) ≠ 0 :=
    abs_ne_zero.mpr (inv_ne_zero (LinearEquiv.isUnit_det' S.toLinearEquiv).ne_zero)
  ext φ
  have he : h.test (h.symm.test φ) = φ := by
    ext x
    change φ (S (S.symm x)) = φ x
    rw [S.apply_symm_apply]
  have ha := mul_left_cancel₀ hj ((h₁ (h.symm.test φ)).symm.trans (h₂ _))
  rwa [he] at ha

def cost (S : Change n) : ℝ := ∑ i, ∑ j, ‖entry S i j‖

theorem cost_nonneg (S : Change n) : 0 ≤ cost S :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem entry_le (S : Change n) (i j : Fin n) : ‖entry S i j‖ ≤ cost S :=
  (Finset.single_le_sum (f := fun k => ‖entry S i k‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum
      (f := fun l => ∑ k, ‖entry S l k‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i))

theorem weightedRepresentation {F : Fin n → Distribution ℝ D}
    (_hc : 0 ≤ M) (A : Change n) (i : Fin n)
    (hf : ∀ k, ∃ g : Space n → ℝ, LpBound D q M g ∧ F k = regularDistribution D g) :
    ∃ g : Space n → ℝ, LpBound D q (n * cost A * M) g ∧
      (∑ k, entry A k i • F k) = regularDistribution D g := by
  choose g hg he using hf
  let v := fun k => entry A k i • g k
  have hv (k) : MemLp (v k) q (domainMeasure D) := (hg k).1.const_smul _
  refine ⟨∑ k, v k, ⟨memLp_finsetSum' _ (fun k _ => hv k), ?_⟩, ?_⟩
  · apply (lpNorm_sum_le (fun k _ => hv k) Fact.out).trans
    calc
      _ ≤ ∑ _k : Fin n, cost A * M := by
        apply Finset.sum_le_sum
        intro k _
        unfold v
        rw [lpNorm_const_smul, coe_nnnorm]
        exact mul_le_mul (entry_le A k i) (hg k).2 lpNorm_nonneg (cost_nonneg A)
      _ = _ := by simp [mul_assoc]
  · refine Eq.trans ?_ (P201.Heat.regularDistribution_sum Finset.univ v
      (fun k _ => domainLoc (hv k))).symm
    apply Finset.sum_congr rfl
    intro k _
    rw [he k]
    ext φ
    rw [smul_apply, P201.Weyl.regular_apply D _ (domainLoc (hg k).1),
      P201.Weyl.regular_apply D _ (domainLoc (hv k))]
    simp only [v, Pi.smul_apply, smul_eq_mul, ← integral_const_mul, mul_assoc]

theorem gradRepresentation (A : Change n) (hw : WeakBounds D q 2 M v) (i : Fin n) :
    ∃ g : Space n → ℝ, LpBound D q (n * cost A * M) g ∧
      grad A i (regularDistribution D v) = regularDistribution D g := by
  apply weightedRepresentation (lpNorm_nonneg.trans hw.2.1) A i
  intro j
  obtain ⟨g,hg,hb,he⟩ := hw.2.2 {j} (by simp)
  exact ⟨g,⟨hg,hb⟩,he⟩

theorem gradGradRepresentation (A : Change n) (hw : WeakBounds D q 2 M v) (i j : Fin n) :
    ∃ g : Space n → ℝ, LpBound D q (n * cost A * (n * cost A * M)) g ∧
      grad A i (grad A j (regularDistribution D v)) = regularDistribution D g := by
  have hM := lpNorm_nonneg.trans hw.2.1
  apply weightedRepresentation (mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (cost_nonneg A)) hM) A i
  intro k
  change ∃ g, _ ∧ diffLinear D {k}
    (∑ l, entry A l j • distributionDerivative {l} (regularDistribution D v)) = _
  simp only [map_sum, map_smul]
  apply weightedRepresentation hM A j
  intro l
  obtain ⟨g,hg,hb,he⟩ := hw.2.2 ({k} + {l}) (by simp)
  exact ⟨g,⟨hg,hb⟩,(P102.U4.derivative_add n ℝ D {k} {l} _).symm.trans he⟩

theorem Related.recover (ht : q ≠ ⊤) (hr : Related h T R)
    (rep : ∃ g : Space n → ℝ, LpBound D q M g ∧ R = regularDistribution D g) :
    ∃ g : Space n → ℝ, LpBound U q (scale S.symm q * M) g ∧ T = regularDistribution U g := by
  obtain ⟨g,hg,rfl⟩ := rep
  have hm := h.symm.mem hg.1
  refine ⟨g ∘ S.symm, ⟨hm, ?_⟩, hr.left_unique ?_⟩
  · rw [h.symm.norm ht hg.1]
    exact mul_le_mul_of_nonneg_left hg.2 (scale_nonneg _ _)
  · simpa only [Function.comp_assoc, S.symm_comp_self, Function.comp_id] using h.reg hm

def backCost (S : Change n) (q : ℝ≥0∞) : ℝ :=
  let c := n * cost S.symm
  scale S.symm q * (1 + c + c*c)

theorem backCost_nonneg (S : Change n) (q : ℝ≥0∞) : 0 ≤ backCost S q := by
  have := cost_nonneg S.symm
  unfold backCost
  apply mul_nonneg (scale_nonneg _ _)
  positivity

set_option maxHeartbeats 600000 in
theorem Matches.recoverBounds (h : Matches S U D) (ht : q ≠ ⊤)
    (hv : MemLp v q (domainMeasure U)) (hw : WeakBounds D q 2 M (v ∘ S)) :
    WeakBounds U q 2 (backCost S q * M) v := by
  let c := n * cost S.symm
  let a := scale S.symm q
  have hc : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _) (cost_nonneg _)
  have ha : 0 ≤ a := scale_nonneg _ _
  have hm := lpNorm_nonneg.trans hw.2.1
  have h0 : lpNorm v q (domainMeasure U) ≤ a*M := by
    have h1 := h.symm.norm ht hw.1
    have he : (v ∘ S) ∘ S.symm = v := by ext; simp
    rw [he] at h1
    exact h1.le.trans (mul_le_mul_of_nonneg_left hw.2.1 ha)
  have bound : lpNorm v q (domainMeasure U) ≤ backCost S q * M := by
    apply h0.trans
    unfold backCost
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right ha (by
      change 1 ≤ 1 + c + c*c
      linarith [sq_nonneg c])) hm
  refine ⟨hv,bound,?_⟩
  intro α hα
  rcases Nat.eq_zero_or_pos α.card with hz | hp
  · rw [Multiset.card_eq_zero.mp hz]
    exact ⟨_,hv,bound,regZeroOrder _⟩
  by_cases he : α.card = 1
  · obtain ⟨i,rfl⟩ := Multiset.card_eq_one.mp he
    obtain ⟨g,hg,eq⟩ := ((h.reg hv).deriv i).recover ht (gradRepresentation S.symm hw i)
    refine ⟨g,hg.1,hg.2.trans ?_,eq⟩
    change a*(c*M) ≤ a*(1+c+c*c)*M
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg c]) ha) hm
  obtain ⟨i,j,rfl⟩ := Multiset.card_eq_two.mp (show α.card = 2 by omega)
  obtain ⟨g,hg,eq⟩ := (((h.reg hv).deriv j).deriv i).recover ht
    (gradGradRepresentation S.symm hw i j)
  refine ⟨g,hg.1,hg.2.trans ?_,(P102.U4.derivative_add n ℝ U {i} {j} _).trans eq⟩
  change a*(c*(c*M)) ≤ a*(1+c+c*c)*M
  rw [← mul_assoc c, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) ha) hm


open scoped MatrixOrder Matrix
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def sym (a : SymbolMatrix n) : Mat n :=
  Matrix.of (fun i j => (a i j + a j i) / 2)

theorem positiveSym {a : SymbolMatrix n} {lam B : ℝ} (hl : 0 < lam)
    (ha : a ∈ symbols n lam B) : (sym a).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    simp [sym, add_comm]
  intro ξ hξ
  have pos : 0 < ∑ i, ξ i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hξ
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  apply (mul_pos hl pos).trans_le
  apply (ha.2 ξ).trans
  have he : (∑ i, ∑ j, a j i * ξ j * ξ i) = ∑ i, ∑ j, a i j * ξ i * ξ j :=
    Finset.sum_comm
  simp only [star_trivial, dotProduct, Matrix.mulVec, sym, Matrix.of_apply, Finset.mul_sum]
  have hterm (i j : Fin n) : ξ i * ((a i j + a j i) / 2 * ξ j) =
      (a i j * ξ i * ξ j + a j i * ξ j * ξ i) / 2 := by ring
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib]
  linarith

theorem entryMatrix (A : Mat n) (hA : IsUnit A.det) :
    ∃ S : Change n, ∀ i j, entry S i j = A i j := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let S := (Matrix.toLinearEquiv b A hA).toContinuousLinearEquiv
  refine ⟨S,?_⟩
  intro i j
  have he := congrArg (fun M : Mat n => M i j) (LinearMap.toMatrix_toLin b b A)
  simp only [LinearMap.toMatrix_apply, b, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr] at he
  exact he

def Normalizes (S : Change n) (a : SymbolMatrix n) : Prop :=
  ∀ k l, (∑ i, ∑ j, entry S.symm k i * sym a i j * entry S.symm l j) =
    unitMatrix n k l

theorem normalize {a : SymbolMatrix n} {lam B : ℝ} (hl : 0 < lam)
    (ha : a ∈ symbols n lam B) : ∃ S : Change n, Normalizes S a := by
  have hp := (positiveSym hl ha).isStrictlyPositive
  obtain ⟨A,hA,he⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_mul_star_self.mp hp
  have hdet := (Matrix.isUnit_iff_isUnit_det A).mp hA
  obtain ⟨R,hR⟩ := entryMatrix A⁻¹ (A.isUnit_nonsing_inv_det hdet)
  refine ⟨R.symm,?_⟩
  have hmul : A⁻¹ * (sym a * (A⁻¹)ᵀ) = 1 := by
    rw [he, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.mul_assoc A, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul A hdet,
      Matrix.transpose_one, Matrix.mul_one, Matrix.nonsing_inv_mul A hdet]
  intro k l
  have hkl := congrArg (fun M : Mat n => M k l) hmul
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, ← mul_assoc,
    Matrix.one_apply] at hkl
  simp only [ContinuousLinearEquiv.symm_symm, hR, unitMatrix]
  exact hkl


theorem gradExpand (A : Change n) (i j : Fin n) (T : Distribution ℝ D) :
    grad A i (grad A j T) =
      ∑ k, ∑ l, (entry A k i * entry A l j) • distributionDerivative {k,l} T := by
  unfold grad
  apply Finset.sum_congr rfl
  intro k _
  change entry A k i • diffLinear D {k} _ = _
  rw [map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [map_smul, smul_smul]
  exact congrArg (_ • ·) (P102.U4.derivative_add n ℝ D {k} {l} T).symm

theorem gradComm (A : Change n) (i j : Fin n) (T : Distribution ℝ D) :
    grad A i (grad A j T) = grad A j (grad A i T) := by
  rw [gradExpand, gradExpand, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  rw [mul_comm, show ({l,k} : MultiIndex n) = {k,l} from add_comm {l} {k}]

private theorem swapFour {E : Type*} [AddCommMonoid E] (F : Fin n → Fin n → Fin n → Fin n → E) :
    (∑ i, ∑ j, ∑ k, ∑ l, F i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, F i j k l := by
  simpa only [Fintype.sum_prod_type] using
    (Finset.sum_comm (s := (Finset.univ : Finset (Fin n × Fin n)))
      (t := (Finset.univ : Finset (Fin n × Fin n)))
      (f := fun ij kl => F ij.1 ij.2 kl.1 kl.2))

set_option maxHeartbeats 600000 in
theorem Normalizes.lap {a : SymbolMatrix n} (hN : Normalizes S a) (T : Distribution ℝ D) :
    (∑ i, ∑ j, a i j • grad S.symm i (grad S.symm j T)) = distributionLaplacian T := by
  let G := fun i j => grad S.symm i (grad S.symm j T)
  have hs : (∑ i, ∑ j, a i j • G i j) = ∑ i, ∑ j, sym a i j • G i j := by
    have ht : (∑ i, ∑ j, a j i • G i j) = ∑ i, ∑ j, a i j • G i j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        congrArg (_ • ·) (gradComm _ _ _ _)
    have hterm (i j) : sym a i j • G i j =
        (1/2 : ℝ) • (a i j • G i j + a j i • G i j) := by
      simp only [sym, Matrix.of_apply]
      module
    simp_rw [hterm, ← Finset.smul_sum, Finset.sum_add_distrib]
    rw [ht]
    module
  change (∑ i, ∑ j, a i j • G i j) = _
  rw [hs]
  unfold G
  simp only [gradExpand, Finset.smul_sum, smul_smul]
  rw [swapFour]
  change _ = ∑ i : Fin n, distributionDerivative {i,i} T
  apply Finset.sum_congr rfl
  intro k _
  have term (l : Fin n) : (∑ i, ∑ j, (sym a i j *
      (entry S.symm k i * entry S.symm l j)) • distributionDerivative {k,l} T) =
      unitMatrix n k l • distributionDerivative {k,l} T := by
    rw [← hN k l, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro j _
    ring_nf
  simp_rw [term]
  simp [unitMatrix, ite_smul]


def Matches.scaled (h : Matches S U D) (a : SmoothCoefficient ℝ U) (c t : ℝ) :
    SmoothCoefficient ℝ D :=
  ⟨t • ((h.coeff a).val - fun _ => c),
    contDiffOn_const.smul ((h.coeff a).property.sub contDiffOn_const)⟩

theorem Matches.scaledProduct (h : Matches S U D) (a : SmoothCoefficient ℝ U)
    (c t : ℝ) (T : Distribution ℝ D) :
    distributionMultiply (h.scaled a c t) T =
      distributionMultiply (h.coeff a) (t • T) - c • (t • T) := by
  ext φ
  change T (P102.U4.testMultiplier (h.scaled a c t) φ) =
    t • T (P102.U4.testMultiplier (h.coeff a) φ) - c • (t • T φ)
  rw [← map_smul T t, ← map_smul T t, ← map_smul T c, ← map_sub]
  congr 1
  ext x
  change t * ((h.coeff a).val x - c) * φ x =
    t * ((h.coeff a).val x * φ x) - c * (t * φ x)
  ring

abbrev Pairs (n : ℕ) := Fin n × Fin n
abbrev Leading (n : ℕ) := Pairs n × Pairs n
abbrev Lower (n r : ℕ) := (Fin r × Fin n) × Fin n

def Matches.lead (h : Matches S U D) (L : System U r) (a : SymbolMatrix n)
    (z : Leading n) : SmoothCoefficient ℝ D :=
  h.scaled (L.a z.1.1 z.1.2) (a z.1.1 z.1.2)
    (entry S.symm z.2.1 z.1.1 * entry S.symm z.2.2 z.1.2)

def Matches.drift (h : Matches S U D) (L : System U r) (s : Fin r)
    (z : Lower n r) : SmoothCoefficient ℝ D :=
  h.scaled (L.b s z.1.1 z.1.2) 0 (entry S.symm z.2 z.1.2)

theorem Matches.leadSum (h : Matches S U D) (L : System U r) {a : SymbolMatrix n}
    (hn : Normalizes S a) (T : Distribution ℝ D) :
    (∑ z : Leading n, distributionMultiply (h.lead L a z)
      (distributionDerivative {z.2.1,z.2.2} T)) =
    (∑ i, ∑ j, distributionMultiply (h.coeff (L.a i j)) (grad S.symm i (grad S.symm j T))) -
      distributionLaplacian T := by
  rw [← hn.lap T]
  simp only [Fintype.sum_prod_type, lead, h.scaledProduct, Finset.sum_sub_distrib,
    gradExpand, Finset.smul_sum, distributionMultiply, map_sum]

theorem Matches.driftSum (h : Matches S U D) (L : System U r) (s : Fin r)
    (T : Fin r → Distribution ℝ D) :
    (∑ z : Lower n r, distributionMultiply (h.drift L s z)
      (distributionDerivative {z.2} (T z.1.1))) =
    ∑ j, ∑ i, distributionMultiply (h.coeff (L.b s j i)) (grad S.symm i (T j)) := by
  simp only [Fintype.sum_prod_type, drift, h.scaledProduct, zero_smul, sub_zero,
    grad, distributionMultiply, map_sum]

theorem Related.second (h₁ : Related h T R) (i j : Fin n) :
    Related h (distributionDerivative {i,j} T) (grad S.symm i (grad S.symm j R)) := by
  rw [show distributionDerivative {i,j} T =
    distributionDerivative {i} (distributionDerivative {j} T) from
    P102.U4.derivative_add n ℝ U {i} {j} T]
  exact (h₁.deriv j).deriv i

set_option maxHeartbeats 800000 in
theorem Matches.transformed (h : Matches S U D) {L : System U r}
    {a : SymbolMatrix n} (hn : Normalizes S a) {u f : Data n r}
    (hu : ∀ l, MemLp (u l) q (domainMeasure U))
    (hf : ∀ l, MemLp (f l) q (domainMeasure U)) (s : Fin r)
    (he : L.derivativePart (fun l => regularDistribution U (u l)) s =
      regularDistribution U (f s)) :
    NearEquation (fun z : Leading n => z.2.1) (fun z => z.2.2) (h.lead L a)
      (fun z : Lower n r => z.2) (h.drift L s) (fun z => u z.1.1 ∘ S)
      (u s ∘ S) (f s ∘ S) := by
  let T := fun l => regularDistribution D (u l ∘ S)
  let A := ∑ i, ∑ j, distributionMultiply (h.coeff (L.a i j))
    (grad S.symm i (grad S.symm j (T s)))
  let B := ∑ j, ∑ i, distributionMultiply (h.coeff (L.b s j i)) (grad S.symm i (T j))
  have hR : Related h (L.derivativePart (fun l => regularDistribution U (u l)) s) (-A+B) := by
    unfold System.derivativePart
    exact (Related.sum fun i => Related.sum fun j =>
      ((h.reg (hu s)).second i j).mul (L.a i j)).neg.add
      (Related.sum fun j => Related.sum fun i => ((h.reg (hu j)).deriv i).mul (L.b s j i))
  rw [he] at hR
  have eq := (h.reg (hf s)).unique hR
  unfold NearEquation
  rw [minusLap_apply, h.leadSum L hn, h.driftSum L s T, eq]
  change -distributionLaplacian (T s) = A - distributionLaplacian (T s) - B + (-A+B)
  abel


def stretch (S : Change n) := (1 + ‖S.toContinuousLinearMap‖)^2
def weight (S : Change n) := (1 + cost S.symm)^2
def jetCost (S : Change n) (B : ℝ) := weight S * (B * stretch S + B)

theorem weight_pos (S : Change n) : 0 < weight S := by
  have := cost_nonneg S.symm
  unfold weight
  positivity

theorem jetCost_nonneg (S : Change n) {B : ℝ} (hB : 0 ≤ B) : 0 ≤ jetCost S B := by
  have := weight_pos S
  unfold jetCost stretch
  positivity

theorem Matches.jet (h : Matches S U D) {B : ℝ} {a : SmoothCoefficient ℝ U}
    (ha : JetBound U B a) : JetBound D (B * stretch S) (h.coeff a) := by
  intro y hy m hm
  have hx := (h y).mpr hy
  have eq := S.iteratedFDerivWithin_comp_right a.val U.isOpen.uniqueDiffOn hx m
  rw [iteratedFDerivWithin_of_isOpen _ (U.isOpen.preimage S.continuous) hx,
    iteratedFDerivWithin_of_isOpen _ U.isOpen hx] at eq
  change ‖iteratedFDeriv ℝ m (a.val ∘ S) y‖ ≤ _
  rw [eq]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  apply mul_le_mul (ha _ hx m hm) _ (by positivity) ((norm_nonneg _).trans (ha _ hx m hm))
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, stretch]
  apply (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) m).trans
  exact pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) hm

theorem Matches.jetScaled (h : Matches S U D) {B : ℝ} {a : SmoothCoefficient ℝ U}
    (ha : JetBound U B a) {c t : ℝ} (hc : ‖c‖ ≤ B) (ht : ‖t‖ ≤ weight S) :
    JetBound D (jetCost S B) (h.scaled a c t) := by
  intro y hy m hm
  let g := (h.coeff a).val
  have hg : ContDiffAt ℝ m g y :=
    ((h.coeff a).property.contDiffAt (D.isOpen.mem_nhds hy)).of_le (by simp)
  have hg' : ContDiffAt ℝ m (g - fun _ => c) y := hg.sub contDiffAt_const
  change ‖iteratedFDeriv ℝ m (t • (g - fun _ => c)) y‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply hg', norm_smul]
  apply mul_le_mul ht _ (norm_nonneg _) (weight_pos S).le
  rw [iteratedFDeriv_sub_apply hg contDiffAt_const]
  apply (norm_sub_le _ _).trans
  apply add_le_add (h.jet ha y hy m hm)
  by_cases hz : m = 0
  · subst m; simpa using hc
  · rw [iteratedFDeriv_const_of_ne hz, Pi.zero_apply, norm_zero]
    exact (norm_nonneg _).trans hc

theorem leadWeight (S : Change n) (z : Leading n) :
    ‖entry S.symm z.2.1 z.1.1 * entry S.symm z.2.2 z.1.2‖ ≤ weight S := by
  rw [norm_mul]
  apply (mul_le_mul (entry_le _ _ _) (entry_le _ _ _) (norm_nonneg _) (cost_nonneg _)).trans
  unfold weight
  nlinarith [cost_nonneg S.symm]

theorem Matches.leadJet (h : Matches S U D) {L : System U r} {a : SymbolMatrix n}
    {lam B : ℝ} (ha : a ∈ symbols n lam B) (hb : L.BoundedOn U B) (z : Leading n) :
    JetBound D (jetCost S B) (h.lead L a z) :=
  h.jetScaled (hb.1 _ _) (ha.1 _ _) (leadWeight S z)

theorem Matches.driftJet (h : Matches S U D) {L : System U r} {B : ℝ}
    (hB : 0 ≤ B) (hb : L.BoundedOn U B) (s : Fin r) (z : Lower n r) :
    JetBound D (jetCost S B) (h.drift L s z) := by
  apply h.jetScaled (hb.2.1 _ _ _) (by simpa using hB)
  exact (entry_le _ _ _).trans (by unfold weight; nlinarith [cost_nonneg S.symm])

theorem Matches.leadSmall (h : Matches S U D) {L : System U r} {a : SymbolMatrix n}
    {δ : ℝ} (x : Space n) (hs : ∀ i j, ‖(L.a i j).val (S x) - a i j‖ ≤ δ / weight S)
    (z : Leading n) : ‖(h.lead L a z).val x‖ ≤ δ := by
  change ‖(entry S.symm z.2.1 z.1.1 * entry S.symm z.2.2 z.1.2) •
    ((L.a z.1.1 z.1.2).val (S x) - a z.1.1 z.1.2)‖ ≤ _
  rw [norm_smul]
  apply (mul_le_mul (leadWeight _ _) (hs _ _) (norm_nonneg _) (weight_pos S).le).trans
  exact le_of_eq (mul_div_cancel₀ _ (weight_pos S).ne')


def normFactor (S : Change n) (q : ℝ≥0∞) :=
  (Fintype.card (P102.U4.SobolevIndex n 2) : ℝ) * backCost S q

theorem normFactor_nonneg (S : Change n) (q : ℝ≥0∞) : 0 ≤ normFactor S q :=
  mul_nonneg (Nat.cast_nonneg _) (backCost_nonneg _ _)

set_option maxHeartbeats 600000 in
theorem Matches.transferEstimate {X Y : Domain n} (h : Matches S U D) (hYX : Matches S Y X)
    (hY : Y ≤ U) (ht : q ≠ ⊤) {C : ℝ} {u f : Data n r}
    (hu : ∀ l, MemLp (u l) q (domainMeasure U))
    (hf : ∀ l, MemLp (f l) q (domainMeasure U))
    (he : Estimate X D q C (fun l => u l ∘ S) (fun l => f l ∘ S)) :
    Estimate Y U q (normFactor S q * (C * scale S q)) u f := by
  obtain ⟨w,hw,hb⟩ := he
  have h2 (l) := hYX.recoverBounds ht
    ((hu l).mono_measure (Measure.restrict_mono hY le_rfl))
    (weakBoundsRepresented (hw l) (k := 2) le_rfl)
  choose v hv hnorm using fun l => (h2 l).sobolev
  refine ⟨v,hv,?_⟩
  have eq : (∑ l, ((eLpNorm (f l ∘ S) q (domainMeasure D)).toReal +
      (eLpNorm (u l ∘ S) q (domainMeasure D)).toReal)) =
      scale S q * ∑ l, ((eLpNorm (f l) q (domainMeasure U)).toReal +
        (eLpNorm (u l) q (domainMeasure U)).toReal) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    simp only [toReal_eLpNorm, mul_add, h.norm ht (hf l), h.norm ht (hu l)]
  rw [eq, ← mul_assoc] at hb
  rw [mul_assoc (normFactor S q)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (normFactor_nonneg S q))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l _
  unfold normFactor
  rw [mul_assoc]
  exact hnorm l

theorem compactPre (S : Change n) (hU : IsCompact (closure (U : Set (Space n)))) :
    IsCompact (closure (pre S U : Set (Space n))) := by
  change IsCompact (closure (S.toHomeomorph ⁻¹' (U : Set (Space n))))
  rw [← S.toHomeomorph.preimage_closure]
  exact S.toHomeomorph.isCompact_preimage.mpr hU

theorem restrictedProblem {lam B : ℝ} (t : LocalProblem Ω U r q lam B)
    (hU : RelativelyCompactIn U Ω) (h : U ≤ Ω) (s : Fin r) :
    (t.L.onDomain h).derivativePart (fun l => regularDistribution U (t.u l)) s =
      regularDistribution U (t.f s) := by
  have hu (l) := (t.hu l).locallyIntegrableOn (show 1 ≤ q from Fact.out)
  have hf := (t.hf s).locallyIntegrableOn (show 1 ≤ q from Fact.out)
  exact (t.L.restrictDerivativePart h t.u hu s).symm.trans
    ((congrArg (P102.U4.restrictDistribution h) (t.eqn s)).trans
      (P201.Weyl.regular_restriction h _ hf))

set_option maxHeartbeats 1500000 in
theorem frozen : FrozenLocalEstimate := by
  intro n r hn p hp Ω U hU lam B hlam hB x hx a ha
  let q := ENNReal.ofReal p
  let _ : Fact (1 ≤ q) := ⟨by simpa [q] using ENNReal.ofReal_le_ofReal hp.le⟩
  have hle : U ≤ Ω := fun _ hy => hU.2 (subset_closure hy)
  obtain ⟨S,hS⟩ := normalize hlam ha
  let D := pre S U
  have h : Matches S U D := matches_pre _ _
  have hD : IsCompact (closure (D : Set (Space n))) := compactPre S hU.1
  have hxD : S.symm x ∈ D := (h.symm x).mpr hx
  obtain ⟨V,hV,hxV⟩ := P102.U4.DifferenceQuotient.exists_relativelyCompact_open
    (isCompact_singleton (x := S.symm x)) (singleton_subset_iff.mpr hxD)
  obtain ⟨δ,hd,localEst⟩ := normalizedInterior hn p hp hV hD (Leading n) (Lower n r) r
  refine ⟨δ / weight S, div_pos hd (weight_pos S), ?_⟩
  intro ρ hρ _ _ _
  let P : Domain n := V ⊓ pre S ⟨Metric.ball x ρ,Metric.isOpen_ball⟩
  have hxP : S.symm x ∈ P :=
    ⟨hxV (mem_singleton _), by
      change S (S.symm x) ∈ Metric.ball x ρ
      rw [S.apply_symm_apply]
      exact Metric.mem_ball_self hρ⟩
  obtain ⟨X,hxX,hXP,C,hC,est⟩ :=
    localEst (jetCost S B) (jetCost_nonneg S hB) P inf_le_left (S.symm x) hxP
  let Y := pre S.symm X
  have hYX : Matches S Y X := (matches_pre S.symm X).symm
  have hY : Y ≤ U := by
    intro y hy
    have hyX : S.symm y ∈ X := hy
    exact (h.symm y).mp (hV.2 (subset_closure (hXP hyX).1))
  refine ⟨Y,hxX,normFactor S q * (C * scale S q),
    mul_nonneg (normFactor_nonneg _ _) (mul_nonneg hC (scale_nonneg _ _)),?_⟩
  intro t small
  let L := t.L.onDomain hle
  have hb : L.BoundedOn U B := ⟨t.bounds.1,t.bounds.2.1,t.bounds.2.2⟩
  have hu (l) := t.hu l U hU
  have hf (l) := t.hf l U hU
  apply h.transferEstimate hYX hY ENNReal.ofReal_ne_top hu hf
  apply est (fun z => z.2.1) (fun z => z.2.2) (h.lead L a)
    (fun z => z.2) (h.drift L) (fun z => z.1.1) _ (h.leadJet ha hb)
    (h.driftJet hB hb) (fun l => t.u l ∘ S) (fun l => t.f l ∘ S)
    (fun l => h.mem (hu l)) (fun l => h.mem (hf l))
  · intro s
    exact h.transformed (L := L) hS hu hf s (restrictedProblem t hU hle s)
  · intro z y hy
    exact h.leadSmall (L := L) (a := a) y (small (S y) hy.2) z
end Frame

/-- Uniform interior W²ᵖ regularity and estimate for distributional systems
with scalar uniformly elliptic principal symbol. -/
theorem uniformInterior : Specs.IndexGeometry.GEO12.InteriorLp.uniformInterior :=
  reduceToFrozen Frame.frozen

end IndexGeometry.GEO12.InteriorLp

