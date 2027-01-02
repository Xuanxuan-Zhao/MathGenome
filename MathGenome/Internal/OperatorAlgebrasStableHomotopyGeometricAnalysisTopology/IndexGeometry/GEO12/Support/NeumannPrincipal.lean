import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.GreenFormulas
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Sobolev.PoincareInequality
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Sobolev.RellichEmbeddings
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.NeumannPrincipal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Trace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.NeumannH2
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.NeumannUpgrade

noncomputable section
open Set MeasureTheory
open scoped ENNReal ContDiff
open ExpandedFA.PartIV.SharpTrace
namespace IndexGeometry.GEO12.Neumann

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {r : ℕ} {B : Model p} {g : Cometric}
  {lam K C : ℝ}

theorem Green.compatible {A : Drift r} {u : Field r} {D : Gradient r}
    {f : Bulk r p} {h : Edge r B} (e : Green g A u D f h) : Compatible g f h := by
  intro k
  simpa [partialTest] using (e k (fun _ => 1) (fun _ _ => contDiffAt_const)).symm

theorem MetricBounds.det_pos (hg : MetricBounds g lam K) (hl : 0 < lam)
    {x : X} (hx : x ∈ closedBall) :
    0 < (Matrix.of (fun i j => g i j x)).det :=
  Upgrade.Bulk.det_pos hl (Upgrade.Bulk.matrix_mem hg hx)

theorem MetricBounds.continuous_density (hg : MetricBounds g lam K) (hl : 0 < lam) :
    ContinuousOn (density g) closedBall := by
  intro x hx
  exact ((Upgrade.Bulk.weight_reg hl (Upgrade.Bulk.matrix_mem hg hx)).comp x
    (Upgrade.Bulk.matrix_reg hg hx)).continuousAt.continuousWithinAt

open private ball_geometry lower_l2 params good rootDet param_mem det_positive
  root_reg uniform_template from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.NeumannH2

private theorem weight_integrable (f : Lp ℝ p μ) {a : X → ℝ}
    (ha : ContinuousOn a closedBall) : Integrable (fun x => a x * f x) μ := by
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr ball_geometry.1.measure_lt_top.ne
  obtain ⟨M,hM⟩ := ball_geometry.1.isCompact_closure.exists_bound_of_continuousOn ha
  exact ((Lp.memLp f).integrable Fact.out).bdd_mul
    ((ha.mono subset_closure).aestronglyMeasurable ball.isOpen.measurableSet)
    ((ae_restrict_mem ball.isOpen.measurableSet).mono fun x hx => hM x (subset_closure hx))


private theorem weight_sub (f t : Lp ℝ p μ) {a : X → ℝ}
    (ha : ContinuousOn a closedBall) :
    (∫ x, a x * (f - t) x ∂μ) =
      (∫ x, a x * f x ∂μ) - ∫ x, a x * t x ∂μ := by
  rw [← integral_sub (weight_integrable f ha) (weight_integrable t ha)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub f t] with x hx
  exact (congrArg (a x * ·) hx).trans (mul_sub _ _ _)

theorem Centered.sub₂ (hg : MetricBounds g lam K) (hl : 0 < lam)
    {u v : W r 2 p} (hu : Centered g (val u)) (hv : Centered g (val v)) :
    Centered g (val (u-v)) := by
  intro k
  exact (weight_sub ((u k).val _) ((v k).val _) (hg.continuous_density hl)).trans
    (sub_eq_zero.mpr ((hu k).trans (hv k).symm))

private theorem zeroEdge (B : Model p) (hp : 1 < p) (ht : p ≠ ⊤) :
    ∃ h : Edge r B, (∀ k, (h k).val = 0) ∧
      ∀ f : Bulk r p, dataSize f h ≤ ‖f‖ := by
  obtain ⟨hb,hc⟩ := ball_geometry
  obtain ⟨_,T,hT,_⟩ := Support.Trace.first ℝ 4 ball hb hc p hp ht
  obtain ⟨D,_,hd⟩ := domain_sharp_bound ℝ 4 ball hb hc.isC1Domain p hp ht B.toBoundaryModel
  obtain ⟨he,hle⟩ := hd T hT 0
  refine ⟨fun _ => ⟨T 0,he⟩, fun _ => map_zero T, fun f => ?_⟩
  exact add_le_of_nonpos_right (Finset.sum_nonpos fun _ _ => by simpa using hle)

private def energy (g : Cometric) (u : W r 2 p) (k : Fin r) (φ : X → ℝ) :=
  ∫ x, density g x * (∑ i, ∑ j, g i j x * grad₂ u k j x * partialTest φ i x) ∂μ

private theorem energy_sum (hg : MetricBounds g lam K) (hl : 0 < lam)
    (u : W r 2 p) (k : Fin r) {φ : X → ℝ} (hφ : Smooth φ) :
    energy g u k φ = ∑ i, ∑ j, ∫ x,
      density g x * g i j x * partialTest φ i x * grad₂ u k j x ∂μ := by
  have hint (i j : I) : Integrable (fun x =>
      density g x * g i j x * partialTest φ i x * grad₂ u k j x) μ := by
    apply weight_integrable
    exact ((hg.continuous_density hl).mul (fun x hx =>
      (hg.1 i j x hx).continuousAt.continuousWithinAt)).mul fun x hx =>
        (( (hφ x hx).continuousAt_fderiv (by simp)).clm_apply continuousAt_const).continuousWithinAt
  simp_rw [← integral_finsetSum _ (fun j _ => hint _ j)]
  rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
  unfold energy
  simp only [Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]

private theorem energy_sub (hg : MetricBounds g lam K) (hl : 0 < lam)
    (u v : W r 2 p) (k : Fin r) {φ : X → ℝ} (hφ : Smooth φ) :
    energy g (u-v) k φ = energy g u k φ - energy g v k φ := by
  simp only [energy_sum hg hl _ _ hφ, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact weight_sub ((u k).val _) ((v k).val _) (a := fun x =>
    density g x * g i j x * partialTest φ i x)
    (((hg.continuous_density hl).mul (fun x hx =>
      (hg.1 i j x hx).continuousAt.continuousWithinAt)).mul fun x hx =>
        (((hφ x hx).continuousAt_fderiv (by simp)).clm_apply continuousAt_const).continuousWithinAt)

private theorem energy_eq {u : W r 2 p} {f : Bulk r p} {h : Edge r B}
    (e : Green g 0 (val u) (grad₂ u) f h) (k : Fin r) {φ : X → ℝ} (hφ : Smooth φ) :
    energy g u k φ = (∫ x, density g x * φ x * f k x ∂μ) +
      (∫ x, area g x * (h k).val x * φ x ∂σ) := by
  simpa [energy, mul_right_comm] using e k φ hφ

theorem Green.sub_same_edge (hg : MetricBounds g lam K) (hl : 0 < lam)
    {u v : W r 2 p} {f t : Bulk r p} {h z : Edge r B} (hz : ∀ k, (z k).val = 0)
    (eu : Green g 0 (val u) (grad₂ u) f h) (ev : Green g 0 (val v) (grad₂ v) t h) :
    Green g 0 (val (u-v)) (grad₂ (u-v)) (f-t) z := by
  intro k φ hφ
  have he := energy_sub hg hl u v k hφ
  rw [energy_eq eu k hφ, energy_eq ev k hφ, add_sub_add_right_eq_sub,
    ← weight_sub (a := fun x => density g x * φ x) (f k) (t k) ((hg.continuous_density hl).mul
      (show ContinuousOn φ closedBall from fun x hx => (hφ x hx).continuousAt.continuousWithinAt))] at he
  have hzero : (∫ x, area g x * (z k).val x * φ x ∂σ) = 0 := by
    rw [hz k]
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero ℝ p σ] with x hx
    rw [hx, Pi.zero_apply, mul_zero, zero_mul]
  rw [hzero, add_zero]
  simpa [energy, mul_right_comm] using he

theorem Isomorphism.bulk_stability (hg : MetricBounds g lam K) (hl : 0 < lam)
    (hp : 1 < p) (ht : p ≠ ⊤) (hC : 0 ≤ C) (iso : Isomorphism B g (0 : Drift r) C)
    (u v : W r 2 p) (f t : Bulk r p) (h : Edge r B)
    (cu : Centered g (val u)) (cv : Centered g (val v))
    (eu : Green g 0 (val u) (grad₂ u) f h) (ev : Green g 0 (val v) (grad₂ v) t h) :
    ‖u - v‖ ≤ C * ‖f - t‖ := by
  obtain ⟨z,hz,hsmall⟩ := zeroEdge (r := r) B hp ht
  have ed := Green.sub_same_edge hg hl hz eu ev
  exact ((iso.2.1 _ _ _ ed).2.2 (Centered.sub₂ hg hl cu cv)).trans
    (mul_le_mul_of_nonneg_left (hsmall _) hC)

private def component {α : Type} (u : Fin r → α) (k : Fin r) : Fin 1 → α :=
  fun _ => u k

private theorem green_iff_components {m : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (u : W r m q) (D : Gradient r) (f : Bulk r p) (h : Edge r B) :
    Green g 0 (val u) D f h ↔ ∀ k, Green g 0 (val (component u k))
      (component D k) (component f k) (component h k) := by
  constructor
  · intro e k i φ hp
    simpa [component] using e k φ hp
  · intro e k φ hp
    simpa [component] using e k 0 φ hp

private theorem edge_nonneg (h : Edge r B) (k : Fin r) :
    0 ≤ B.toBoundaryModel.dataNorm _ (h k) := by
  unfold ExpandedFA.PartIV.SharpTrace.BoundaryModel.dataNorm
    ExpandedFA.PartIV.FractionalSobolev.Boundary.FiniteAtlas.fractionalNorm
  apply Finset.sum_nonneg
  intro i _
  unfold ExpandedFA.PartIV.FractionalSobolev.fractionalNorm
  positivity

private theorem norm_component {α : Type} [NormedAddCommGroup α] (u : Fin r → α) (k : Fin r) :
    ‖component u k‖ = ‖u k‖ := by
  exact le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ => le_rfl)
    (norm_le_pi_norm (component u k) 0)

private theorem data_component (f : Bulk r p) (h : Edge r B) (k : Fin r) :
    dataSize (component f k) (component h k) =
      ‖f k‖ + B.toBoundaryModel.dataNorm _ (h k) := by
  rw [dataSize, norm_component, Fin.sum_univ_one]
  rfl

private theorem forward_components (iso : Isomorphism B g (0 : Drift 1) C)
    (u : W r 2 p) :
    ∃! d : Bulk r p × Edge r B, Green g 0 (val u) (grad₂ u) d.1 d.2 := by
  choose d hd using fun k => (iso.1 (component u k)).exists
  let f : Bulk r p := fun k => (d k).1 0
  let h : Edge r B := fun k => (d k).2 0
  refine ⟨(f,h), (green_iff_components u _ f h).mpr ?_, ?_⟩
  · intro k i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact hd k 0
  · rintro ⟨a,b⟩ e
    have H (k : Fin r) : (component a k,component b k) = d k :=
      (iso.1 (component u k)).unique ((green_iff_components u _ a b).mp e k) (hd k)
    exact Prod.ext (funext fun k => congrArg (fun z => z.1 0) (H k))
      (funext fun k => congrArg (fun z => z.2 0) (H k))

private theorem estimates_components (iso : Isomorphism B g (0 : Drift 1) C)
    (hc : 0 ≤ C) (u : W r 2 p) (f : Bulk r p) (h : Edge r B)
    (e : Green g 0 (val u) (grad₂ u) f h) :
    dataSize f h ≤ ((r:ℝ)+1)*C * ‖u‖ ∧
    (Centered g (val u) → ‖u‖ ≤ ((r:ℝ)+1)*C * dataSize f h) := by
  have H (k : Fin r) := (iso.2.1 (component u k) (component f k) (component h k)
    ((green_iff_components u _ f h).mp e k)).2
  simp only [data_component, norm_component] at H
  have hle (k : Fin r) := (H k).1.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm u k) hc)
  constructor
  · have hf : ‖f‖ ≤ C * ‖u‖ := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k =>
      (le_add_of_nonneg_right (edge_nonneg h k)).trans (hle k)
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun k _ =>
      (le_add_of_nonneg_left (norm_nonneg (f k))).trans (hle k))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
    unfold dataSize
    linarith
  · intro hu
    have hn : 0 ≤ dataSize f h := add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun k _ => edge_nonneg h k)
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro k
    refine ((H k).2 (fun _ => hu k)).trans ?_
    apply mul_le_mul _ _ (add_nonneg (norm_nonneg _) (edge_nonneg h k)) (by positivity)
    · nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hc]
    · exact add_le_add (norm_le_pi_norm f k)
        (Finset.single_le_sum (fun i _ => edge_nonneg h i) (Finset.mem_univ _))

theorem Isomorphism.finite_rank (iso : Isomorphism B g (0 : Drift 1) C)
    (hc : 0 ≤ C) (r : ℕ) : Isomorphism B g (0 : Drift r) (((r:ℝ)+1)*C) := by
  refine ⟨forward_components iso, fun u f h e =>
    ⟨e.compatible, estimates_components iso hc u f h e⟩, ?_, ?_, ?_⟩
  · intro f h hcomp
    have H (k : Fin r) := iso.2.2.1 (component f k) (component h k) (fun _ => hcomp k)
    choose u hu using fun k => (H k).exists
    let a : W r 2 p := fun k => u k 0
    refine ⟨a, ⟨fun k => (hu k).1 0, (green_iff_components a _ f h).mpr ?_⟩, ?_⟩
    · intro k i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      simpa [component, a, grad₂] using (hu k).2 0
    · rintro v ⟨cv,ev⟩
      funext k
      have he : component v k = u k := (H k).unique
        ⟨fun _ => cv k, (green_iff_components v _ f h).mp ev k⟩ (hu k)
      exact congrFun he 0
  · intro v f h e
    choose u hu eu using fun k => iso.2.2.2.1 (component v k) (component f k)
      (component h k) ((green_iff_components v _ f h).mp e k)
    let a : W r 2 p := fun k => u k 0
    refine ⟨a, fun k => hu k 0, (green_iff_components a _ f h).mpr ?_⟩
    intro k i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simpa [component, a, grad₂] using eu k 0
  · intro u h hz
    rw [green_iff_components]
    have H (k : Fin r) := iso.2.2.2.2 (component u k) (component h k) (fun _ => hz k)
    constructor
    · intro e
      choose c hc' using fun k => (H k).mp (e k)
      exact ⟨fun k => c k 0, fun k => hc' k 0⟩
    · rintro ⟨c,he⟩ k
      exact (H k).mpr ⟨fun _ => c k, fun _ => he k⟩

/-- Reduction to a uniform one-component inverse on the same metric family. -/
theorem principal_of_scalar
    (scalar : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 2 < p → p < 4 → ∀ (B : Model p)
      (lam K : ℝ), 0 < lam → 0 < K → ∃ C : ℝ, 1 ≤ C ∧
      ∀ g, MetricBounds g lam K → Isomorphism B g (0 : Drift 1) C) :
    Specs.IndexGeometry.GEO12.Neumann.principal := by
  intro p _ hp hp' r B lam K hl hk
  obtain ⟨C,hc,h⟩ := scalar p hp hp' B lam K hl hk
  have hC : 1 ≤ ((r:ℝ)+1)*C := one_le_mul_of_one_le_of_one_le (by simp) hc
  refine ⟨_, hC, fun g hg => ?_⟩
  have iso := (h g hg).finite_rank (zero_le_one.trans hc) r
  exact ⟨iso, iso.bulk_stability hg hl (lt_trans (by norm_num) hp)
    (ne_of_lt (lt_of_lt_of_le hp' le_top)) (zero_le_one.trans hC)⟩


open ExpandedFA.Sobolev.Trace

private theorem density_pos (hg : MetricBounds g lam K) (hl : 0 < lam)
    {x : X} (hx : x ∈ closedBall) : 0 < density g x :=
  inv_pos.mpr (Real.sqrt_pos.mpr (hg.det_pos hl hx))

private theorem area_pos (hg : MetricBounds g lam K) (hl : 0 < lam)
    {x : X} (hx : x ∈ frontier (ball : Set X)) : 0 < area g x := by
  have hm := frontier_subset_closure hx
  refine mul_pos (density_pos hg hl hm) (Real.sqrt_pos.mpr ?_)
  exact lt_of_lt_of_le (by rw [Upgrade.Bulk.sphere hx, mul_one]; exact hl) ((hg.2 x hm).2.1 x)

private theorem area_integrable (hg : MetricBounds g lam K) (hl : 0 < lam)
    (h : Lp ℝ p σ) : Integrable (fun x => area g x * h x) σ := by
  have hcompact : IsCompact (frontier (ball : Set X)) :=
    ball_geometry.1.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have : IsFiniteMeasure σ := ⟨surfaceMeasure_univ_lt_top ball ball_geometry.2.isC1Domain hcompact⟩
  have hc : ∀ i j, ContinuousOn (g i j) closedBall :=
    fun i j x hx => (hg.1 i j x hx).continuousAt.continuousWithinAt
  have ha : ContinuousOn (area g) closedBall := by
    refine (hg.continuous_density hl).mul (ContinuousOn.sqrt ?_)
    unfold quad
    fun_prop
  obtain ⟨M,hM⟩ := ball_geometry.1.isCompact_closure.exists_bound_of_continuousOn ha
  apply ((Lp.memLp h).integrable Fact.out).bdd_mul (c := M)
  · have hm : AEStronglyMeasurable (area g) (σ.restrict closedBall) :=
      ha.aestronglyMeasurable isClosed_closure.measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ x ∂σ, x ∈ closedBall from
      (surfaceMeasure_ae_frontier ball).mono fun _ hx => frontier_subset_closure hx)] at hm
  · filter_upwards [surfaceMeasure_ae_frontier ball] with x hx
    exact hM x (frontier_subset_closure hx)


private theorem weighted_unique {ν : Measure X} (a : X → ℝ)
    (ha : ∀ᵐ x ∂ν, 0 < a x) (f t : Lp ℝ p ν)
    (hf : Integrable (fun x => a x * f x) ν)
    (ht : Integrable (fun x => a x * t x) ν)
    (he : ∀ φ, Smooth φ → (∫ x, a x * f x * φ x ∂ν) = ∫ x, a x * t x * φ x ∂ν) :
    f = t := by
  have H := ae_eq_of_integral_contDiff_smul_eq hf.locallyIntegrable ht.locallyIntegrable
    (fun φ hφ _ => by
      simp only [smul_eq_mul, mul_comm (φ _)]
      exact he φ (fun _ _ => hφ.contDiffAt))
  apply Lp.ext
  filter_upwards [H,ha] with x hx hp
  exact mul_left_cancel₀ hp.ne' hx

private def defining (x : X) := 1 - ∑ j, (x j)^2

omit [Fact (1 ≤ p)] in
private theorem kill_edge (g : Cometric) (h : Lp ℝ p σ) (φ : X → ℝ) :
    (∫ x, area g x * h x * (defining x * φ x) ∂σ) = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [surfaceMeasure_ae_frontier ball] with x hx
  simp [defining, Upgrade.Bulk.sphere hx]

/-- Multiplying a test by the defining function separates the volume datum
from the boundary datum without any regularity hypothesis on the unknown. -/
theorem Green.unique_data (hg : MetricBounds g lam K) (hl : 0 < lam)
    {A : Drift r} {u : Field r} {D : Gradient r} {f t : Bulk r p} {h z : Edge r B}
    (e : Green g A u D f h) (e' : Green g A u D t z) : f = t ∧ h = z := by
  have hd : ContDiff ℝ ∞ defining := by unfold defining; fun_prop
  have hw : ContinuousOn (fun x => density g x * defining x) closedBall :=
    (hg.continuous_density hl).mul hd.continuous.continuousOn
  have hp : ∀ᵐ x ∂μ, 0 < density g x * defining x := by
    filter_upwards [ae_restrict_mem ball.isOpen.measurableSet] with x hx
    apply mul_pos (density_pos hg hl (subset_closure hx))
    apply sub_pos.mpr
    change ∑ j, (x j - (0 : X) j)^2 < (1:ℝ)^2 at hx
    simpa using hx
  have hf : f = t := by
    funext k
    apply weighted_unique _ hp _ _ (weight_integrable _ hw) (weight_integrable _ hw)
    intro φ hφ
    have hs : Smooth (fun x => defining x * φ x) :=
      fun x hx => hd.contDiffAt.mul (hφ x hx)
    have H := (e k _ hs).symm.trans (e' k _ hs)
    rw [kill_edge g (h k).val φ, kill_edge g (z k).val φ, add_zero, add_zero] at H
    simpa only [mul_assoc, mul_comm, mul_left_comm] using H
  subst t
  refine ⟨rfl, ?_⟩
  funext k
  apply Subtype.ext
  apply weighted_unique (area g) ((surfaceMeasure_ae_frontier ball).mono fun _ hx =>
    area_pos hg hl hx) _ _ (area_integrable hg hl _) (area_integrable hg hl _)
  intro φ hφ
  exact add_left_cancel ((e k φ hφ).symm.trans (e' k φ hφ))



open ExpandedFA.Sobolev ExpandedFA.PartIV.SecondTraceFlat

private theorem memLp_closed {a : X → ℝ} (ha : ContinuousOn a closedBall) :
    MemLp a p μ := by
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr ball_geometry.1.measure_lt_top.ne
  obtain ⟨M,hM⟩ := ball_geometry.1.isCompact_closure.exists_bound_of_continuousOn ha
  exact MemLp.of_bound ((ha.mono subset_closure).aestronglyMeasurable ball.isOpen.measurableSet)
    M ((ae_restrict_mem ball.isOpen.measurableSet).mono fun x hx => hM x (subset_closure hx))

theorem constant_jet (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : Fin r → ℝ) :
    ∃ u : W r 2 p, (∀ k, val u k =ᵐ[μ] fun _ => c k) ∧
      ∀ k i, grad₂ u k i =ᵐ[μ] fun _ => 0 := by
  have hc (k : Fin r) : ContDiff ℝ ∞ (fun _ : X => c k) := contDiff_const
  have hm (k : Fin r) (α : DerivativeIndex 4 2) :
      MemLp (Smoothing.classicalDerivative α (fun _ : X => c k)) p μ :=
    memLp_closed (Smoothing.partialFunction_contDiff _ _ (hc k)).continuous.continuousOn
  refine ⟨fun k => smoothLpSobolev ball 2 p _ (hc k) (hm k), ?_, ?_⟩
  · intro k
    have hv := smoothLpSobolev_coe ball 2 p _ (hc k) (hm k) (zeroIndex 4 2)
    rw [classicalDerivative_zero] at hv
    exact hv
  · intro k i
    have hv := smoothLpSobolev_coe ball 2 p _ (hc k) (hm k) (normalIndex i)
    rw [classicalDerivative_normal] at hv
    filter_upwards [hv] with x hx
    exact hx.trans (by simp)

theorem green_of_constant (u : W r 2 p) (h : Edge r B) (hz : ∀ k, (h k).val = 0)
    {c : Fin r → ℝ} (hu : ∀ k, val u k =ᵐ[μ] fun _ => c k) :
    Green g 0 (val u) (grad₂ u) (0 : Bulk r p) h := by
  obtain ⟨v,hv,dv⟩ := constant_jet p c
  have he : u = v := by
    funext k
    apply sobolev_underlying_injective ℝ 4 ball 2 p
    exact Lp.ext ((hu k).trans (hv k).symm)
  subst u
  intro k φ _
  have hf : (∫ x, density g x * (0 : Bulk r p) k x * φ x ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero ℝ p μ] with x hx
    rw [Pi.zero_apply, hx, Pi.zero_apply, mul_zero, zero_mul]
  have hh : (∫ x, area g x * (h k).val x * φ x ∂σ) = 0 := by
    rw [hz k]
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero ℝ p σ] with x hx
    rw [hx, Pi.zero_apply, mul_zero, zero_mul]
  rw [hf,hh,add_zero]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_all_iff.mpr (dv k)] with x hx
  simp [hx]

theorem MetricBounds.mass_pos (hg : MetricBounds g lam K) (hl : 0 < lam) :
    0 < ∫ x, density g x ∂μ := by
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr ball_geometry.1.measure_lt_top.ne
  have hi := (memLp_closed (p := 1) (hg.continuous_density hl)).integrable le_rfl
  have hp (x : X) (hx : x ∈ (ball : Set X)) := density_pos hg hl (subset_closure hx)
  refine (integral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem ball.isOpen.measurableSet).mono fun x hx => (hp x hx).le) hi).mpr ?_
  refine lt_of_lt_of_le (b := μ (ball : Set X)) ?_ (measure_mono fun x hx => (hp x hx).ne')
  unfold μ
  rw [Measure.restrict_apply ball.isOpen.measurableSet, inter_self]
  apply ball.isOpen.measure_pos (volume : Measure X)
  exact ⟨0, by change ∑ j, ((0 : X) j - (0 : X) j)^2 < (1:ℝ)^2; simp⟩

theorem center_by_constant (hg : MetricBounds g lam K) (hl : 0 < lam) (u : W r 2 p) :
    ∃ v : W r 2 p, (∃ c : Fin r → ℝ, ∀ k, val v k =ᵐ[μ] fun _ => c k) ∧
      Centered g (val (u-v)) := by
  let c := fun k => (∫ x, density g x * val u k x ∂μ) / (∫ x, density g x ∂μ)
  obtain ⟨v,hv,_⟩ := constant_jet p c
  refine ⟨v,⟨c,hv⟩,fun k => ?_⟩
  have he : (∫ x, density g x * val v k x ∂μ) = (∫ x, density g x * val u k x ∂μ) := by
    calc
      _ = ∫ x, density g x * c k ∂μ := by
        apply integral_congr_ae
        filter_upwards [hv k] with x hx
        rw [hx]
      _ = _ := by rw [integral_mul_const]; unfold c; rw [mul_div_cancel₀ _ (hg.mass_pos hl).ne']
  exact (weight_sub ((u k).val _) ((v k).val _) (hg.continuous_density hl)).trans
    (sub_eq_zero.mpr he.symm)

open InnerProductSpace
open scoped RealInnerProductSpace

/-- Allow a compact lower order term in the coercivity estimate. -/
theorem solve_of_shifted_coercive {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V]
    (A J : V →L[ℝ] V →L[ℝ] ℝ) (hc : IsCoercive (A + J))
    (hj : IsCompactOperator J) (hi : ∀ x, A x = 0 → x = 0) :
    Function.Surjective A := by
  let L : V ≃L[ℝ] (V →L[ℝ] ℝ) :=
    hc.continuousLinearEquivOfBilin.trans (toDual ℝ V).toContinuousLinearEquiv
  have hL (v : V) : L v = A v + J v := by
    ext w
    exact hc.continuousLinearEquivOfBilin_apply v w
  let T : V →L[ℝ] V := L.symm.toContinuousLinearMap.comp J
  have ht : IsCompactOperator T := hj.clm_comp L.symm.toContinuousLinearMap
  have he (v : V) : L (v - T v) = A v := by
    rw [map_sub, hL]
    change A v + J v - L (L.symm (J v)) = _
    rw [L.apply_symm_apply, add_sub_cancel_right]
  rcases ht.hasEigenvalue_or_mem_resolventSet (one_ne_zero : (1 : ℝ) ≠ 0) with h|h
  · exfalso
    apply h
    apply eq_bot_iff.mpr
    intro v hv
    have hv' : T v = v := by simpa using Module.End.mem_eigenspace_iff.mp hv
    exact hi v (by rw [← he, hv', sub_self, map_zero])
  · rw [spectrum.mem_resolventSet_iff, ContinuousLinearMap.isUnit_iff_bijective] at h
    intro f
    obtain ⟨v,hv⟩ := h.2 (L.symm f)
    have hv' : v - T v = L.symm f := by simpa using hv
    exact ⟨v, by rw [← he, hv', L.apply_symm_apply]⟩

abbrev EnergySpace := ↥(hilbertDerivativeGraph ℝ ball 1)
abbrev L2Ball := Lp ℝ 2 μ
def jetProjection (α : DerivativeIndex 4 1) : EnergySpace →L[ℝ] L2Ball :=
  (PiLp.proj 2 _ α).comp (hilbertDerivativeGraph ℝ ball 1).subtypeL

theorem compact_value : IsCompactOperator (jetProjection (zeroIndex 4 1)) := by
  obtain ⟨hb,hc⟩ := ball_geometry
  obtain ⟨J,hJ,hcomp⟩ := Rellich.same_exponent ℝ 4 ball hc.isC1Domain hb 2 (by norm_num)
  have hj : IsCompactOperator J := by
    rw [isCompactOperator_iff_exists_mem_nhds_image_subset_compact]
    exact ⟨Metric.ball 0 1, Metric.ball_mem_nhds _ one_pos, _,
      hcomp _ Metric.isBounded_ball, subset_closure⟩
  have he : jetProjection (zeroIndex 4 1) =
      J.comp (sobolevToHilbert ℝ 4 ball 1).symm.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro u
    exact Lp.ext (hJ ((sobolevToHilbert ℝ 4 ball 1).symm u)).symm
  rw [he]
  exact hj.comp_clm _

private theorem multiplier_exists {a : X → ℝ} (ha : ContinuousOn a closedBall) :
    ∃ M : L2Ball →L[ℝ] L2Ball, ∀ v, M v =ᵐ[μ] fun x => a x * v x := by
  obtain ⟨C,hC⟩ := ball_geometry.1.isCompact_closure.exists_bound_of_continuousOn ha
  have hm : AEStronglyMeasurable a μ :=
    (ha.mono subset_closure).aestronglyMeasurable ball.isOpen.measurableSet
  have hb (v : L2Ball) : ∀ᵐ x ∂μ, ‖a x * v x‖ ≤ C * ‖v x‖ := by
    filter_upwards [ae_restrict_mem ball.isOpen.measurableSet] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC x (subset_closure hx)) (norm_nonneg _)
  have hmem (v : L2Ball) : MemLp (fun x => a x * v x) 2 μ :=
    (Lp.memLp v).of_le_mul (hm.mul (Lp.aestronglyMeasurable v)) (hb v)
  let M := fun v => (hmem v).toLp _
  have he (v : L2Ball) : M v =ᵐ[μ] fun x => a x * v x := MemLp.coeFn_toLp _
  let L : L2Ball →ₗ[ℝ] L2Ball := {
    toFun := M
    map_add' := by
      intro u v
      apply Lp.ext
      refine (he _).trans (Filter.EventuallyEq.trans ?_ (Lp.coeFn_add (M u) (M v)).symm)
      filter_upwards [he u, he v, Lp.coeFn_add u v] with x hu hv hx
      rw [hx, Pi.add_apply, Pi.add_apply, hu, hv, mul_add]
    map_smul' := by
      intro c u
      apply Lp.ext
      refine (he _).trans (Filter.EventuallyEq.trans ?_ (Lp.coeFn_smul c (M u)).symm)
      filter_upwards [he u, Lp.coeFn_smul c u] with x hu hx
      rw [hx, Pi.smul_apply, Pi.smul_apply, hu, smul_eq_mul, smul_eq_mul, mul_left_comm] }
  have hL (v : L2Ball) : ‖L v‖ ≤ C * ‖v‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [he v,hb v] with x hx hy
    exact (congrArg norm hx).trans_le hy
  exact ⟨L.mkContinuous C hL, he⟩

private def pairing {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (E F : EnergySpace →L[ℝ] V) : EnergySpace →L[ℝ] EnergySpace →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ EnergySpace V ℝ).flip F).comp ((innerSL ℝ).comp E)

private theorem pairing_apply {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (E F : EnergySpace →L[ℝ] V) (u v : EnergySpace) :
    pairing E F u v = ⟪E u, F v⟫ := rfl

abbrev valueProj := jetProjection (zeroIndex 4 1)
abbrev derivProj (i : I) := jetProjection (coordinateIndex i)

private theorem compact_mass : IsCompactOperator (pairing valueProj valueProj) :=
  compact_value.clm_comp (((ContinuousLinearMap.compL ℝ EnergySpace L2Ball ℝ).flip valueProj).comp
    (innerSL ℝ))


def integrand (g : Cometric) (u v : EnergySpace) (x : X) :=
  density g x * ∑ i, ∑ j, g i j x * derivProj j u x * derivProj i v x

set_option maxHeartbeats 800000 in
private theorem dirichlet_form (hg : MetricBounds g lam K) (hl : 0 < lam) :
    ∃ A : EnergySpace →L[ℝ] EnergySpace →L[ℝ] ℝ, ∀ u v,
      Integrable (integrand g u v) μ ∧ A u v = ∫ x, integrand g u v x ∂μ := by
  have hc (i j : I) : ContinuousOn (fun x => density g x * g i j x) closedBall :=
    (hg.continuous_density hl).mul fun x hx => (hg.1 i j x hx).continuousAt.continuousWithinAt
  choose M hM using fun i j => multiplier_exists (hc i j)
  refine ⟨∑ i, ∑ j, pairing ((M i j).comp (derivProj j)) (derivProj i), fun u v => ?_⟩
  let F := fun (i j : I) (x : X) => ⟪M i j (derivProj j u) x, derivProj i v x⟫
  have hi (i j : I) : Integrable (F i j) μ := L2.integrable_inner _ _
  have hs (i : I) : Integrable (fun x => ∑ j, F i j x) μ :=
    integrable_finsetSum _ (fun j _ => hi i j)
  have he : (fun x => ∑ i, ∑ j, F i j x) =ᵐ[μ] integrand g u v := by
    filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      hM i j (derivProj j u)] with x hx
    unfold integrand
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold F
    rw [Real.inner_apply, hx i j, mul_assoc, mul_assoc, mul_assoc]
  refine ⟨(integrable_finsetSum _ (fun i _ => hs i)).congr he, ?_⟩
  rw [← integral_congr_ae he, integral_finsetSum _ (fun i _ => hs i)]
  simp only [sum_apply, pairing_apply, ContinuousLinearMap.comp_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  rfl

open HalfSpace
open private exists_coordinate_of_ne_zero coordinateIndex_injective from
  MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Sobolev.HalfSpaceExtension

theorem energy_norm_sq (u : EnergySpace) :
    ‖u‖^2 = ‖valueProj u‖^2 + ∑ i, ‖derivProj i u‖^2 := by
  let t : Option I → DerivativeIndex 4 1 := fun o => o.elim (zeroIndex 4 1) HalfSpace.coordinateIndex
  have ht : Function.Bijective t := by
    constructor
    · intro a b hab
      cases a <;> cases b
      · rfl
      · exact (coordinateIndex_ne_zero _ hab.symm).elim
      · exact (coordinateIndex_ne_zero _ hab).elim
      · exact congrArg some (coordinateIndex_injective hab)
    · intro α
      by_cases h : α = zeroIndex 4 1
      · exact ⟨none,h.symm⟩
      obtain ⟨i,hi⟩ := exists_coordinate_of_ne_zero α h
      exact ⟨some i,hi.symm⟩
  change ‖u.val‖^2 = _
  rw [PiLp.norm_sq_eq_of_L2, ← Equiv.sum_comp (Equiv.ofBijective t ht), Fintype.sum_option]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
  change ‖u.val (HalfSpace.coordinateIndex i)‖^2 = _
  rw [← Upgrade.Bulk.idx_eq]
  rfl

private theorem grad_sq_integral (u : EnergySpace) :
    Integrable (fun x => ∑ i, (derivProj i u x)^2) μ ∧
    (∫ x, ∑ i, (derivProj i u x)^2 ∂μ) = ∑ i, ‖derivProj i u‖^2 := by
  have hi (i : I) : Integrable (fun x => (derivProj i u x)^2) μ := by
    simpa only [sq, Real.inner_apply] using
      L2.integrable_inner (𝕜 := ℝ) (derivProj i u) (derivProj i u)
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [Real.inner_apply, sq]

set_option maxHeartbeats 800000 in
private theorem elliptic_energy (hg : MetricBounds g lam K) (hl : 0 < lam) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : EnergySpace, Integrable (integrand g u u) μ →
      δ * (∑ i, ‖derivProj i u‖^2) ≤ ∫ x, integrand g u u x ∂μ := by
  have hn : closedBall.Nonempty :=
    ⟨0, subset_closure (show (0:X) ∈ (ball : Set X) from by
      change ∑ j, ((0 : X) j - (0 : X) j)^2 < (1:ℝ)^2; simp)⟩
  obtain ⟨y,hy,hmin⟩ := ball_geometry.1.isCompact_closure.exists_isMinOn hn
    (hg.continuous_density hl)
  have hpos := density_pos hg hl hy
  refine ⟨density g y * lam, mul_pos hpos hl, fun u hu => ?_⟩
  rw [← (grad_sq_integral u).2, ← integral_const_mul]
  apply integral_mono_ae ((grad_sq_integral u).1.const_mul _) hu
  filter_upwards [ae_restrict_mem ball.isOpen.measurableSet] with x hx
  have hxc : x ∈ closedBall := subset_closure hx
  rw [mul_assoc]
  refine (mul_le_mul (hmin hxc) ((hg.2 x hxc).2.1 (fun i => derivProj i u x))
    (mul_nonneg hl.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (density_pos hg hl hxc).le).trans ?_
  apply le_of_eq
  unfold quad integrand
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact mul_right_comm _ _ _

private theorem test_jet {φ : X → ℝ} (hφ : Smooth φ) :
    ∃ v : EnergySpace, valueProj v =ᵐ[μ] φ ∧ ∀ i, derivProj i v =ᵐ[μ] partialTest φ i := by
  have hf : ContDiffOn ℝ 1 φ (ball : Set X) :=
    fun x hx => ((hφ x (subset_closure hx)).of_le (by simp)).contDiffWithinAt
  obtain ⟨v,hv,hd⟩ := C1Extension.Classical.c1_mem_sobolev (p := 2) (Ω := ball)
    φ hf (memLp_closed fun x hx => (hφ x hx).continuousAt.continuousWithinAt)
      (fun i => memLp_closed fun x hx =>
        (((hφ x hx).continuousAt_fderiv (by simp)).clm_apply continuousAt_const).continuousWithinAt)
  refine ⟨sobolevToHilbert ℝ 4 ball 1 v, hv, fun i => ?_⟩
  have h := hd i
  rw [← Upgrade.Bulk.idx_eq] at h
  exact h

private def unHilbert := (sobolevToHilbert ℝ 4 ball 1).symm

private theorem solution_zero (u : EnergySpace) (hu : valueProj u =ᵐ[μ] fun _ => 0) :
    u = 0 := by
  apply (sobolevToHilbert ℝ 4 ball 1).symm.injective
  rw [map_zero]
  apply sobolev_underlying_injective ℝ 4 ball 1 2
  exact Lp.ext (hu.trans (Lp.coeFn_zero ℝ 2 μ).symm)

private theorem functional_of_weight {ν : Measure X} [IsFiniteMeasure ν]
    (hs : ∀ᵐ x ∂ν, x ∈ closedBall) {a : X → ℝ} (ha : ContinuousOn a closedBall)
    (hp : 2 ≤ p) (f : Lp ℝ p ν) (T : EnergySpace →L[ℝ] Lp ℝ 2 ν) :
    ∃ L : EnergySpace →L[ℝ] ℝ, ∀ (v : EnergySpace) (φ : X → ℝ),
      T v =ᵐ[ν] φ → L v = ∫ x, a x * f x * φ x ∂ν := by
  obtain ⟨C,hC⟩ := ball_geometry.1.isCompact_closure.exists_bound_of_continuousOn ha
  have hm : AEStronglyMeasurable a ν := by
    have h : AEStronglyMeasurable a (ν.restrict closedBall) :=
      ha.aestronglyMeasurable isClosed_closure.measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem hs] at h
  have hf : MemLp (fun x => a x * f x) 2 ν := by
    apply ((Lp.memLp f).mono_exponent hp).of_le_mul (c := C)
      (hm.mul (Lp.aestronglyMeasurable f))
    filter_upwards [hs] with x hx
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)
  refine ⟨(innerSL ℝ (hf.toLp _)).comp T, fun v φ hv => ?_⟩
  change ⟪hf.toLp _, T v⟫ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hv] with x hx hvx
  rw [Real.inner_apply, hx, hvx]

private theorem rhs_exists (hg : MetricBounds g lam K) (hl : 0 < lam) (hp : 2 ≤ p)
    (f : Lp ℝ p μ) (h : Lp ℝ p σ) :
    ∃ L : EnergySpace →L[ℝ] ℝ, ∀ (v : EnergySpace) (φ : X → ℝ),
      Smooth φ → valueProj v =ᵐ[μ] φ →
      L v = (∫ x, density g x * f x * φ x ∂μ) + ∫ x, area g x * h x * φ x ∂σ := by
  obtain ⟨hb,hc⟩ := ball_geometry
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have : IsFiniteMeasure σ := ⟨surfaceMeasure_univ_lt_top ball hc.isC1Domain
    (hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure)⟩
  obtain ⟨_,T,hT,_⟩ := Support.Trace.first ℝ 4 ball hb hc 2 (by norm_num) (by norm_num)
  have hcont : ∀ i j, ContinuousOn (g i j) closedBall :=
    fun i j x hx => (hg.1 i j x hx).continuousAt.continuousWithinAt
  have ha : ContinuousOn (area g) closedBall := by
    refine (hg.continuous_density hl).mul (ContinuousOn.sqrt ?_)
    unfold quad
    fun_prop
  obtain ⟨F,hF⟩ := functional_of_weight (ν := μ)
    ((ae_restrict_mem ball.isOpen.measurableSet).mono fun _ hx => subset_closure hx)
    (hg.continuous_density hl) hp f valueProj
  obtain ⟨H,hH⟩ := functional_of_weight (ν := σ)
    ((surfaceMeasure_ae_frontier ball).mono fun _ hx => frontier_subset_closure hx)
    ha hp h (T.comp unHilbert.toContinuousLinearMap)
  refine ⟨F + H, fun v φ hφ hv => congrArg₂ (· + ·) (hF v φ hv) (hH v φ ?_)⟩
  exact Support.Trace.restriction ℝ 4 ball hb hc 2 (by norm_num) (by norm_num) T hT
    (unHilbert v) φ (fun x hx => (hφ x hx).continuousAt.continuousWithinAt) hv

private def meanPenalty (m : EnergySpace →L[ℝ] ℝ) :
    EnergySpace →L[ℝ] EnergySpace →L[ℝ] ℝ := m.smulRight m

private theorem shifted_coercive (hg : MetricBounds g lam K) (hl : 0 < lam)
    {A : EnergySpace →L[ℝ] EnergySpace →L[ℝ] ℝ}
    (hA : ∀ u v, Integrable (integrand g u v) μ ∧ A u v = ∫ x, integrand g u v x ∂μ)
    (m : EnergySpace →L[ℝ] ℝ) :
    IsCoercive (A + meanPenalty m + pairing valueProj valueProj) := by
  obtain ⟨δ,hδ,hd⟩ := elliptic_energy hg hl
  refine ⟨min 1 δ, lt_min one_pos hδ, fun u => ?_⟩
  change min 1 δ * ‖u‖ * ‖u‖ ≤ A u u + m u * m u + ⟪valueProj u, valueProj u⟫
  rw [mul_assoc, ← sq, energy_norm_sq, mul_add, real_inner_self_eq_norm_sq, (hA u u).2]
  have h1 := mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) δ) (sq_nonneg ‖valueProj u‖)
  have h2 := (mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) δ)
    (Finset.sum_nonneg (s := Finset.univ) fun i _ => sq_nonneg ‖derivProj i u‖)).trans
    (hd u (hA u u).1)
  linarith [mul_self_nonneg (m u)]

private theorem mean_functional (hg : MetricBounds g lam K) (hl : 0 < lam) :
    ∃ m : EnergySpace →L[ℝ] ℝ, ∀ u, m u = ∫ x, density g x * valueProj u x ∂μ := by
  have hw := memLp_closed (p := 2) (hg.continuous_density hl)
  refine ⟨(innerSL ℝ (hw.toLp _)).comp valueProj, fun u => ?_⟩
  change ⟪hw.toLp _, valueProj u⟫ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hw.coeFn_toLp] with x hx
  rw [Real.inner_apply,hx]

def testedEnergy (g : Cometric) (u : EnergySpace) (φ : X → ℝ) :=
  ∫ x, density g x * ∑ i, ∑ j, g i j x * derivProj j u x * partialTest φ i x ∂μ

private theorem remove_penalty (hg : MetricBounds g lam K) (hl : 0 < lam)
    {A : EnergySpace →L[ℝ] EnergySpace →L[ℝ] ℝ}
    (hA : ∀ u v, Integrable (integrand g u v) μ ∧ A u v = ∫ x, integrand g u v x ∂μ)
    {m : EnergySpace →L[ℝ] ℝ} (hm : ∀ u, m u = ∫ x, density g x * valueProj u x ∂μ)
    (u : EnergySpace) (F : (X → ℝ) → ℝ) (hF : F (fun _ => 1) = 0)
    (e : ∀ v φ, Smooth φ → valueProj v =ᵐ[μ] φ → (A + meanPenalty m) u v = F φ) :
    (∫ x, density g x * valueProj u x ∂μ) = 0 ∧
    ∀ φ, Smooth φ → testedEnergy g u φ = F φ := by
  have ht (φ : X → ℝ) (hφ : Smooth φ) :
      testedEnergy g u φ + m u * (∫ x, density g x * φ x ∂μ) = F φ := by
    obtain ⟨v,hv,hd⟩ := test_jet hφ
    have he := e v φ hφ hv
    change A u v + m u * m v = F φ at he
    rw [(hA u v).2, hm v] at he
    refine Eq.trans (congrArg₂ (· + ·) ?_ (congrArg (m u * ·) ?_)) he
    · apply integral_congr_ae
      filter_upwards [ae_all_iff.mpr hd] with x hx
      simp only [integrand, hx]
    · apply integral_congr_ae
      filter_upwards [hv] with x hx
      rw [hx]
  have h1 := ht (fun _ => 1) (fun _ _ => contDiffAt_const)
  have h0 : m u * (∫ x, density g x ∂μ) = 0 := by
    simpa [testedEnergy, partialTest, hF] using h1
  have hz := (mul_eq_zero.mp h0).resolve_right (hg.mass_pos hl).ne'
  exact ⟨(hm u).symm.trans hz, fun φ hφ => by simpa [hz] using ht φ hφ⟩

open Smoothing Filter
open scoped Topology

private theorem ball_convex : Convex ℝ (ball : Set X) := by
  intro x hx y hy a b ha hb hab
  change ∑ i, (x i - (0:X) i)^2 < (1:ℝ)^2 at hx
  change ∑ i, (y i - (0:X) i)^2 < (1:ℝ)^2 at hy
  change ∑ i, ((a • x + b • y) i - (0:X) i)^2 < (1:ℝ)^2
  simp only [Pi.zero_apply, sub_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  calc
    _ ≤ ∑ i, (a * (x i)^2 + b * (y i)^2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x i - y i))
      linear_combination h + (a * (x i)^2 + b * (y i)^2) * hab
    _ < _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rcases ha.eq_or_lt with h|h
      · subst a
        simp at hab
        simpa [hab] using hy
      · nlinarith [mul_lt_mul_of_pos_left hx h, mul_le_mul_of_nonneg_left hy.le hb]

private theorem smooth_zero (ρ : X → ℝ) (ε : ℝ) (x : X) :
    regularize (Ω := ball) ρ ε (0 : L2Ball) x = 0 := by
  have he : zeroExtend (Ω := ball) (0 : L2Ball) =ᵐ[volume] fun _ => (0:ℝ) := by
    have h := (ae_eq_restrict_iff_indicator_ae_eq ball.isOpen.measurableSet).mp
      (Lp.coeFn_zero ℝ 2 μ)
    simpa only [zeroExtend, Set.indicator_zero'] using! h
  unfold regularize ExpandedFA.Distributions.SmoothApproximateIdentitiesSpec.MollifyValue
  rw [MeasureTheory.convolution_eq_swap]
  apply integral_eq_zero_of_ae
  filter_upwards [he] with y hy
  rw [hy, map_zero]; rfl

private theorem linear_zero (L : X →L[ℝ] ℝ)
    (h : ∀ i : I, L (Pi.single i 1) = 0) : L = 0 := by
  ext v
  have hv : ∑ i, v i • (Pi.single i (1:ℝ) : X) = v := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← hv, map_sum]
  simp [h]


set_option maxHeartbeats 900000 in
private theorem constant_of_zero_gradient (u : EnergySpace)
    (hu : ∀ i, derivProj i u = 0) :
    ∃ c : ℝ, valueProj u =ᵐ[μ] fun _ => c := by
  obtain ⟨ρ,hρ⟩ := exists_mollifier 4
  let f := fun ε => regularize (Ω := ball) ρ ε (valueProj u)
  have hlim : TendstoInMeasure μ f (𝓝[>] (0:ℝ)) (valueProj u) :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
      (regularize_restrict_tendsto (Ω := ball) (by norm_num) ρ hρ (valueProj u)
        ball.isOpen.measurableSet (subset_refl _))
  obtain ⟨ε,hε,hlim'⟩ := hlim.exists_seq_tendsto_ae'
  have he (x y : X) (hx : x ∈ (ball : Set X)) (hy : y ∈ (ball : Set X)) :
      ∀ᶠ t in 𝓝[>] (0:ℝ), f t y = f t x := by
    have hder := interior_derivative_identity ℝ 4 ball 1 2 ρ hρ (unHilbert u)
      (segment ℝ x y) (by rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)) (ball_convex.segment_subset hx hy)
    filter_upwards [hder,self_mem_nhdsWithin] with t ht htpos
    have hf : Differentiable ℝ (f t) :=
      (regularize_contDiff (Ω := ball) ρ hρ (show 0 < t from htpos) (valueProj u)).differentiable
        (by simp)
    have hz (z) (hz : z ∈ segment ℝ x y) : fderiv ℝ (f t) z = 0 := by
      apply linear_zero
      intro i
      have H := ht (ExpandedFA.Sobolev.coordinateIndex i) z hz
      change classicalDerivative (ExpandedFA.Sobolev.coordinateIndex i) (f t) z =
        regularize (Ω := ball) ρ t (derivProj i u) z at H
      rw [hu, smooth_zero] at H
      simpa only [classicalDerivative, multiIndexWord_coordinateIndex, List.reverse_singleton,
        ExpandedFA.Distributions.partialFunction] using! H
    have hb := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hf z) (C := 0) (fun z hz' => by rw [hz z hz', norm_zero])
      (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hb))
  by_cases hμ : μ = 0
  · exact ⟨0, by rw [Filter.EventuallyEq, ae_iff]; simp [hμ]⟩
  have : NeZero μ := ⟨hμ⟩
  obtain ⟨x,hx,hxt⟩ := ((ae_restrict_mem ball.isOpen.measurableSet).and hlim').exists
  refine ⟨valueProj u x, ?_⟩
  filter_upwards [ae_restrict_mem ball.isOpen.measurableSet, hlim'] with y hy hyt
  have heq : (fun i => f (ε i) y) =ᶠ[atTop] fun i => f (ε i) x := hε.eventually (he x y hx hy)
  exact tendsto_nhds_unique (hyt.congr' heq) hxt

private theorem penalized_injective (hg : MetricBounds g lam K) (hl : 0 < lam)
    {A : EnergySpace →L[ℝ] EnergySpace →L[ℝ] ℝ}
    (hA : ∀ u v, Integrable (integrand g u v) μ ∧ A u v = ∫ x, integrand g u v x ∂μ)
    {m : EnergySpace →L[ℝ] ℝ} (hm : ∀ u, m u = ∫ x, density g x * valueProj u x ∂μ)
    (u : EnergySpace) (hu : (A + meanPenalty m) u = 0) : u = 0 := by
  obtain ⟨δ,hδ,hb⟩ := elliptic_energy hg hl
  have he : A u u + m u * m u = 0 := congrArg (fun F : EnergySpace →L[ℝ] ℝ => F u) hu
  rw [(hA u u).2] at he
  have hle := hb u (hA u u).1
  have hs : 0 ≤ ∑ i, ‖derivProj i u‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hm0 : m u = 0 := by nlinarith [mul_nonneg hδ.le hs]
  have hd (i : I) : derivProj i u = 0 := by
    have hi : ‖derivProj i u‖^2 ≤ ∑ j, ‖derivProj j u‖^2 :=
      Finset.single_le_sum (f := fun j => ‖derivProj j u‖^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    apply norm_eq_zero.mp
    have hz : (∑ j, ‖derivProj j u‖^2) ≤ 0 :=
      nonpos_of_mul_nonpos_right (by nlinarith) hδ
    nlinarith
  obtain ⟨c,hc⟩ := constant_of_zero_gradient u hd
  have hmc : m u = (∫ x, density g x ∂μ) * c := by
    rw [hm, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [hc] with x hx
    rw [hx]
  have hz := (mul_eq_zero.mp (hmc.symm.trans hm0)).resolve_left (hg.mass_pos hl).ne'
  subst c
  exact solution_zero u hc

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 120000 in
theorem weak_existence (hg : MetricBounds g lam K) (hl : 0 < lam)
    (hp : 2 ≤ p)
    (f : Bulk r p) (h : Edge r B) (hf : Compatible g f h) :
    ∃ v : W r 1 2, Centered g (val v) ∧ Green g 0 (val v) (grad₁ v) f h := by
  have : CompleteSpace EnergySpace := hilbertDerivativeGraph_complete ℝ 4 ball 1
  obtain ⟨A,hA⟩ := dirichlet_form hg hl
  obtain ⟨m,hm⟩ := mean_functional hg hl
  have hsolve : Function.Surjective (fun u : EnergySpace => A u + m u • m) :=
    solve_of_shifted_coercive (A + meanPenalty m) _ (shifted_coercive hg hl hA m)
      compact_mass (penalized_injective hg hl hA hm)
  choose L hL using fun k => rhs_exists hg hl hp (f k) (h k).val
  choose u hu using fun k => hsolve (L k)
  have H (k : Fin r) := remove_penalty hg hl hA hm (u k)
    (fun φ => (∫ x, density g x * f k x * φ x ∂μ) + ∫ x, area g x * (h k).val x * φ x ∂σ)
    (by simpa using hf k)
    (fun v φ hφ hv =>
      (congrArg (fun M : EnergySpace →L[ℝ] ℝ => M v) (hu k)).trans (hL k v φ hφ hv))
  refine ⟨fun k => unHilbert (u k), fun k => (H k).1, ?_⟩
  intro k φ hφ
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  exact (H k).2 φ hφ

private theorem tests_separate (L : EnergySpace →L[ℝ] ℝ)
    (hL : ∀ φ : X → ℝ, Smooth φ → ∃ v : EnergySpace, valueProj v =ᵐ[μ] φ ∧ L v = 0) :
    ∀ v, L v = 0 := by
  obtain ⟨hb,hc⟩ := ball_geometry
  have hd := C1Extension.smooth_density ℝ 4 ball hc.isC1Domain
    (hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure)
    2 (by norm_num)
  let E := sobolevToHilbert ℝ 4 ball 1
  have he : ∀ v, L (E v) = 0 := by
    refine hd.induction (P := fun v => L (E v) = 0) ?_ ?_
    · rintro v ⟨φ,hφ,hv⟩
      obtain ⟨w,hw,hz⟩ := hL φ (fun _ _ => hφ.contDiffAt)
      have h : E v = w := by
        apply E.symm.injective
        rw [E.symm_apply_apply]
        apply sobolev_underlying_injective ℝ 4 ball 1 2
        exact Lp.ext (hv.trans hw.symm)
      rw [h,hz]
    · exact isClosed_eq (L.continuous.comp E.continuous) continuous_const
  exact fun v => (congrArg L (E.apply_symm_apply v)).symm.trans (he _)

private theorem tested_comparison (hg : MetricBounds g lam K) (hl : 0 < lam)
    (u v : EnergySpace) (he : ∀ φ, Smooth φ → testedEnergy g u φ = testedEnergy g v φ) :
    ∃ c : ℝ, valueProj (u-v) =ᵐ[μ] fun _ => c := by
  obtain ⟨A,hA⟩ := dirichlet_form hg hl
  have H : A (u - v) (u - v) = 0 := by
    refine tests_separate _ ?_ _
    intro φ hφ
    obtain ⟨w,hw,hd⟩ := test_jet hφ
    have eq (a : EnergySpace) : A a w = testedEnergy g a φ := by
      rw [(hA a w).2]
      apply integral_congr_ae
      filter_upwards [ae_all_iff.mpr hd] with x hx
      simp only [integrand, hx]
    refine ⟨w,hw,?_⟩
    rw [map_sub, ContinuousLinearMap.sub_apply, eq, eq, he φ hφ, sub_self]
  obtain ⟨δ,hδ,hb⟩ := elliptic_energy hg hl
  rw [(hA _ _).2] at H
  have hs : (∑ i, ‖derivProj i (u-v)‖^2) ≤ 0 :=
    nonpos_of_mul_nonpos_right ((hb _ (hA _ _).1).trans_eq H) hδ
  apply constant_of_zero_gradient
  intro i
  have hi : ‖derivProj i (u-v)‖^2 ≤ 0 :=
    (Finset.single_le_sum (f := fun j => ‖derivProj j (u-v)‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hs
  exact norm_eq_zero.mp (by nlinarith)

private theorem energy_representative (hp : 2 ≤ p) (u : W r 2 p) (k : Fin r) :
    ∃ w : EnergySpace, valueProj w =ᵐ[μ] val u k ∧
      ∀ φ, testedEnergy g w φ = energy g u k φ := by
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr ball_geometry.1.measure_lt_top.ne
  let v := C1Extension.Transport.lowerExponent hp (orderOnePart (u k))
  have hv (α : DerivativeIndex 4 1) : v.val α =ᵐ[μ] (u k).val (orderOneToTwo α) :=
    C1Extension.Transport.lowerExponent_coe hp (orderOnePart (u k)) α
  refine ⟨sobolevToHilbert ℝ 4 ball 1 v, ?_, fun φ => ?_⟩
  · have h := hv (zeroIndex 4 1)
    rw [orderOneToTwo_zero] at h
    exact h
  have hd (i : I) : derivProj i (sobolevToHilbert ℝ 4 ball 1 v) =ᵐ[μ] grad₂ u k i := by
    have h := hv (ExpandedFA.Sobolev.coordinateIndex i)
    have hi : orderOneToTwo (ExpandedFA.Sobolev.coordinateIndex i) = normalIndex i := by
      apply Subtype.ext
      funext j
      apply Fin.ext
      by_cases he : j = i <;>
        simp [orderOneToTwo, boundedIndex, natIndex, ExpandedFA.Sobolev.coordinateIndex, normalIndex, he]
    rw [hi] at h
    exact h
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr hd] with x hx
  simp only [hx]

private theorem tested_diff_constant (hg : MetricBounds g lam K) (hl : 0 < lam)
    (u v : EnergySpace) (he : ∀ φ, Smooth φ → testedEnergy g u φ = testedEnergy g v φ) :
    ∃ c : ℝ, ∀ᵐ x ∂μ, valueProj u x - valueProj v x = c := by
  obtain ⟨c,hc⟩ := tested_comparison hg hl u v he
  rw [map_sub] at hc
  exact ⟨c,(Lp.coeFn_sub _ _).symm.trans hc⟩

theorem green_kernel (hg : MetricBounds g lam K) (hl : 0 < lam) (hp : 2 ≤ p)
    (u : W r 2 p) (h : Edge r B) (hz : ∀ k, (h k).val = 0) :
    Green g 0 (val u) (grad₂ u) (0 : Bulk r p) h ↔
      ∃ c : Fin r → ℝ, ∀ k, val u k =ᵐ[μ] fun _ => c k := by
  constructor
  · intro e
    obtain ⟨v,hv,_⟩ := constant_jet p (fun _ : Fin r => 0)
    have ev := green_of_constant (g := g) v h hz hv
    have hconst (k : Fin r) : ∃ c : ℝ, val u k =ᵐ[μ] fun _ => c := by
      obtain ⟨a,ha,ea⟩ := energy_representative (g := g) hp u k
      obtain ⟨b,hb,eb⟩ := energy_representative (g := g) hp v k
      obtain ⟨c,hc⟩ := tested_diff_constant hg hl a b (fun φ hφ => by
        rw [ea,eb,energy_eq e k hφ,energy_eq ev k hφ])
      refine ⟨c,?_⟩
      filter_upwards [hc,ha,hb.trans (hv k)] with x hx hax hbx
      rwa [hax,hbx,sub_zero] at hx
    choose c hc using hconst
    exact ⟨c,hc⟩
  · rintro ⟨c,hc⟩
    exact green_of_constant u h hz hc

/-- Assemble the Green graph from forward bounds, regularity,
and a centered estimate. -/
theorem isomorphism_of_estimates (hg : MetricBounds g lam K) (hl : 0 < lam)
    (hp : 2 ≤ p) (ht : p ≠ ⊤) (hc : 0 ≤ C)
    (forward : ∀ u : W r 2 p, ∃ (f : Bulk r p) (h : Edge r B),
      Green g 0 (val u) (grad₂ u) f h ∧ dataSize f h ≤ C * ‖u‖)
    (reg : ∀ (v : W r 1 2) (f : Bulk r p) (h : Edge r B), Green g 0 (val v) (grad₁ v) f h →
      ∃ u : W r 2 p, (∀ k, val u k =ᵐ[μ] val v k) ∧ Green g 0 (val u) (grad₂ u) f h)
    (bound : ∀ (u : W r 2 p) (f : Bulk r p) (h : Edge r B), Green g 0 (val u) (grad₂ u) f h →
      Centered g (val u) → ‖u‖ ≤ C * dataSize f h) :
    Isomorphism B g (0 : Drift r) C := by
  refine ⟨?_, ?_, ?_, reg, green_kernel hg hl hp⟩
  · intro u
    obtain ⟨f,h,e,_⟩ := forward u
    refine ⟨(f,h),e,fun d hd => ?_⟩
    obtain ⟨hf,hh⟩ := Green.unique_data hg hl hd e
    exact Prod.ext hf hh
  · intro u f h e
    obtain ⟨t,z,et,b⟩ := forward u
    obtain ⟨rfl,rfl⟩ := Green.unique_data hg hl et e
    exact ⟨e.compatible,b,bound _ _ _ e⟩
  · intro f h hf
    obtain ⟨v,cv,ev⟩ := weak_existence hg hl hp f h hf
    obtain ⟨u,hu,eu⟩ := reg v f h ev
    have cu : Centered g (val u) := by
      intro k
      refine Eq.trans (integral_congr_ae ?_) (cv k)
      filter_upwards [hu k] with x hx
      rw [hx]
    refine ⟨u,⟨cu,eu⟩,?_⟩
    rintro w ⟨cw,ew⟩
    obtain ⟨z,hz,hs⟩ := zeroEdge (r := r) B (lt_of_lt_of_le (by norm_num) hp) ht
    have ed := Green.sub_same_edge hg hl hz ew eu
    have hb := (bound _ _ _ ed (Centered.sub₂ hg hl cw cu)).trans
      (mul_le_mul_of_nonneg_left (hs _) hc)
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hb))


namespace Forward
open ExpandedFA.PartIV.GreenFormulas ExpandedFA.PartIV.SecondTraceTransport
open ExpandedFA.Distributions ExpandedFA.FunctionSpaces
abbrev S (p : ℝ≥0∞) [Fact (1 ≤ p)] := SobolevSpace ℝ 4 ball 1 p
abbrev base (v : S p) := v.val (zeroIndex 4 1)
abbrev der (v : S p) (i : I) := v.val (HalfSpace.coordinateIndex i)

private theorem bulk_support : ∀ᵐ x ∂μ, x ∈ closedBall :=
  (ae_restrict_mem ball.isOpen.measurableSet).mono fun _ hx => subset_closure hx
private theorem edge_support : ∀ᵐ x ∂σ, x ∈ closedBall :=
  (surfaceMeasure_ae_frontier ball).mono fun _ hx => frontier_subset_closure hx
attribute [local instance] H2.finiteBulk
local instance finiteEdge : IsFiniteMeasure σ :=
  ⟨surfaceMeasure_univ_lt_top ball ball_geometry.2.isC1Domain
    (ball_geometry.1.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure)⟩

private theorem pair_cont {ν : Measure X} [IsFiniteMeasure ν] (hs : ∀ᵐ x ∂ν, x ∈ closedBall)
    {a : X → ℝ} (ha : ContinuousOn a closedBall) :
    Continuous (fun v : Lp ℝ p ν => ∫ x, v x * a x ∂ν) ∧
    ∀ v : Lp ℝ p ν, Integrable (fun x => v x * a x) ν := by
  let q := ENNReal.conjExponent p
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  obtain ⟨M,hM⟩ := ball_geometry.1.isCompact_closure.exists_bound_of_continuousOn ha
  have hm : AEStronglyMeasurable a ν := by
    have h : AEStronglyMeasurable a (ν.restrict closedBall) :=
      ha.aestronglyMeasurable isClosed_closure.measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem hs] at h
  have hq : MemLp a q ν := MemLp.of_bound hm M (hs.mono fun x hx => hM x hx)
  have he (v : Lp ℝ p ν) : (fun x => v x * a x) =ᵐ[ν] fun x => v x * hq.toLp a x := by
    filter_upwards [hq.coeFn_toLp] with x hx
    rw [hx]
  refine ⟨(lpIntegralPairing ν p q (hq.toLp a)).continuous.congr (fun v => ?_), fun v => ?_⟩
  · exact (lpIntegralPairing_apply _ _ _ _ _).trans (integral_congr_ae (he v).symm)
  · exact ((lp_pairing_integral ν p q (hq.toLp a) v).1).congr (he v).symm

private theorem smooth_repr {φ : X → ℝ} (hφ : Smooth φ) :
    ∃ v : S 2, base v =ᵐ[μ] φ ∧ ∀ i, der v i =ᵐ[μ] partialTest φ i := by
  obtain ⟨v,hv,hd⟩ := test_jet hφ
  refine ⟨unHilbert v,hv,fun i => ?_⟩
  unfold der
  rw [← Upgrade.Bulk.idx_eq]
  exact hd i

private theorem smooth_parts {a φ : X → ℝ} (ha : Smooth a) (hφ : Smooth φ) (i : I) :
    (∫ x, a x * partialTest φ i x + partialTest a i x * φ x ∂μ) =
    ∫ x, a x * φ x * x i ∂σ := by
  obtain ⟨hb,hc⟩ := ball_geometry
  obtain ⟨_,T,hT,_⟩ := Support.Trace.first ℝ 4 ball hb hc 2 (by norm_num) (by norm_num)
  obtain ⟨u,hu,du⟩ := smooth_repr ha
  obtain ⟨v,hv,dv⟩ := smooth_repr hφ
  have ht := Support.Trace.restriction ℝ 4 ball hb hc 2 (by norm_num) (by norm_num) T hT
  have tu := ht u a (fun x hx => (ha x hx).continuousAt.continuousWithinAt) hu
  have tv := ht v φ (fun x hx => (hφ x hx).continuousAt.continuousWithinAt) hv
  have H := (firstOrder_green ℝ 4 ball hb hc).2.2 _ Upgrade.Bulk.radial_normal T hT u v i
  unfold FirstIdentity at H
  refine Eq.trans ?_ (H.trans ?_)
  · apply integral_congr_ae
    filter_upwards [hu,hv,du i,dv i] with x h1 h2 h3 h4
    change _ = base u x * _ + der u i x * _
    simp only [RCLike.conj_to_real, weakPartial, firstIndex_eq_coordinateIndex, value,
      base, der] at *
    simp [h1,h2,h3,h4]
  · apply integral_congr_ae
    filter_upwards [tu,tv] with x hx hy
    simp [hx,hy]


private theorem cont {a : X → ℝ} (ha : Smooth a) : ContinuousOn a closedBall :=
  fun x hx => (ha x hx).continuousAt.continuousWithinAt

private theorem contPartial {a : X → ℝ} (ha : Smooth a) (i : I) :
    ContinuousOn (partialTest a i) closedBall :=
  fun x hx => (((ha x hx).continuousAt_fderiv (by simp)).clm_apply continuousAt_const).continuousWithinAt

private theorem area_cont (hg : MetricBounds g lam K) (hl : 0 < lam) :
    ContinuousOn (area g) closedBall := by
  have hcont := fun i j => cont (hg.1 i j)
  refine (hg.continuous_density hl).mul (ContinuousOn.sqrt ?_)
  unfold quad
  fun_prop

set_option maxHeartbeats 850000 in
private theorem parts (hg : MetricBounds g lam K) (hl : 0 < lam)
    (hp : 1 < p) (ht : p ≠ ⊤) (T : S p →L[ℝ] Lp ℝ p σ) (hT : IsTrace T)
    (i : I) (q : X → ℝ) (hq : ContinuousOn q closedBall)
    (hqa : ∀ x ∈ frontier (ball : Set X), q x * area g x = x i)
    (M : S p →L[ℝ] S p) (hM : ∀ v, base (M v) =ᵐ[μ] fun x => q x * base v x)
    {φ : X → ℝ} (hφ : Smooth φ) (v : S p) :
    (∫ x, base v x * partialTest φ i x ∂μ) + (∫ x, der v i x * φ x ∂μ) =
      ∫ x, T (M v) x * (area g x * φ x) ∂σ := by
  obtain ⟨hb,hc⟩ := ball_geometry
  have hd := C1Extension.smooth_density ℝ 4 ball hc.isC1Domain
    (hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure) p ht
  have h1 := pair_cont (p := p) bulk_support (contPartial hφ i)
  have h2 := pair_cont (p := p) bulk_support (cont hφ)
  have h3 := pair_cont (p := p) edge_support ((area_cont hg hl).mul (cont hφ))
  refine hd.induction (P := fun w : S p =>
    (∫ x, base w x * partialTest φ i x ∂μ) + (∫ x, der w i x * φ x ∂μ) =
      ∫ x, T (M w) x * (area g x * φ x) ∂σ) ?_ ?_ v
  · rintro w ⟨a,ha,hw⟩
    have dw := C1Extension.Classical.c1_representative_derivative w a
      ((ha.of_le (by simp)).contDiffOn) hw i
    have tw := Support.Trace.restriction ℝ 4 ball hb hc p hp ht T hT (M w)
      (fun x => q x * a x) (hq.mul ha.continuous.continuousOn)
      ((hM w).trans (hw.mono fun x hx => congrArg (q x * ·) hx))
    rw [← integral_add (h1.2 _) (h2.2 _)]
    refine Eq.trans ?_ ((smooth_parts (a := a) (fun _ _ => ha.contDiffAt) hφ i).trans ?_)
    · apply integral_congr_ae
      filter_upwards [hw,dw] with x hx hy
      unfold base der
      rw [hx,hy]
      rfl
    · apply integral_congr_ae
      filter_upwards [tw,surfaceMeasure_ae_frontier ball] with x hx hy
      rw [hx, ← hqa x hy]
      ring
  · exact isClosed_eq ((h1.1.comp (evalOne (𝕜 := ℝ) (Ω := ball) (p := p)
        (zeroIndex 4 1)).continuous).add (h2.1.comp (evalOne (HalfSpace.coordinateIndex i)).continuous))
      (h3.1.comp (T.comp M).continuous)

structure Coeff (a : X → ℝ) (D : ℝ) : Prop where
  reg : ∀ x ∈ closedBall, ContDiffAt ℝ 1 a x
  val_le : ∀ x ∈ closedBall, ‖a x‖ ≤ D
  partial_le : ∀ i x, x ∈ closedBall → ‖partialTest a i x‖ ≤ D

variable {a : X → ℝ} {D : ℝ}

lemma Coeff.cont (h : Coeff a D) : ContinuousOn a closedBall :=
  fun x hx => (h.reg x hx).continuousAt.continuousWithinAt

lemma Coeff.bulk (h : Coeff a D) (v : Lp ℝ p μ) :
    ∃ w : Lp ℝ p μ, (w =ᵐ[μ] fun x => a x * v x) ∧ ‖w‖ ≤ D * ‖v‖ := by
  have hm := (h.cont.mono subset_closure).aestronglyMeasurable
    (μ := volume) ball.isOpen.measurableSet
  exact ⟨_,C1Extension.Transport.aeSmulLp_coe a hm D
    (bulk_support.mono fun x hx => h.val_le x hx) v,
    C1Extension.Transport.aeSmulLp_norm_le _ _ _ _ _⟩

private abbrev count : ℝ := Fintype.card (DerivativeIndex 4 1)

open ExpandedFA.Sobolev.HalfSpace


set_option maxHeartbeats 700000 in
theorem Coeff.multiplier (h : Coeff a D) (hD : 0 ≤ D) (ht : p ≠ ⊤) :
    ∃ M : S p →L[ℝ] S p, (∀ v, base (M v) =ᵐ[μ] fun x => a x * base v x) ∧
      ∀ v, ‖M v‖ ≤ count * (2 * D) * ‖v‖ := by
  have ha : ContDiffOn ℝ 1 a (ball : Set X) :=
    fun x hx => (h.reg x (subset_closure hx)).contDiffWithinAt
  have hb := fun x (hx : x ∈ (ball : Set X)) => h.val_le x (subset_closure hx)
  have hd := fun i x (hx : x ∈ (ball : Set X)) => h.partial_le i x (subset_closure hx)
  let M : S p →L[ℝ] S p := localC1Multiply a ha D hb hd ht
  have hM (v : S p) : base (M v) =ᵐ[μ] fun x => a x * base v x :=
    localC1Multiply_coe a ha D hb hd ht v
  refine ⟨M,hM,fun v => ?_⟩
  have aux (α : DerivativeIndex 4 1) (b : X → ℝ) (hc : ContinuousOn b closedBall)
      (hle : ∀ x ∈ closedBall, ‖b x‖ ≤ D) :
      ∃ z : Lp ℝ p μ, (z =ᵐ[μ] fun x => b x * v.val α x) ∧ ‖z‖ ≤ D * ‖v‖ := by
    have hm := (hc.mono subset_closure).aestronglyMeasurable (μ := volume) ball.isOpen.measurableSet
    refine ⟨_,C1Extension.Transport.aeSmulLp_coe b hm D
      (bulk_support.mono fun x hx => hle x hx) (v.val α), ?_⟩
    exact (C1Extension.Transport.aeSmulLp_norm_le _ _ _ _ _).trans
      (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v.val α) hD)
  have H (α : DerivativeIndex 4 1) : ‖(M v).val α‖ ≤ 2 * D * ‖v‖ := by
    obtain ⟨w,hw,hwn⟩ := aux α a h.cont h.val_le
    by_cases he : α = zeroIndex 4 1
    · subst α
      have heq : base (M v) = w := Lp.ext ((hM v).trans hw.symm)
      change ‖base (M v)‖ ≤ _
      rw [heq]
      linarith [mul_nonneg hD (norm_nonneg v)]
    obtain ⟨i,rfl⟩ := exists_coordinate_of_ne_zero α he
    have hc : ContinuousOn (partialTest a i) closedBall :=
      fun x hx => (((h.reg x hx).continuousAt_fderiv (by simp)).clm_apply
        continuousAt_const).continuousWithinAt
    obtain ⟨z,hz,hzn⟩ := aux (zeroIndex 4 1) _ hc (h.partial_le i)
    have heq : der (M v) i = w + z := by
      apply Lp.ext
      refine Filter.EventuallyEq.trans (localProductJet_coordinate_coe a ha D hb hd v i) ?_
      exact (hw.add hz).symm.trans (Lp.coeFn_add w z).symm
    change ‖der (M v) i‖ ≤ _
    rw [heq]
    exact (norm_add_le _ _).trans (by linarith)
  rw [sobolev_norm_formula]
  refine (Finset.sum_le_sum fun i _ => H i).trans ?_
  simp [count, mul_assoc]

/-- The smooth coefficient bounds used for energy regularity also control
the first-order Sobolev multipliers for the volume and boundary data. -/
private theorem coeff_of_uniform (h : H2.Uniform a D) : Coeff a D :=
  ⟨fun x hx => (h.smooth x hx).of_le (by simp), h.val_le, h.deriv_le⟩

open H2.Density (Parameters)

private def extQuad (z : Parameters) :=
  (∑ i, ∑ j, z.2 i j * z.1 i * z.1 j) + (1 - ∑ i, (z.1 i)^2)^2

private theorem ext_pos (hl : 0 < lam) {z : Parameters} (hz : z ∈ good lam K) :
    0 < extQuad z := by
  have h := hz.2.2.2 z.1
  have hn : 0 ≤ ∑ i, (z.1 i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold extQuad
  rcases hn.eq_or_lt with h0|h0
  · rw [← h0] at h ⊢
    linarith
  · exact add_pos_of_pos_of_nonneg ((mul_pos hl h0).trans_le h) (sq_nonneg _)

lemma Coeff.mono (h : Coeff a D) (hDC : D ≤ C) : Coeff a C :=
  ⟨h.reg, fun x hx => (h.val_le x hx).trans hDC,
    fun i x hx => (h.partial_le i x hx).trans hDC⟩

private theorem uniform_family {ι : Type} [Finite ι] (F : ι → Parameters → ℝ)
    (hK : 0 ≤ K) (hF : ∀ i z, z ∈ good lam K → ContDiffAt ℝ ∞ (F i) z) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ g, MetricBounds g lam K → ∀ i, Coeff (F i ∘ params g) D := by
  choose d _ hd using fun i => uniform_template hK (hF i)
  obtain ⟨M,hM⟩ := (Set.finite_range d).bddAbove
  exact ⟨max 0 M,le_max_left _ _,fun g hg i =>
    (coeff_of_uniform (hd i g hg)).mono ((hM (mem_range_self i)).trans (le_max_right _ _))⟩

private def edgeFactor (g : Cometric) (i : I) (x : X) :=
  x i * rootDet (params g x) / Real.sqrt (extQuad (params g x))

private theorem edgeFactor_spec (hg : MetricBounds g lam K) (hl : 0 < lam)
    (i : I) (x : X) (hx : x ∈ frontier (ball : Set X)) :
    edgeFactor g i x * area g x = x i := by
  have hq : extQuad (params g x) = quad g x x := by
    simp only [extQuad,params,Upgrade.Bulk.sphere hx,sub_self,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,add_zero,quad]
  have hr : 0 < rootDet (params g x) :=
    Real.sqrt_pos.mpr (hg.det_pos hl (frontier_subset_closure hx))
  have hpos : 0 < quad g x x := by
    refine lt_of_lt_of_le ?_ ((hg.2 x (frontier_subset_closure hx)).2.1 x)
    rw [Upgrade.Bulk.sphere hx,mul_one]
    exact hl
  unfold edgeFactor area
  rw [hq]
  change _ * ((rootDet (params g x))⁻¹ * _) = _
  have hn := (Real.sqrt_pos.mpr hpos).ne'
  have hr' := hr.ne'
  field_simp

private structure Bounds (g : Cometric) (D : ℝ) : Prop where
  flux : ∀ i j, Coeff (fun x => density g x * g i j x) D
  edge : ∀ i, Coeff (edgeFactor g i) D
  bulk : Coeff (fun x => -(density g x)⁻¹) D

private theorem uniform_bounds (hl : 0 < lam) (hK : 0 ≤ K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ g, MetricBounds g lam K → Bounds g D := by
  obtain ⟨A,ha,ha'⟩ := uniform_family (lam := lam)
    (fun ij : I × I => fun z => (rootDet z)⁻¹ * z.2 ij.1 ij.2) hK (by
      intro ij z hz
      exact ((root_reg hl hz).inv (Real.sqrt_pos.mpr (det_positive hl hz)).ne').mul (by fun_prop))
  obtain ⟨B,hb,hb'⟩ := uniform_family (lam := lam)
    (fun i : I => fun z => z.1 i * rootDet z / Real.sqrt (extQuad z)) hK (by
      intro i z hz
      have he : ContDiffAt ℝ ∞ extQuad z := by unfold extQuad; fun_prop
      exact (ContDiffAt.mul (by fun_prop) (root_reg hl hz)).div
        (he.sqrt (ext_pos hl hz).ne') (Real.sqrt_pos.mpr (ext_pos hl hz)).ne')
  obtain ⟨C,hc,hc'⟩ := uniform_template (lam := lam) (F := fun z => -rootDet z)
    hK (fun _ hz => (root_reg hl hz).neg)
  refine ⟨A+B+C,by positivity,fun g hg => ⟨fun i j => (ha' g hg (i,j)).mono (by linarith),
    fun i => (hb' g hg i).mono (by linarith),?_⟩⟩
  simp only [density,inv_inv]
  exact (coeff_of_uniform (hc' g hg)).mono (by linarith)

private lemma pair_sum {ν : Measure X} [IsFiniteMeasure ν] (hs : ∀ᵐ x ∂ν, x ∈ closedBall)
    {a : X → ℝ} (ha : ContinuousOn a closedBall) (v : I → Lp ℝ p ν) :
    (∫ x, (∑ i, v i : Lp ℝ p ν) x * a x ∂ν) = ∑ i, ∫ x, v i x * a x ∂ν := by
  rw [← integral_finsetSum _ (fun i _ => (pair_cont hs ha).2 (v i))]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_finsetSum Finset.univ v] with x hx
  rw [hx, Finset.sum_apply, Finset.sum_mul]

private theorem four_sum {E : Type} [NormedAddCommGroup E] (w : I → E) {R : ℝ}
    (h : ∀ i, ‖w i‖ ≤ R) : ‖∑ i, w i‖ ≤ 4 * R := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans ?_)
  simp [I]

private def fluxBound (D : ℝ) := 4 * (count * (2 * D)) * count

private theorem make_flux (hg : MetricBounds g lam K) (hl : 0 < lam)
    (h : Bounds g D) (hD : 0 ≤ D) (ht : p ≠ ⊤) (u : W r 2 p) (k : Fin r) :
    ∃ V : I → S p, (∀ i, ‖V i‖ ≤ fluxBound D * ‖u‖) ∧
      ∀ φ, Smooth φ → energy g u k φ =
        ∑ i, ∫ x, base (V i) x * partialTest φ i x ∂μ := by
  choose M hM hN using fun i j => (h.flux i j).multiplier hD ht
  let W' (i j : I) := M i j (derivativePart j (u k))
  refine ⟨fun i => ∑ j, W' i j, ?_, ?_⟩
  · intro i
    have hb (j : I) : ‖derivativePart j (u k)‖ ≤ count * ‖u‖ :=
      (derivativePart_norm_le j _).trans
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm u k) (by positivity))
    refine (four_sum (W' i) (fun j => (hN i j _).trans (mul_le_mul_of_nonneg_left (hb j)
      (by unfold count; positivity)))).trans ?_
    unfold fluxBound
    exact le_of_eq (by ring)
  intro φ hφ
  rw [energy_sum hg hl u k hφ]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : base (∑ j, W' i j) = ∑ j, base (W' i j) :=
    map_sum (evalOne (Ω := ball) (p := p) (𝕜 := ℝ) (zeroIndex 4 1)) (W' i) Finset.univ
  rw [he, pair_sum bulk_support (contPartial hφ i)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hw : base (W' i j) =ᵐ[μ] fun x => density g x * g i j x * grad₂ u k j x := by
    have hm := hM i j (derivativePart j (u k))
    unfold base at hm
    simp only [derivativePart_apply,derivativePartIndex_zero] at hm
    exact hm
  apply integral_congr_ae
  filter_upwards [hw] with x hx
  rw [hx,mul_right_comm (density g x * g i j x)]

private theorem bulk_output (hg : MetricBounds g lam K) (hl : 0 < lam)
    (h : Bounds g D) (hD : 0 ≤ D) (V : I → S p) {R : ℝ} (hv : ∀ i, ‖V i‖ ≤ R) :
    ∃ f : Lp ℝ p μ, ‖f‖ ≤ D * (4 * R) ∧ ∀ φ, Smooth φ →
      (∫ x, density g x * f x * φ x ∂μ) = -(∑ i, ∫ x, der (V i) i x * φ x ∂μ) := by
  let d := fun i => der (V i) i
  obtain ⟨f,hf,hfn⟩ := h.bulk.bulk (∑ i, d i)
  refine ⟨f,hfn.trans (mul_le_mul_of_nonneg_left (four_sum d fun i =>
    (PiLp.norm_apply_le (V i).val (HalfSpace.coordinateIndex i)).trans (hv i)) hD), ?_⟩
  intro φ hφ
  rw [← pair_sum bulk_support (cont hφ) d, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [hf,bulk_support] with x hx hx'
  have hn := (density_pos hg hl hx').ne'
  rw [hx]
  field_simp

private abbrev Datum (B : Model p) := B.toBoundaryModel.Data (1 - 1 / p.toReal)
private def edgeBound (D : ℝ) := 4 * (count * (2 * D))

set_option maxHeartbeats 700000 in
private theorem edge_output (hg : MetricBounds g lam K) (hl : 0 < lam)
    (h : Bounds g D) (hD : 0 ≤ D) (hp : 1 < p) (ht : p ≠ ⊤)
    (T : S p →L[ℝ] Lp ℝ p σ) (hT : IsTrace T) (B : Model p)
    (L : ℝ) (hL : 0 ≤ L)
    (hsharp : ∀ v, ∃ he : B.toBoundaryModel.FiniteEnergy (1 - 1 / p.toReal) (T v),
      B.toBoundaryModel.dataNorm _ ⟨T v,he⟩ ≤ L * ‖v‖)
    (V : I → S p) {R : ℝ} (hv : ∀ i, ‖V i‖ ≤ R) :
    ∃ z : Datum B, B.toBoundaryModel.dataNorm _ z ≤ L * (edgeBound D * R) ∧
      ∀ φ, Smooth φ →
        (∫ x, area g x * z.val x * φ x ∂σ) =
        (∑ i, ∫ x, base (V i) x * partialTest φ i x ∂μ) +
          ∑ i, ∫ x, der (V i) i x * φ x ∂μ := by
  choose M hM hN using fun i => (h.edge i).multiplier hD ht
  let W' := fun i => M i (V i)
  have hb : ‖∑ i, W' i‖ ≤ edgeBound D * R := by
    unfold edgeBound
    rw [mul_assoc]
    exact four_sum W' fun i => (hN i _).trans (mul_le_mul_of_nonneg_left (hv i)
      (by unfold count; positivity))
  obtain ⟨he,hn⟩ := hsharp (∑ i, W' i)
  refine ⟨⟨_,he⟩,hn.trans (mul_le_mul_of_nonneg_left hb hL), ?_⟩
  intro φ hφ
  have hpair : ContinuousOn (fun x => area g x * φ x) closedBall :=
    (area_cont hg hl).mul (cont hφ)
  have hsum : (∫ x, area g x * T (∑ i, W' i) x * φ x ∂σ) =
      ∑ i, ∫ x, T (W' i) x * (area g x * φ x) ∂σ := by
    rw [map_sum, ← pair_sum edge_support hpair (fun i => T (W' i))]
    apply integral_congr_ae
    filter_upwards with x
    rw [mul_comm (area g x), mul_assoc]
  refine hsum.trans ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    (parts hg hl hp ht T hT i _ (h.edge i).cont (edgeFactor_spec hg hl i) (M i) (hM i) hφ (V i)).symm

theorem uniform_forward (B : Model p) (hp : 1 < p) (ht : p ≠ ⊤)
    (hl : 0 < lam) (hK : 0 < K) (r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ g, MetricBounds g lam K →
      ∀ u : W r 2 p, ∃ (f : Bulk r p) (h : Edge r B),
        Green g 0 (val u) (grad₂ u) f h ∧ dataSize f h ≤ C * ‖u‖ := by
  obtain ⟨hb,hc⟩ := ball_geometry
  obtain ⟨_,T,hT,_⟩ := Support.Trace.first ℝ 4 ball hb hc p hp ht
  obtain ⟨L,hL,hsharp⟩ := domain_sharp_bound ℝ 4 ball hb hc.isC1Domain p hp ht B.toBoundaryModel
  obtain ⟨D,hD,hbounds⟩ := uniform_bounds hl hK.le
  let C := D * (4 * fluxBound D) + r * (L * (edgeBound D * fluxBound D))
  refine ⟨max 1 C,le_max_left _ _,fun g hg u => ?_⟩
  have h := hbounds g hg
  choose V hv he using make_flux hg hl h hD ht u
  choose f hf hfe using fun k => bulk_output hg hl h hD (V k) (hv k)
  choose z hz hze using fun k => edge_output hg hl h hD hp ht T hT B L hL (hsharp T hT) (V k) (hv k)
  refine ⟨f,z,?_,?_⟩
  · intro k φ hφ
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    change energy g u k φ = _
    rw [he k φ hφ, hfe k φ hφ,hze k φ hφ]
    ring
  · have hf' : ‖f‖ ≤ D * (4 * (fluxBound D * ‖u‖)) :=
      (pi_norm_le_iff_of_nonneg (by unfold fluxBound count; positivity)).mpr hf
    have hz' := Finset.sum_le_sum (s := Finset.univ) fun k _ => hz k
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hz'
    refine (add_le_add hf' hz').trans (le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_right (le_max_right 1 C) (norm_nonneg u)))
    unfold C
    ring
end Forward


/-- A uniform spectral gap for normalized functions whose values are separated
from the constant subspace by a prescribed factor. -/
theorem unit_gap (D : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : EnergySpace, ‖u‖ = 1 →
      (∀ w : L2Ball, (∃ c : ℝ, w =ᵐ[μ] fun _ => c) →
        ‖valueProj u‖ ≤ D * ‖valueProj u - w‖) →
      δ ≤ ∑ i, ‖derivProj i u‖^2 := by
  by_contra! hn
  choose u hu hw hd using fun n : ℕ => hn (1 / ((n : ℝ) + 1)) (by positivity)
  have hc : IsCompact (closure (valueProj '' Metric.closedBall 0 1)) :=
    compact_value.isCompact_closure_image_closedBall 1
  obtain ⟨a,_,s,hs,ha⟩ := hc.tendsto_subseq (x := fun n => valueProj (u n))
    (fun n => subset_closure ⟨u n,by simp [Metric.mem_closedBall,hu],rfl⟩)
  let v := u ∘ s
  have h0 (i : I) : Tendsto (fun n => derivProj i (v n)) atTop (𝓝 0) := by
    have h : Tendsto (fun n => ‖derivProj i (u n)‖^2) atTop (𝓝 0) :=
      squeeze_zero (fun _ => sq_nonneg _) (fun n =>
        le_trans (Finset.single_le_sum (f := fun j => ‖derivProj j (u n)‖^2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) (hd n).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [Function.comp_def,v] using h.sqrt.comp hs.tendsto_atTop
  have hv : CauchySeq v := by
    have ht := cauchySeq_iff_tendsto_dist_atTop_0.mp ha.cauchySeq
    have hd' (i : I) := cauchySeq_iff_tendsto_dist_atTop_0.mp (h0 i).cauchySeq
    have hsum := tendsto_finsetSum Finset.univ (fun i _ => (hd' i).pow 2)
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    simpa only [dist_eq_norm, ← map_sub, Function.comp_apply, v, ← energy_norm_sq,
      Real.sqrt_sq (norm_nonneg _), zero_pow (by decide : (2:ℕ) ≠ 0),
      Finset.sum_const_zero, add_zero, Real.sqrt_zero] using ((ht.pow 2).add hsum).sqrt
  let : CompleteSpace EnergySpace := hilbertDerivativeGraph_complete ℝ 4 ball 1
  obtain ⟨b,hb⟩ := cauchySeq_tendsto_of_complete hv
  have hb0 (i : I) : derivProj i b = 0 :=
    tendsto_nhds_unique (((derivProj i).continuous.tendsto b).comp hb) (h0 i)
  have ht : Tendsto (fun n => valueProj (v n)) atTop (𝓝 (valueProj b)) :=
    (valueProj.continuous.tendsto b).comp hb
  have hle := le_of_tendsto_of_tendsto' ht.norm
    ((ht.sub (tendsto_const_nhds (x := valueProj b))).norm.const_mul D)
    (fun n => hw (s n) (valueProj b) (constant_of_zero_gradient b hb0))
  have he : ‖b‖ = 1 := tendsto_nhds_unique hb.norm
    (by simp [v,Function.comp_def,hu])
  simp only [sub_self,norm_zero,mul_zero] at hle
  have h := energy_norm_sq b
  simp [he,hb0,le_antisymm hle (norm_nonneg _)] at h

namespace Forward

theorem density_bounds (hl : 0 < lam) (hk : 0 ≤ K) :
    ∃ A D : ℝ, 0 < A ∧ 0 ≤ D ∧ ∀ g, MetricBounds g lam K →
      Coeff (density g) D ∧ ∀ x ∈ closedBall, A ≤ density g x := by
  obtain ⟨R,D,hR,hD,h⟩ := H2.Density.bounds hl hk
  refine ⟨(R+1)⁻¹,D,by positivity,hD,fun g hg => ?_⟩
  obtain ⟨hr,hd,hpos⟩ := h g hg
  refine ⟨coeff_of_uniform hd, fun x hx => ?_⟩
  rw [← inv_inv (density g x)]
  apply inv_anti₀ (inv_pos.mpr (hpos x hx))
  exact (le_trans (le_abs_self _) (hr.val_le x hx)).trans (le_add_of_nonneg_right zero_le_one)

theorem separation {A D : ℝ} (ha : 0 < A) (hd : 0 ≤ D) {a : X → ℝ}
    (h : Coeff a D) (hlo : ∀ x ∈ closedBall, A ≤ a x) (v : L2Ball)
    (hm : (∫ x, a x * v x ∂μ) = 0) (w : L2Ball)
    (hw : ∃ c : ℝ, w =ᵐ[μ] fun _ => c) :
    ‖v‖ ≤ (D / A) * ‖v - w‖ := by
  obtain ⟨z,hz,hb⟩ := h.bulk v
  obtain ⟨c,hc⟩ := hw
  have he : ⟪z,w⟫ = 0 := by
    rw [L2.inner_def, ← mul_zero c, ← hm, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hz,hc] with x hx hy
    rw [Real.inner_apply,hx,hy,mul_comm]
  have hle : A * ‖v‖^2 ≤ ⟪z,v⟫ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def,L2.inner_def,← integral_const_mul]
    apply integral_mono_ae ((L2.integrable_inner (𝕜 := ℝ) v v).const_mul _)
      (L2.integrable_inner (𝕜 := ℝ) z v)
    filter_upwards [hz,bulk_support] with x hx hy
    rw [Real.inner_apply,Real.inner_apply,hx,mul_assoc]
    exact mul_le_mul_of_nonneg_right (hlo x hy) (mul_self_nonneg _)
  have he' : ⟪z,v⟫ = ⟪z,v-w⟫ := by rw [inner_sub_right,he,sub_zero]
  rw [he'] at hle
  have hfin := hle.trans ((real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right hb (norm_nonneg _)))
  by_cases hv : v = 0
  · rw [hv,norm_zero]
    positivity
  rw [div_mul_eq_mul_div,le_div_iff₀ ha]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hv)
  nlinarith
end Forward


theorem uniform_poincare (hl : 0 < lam) (hk : 0 ≤ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g, MetricBounds g lam K → ∀ u : EnergySpace,
      (∫ x, density g x * valueProj u x ∂μ) = 0 →
      δ * ‖u‖^2 ≤ ∑ i, ‖derivProj i u‖^2 := by
  obtain ⟨A,D,ha,hd,h⟩ := Forward.density_bounds hl hk
  obtain ⟨δ,hδ,hgap⟩ := unit_gap (D/A)
  refine ⟨δ,hδ,fun g hg u hm => ?_⟩
  by_cases hu : u = 0
  · simp [hu]
  have hn := norm_pos_iff.mpr hu
  obtain ⟨m,hme⟩ := mean_functional hg hl
  let v := ‖u‖⁻¹ • u
  have hv : ‖v‖ = 1 := by simp only [v,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ hn.ne']
  have hm' : (∫ x, density g x * valueProj v x ∂μ) = 0 := by
    unfold v; rw [← hme,map_smul,hme,hm,smul_zero]
  have hb := hgap v hv (Forward.separation ha hd (h g hg).1 (h g hg).2 _ hm')
  simp only [v,map_smul,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_eq_div,
    div_pow,← Finset.sum_div] at hb
  exact (le_div_iff₀ (by positivity : 0 < ‖u‖^2)).mp hb

set_option maxHeartbeats 800000 in
private theorem uniform_centered_coercivity (hl : 0 < lam) (hk : 0 ≤ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g, MetricBounds g lam K → ∀ u : EnergySpace,
      (∫ x, density g x * valueProj u x ∂μ) = 0 → Integrable (integrand g u u) μ →
      δ * ‖u‖^2 ≤ ∫ x, integrand g u u x ∂μ := by
  obtain ⟨A,D,ha,_,h⟩ := Forward.density_bounds hl hk
  obtain ⟨δ,hδ,hgap⟩ := uniform_poincare hl hk
  refine ⟨A * lam * δ,by positivity,fun g hg u hm hu => ?_⟩
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (hgap g hg u hm) (mul_pos ha hl).le).trans ?_
  rw [← (grad_sq_integral u).2, ← integral_const_mul]
  apply integral_mono_ae ((grad_sq_integral u).1.const_mul _) hu
  filter_upwards [ae_restrict_mem ball.isOpen.measurableSet] with x hx
  have hxc : x ∈ closedBall := subset_closure hx
  rw [mul_assoc]
  refine (mul_le_mul ((h g hg).2 x hxc) ((hg.2 x hxc).2.1 (fun i => derivProj i u x))
    (mul_nonneg hl.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (density_pos hg hl hxc).le).trans ?_
  apply le_of_eq
  unfold quad integrand
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact mul_right_comm _ _ _

/-- Only scalar boundary regularity and the centered a priori bound remain. -/
theorem principal_of_boundary_estimate
    (regularity : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 2 < p → p < 4 → ∀ (B : Model p)
      (lam K : ℝ), 0 < lam → 0 < K → ∃ C : ℝ, 0 ≤ C ∧
      ∀ g, MetricBounds g lam K →
      ∀ (v : W 1 1 2) (f : Bulk 1 p) (h : Edge 1 B),
        Green g 0 (val v) (grad₁ v) f h →
        ∃ u : W 1 2 p, (∀ k, val u k =ᵐ[μ] val v k) ∧ Green g 0 (val u) (grad₂ u) f h ∧
          (Centered g (val u) → ‖u‖ ≤ C * dataSize f h)) :
    Specs.IndexGeometry.GEO12.Neumann.principal := by
  apply principal_of_scalar
  intro p _ hp ht B lam K hl hk
  have hp1 := lt_trans (by norm_num : (1:ℝ≥0∞) < 2) hp
  have hpfin := ne_of_lt (lt_of_lt_of_le ht le_top)
  obtain ⟨C,hC,reg⟩ := regularity p hp ht B lam K hl hk
  obtain ⟨D,hD,fwd⟩ := Forward.uniform_forward B hp1 hpfin hl hk 1
  refine ⟨max C D, hD.trans (le_max_right _ _), fun g hg => ?_⟩
  refine isomorphism_of_estimates hg hl hp.le hpfin (hC.trans (le_max_left _ _)) ?_ ?_ ?_
  · intro u
    obtain ⟨f,h,e,hb⟩ := fwd g hg u
    exact ⟨f,h,e,hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩
  · intro v f h e
    obtain ⟨u,hu,eu,_⟩ := reg g hg v f h e
    exact ⟨u,hu,eu⟩
  · intro u f h e hu
    choose a ha ea using energy_representative (g := g) hp.le u
    let v : W 1 1 2 := fun k => unHilbert (a k)
    have ev : Green g 0 (val v) (grad₁ v) f h := by
      intro k φ hφ
      have eu := e k φ hφ
      simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero] at eu ⊢
      exact (ea k φ).trans eu
    obtain ⟨w,hw,_,hb⟩ := reg g hg v f h ev
    have he : w = u := by
      funext k
      apply sobolev_underlying_injective ℝ 4 ball 2 p
      exact Lp.ext ((hw k).trans (ha k))
    subst w
    have hn : 0 ≤ dataSize f h := add_nonneg (norm_nonneg _)
      (Finset.sum_nonneg fun i _ => edge_nonneg h i)
    exact (hb hu).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn)

namespace Forward
attribute [local instance] H2.finiteBulk finiteEdge

private def radial (g : Cometric) (i : I) (x : X) :=
  x i * ((rootDet (params g x))⁻¹ * Real.sqrt (extQuad (params g x)))

private theorem radial_bounds (hl : 0 < lam) (hk : 0 ≤ K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ g, MetricBounds g lam K → ∀ i, Coeff (radial g i) D := by
  apply uniform_family (fun i : I => fun z => z.1 i *
    ((rootDet z)⁻¹ * Real.sqrt (extQuad z))) hk
  intro i z hz
  have he : ContDiffAt ℝ ∞ extQuad z := by unfold extQuad; fun_prop
  exact ContDiffAt.mul (by fun_prop) (((root_reg hl hz).inv
    (Real.sqrt_pos.mpr (det_positive hl hz)).ne').mul (he.sqrt (ext_pos hl hz).ne'))

private theorem trace_sum (hg : MetricBounds g lam K) (hl : 0 < lam)
    (hp : 1 < p) (ht : p ≠ ⊤) (T : S p →L[ℝ] Lp ℝ p σ) (hT : IsTrace T)
    (M N : I → S p →L[ℝ] S p)
    (hM : ∀ i v, base (M i v) =ᵐ[μ] fun x => edgeFactor g i x * base v x)
    (hN : ∀ i v, base (N i v) =ᵐ[μ] fun x => radial g i x * base v x)
    (v : S p) :
    ∑ i, T (M i (N i v)) = T v := by
  obtain ⟨hb,hc⟩ := ball_geometry
  have hd := C1Extension.smooth_density ℝ 4 ball hc.isC1Domain
    (hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure) p ht
  refine hd.induction (P := fun w : S p => ∑ i, T (M i (N i w)) = T w) ?_
    (isClosed_eq (continuous_finsetSum _ fun i _ =>
      T.continuous.comp ((M i).continuous.comp (N i).continuous)) T.continuous) v
  rintro w ⟨a,ha,hw⟩
  have tr := Support.Trace.restriction ℝ 4 ball hb hc p hp ht T hT
  have ht' (i : I) : T (M i (N i w)) =ᵐ[σ] fun x => (x i)^2 * a x := by
    apply tr _ _ (ContinuousOn.mul (by fun_prop) ha.continuous.continuousOn)
    refine (hM i _).trans ?_
    filter_upwards [hN i w,hw,bulk_support] with x hx hy hz
    rw [hx,show base w x = a x from hy]
    have hdet : 0 < rootDet (params g x) := Real.sqrt_pos.mpr (hg.det_pos hl hz)
    have hq : 0 < Real.sqrt (extQuad (params g x)) :=
      Real.sqrt_pos.mpr (ext_pos hl (param_mem hg ((norm_nonneg _).trans ((hg.2 x hz).2.2 0 0 0 (by decide))) hz))
    unfold edgeFactor radial
    field_simp
    rfl
  apply Lp.ext
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => T (M i (N i w))),
    ae_all_iff.mpr ht', tr w a ha.continuous.continuousOn hw,
    surfaceMeasure_ae_frontier ball] with x hx hi hy hz
  rw [hx,Finset.sum_apply,hy]
  simp_rw [hi, ← Finset.sum_mul,Upgrade.Bulk.sphere hz,one_mul]

theorem flux_extension (B : Model p) (hp : 1 < p) (ht : p ≠ ⊤)
    (hl : 0 < lam) (hk : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g, MetricBounds g lam K → ∀ h : Datum B,
      ∃ V : I → S p, (∀ i, ‖V i‖ ≤ C * B.toBoundaryModel.dataNorm _ h) ∧
        ∀ φ, Smooth φ →
          (∫ x, area g x * h.val x * φ x ∂σ) =
          (∑ i, ∫ x, base (V i) x * partialTest φ i x ∂μ) +
            ∑ i, ∫ x, der (V i) i x * φ x ∂μ := by
  obtain ⟨hb,hc⟩ := ball_geometry
  obtain ⟨_,T,hT,_⟩ := Support.Trace.first ℝ 4 ball hb hc p hp ht
  obtain ⟨L,E,hL,_,_,hbnd,hinv⟩ := domain_right_inverse ℝ 4 ball hb hc.isC1Domain p hp ht B.toBoundaryModel
  obtain ⟨D,hD,hbounds⟩ := uniform_bounds hl hk
  obtain ⟨A,hA,ha⟩ := radial_bounds hl hk
  refine ⟨count * (2 * A) * L, by unfold count; positivity, fun g hg h => ?_⟩
  choose N hN hn using fun i => (ha g hg i).multiplier hA ht
  choose M hM hm using fun i => (Bounds.edge (hbounds g hg) i).multiplier hD ht
  let V := fun i => N i (E h)
  refine ⟨V, fun i => (hn i _).trans ?_, fun φ hφ => ?_⟩
  · rw [mul_assoc (count * _)]
    exact mul_le_mul_of_nonneg_left (hbnd h) (by unfold count; positivity)
  have he : ∑ i, T (M i (V i)) = h.val :=
    (trace_sum hg hl hp ht T hT M N hM hN (E h)).trans (hinv T hT h)
  have hpair : ContinuousOn (fun x => area g x * φ x) closedBall :=
    (area_cont hg hl).mul (cont hφ)
  have hsum : (∫ x, area g x * h.val x * φ x ∂σ) =
      ∑ i, ∫ x, T (M i (V i)) x * (area g x * φ x) ∂σ := by
    rw [← pair_sum edge_support hpair (fun i => T (M i (V i))), he]
    apply integral_congr_ae
    filter_upwards with x
    rw [mul_comm (area g x), mul_assoc]
  refine hsum.trans ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    (parts hg hl hp ht T hT i _ (Bounds.edge (hbounds g hg) i).cont (edgeFactor_spec hg hl i)
      (M i) (hM i) hφ (V i)).symm

def forcing (b : Lp ℝ p μ) (V : I → S p) (φ : X → ℝ) :=
  (∫ x, b x * φ x ∂μ) + ∑ i, ∫ x, base (V i) x * partialTest φ i x ∂μ

theorem represent_data (B : Model p) (hp : 1 < p) (ht : p ≠ ⊤)
    (hl : 0 < lam) (hk : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g, MetricBounds g lam K →
      ∀ (f : Bulk r p) (h : Edge r B) (k : Fin r),
      ∃ (b : Lp ℝ p μ) (V : I → S p), ‖b‖ ≤ C * dataSize f h ∧
        (∀ i, ‖V i‖ ≤ C * dataSize f h) ∧ ∀ φ, Smooth φ →
        (∫ x, density g x * f k x * φ x ∂μ) + (∫ x, area g x * (h k).val x * φ x ∂σ) =
          forcing b V φ := by
  obtain ⟨A,D,_,hd,hw⟩ := density_bounds hl hk
  obtain ⟨L,hL,he⟩ := flux_extension B hp ht hl hk
  refine ⟨D + 4*L, by positivity, fun g hg f h k => ?_⟩
  obtain ⟨V,hv,hev⟩ := he g hg (h k)
  obtain ⟨w,hw',hn⟩ := (hw g hg).1.bulk (f k)
  have hf : ‖f k‖ ≤ dataSize f h := (norm_le_pi_norm f k).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => edge_nonneg h i))
  have hpos := (norm_nonneg _).trans hf
  have hv' (i : I) : ‖V i‖ ≤ L * dataSize f h :=
    (hv i).trans (mul_le_mul_of_nonneg_left
      ((Finset.single_le_sum (fun j _ => edge_nonneg h j) (Finset.mem_univ k)).trans
        (le_add_of_nonneg_left (norm_nonneg f))) hL)
  let z := fun i => der (V i) i
  refine ⟨w + ∑ i, z i,V,?_,fun i => (hv' i).trans
    (mul_le_mul_of_nonneg_right (by linarith) hpos),fun φ hφ => ?_⟩
  · refine (norm_add_le _ _).trans ?_
    rw [add_mul,mul_assoc 4]
    exact add_le_add (hn.trans (mul_le_mul_of_nonneg_left hf hd))
      (four_sum z fun i => (PiLp.norm_apply_le (V i).val _).trans (hv' i))
  have hc := (pair_cont (p := p) bulk_support (cont hφ)).2
  have hadd : (∫ x, (w + ∑ i, z i : Lp ℝ p μ) x * φ x ∂μ) =
      (∫ x, density g x * f k x * φ x ∂μ) + ∑ i, ∫ x, z i x * φ x ∂μ := by
    rw [← pair_sum bulk_support (cont hφ) z]
    have hwi := (hc w).congr (g := fun x => density g x * f k x * φ x)
      (hw'.mono fun x hx => congrArg (· * φ x) hx)
    rw [← integral_add hwi (hc _)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add w (∑ i, z i), hw'] with x hx hy
    rw [hx,Pi.add_apply,hy,add_mul]
  unfold forcing
  rw [hev φ hφ,hadd]
  unfold z
  ring

private theorem test_pair {f : Lp ℝ p μ} {b v : L2Ball} {φ : X → ℝ}
    (hb : b =ᵐ[μ] f) (hv : v =ᵐ[μ] φ) :
    ⟪b,v⟫ = ∫ x, f x * φ x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hb,hv] with x hx hy
  rw [Real.inner_apply,hx,hy]

/-- The natural variational equation holds for all energy tests, including
ones with nonzero trace. The right hand side uses L² representatives. -/
theorem energy_tests (hg : MetricBounds g lam K) (hl : 0 < lam)
    {u : EnergySpace} {b : Lp ℝ p μ} {V : I → S p}
    {a : L2Ball} {w : I → L2Ball}
    (ha : a =ᵐ[μ] b) (hw : ∀ i, w i =ᵐ[μ] base (V i))
    (he : ∀ φ, Smooth φ → testedEnergy g u φ = forcing b V φ)
    (v : EnergySpace) :
    Integrable (integrand g u v) μ ∧
      (∫ x, integrand g u v x ∂μ) = ⟪a,valueProj v⟫ + ∑ i, ⟪w i,derivProj i v⟫ := by
  obtain ⟨A,hA⟩ := dirichlet_form hg hl
  let F := (innerSL ℝ a).comp valueProj
  let G := fun i => (innerSL ℝ (w i)).comp (derivProj i)
  have eq (v : EnergySpace) : A u v = ⟪a,valueProj v⟫ + ∑ i, ⟪w i,derivProj i v⟫ := by
    have hz : (A u - (F + ∑ i, G i)) v = 0 := by
      refine tests_separate _ ?_ _
      intro φ hφ
      obtain ⟨t,ht',hd⟩ := test_jet hφ
      refine ⟨t,ht',?_⟩
      have et : A u t = testedEnergy g u φ := by
        rw [(hA u t).2]
        apply integral_congr_ae
        filter_upwards [ae_all_iff.mpr hd] with x hx
        simp only [integrand,hx]
      rw [ContinuousLinearMap.sub_apply,sub_eq_zero,et,he φ hφ,
        ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply]
      exact congrArg₂ (· + ·) (test_pair ha ht').symm
        (Finset.sum_congr rfl fun i _ => (test_pair (hw i) (hd i)).symm)
    rw [ContinuousLinearMap.sub_apply,sub_eq_zero,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sum_apply] at hz
    exact hz
  exact ⟨(hA u v).1, (hA u v).2.symm.trans (eq v)⟩

/-- Integral version with the original data. -/
theorem weak_test (hg : MetricBounds g lam K) (hl : 0 < lam)
    (hp : 2 ≤ p) (ht : p ≠ ⊤)
    {u : EnergySpace} {b : Lp ℝ p μ} {V : I → S p}
    (he : ∀ φ, Smooth φ → testedEnergy g u φ = forcing b V φ)
    (v : EnergySpace) :
    (∫ x, integrand g u v x ∂μ) = (∫ x, b x * valueProj v x ∂μ) +
      ∑ i, ∫ x, base (V i) x * derivProj i v x ∂μ := by
  obtain ⟨_,_,hlo⟩ := lower_l2 hp ht
  obtain ⟨a,ha,_⟩ := hlo b
  choose w hw _ using fun i => hlo (base (V i))
  rw [(energy_tests hg hl ha hw he v).2]
  exact congrArg₂ (· + ·) (test_pair ha (EventuallyEq.refl _ _))
    (Finset.sum_congr rfl fun i _ => test_pair (hw i) (EventuallyEq.refl _ _))

set_option maxHeartbeats 800000 in
theorem variational_bound (hp : 2 ≤ p) (ht : p ≠ ⊤)
    (hl : 0 < lam) (hk : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g, MetricBounds g lam K →
      ∀ (u : EnergySpace) (b : Lp ℝ p μ) (V : I → S p) (R : ℝ),
      ‖b‖ ≤ R → (∀ i, ‖V i‖ ≤ R) →
      (∀ φ, Smooth φ → testedEnergy g u φ = forcing b V φ) →
      (∫ x, density g x * valueProj u x ∂μ) = 0 → ‖u‖ ≤ C * R := by
  obtain ⟨L,hL,hlo⟩ := lower_l2 hp ht
  obtain ⟨δ,hδ,hco⟩ := uniform_centered_coercivity hl hk
  refine ⟨5*L/δ, by positivity,fun g hg u b V R hb hv he hm => ?_⟩
  have hR := (norm_nonneg _).trans hb
  obtain ⟨a,ha,han⟩ := hlo b
  choose w hw hwn using fun i => hlo (base (V i))
  have bound (z : L2Ball) (α : DerivativeIndex 4 1) (hz : ‖z‖ ≤ L * R) :
      ⟪z,jetProjection α u⟫ ≤ L * R * ‖u‖ :=
    (real_inner_le_norm _ _).trans
      (mul_le_mul hz (PiLp.norm_apply_le u.val α) (norm_nonneg _) (by positivity))
  have hs : (∑ i, ⟪w i,derivProj i u⟫) ≤ 4 * (L * R * ‖u‖) := by
    refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => bound (w i)
      (ExpandedFA.Sobolev.coordinateIndex i) ((hwn i).trans (mul_le_mul_of_nonneg_left
        ((PiLp.norm_apply_le (V i).val _).trans (hv i)) hL))).trans ?_
    simp [I]
  obtain ⟨hi,eq⟩ := energy_tests hg hl ha hw he u
  have h := hco g hg u hm hi
  rw [eq] at h
  have hfin := h.trans (add_le_add (bound a (zeroIndex 4 1)
    (han.trans (mul_le_mul_of_nonneg_left hb hL))) hs)
  by_cases hu : u = 0
  · rw [hu,norm_zero]
    positivity
  rw [div_mul_eq_mul_div,le_div_iff₀ hδ]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hu)
  nlinarith
end Forward

open Forward
/-- Reduction to a localizable scalar variational estimate, with no trace data
and no normalization required of the weak solution. -/
theorem principal_of_variational_estimate
    (regularity : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 2 < p → p < 4 →
      ∀ (lam K : ℝ), 0 < lam → 0 < K → ∃ C : ℝ, 0 ≤ C ∧
      ∀ g, MetricBounds g lam K →
      ∀ (v : EnergySpace) (b : Lp ℝ p μ) (V : I → S p) (R : ℝ),
        ‖b‖ ≤ R → (∀ i, ‖V i‖ ≤ R) →
        (∀ φ, Smooth φ → testedEnergy g v φ = forcing b V φ) →
        ∃ u : SobolevSpace ℝ 4 ball 2 p, u.val (zeroIndex 4 2) =ᵐ[μ] valueProj v ∧
          ‖u‖ ≤ C * (R + ‖v‖)) :
    Specs.IndexGeometry.GEO12.Neumann.principal := by
  apply principal_of_boundary_estimate
  intro p _ hp ht B lam K hl hk
  have hp1 := lt_trans (by norm_num : (1:ℝ≥0∞) < 2) hp
  have hpfin := ne_of_lt (lt_of_lt_of_le ht le_top)
  obtain ⟨C,hC,reg⟩ := regularity p hp ht lam K hl hk
  obtain ⟨D,hD,rep⟩ := represent_data (r := 1) B hp1 hpfin hl hk.le
  obtain ⟨L,hL,bnd⟩ := variational_bound hp.le hpfin hl hk.le
  refine ⟨C * (D + L*D), by positivity, fun g hg v f h e => ?_⟩
  choose b V hb hv he using rep g hg f h
  let w := fun k => sobolevToHilbert ℝ 4 ball 1 (v k)
  have hw (k : Fin 1) (φ : X → ℝ) (hφ : Smooth φ) :
      testedEnergy g (w k) φ = forcing (b k) (V k) φ := by
    have eq := e k φ hφ
    simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero] at eq
    exact eq.trans (he k φ hφ)
  choose u hu hn using fun k => reg g hg (w k) (b k) (V k) _ (hb k) (hv k) (hw k)
  refine ⟨u, hu, ?_, fun hc => ?_⟩
  · intro k φ hφ
    obtain ⟨a,ha,ea⟩ := energy_representative (g := g) hp.le u k
    have heq : a = w k := by
      apply (sobolevToHilbert ℝ 4 ball 1).symm.injective
      apply sobolev_underlying_injective ℝ 4 ball 1 2
      exact Lp.ext (ha.trans (hu k))
    simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero]
    rw [heq] at ea
    exact (ea φ).symm.trans ((hw k φ hφ).trans (he k φ hφ).symm)
  · have hpos : 0 ≤ dataSize f h := add_nonneg (norm_nonneg _)
      (Finset.sum_nonneg fun i _ => edge_nonneg h i)
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro k
    have hm : (∫ x, density g x * valueProj (w k) x ∂μ) = 0 := by
      refine Eq.trans (integral_congr_ae ?_) (hc k)
      filter_upwards [hu k] with x hx
      exact congrArg (density g x * ·) hx.symm
    have hle := bnd g hg _ _ _ _ (hb k) (hv k) (hw k) hm
    refine (hn k).trans ?_
    rw [mul_assoc C,add_mul,mul_assoc L]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hle) hC

/-- The zero-drift Neumann isomorphism on the four-ball, with the same
uniform inverse bound for differences having equal boundary data. -/
theorem principal : Specs.IndexGeometry.GEO12.Neumann.principal := by
  apply principal_of_variational_estimate
  intro p _ hp ht lam K hl hk
  obtain ⟨A,hA,h₂⟩ := variationalH2 p hp ht lam K hl hk
  obtain ⟨D,hD,hpReg⟩ := upgrade p hp ht lam K hl hk
  refine ⟨D * (1 + A), by positivity, ?_⟩
  intro g hg v b V R hb hV he
  have eq := Forward.weak_test hg hl hp.le (ht.trans_le le_top).ne he
  obtain ⟨z,hz,hzNorm⟩ := h₂ g hg v b V R hb hV eq
  obtain ⟨u,hu,huNorm⟩ := hpReg g hg v b V R hb hV eq z hz
  refine ⟨u,hu,huNorm.trans ?_⟩
  rw [mul_assoc D, add_mul, one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hzNorm) hD

end IndexGeometry.GEO12.Neumann
