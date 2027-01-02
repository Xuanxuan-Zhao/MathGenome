import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Sobolev.RellichEmbeddings
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.GreenFormulas
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.InteriorLp
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.NeumannCharts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.NeumannChartVolume
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.NeumannChartFlux
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Sobolev.FourierHilbertScale
import MathGenome.Internal.LinearPDE.P201.Elliptic.WholeSpaceW2p
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Topology.MetricSpace.Contracting
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.NeumannUpgrade
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Trace
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Sobolev.HigherSobolevEmbeddings

noncomputable section
open MeasureTheory Set ExpandedFA.Sobolev ExpandedFA.Sobolev.Higher
open Specs.ExpandedFA.Sobolev.WeakDerivativeSpaces
open scoped ENNReal NNReal
namespace IndexGeometry.GEO12.Neumann.Upgrade

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem firstInclusion (hp : p < 4) : LpInclusion ℝ ball 1 2 p := by
  obtain ⟨hb,hc⟩ := Support.Trace.geometry 4 (0 : X) 1 one_pos
  have he := c1_extension_domains ℝ 4 ball hc.isC1Domain
    (hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure)
  have h4 : LpInclusion ℝ ball 1 2 4 := by
    have : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
    have h := firstOrder_subcritical he 2 (by norm_num) (by norm_num)
    have e : Subcritical.criticalExponent 4 2 = 4 := by
      unfold Subcritical.criticalExponent
      apply NNReal.eq
      rw [NNReal.coe_div, NNReal.coe_sub (by norm_num)]
      norm_num
    simpa [e] using h
  have ht := ne_of_lt (lt_of_lt_of_le hp le_top)
  have hq : 1 ≤ p.toNNReal := by
    simpa using ENNReal.toNNReal_mono ht (show 1 ≤ p from Fact.out)
  simpa only [ENNReal.coe_toNNReal ht] using
    lpInclusion_lowerTarget p.toNNReal hq (by rw [ENNReal.coe_toNNReal ht]; exact hp.le : (p.toNNReal : ℝ≥0∞) ≤ 4) hb h4

theorem lowOrder (hp : p < 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : SpaceValue ℝ 4 ball 2 2,
      ∀ α : DerivativeIndex 4 2, (∑ i, natIndex α i) ≤ 1 →
        MemLp (z.val α) p μ ∧ (eLpNorm (z.val α) p μ).toReal ≤ C * ‖z‖ := by
  obtain ⟨C,hC⟩ := firstInclusion hp
  refine ⟨C, C.2, fun z α hα => ?_⟩
  have h : (∑ i, natIndex α i) + 1 ≤ 2 := by omega
  have e : shiftIndex (natIndex α) h (zeroIndex 4 1) = α := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    simp [shiftIndex,natIndex,zeroIndex]
  obtain ⟨hm,hn⟩ := hC (derivativeReduction (natIndex α) h z)
  rw [derivativeReduction_val,e] at hm hn
  refine ⟨hm, ?_⟩
  have ht := ENNReal.toReal_mono (by finiteness) hn
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal (norm_nonneg _)] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (derivativeReduction_norm_le _ h z) C.2)

/-- Only the top order components need a boundary estimate. -/
theorem rebuild (hp : p < 4) (B : ℝ) (hB : 0 ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (z : SpaceValue ℝ 4 ball 2 2) (T : ℝ), ‖z‖ ≤ T →
      (∀ α : DerivativeIndex 4 2, (∑ i, natIndex α i) = 2 →
        MemLp (z.val α) p μ ∧ (eLpNorm (z.val α) p μ).toReal ≤ B * T) →
      ∃ u : SpaceValue ℝ 4 ball 2 p, (∀ α, u.val α =ᵐ[μ] z.val α) ∧ ‖u‖ ≤ D * T := by
  obtain ⟨C,hC,hlo⟩ := lowOrder hp
  refine ⟨(Fintype.card (DerivativeIndex 4 2) : ℝ) * (C+B), by positivity, ?_⟩
  intro z T hT hhi
  have ht := (norm_nonneg z).trans hT
  have hall (α : DerivativeIndex 4 2) :
      MemLp (z.val α) p μ ∧ (eLpNorm (z.val α) p μ).toReal ≤ (C+B) * T := by
    by_cases ha : (∑ i, natIndex α i) ≤ 1
    · obtain ⟨hm,hn⟩ := hlo z α ha
      exact ⟨hm, hn.trans (mul_le_mul (le_add_of_nonneg_right hB) hT (norm_nonneg _) (by positivity))⟩
    · have hd : (∑ i, natIndex α i) ≤ 2 := α.property
      obtain ⟨hm,hn⟩ := hhi α (by omega)
      exact ⟨hm, hn.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) ht)⟩
  let u := changeExponent z (fun α => (hall α).1)
  have hu : ∀ α, u.val α =ᵐ[μ] z.val α := changeExponent_coe z _
  refine ⟨u, hu, ?_⟩
  rw [sobolev_norm_formula]
  calc
    ∑ α, ‖u.val α‖ ≤ ∑ _α : DerivativeIndex 4 2, (C+B)*T := by
      apply Finset.sum_le_sum
      intro α _
      rw [Lp.norm_def, eLpNorm_congr_ae (hu α)]
      exact (hall α).2
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

structure Problem (p : ℝ≥0∞) [Fact (1 ≤ p)] (lam K : ℝ) where
  g : Cometric
  hg : MetricBounds g lam K
  v : ↥(hilbertDerivativeGraph ℝ ball 1)
  b : Lp ℝ p μ
  V : I → SpaceValue ℝ 4 ball 1 p
  R : ℝ
  hb : ‖b‖ ≤ R
  hV : ∀ i, ‖V i‖ ≤ R
  weak : ∀ t : ↥(hilbertDerivativeGraph ℝ ball 1),
    (∫ x, density g x * (∑ i, ∑ j, g i j x * v.val (_root_.ExpandedFA.Sobolev.coordinateIndex j) x *
      t.val (_root_.ExpandedFA.Sobolev.coordinateIndex i) x) ∂μ) =
    (∫ x, b x * t.val (zeroIndex 4 1) x ∂μ) +
    ∑ i, ∫ x, (V i).val (zeroIndex 4 1) x * t.val (_root_.ExpandedFA.Sobolev.coordinateIndex i) x ∂μ
  z : SpaceValue ℝ 4 ball 2 2
  hz : z.val (zeroIndex 4 2) =ᵐ[μ] v.val (zeroIndex 4 1)

variable {lam K : ℝ}

def Problem.size (w : Problem p lam K) := w.R + ‖w.v‖ + ‖w.z‖

theorem Problem.le_size (w : Problem p lam K) : ‖w.z‖ ≤ w.size :=
  le_add_of_nonneg_left (add_nonneg ((norm_nonneg _).trans w.hb) (norm_nonneg _))

theorem Problem.size_nonneg (w : Problem p lam K) : 0 ≤ w.size :=
  (norm_nonneg _).trans w.le_size

theorem Problem.data_le_size (w : Problem p lam K) : w.R ≤ w.size :=
  (le_add_of_nonneg_right (norm_nonneg w.v)).trans (le_add_of_nonneg_right (norm_nonneg w.z))

def LocalEstimate (p : ℝ≥0∞) [Fact (1 ≤ p)] (lam K : ℝ) (x : X) : Prop :=
  ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ w : Problem p lam K, ∀ α : DerivativeIndex 4 2, (∑ i, natIndex α i) = 2 →
      eLpNorm (w.z.val α) p (μ.restrict U) ≤ ENNReal.ofReal (C * w.size)

theorem globalHessian (loc : ∀ x : ↥closedBall, LocalEstimate p lam K x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Problem p lam K,
      ∀ α : DerivativeIndex 4 2, (∑ i, natIndex α i) = 2 →
        MemLp (w.z.val α) p μ ∧ (eLpNorm (w.z.val α) p μ).toReal ≤ C * w.size := by
  classical
  unfold LocalEstimate at loc
  choose U ho hx C hc h using loc
  have hcomp : IsCompact closedBall :=
    (Support.Trace.geometry 4 (0 : X) 1 one_pos).1.isCompact_closure
  obtain ⟨s,hs⟩ := hcomp.elim_finite_subcover U ho
    (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,hx _⟩)
  refine ⟨∑ i ∈ s, C i, Finset.sum_nonneg (fun i _ => hc i), ?_⟩
  intro w α ha
  let f := w.z.val α
  let F := fun i => (U i).indicator (fun y => ‖f y‖)
  have hm : AEStronglyMeasurable f μ := (Lp.memLp f).aestronglyMeasurable
  have hw := w.size_nonneg
  have hn : eLpNorm f p μ ≤ ENNReal.ofReal ((∑ i ∈ s, C i) * w.size) := by
    rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hc i) hw)]
    refine le_trans (b := eLpNorm (∑ i ∈ s, F i) p μ) (eLpNorm_mono_ae_real hm ?_)
      ((eLpNorm_sum_le Fact.out).trans (Finset.sum_le_sum ?_))
    · filter_upwards [ae_restrict_mem ball.isOpen.measurableSet] with y hy
      obtain ⟨i,hi,hiy⟩ := mem_iUnion₂.mp (hs (subset_closure hy))
      rw [Finset.sum_apply]
      apply le_trans _ (Finset.single_le_sum (f := fun j => F j y)
        (fun j _ => indicator_nonneg (fun _ _ => norm_nonneg _) _) hi)
      exact (indicator_of_mem hiy (fun y => ‖f y‖)).symm.le
    · intro i _
      unfold F
      rw [eLpNorm_indicator_eq_eLpNorm_restrict (ho i).measurableSet.nullMeasurableSet,
        eLpNorm_norm f hm.restrict]
      exact h i w α ha
  refine ⟨hn.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hn).trans
    (ENNReal.toReal_ofReal (mul_nonneg (Finset.sum_nonneg (fun i _ => hc i)) hw)).le

theorem of_local
    (loc : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 2 < p → p < 4 →
      ∀ lam K : ℝ, 0 < lam → 0 < K → ∀ x : ↥closedBall, LocalEstimate p lam K x) :
    Specs.IndexGeometry.GEO12.Neumann.upgrade := by
  intro p _ hp ht lam K hl hk
  obtain ⟨C,hC,hh⟩ := globalHessian (loc p hp ht lam K hl hk)
  obtain ⟨D,hD,hd⟩ := rebuild ht C hC
  refine ⟨D,hD,?_⟩
  intro g hg v b V R hb hV weak z hz
  let w : Problem p lam K := ⟨g,hg,v,b,V,R,hb,hV,weak,z,hz⟩
  obtain ⟨u,hu,hn⟩ := hd z w.size w.le_size (hh w)
  exact ⟨u,(hu _).trans hz,hn⟩

end IndexGeometry.GEO12.Neumann.Upgrade

namespace IndexGeometry.GEO12.Neumann.Upgrade.Flat
open P102.U2.CZLpData Filter

abbrev L (q : ℝ≥0∞) := P102.U2.CZLpData.Space 4 q
abbrev Riesz := fun i : I => P102.U3.Riesz.rieszL2 i
abbrev ErrorField := I × I → L ∞
variable {q : ℝ≥0∞} [Fact (1 ≤ q)]

def perturb (R : I → L q →L[ℂ] L q) (e : ErrorField) : L q →L[ℂ] L q :=
  ∑ k : I × I, (((ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ q q) (e k)).comp
    ((R k.1).comp (R k.2))

theorem perturb_apply (R : I → L q →L[ℂ] L q) (e : ErrorField) (u : L q) :
    perturb R e u = ∑ k : I × I, (e k • R k.1 (R k.2 u) : L q) := by
  unfold perturb
  rw [ContinuousLinearMap.sum_apply]
  rfl

def factor (R : I → L q →L[ℂ] L q) : ℝ := ∑ k : I × I, ‖R k.1‖ * ‖R k.2‖

theorem factor_nonneg (R : I → L q →L[ℂ] L q) : 0 ≤ factor R :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem small (R : I → L q →L[ℂ] L q) (e : ErrorField) {δ : ℝ} (hd : 0 ≤ δ)
    (he : ∀ k, ‖e k‖ ≤ δ) : ‖perturb R e‖ ≤ δ * factor R := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hd (factor_nonneg R))
  intro u
  rw [perturb_apply, factor, Finset.mul_sum, Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro k _
  apply (Lp.norm_smul_le _ _).trans
  rw [mul_assoc δ, mul_assoc]
  exact mul_le_mul (he k) (((R k.1).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((R k.2).le_opNorm _) (norm_nonneg _))) (norm_nonneg _) hd

variable {a : Exponent} {R : I → StrongOperator 4 a}

theorem agree (hR : ∀ i, Agrees (Riesz i) a (R i)) (i : I)
    {x : L 2} {y : L a.val} (h : x =ᵐ[volume] y) :
    Riesz i x =ᵐ[volume] R i y := by
  have hy := (Lp.memLp y).ae_eq h.symm
  have he := hR i x hy (Lp.memLp x)
  rw [Lp.toLp_coeFn, show hy.toLp x = y from Lp.ext (hy.coeFn_toLp.trans h)] at he
  exact he.symm

theorem compatible (hR : ∀ i, Agrees (Riesz i) a (R i)) (e : ErrorField)
    {x : L 2} {y : L a.val} (h : x =ᵐ[volume] y) :
    perturb Riesz e x =ᵐ[volume] perturb R e y := by
  rw [perturb_apply, perturb_apply]
  refine (Lp.coeFn_finsetSum _ _).trans (EventuallyEq.trans ?_ (Lp.coeFn_finsetSum _ _).symm)
  apply eventuallyEq_sum
  intro k _
  refine (Lp.coeFn_lpSMul _ _).trans (EventuallyEq.trans ?_ (Lp.coeFn_lpSMul _ _).symm)
  filter_upwards [agree hR k.1 (agree hR k.2 h)] with t ht
  exact congrArg (fun z : ℂ => (e k) t * z) ht

theorem iteration (P : L q →L[ℂ] L q) (hP : ‖P‖ ≤ 1/2) (g : L q) :
    ContractingWith ‖P‖₊ (fun u => g + P u) := by
  constructor
  · change ‖P‖ < (1 : ℝ)
    linarith
  · apply LipschitzWith.of_dist_le_mul
    intro u v
    simpa only [dist_add_left] using P.lipschitzWith.dist_le_mul u v

/-- Perturb the identity by a small measurable principal error. The equation
is assumed only in L². Compatibility of the Riesz transforms and convergence
in measure identify the two fixed points even on infinite volume. -/
theorem gain (a : Exponent) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e : ErrorField, (∀ k, ‖e k‖ ≤ δ) →
    ∀ (x b : L 2) (g : L a.val), b =ᵐ[volume] g →
      x = b + perturb Riesz e x →
      ∃ y : L a.val, x =ᵐ[volume] y ∧ ‖y‖ ≤ 2 * ‖g‖ := by
  obtain ⟨R,hR⟩ := P201.Elliptic.WholeSpaceW2p.rieszLp_exists (n := 4) (by decide) a
  let M := factor Riesz + factor R + 1
  have h1 := factor_nonneg Riesz
  have h2 := factor_nonneg R
  have hm : 0 < M := by unfold M; positivity
  let δ := (2*M)⁻¹
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ, hd, ?_⟩
  intro e he x b g hb hx
  have bound (t : ℝ) (ht : t ≤ M) : δ * t ≤ 1/2 := by
    unfold δ
    rw [← div_eq_inv_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hp := (small Riesz e hd.le he).trans (bound _ (by unfold M; linarith))
  have hq := (small R e hd.le he).trans (bound _ (by unfold M; linarith))
  let F := fun u => b + perturb Riesz e u
  let G := fun u => g + perturb R e u
  have hf := iteration _ hp b
  have hg := iteration _ hq g
  let y := hg.fixedPoint G
  have hy : g + perturb R e y = y := hg.fixedPoint_isFixedPt
  refine ⟨y, ?_, ?_⟩
  · have hx' : Tendsto (fun n : ℕ => F^[n] b) atTop (nhds x) := by
      rw [hf.fixedPoint_unique (show Function.IsFixedPt F x from hx.symm)]
      exact hf.tendsto_iterate_fixedPoint b
    have hy' : Tendsto (fun n : ℕ => G^[n] g) atTop (nhds y) := hg.tendsto_iterate_fixedPoint g
    have heq (n : ℕ) : F^[n] b =ᵐ[volume] G^[n] g := by
      induction n with
      | zero => exact hb
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact (Lp.coeFn_add _ _).trans ((hb.add (compatible hR e ih)).trans (Lp.coeFn_add _ _).symm)
    exact tendstoInMeasure_ae_unique ((tendstoInMeasure_of_tendsto_Lp hx').congr_left heq)
      (tendstoInMeasure_of_tendsto_Lp hy')
  · have h := norm_add_le g (perturb R e y)
    rw [hy] at h
    linarith [(perturb R e).le_opNorm y, mul_le_mul_of_nonneg_right hq (norm_nonneg y)]


/-- The L² graph can be given by approximation of the negative Laplacian and
the Hessian in Schwartz space. No Lᵖ convergence of the approximants is needed. -/
theorem graph_limit (x : L 2) (H : I → I → L 2)
    (u : ℕ → SchwartzMap (P201.Space 4) ℂ)
    (hx : Tendsto (fun n => (P201Specs.Elliptic.WholeSpaceW2p.negativeLaplacianSchwartz
      (u n)).toLp 2) atTop (nhds x))
    (hH : ∀ i j, Tendsto (fun n => (P201Specs.Elliptic.WholeSpaceW2p.schwartzHessian
      (u n) i j).toLp 2) atTop (nhds (H i j))) :
    ∀ i j, H i j = Riesz i (Riesz j x) := by
  intro i j
  apply tendsto_nhds_unique (hH i j)
  have h := ((Riesz i).continuous.tendsto (Riesz j x)).comp
    (((Riesz j).continuous.tendsto x).comp hx)
  exact h.congr ( fun n =>
    P201.Elliptic.WholeSpaceW2p.l2Representation 4 (by decide) (u n) i j)

set_option maxHeartbeats 800000 in
theorem hessian_gain (a : Exponent) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ e : ErrorField, (∀ k, ‖e k‖ ≤ δ) →
    ∀ (x b : L 2) (g : L a.val), b =ᵐ[volume] g →
      x = b + perturb Riesz e x →
      ∀ i j, ∃ h : L a.val, Riesz i (Riesz j x) =ᵐ[volume] h ∧ ‖h‖ ≤ C * ‖g‖ := by
  obtain ⟨δ,hd,hgain⟩ := gain a
  obtain ⟨R,hR⟩ := P201.Elliptic.WholeSpaceW2p.rieszLp_exists (n := 4) (by decide) a
  refine ⟨δ, (‖R‖ * ‖R‖) * 2, hd, by positivity, ?_⟩
  intro e he x b g hb hx i j
  obtain ⟨y,hy,hn⟩ := hgain e he x b g hb hx
  refine ⟨R i (R j y), agree (a := a) (R := R) hR i (agree (a := a) (R := R) hR j hy), ?_⟩
  calc
    _ ≤ ‖R i‖ * ‖R j (y)‖ := (R i).le_opNorm _
    _ ≤ ‖R‖ * (‖R‖ * (2 * ‖g‖)) := by
      exact mul_le_mul (norm_le_pi_norm R i)
        (((R j).le_opNorm y).trans (mul_le_mul (norm_le_pi_norm R j) hn
          (norm_nonneg _) (norm_nonneg _))) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp only [mul_assoc]

end IndexGeometry.GEO12.Neumann.Upgrade.Flat

namespace IndexGeometry.GEO12.Neumann.Upgrade
open ExpandedFA.PartIV.SecondTraceFlat
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {lam K : ℝ}

/-- Equality of the underlying functions identifies the whole first jet. -/
theorem Problem.firstJet (w : Problem p lam K) :
    (sobolevToHilbert ℝ 4 ball 1).symm w.v = orderOnePart w.z := by
  apply sobolev_underlying_injective ℝ 4 ball 1 2
  dsimp only
  rw [orderOnePart_apply, orderOneToTwo_zero]
  exact Lp.ext w.hz.symm

theorem Problem.gradient (w : Problem p lam K) (i : I) :
    w.v.val (_root_.ExpandedFA.Sobolev.coordinateIndex i) = w.z.val (normalIndex i) := by
  have e := congrArg (fun t : SpaceValue ℝ 4 ball 1 2 =>
    t.val (_root_.ExpandedFA.Sobolev.coordinateIndex i)) w.firstJet
  have hi : orderOneToTwo (_root_.ExpandedFA.Sobolev.coordinateIndex i) = normalIndex i := by
    apply Subtype.ext
    funext j
    apply Fin.ext
    by_cases he : j = i <;>
      simp [orderOneToTwo, boundedIndex, natIndex, _root_.ExpandedFA.Sobolev.coordinateIndex,
        normalIndex, he]
  dsimp only at e
  rw [orderOnePart_apply, hi] at e
  exact e

end IndexGeometry.GEO12.Neumann.Upgrade

namespace IndexGeometry.GEO12.Neumann.Upgrade
open ExpandedFA.Distributions ExpandedFA.Sobolev.HalfSpace ExpandedFA.Sobolev.Lines
open ExpandedFA.PartIV.FractionalSobolev ExpandedFA.PartIV.SharpTraceBound
open ExpandedFA.PartIV.SecondTraceFlat

/-- Lift the normal derivative when the datum is supplied as a first-order
function on the half-space. This is the format of the transformed flux. -/
theorem liftNormal {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (ht : p ≠ ∞)
    (i : Fin (3+1)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (T : SpaceValue ℝ 4 (upper i) 1 p →L[ℝ]
        Lp ℝ p (volume : Measure (Transverse i))), CoordinateTraceCondition i T →
      ∀ u : SpaceValue ℝ 4 (upper i) 1 p,
        ∃ l : SpaceValue ℝ 4 (upper i) 2 p, ‖l‖ ≤ C * ‖u‖ ∧
          HasBoundaryJets i T l 0 (reindexedTrace i T u) := by
  have : Fact (p ≠ ∞) := ⟨ht⟩
  obtain ⟨A,ha,hA⟩ := sharp_trace_bound 3 p hp ht
  obtain ⟨B,hb,hB⟩ := bounded_jet_extension_clm 3 p hp ht
  obtain ⟨E,hE,_,hj⟩ := hB ℝ i
  refine ⟨B*A, mul_nonneg hb ha, ?_⟩
  intro T hT u
  obtain ⟨h,hn⟩ := (hA ℝ i).2 T hT u
  let k : FractionalSpace ℝ 3 (1 - 1 / p.toReal) p := ⟨_,h⟩
  refine ⟨E (0,k), (hE 0 k).trans ?_, ?_⟩
  · have hz : higherFractionalNorm (2 - 1 / p.toReal) p
        (0 : HigherFractionalSpace ℝ 3 (2 - 1 / p.toReal) p) = 0 := by
      change ‖(0 : HigherFractionalSpace ℝ 3 (2 - 1 / p.toReal) p)‖ = 0
      exact norm_zero
    rw [hz, zero_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left hn hb
  · have hz : wholeLp ((0 : HigherFractionalSpace ℝ 3 (2 - 1 / p.toReal) p).val.val
        (zeroIndex 3 1)) = (0 : Lp ℝ p (volume : Measure (Domain 3))) := wholeLp_zero
    have hh := hj T hT 0 k
    rw [hz] at hh
    exact hh

end IndexGeometry.GEO12.Neumann.Upgrade

open IndexGeometry.GEO12.Neumann.Localization (hidx)

namespace IndexGeometry.GEO12.Neumann.Upgrade.Reflection

open ExpandedFA.Distributions ExpandedFA.Sobolev.HalfSpace ExpandedFA.Sobolev.Lines
open ExpandedFA.PartIV.SecondTraceFlat ExpandedFA.PartIV.SecondTraceTransport
open ExpandedFA.PartIV.SharpTraceBound ExpandedFA.Sobolev.C1Extension
open TopologicalSpace
local notation "idx" => HalfSpace.coordinateIndex

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {i : Fin (3+1)}

abbrev Half (i : Fin (3+1)) (m : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)] :=
  SpaceValue ℝ 4 (upper i) m q
abbrev Full (m : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)] := SpaceValue ℝ 4 ⊤ m q
abbrev Tr (i : Fin (3+1)) (q : ℝ≥0∞) [Fact (1 ≤ q)] :=
  Half i 1 q →L[ℝ] Lp ℝ q (volume : Measure (Transverse i))

theorem oddEntry (f : DomainLp ℝ (upper i) p) (b : Bool) :
    zeroLp ⊤ f + zeroLp ⊤ f - reflectLp i b f = reflectLp i (!b) f := by
  apply Lp.ext
  simp only [Opens.coe_top, Measure.restrict_univ]
  have hz : zeroLp ⊤ f =ᵐ[volume] (upper i : Set X).indicator f := by
    simpa using (zeroLp_coe (Λ := ⊤) f)
  have hs := Lp.coeFn_sub (zeroLp ⊤ f + zeroLp ⊤ f) (reflectLp i b f)
  have ha := Lp.coeFn_add (zeroLp ⊤ f) (zeroLp ⊤ f)
  simp only [Opens.coe_top, Measure.restrict_univ] at hs ha
  filter_upwards [hs,ha,hz,reflectLp_coe i b f,reflectLp_coe i (!b) f] with x h1 h2 h3 h4 h5
  rw [h1,Pi.sub_apply,h2,Pi.add_apply,h3,h4,h5]
  cases b <;> simp only [reflection, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ite_false, ite_true] <;> abel

/-- Odd extension is twice the zero extension minus the even extension.
The zero trace is needed for the zero extension to be Sobolev. -/
theorem odd (hp : p ≠ ∞) (T : Tr i p) (hT : CoordinateTraceCondition i T)
    (u : Half i 1 p) (hu : reindexedTrace i T u = 0) :
    ∃ v : Full 1 p, ∀ α, v.val α = reflectLp i (!(normalParity i α)) (u.val α) := by
  have ht : T u = 0 := by
    apply (boundaryPullback i p).injective
    rw [map_zero]
    exact hu
  have he := Trace.hasSobolevZeroExtension_of_coordinate_trace_zero i hp T hT u ht
  have hz : Trace.zeroExtensionTuple u ∈ derivativeGraph ℝ ⊤ 1 p :=
    Trace.firstJet_zero_extension_mem_of_normal_limits i u _
      (fun α => by
        change zeroLp ⊤ (u.val α) =ᵐ[volume] _
        simpa using (zeroLp_coe (Λ := ⊤) (u.val α)))
      (Trace.normal_limits_of_hasSobolevZeroExtension i u he)
  let z : Full 1 p := ⟨_,hz⟩
  exact ⟨z + z - sobolevReflection weak_reflection i u, fun α => oddEntry (u.val α) _⟩

theorem index_one (j : I) : orderOneToTwo (idx j) = normalIndex j := by
  apply Subtype.ext
  funext k
  apply Fin.ext
  by_cases he : k = j <;>
    simp [orderOneToTwo, boundedIndex, natIndex, HalfSpace.coordinateIndex,
      normalIndex, he]

theorem assemble (v : Full 1 p) (w : I → Full 1 p)
    (hw : ∀ j, (w j).val (zeroIndex 4 1) = v.val (idx j)) :
    ∃ U : Full 2 p, orderOnePart U = v ∧ ∀ j, derivativePart j U = w j := by
  let U : Full 2 p := ⟨twoJet v w, twoJet_mem v w hw⟩
  have hv : orderOnePart U = v := by
    apply sobolev_underlying_injective ℝ 4 ⊤ 1 p
    dsimp only
    rw [orderOnePart_apply,orderOneToTwo_zero]
    exact twoJet_zero v w
  refine ⟨U,hv, fun j => ?_⟩
  apply sobolev_underlying_injective ℝ 4 ⊤ 1 p
  dsimp only
  rw [derivativePart_apply,derivativePartIndex_zero,hw,← hv,orderOnePart_apply,index_one]

def parity (i j k : I) : Bool :=
  if j = i then !(decide (k = i)) else decide (k = i)

/-- When the normal trace vanishes, even extension has a full second jet.
Each normal index changes the sign of the reflected Hessian component. -/
theorem evenSecond (hp : p ≠ ∞) (T : Tr i p) (hT : CoordinateTraceCondition i T)
    (u : Half i 2 p) (hu : reindexedTrace i T (derivativePart i u) = 0) :
    ∃ U : Full 2 p,
      U.val (zeroIndex 4 2) = reflectLp i false (u.val (zeroIndex 4 2)) ∧
      ∀ j k, U.val (hidx j k) = reflectLp i (parity i j k) (u.val (hidx j k)) := by
  let v := sobolevReflection weak_reflection i (orderOnePart u)
  have hv (α) : v.val α = reflectLp i (normalParity i α) ((orderOnePart u).val α) := rfl
  have ex (j : I) : ∃ w : Full 1 p, ∀ α,
      w.val α = reflectLp i (if j = i then !(normalParity i α) else normalParity i α)
        ((derivativePart j u).val α) := by
    by_cases hj : j = i
    · subst j
      simpa only [ite_true] using odd hp T hT (derivativePart i u) hu
    · refine ⟨sobolevReflection weak_reflection i (derivativePart j u),fun α => ?_⟩
      rw [ite_eq_right hj]
      rfl
  choose w hw using ex
  have h0 (j : I) : (w j).val (zeroIndex 4 1) = v.val (idx j) := by
    rw [hw,hv,normalParity_zero,normalParity_coordinate,derivativePart_apply,
      derivativePartIndex_zero,orderOnePart_apply,index_one]
    by_cases hj : j = i <;> simp [hj]
  obtain ⟨U,hv',hw'⟩ := assemble v w h0
  refine ⟨U, ?_, fun j k => ?_⟩
  · have h := hv (zeroIndex 4 1)
    rw [← hv',orderOnePart_apply,orderOnePart_apply,orderOneToTwo_zero,normalParity_zero] at h
    exact h
  · have h := hw j (idx k)
    rw [← hw',derivativePart_apply,derivativePart_apply,normalParity_coordinate] at h
    exact h

end IndexGeometry.GEO12.Neumann.Upgrade.Reflection

namespace IndexGeometry.GEO12.Neumann.Upgrade.Flat
open Reflection ExpandedFA.Sobolev.FourierScale ExpandedFA.Fourier
open scoped FourierTransform

theorem symbol_hessian (j k : I) (ξ : P201.Space 4) :
    derivativeSymbol (natIndex (hidx j k)) ξ =
      (2 * Real.pi * Complex.I * (ξ k : ℂ)) * (2 * Real.pi * Complex.I * (ξ j : ℂ)) := by
  rw [hidx,ExpandedFA.PartIV.SecondTraceFlat.derivativePartIndex]
  simp only [derivativeSymbol, natIndex_boundedIndex, HalfSpace.coordinateIndex,
    Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  simp [Pi.single_apply, apply_ite]

theorem fourier_entry (u : IntegerSobolev 4 2) (j k : I) :
    P102.Specs.U3.Riesz.F2 4 (domainToEuclideanL2 4 (u.val (hidx j k))) =ᵐ[volume]
      fun ξ => (2 * Real.pi * Complex.I * (ξ k : ℂ)) * (2 * Real.pi * Complex.I * (ξ j : ℂ)) *
        P102.Specs.U3.Riesz.F2 4 (domainToEuclideanL2 4 (u.val (zeroIndex 4 2))) ξ := by
  simp_rw [← symbol_hessian]
  exact sobolev_fourier_derivative_ae u _

def hess (u : IntegerSobolev 4 2) (j k : I) : L 2 :=
  domainToEuclideanL2 4 (u.val (hidx j k))

def negLap (u : IntegerSobolev 4 2) : L 2 := -∑ i, hess u i i

local notation "FT" => P102.Specs.U3.Riesz.F2 4

theorem fourier_negLap (u : IntegerSobolev 4 2) :
    FT (negLap u) =ᵐ[volume] fun ξ =>
      (2 * Real.pi : ℂ)^2 * (‖ξ‖ : ℂ)^2 *
        FT (domainToEuclideanL2 4 (u.val (zeroIndex 4 2))) ξ := by
  unfold negLap
  rw [map_neg,map_sum]
  filter_upwards [Lp.coeFn_neg (∑ i, FT (hess u i i)),
    Lp.coeFn_finsetSum Finset.univ (fun i => FT (hess u i i)),
    ae_all_iff.mpr (fun i => fourier_entry u i i)] with ξ h₁ h₂ h₃
  have hn : (‖ξ‖ : ℂ)^2 = ∑ i : I, (ξ i : ℂ)^2 := by
    exact_mod_cast EuclideanSpace.real_norm_sq_eq ξ
  rw [h₁,Pi.neg_apply,h₂,Finset.sum_apply,← Finset.sum_neg_distrib,hn,
    Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [hess,h₃ i]
  generalize FT (domainToEuclideanL2 4 (u.val (zeroIndex 4 2))) ξ = z
  ring_nf
  simp [Complex.I_sq]

theorem riesz_hessian (u : IntegerSobolev 4 2) (j k : I) :
    hess u j k = Riesz j (Riesz k (negLap u)) := by
  apply (FT).injective
  apply Lp.ext
  have hj := P102.U3.RieszTransforms.canonical_multiplier (by decide : 1 ≤ 4) j 0
    (Riesz k (negLap u))
  have hk := P102.U3.RieszTransforms.canonical_multiplier (by decide : 1 ≤ 4) k 0 (negLap u)
  filter_upwards [hj, hk, fourier_negLap u, fourier_entry u j k] with ξ hj' hk' hl hh
  unfold hess Riesz
  rw [hh,hj',hk',hl]
  by_cases hz : ξ = 0
  · simp [P102.Specs.U3.Riesz.symbolAtOrigin,hz]
  · have hn : (‖ξ‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
    simp only [P102.Specs.U3.Riesz.symbolAtOrigin, ite_eq_right hz,
      P102.Specs.U3.Riesz.symbolValue, Complex.ofReal_div]
    field_simp

open TopologicalSpace Filter
abbrev RSpace (p : ℝ≥0∞) [Fact (1 ≤ p)] := DomainLp ℝ (⊤ : Opens X) p
abbrev fullMeasure := volume.restrict ((⊤ : Opens X) : Set X)

theorem volumeMap : MeasurePreserving (@WithLp.ofLp 2 X) volume fullMeasure := by
  simpa [fullMeasure] using PiLp.volume_preserving_ofLp (Fin 4)

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

def transport (f : RSpace p) : L p :=
  Lp.compMeasurePreserving _ volumeMap (lpComplexify f)

theorem transport_coe (f : RSpace p) :
    transport f =ᵐ[volume] fun x => (f (WithLp.ofLp x) : ℂ) :=
  (Lp.coeFn_compMeasurePreserving (lpComplexify f) volumeMap).trans
    (volumeMap.quasiMeasurePreserving.ae_eq_comp (Complex.ofRealCLM.coeFn_compLp' f))

theorem transport_norm (q : ℝ≥0∞) (f : RSpace p) :
    eLpNorm (transport f) q volume = eLpNorm f q fullMeasure := by
  rw [← eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f) volumeMap]
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _)
    ((Lp.memLp f).comp_measurePreserving volumeMap).aestronglyMeasurable
  filter_upwards [transport_coe f] with x hx
  rw [hx,Complex.norm_real,Function.comp_apply]

theorem transport_isometry (f : RSpace p) : ‖transport f‖ = ‖f‖ := by
  rw [Lp.norm_def,Lp.norm_def,transport_norm]

theorem hess_real (u : Full 2 2) (j k : I) :
    hess (sobolevComplexify 2 u) j k = transport (u.val (hidx j k)) := rfl

def residual (E H : I × I → ℝ) : ℝ :=
  -(∑ j : I, H (j,j)) - ∑ k, E k * H k

def equation {Ω : Opens X} (u : SpaceValue ℝ 4 Ω 2 2) (e : I × I → DomainLp ℝ Ω ∞)
    (f : DomainLp ℝ Ω p) : Prop :=
  ∀ᵐ x ∂volume.restrict (Ω : Set X), residual (fun k => e k x)
    (fun k => u.val (hidx k.1 k.2) x) = f x

theorem transport_equation (u : Full 2 2) (e : I × I → RSpace ∞) (f : RSpace p)
    (he : equation u e f) :
    let x := negLap (sobolevComplexify 2 u)
    ⇑(x - perturb Riesz (fun k => transport (e k)) x) =ᵐ[volume] transport f := by
  let v := sobolevComplexify 2 u
  let H (k : I × I) := hess v k.1 k.2
  let P (k : I × I) : L 2 := transport (e k) • H k
  have hp : perturb Riesz (fun k => transport (e k)) (negLap v) = ∑ k, P k := by
    rw [perturb_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [← riesz_hessian]
  have hh (k : I × I) : H k =ᵐ[volume] fun x =>
      (u.val (hidx k.1 k.2) (WithLp.ofLp x) : ℂ) :=
    transport_coe _
  have hP (k : I × I) : P k =ᵐ[volume] fun x =>
      (e k (WithLp.ofLp x) : ℂ) * H k x := by
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (transport (e k)) (H k),transport_coe (e k)] with x hx he'
    change (transport (e k) • H k : L 2) x = _
    rw [hx,Pi.smul_apply',he']
    rfl
  change ⇑(negLap v - perturb _ _ (negLap v)) =ᵐ[volume] _
  rw [hp]
  filter_upwards [Lp.coeFn_sub (negLap v) (∑ k, P k),
    Lp.coeFn_neg (∑ j : I, H (j,j)),Lp.coeFn_finsetSum Finset.univ (fun j : I => H (j,j)),
    Lp.coeFn_finsetSum Finset.univ P,ae_all_iff.mpr hh,ae_all_iff.mpr hP,
    transport_coe f,volumeMap.quasiMeasurePreserving.ae he] with x h1 h2 h3 h4 h5 h6 h7 h8
  rw [h1,Pi.sub_apply,h7,← h8]
  change (-(∑ j : I, H (j,j))) x - (∑ k, P k) x = _
  rw [h2,Pi.neg_apply,h3,h4,Finset.sum_apply,Finset.sum_apply]
  simp only [h6,h5,residual,Complex.ofReal_sub,Complex.ofReal_neg,Complex.ofReal_sum,
    Complex.ofReal_mul]

/-- A strong L² solution gains p-integrable second derivatives for small
measurable principal perturbations, without any continuity assumption. -/
theorem full_estimate (hp : 1 < p) (ht : p ≠ ∞) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
    ∀ (u : Full 2 2) (e : I × I → RSpace ∞) (f : RSpace p),
      (∀ k, ‖e k‖ ≤ δ) → equation u e f →
      ∀ j k, eLpNorm (u.val (hidx j k)) p fullMeasure ≤ ENNReal.ofReal (C * ‖f‖) := by
  let a : P102.U2.CZLpData.Exponent := ⟨p,hp,lt_top_iff_ne_top.mpr ht⟩
  obtain ⟨δ,C,hd,hC,h⟩ := hessian_gain a
  refine ⟨δ,C,hd,hC,?_⟩
  intro u e f he eq j k
  let E := fun k => transport (e k)
  let v := sobolevComplexify 2 u
  let x := negLap v
  have hE (l) : ‖E l‖ ≤ δ := by unfold E; rw [transport_isometry]; exact he l
  obtain ⟨g,hg,hn⟩ := h E hE x (x - perturb Riesz E x) (transport f)
    (transport_equation u e f eq) (sub_add_cancel _ _).symm j k
  rw [← transport_norm p,← hess_real,riesz_hessian]
  change eLpNorm (Riesz j (Riesz k x)) a.val volume ≤ _
  rw [eLpNorm_congr_ae hg,← Lp.enorm_def,← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  exact hn.trans_eq (congrArg (C * ·) (transport_isometry f))

open HalfSpace
variable {i : Fin (3+1)}

theorem residual_reflect (i : Fin (3+1)) (e H : I × I → X → ℝ) (x : X) :
    residual (fun k => reflection i (parity i k.1 k.2) (e k) x)
      (fun k => reflection i (parity i k.1 k.2) (H k) x) =
    reflection i false (fun y => residual (fun k => e k y) (fun k => H k y)) x := by
  rcases lt_trichotomy (x i) 0 with h|h|h
  · simp only [reflection_of_neg _ _ _ h, Bool.false_eq_true,ite_false,residual]
    congr 1
    · congr 1
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j = i <;> simp [parity,hj]
    · apply Finset.sum_congr rfl
      intro k _
      cases parity i k.1 k.2 <;> simp
  · simp [reflection_of_zero _ _ _ h,residual]
  · simp only [reflection_of_pos _ _ _ h]

theorem equation_reflect (u : Half i 2 2) (e : I × I → DomainLp ℝ (upper i) ∞)
    (f : DomainLp ℝ (upper i) p) (he : equation u e f) (U : Full 2 2)
    (hu : ∀ j k, U.val (hidx j k) = reflectLp i (parity i j k) (u.val (hidx j k))) :
    equation U (fun k => reflectLp i (parity i k.1 k.2) (e k)) (reflectLp i false f) := by
  unfold equation
  simp only [Opens.coe_top, Measure.restrict_univ]
  let H (k : I × I) : X → ℝ := u.val (hidx k.1 k.2)
  have hd (k : I × I) : U.val (hidx k.1 k.2) =ᵐ[volume]
      reflection i (parity i k.1 k.2) (H k) := by rw [hu]; exact reflectLp_coe _ _ _
  have eq : (fun y => residual (fun k => e k y) (fun k => H k y)) =ᵐ[
      volume.restrict (upper i : Set X)] f := he
  filter_upwards [reflection_congr i false eq, reflectLp_coe i false f,
    ae_all_iff.mpr hd,ae_all_iff.mpr (fun k : I × I =>
      reflectLp_coe i (parity i k.1 k.2) (e k))] with x h1 h2 h3 h4
  rw [h2,← h1]
  simp only [h3,h4]
  exact residual_reflect i (fun k => e k) H x
open ExpandedFA.PartIV.SharpTraceBound

/-- Zero normal trace permits reflection with the same smallness threshold. -/
theorem half_estimate (hp : 1 < p) (ht : p ≠ ∞) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
    ∀ (i : Fin (3+1)) (T : Tr i 2), CoordinateTraceCondition i T →
    ∀ (u : Half i 2 2) (e : I × I → DomainLp ℝ (upper i) ∞) (f : DomainLp ℝ (upper i) p),
      (∀ k, ‖e k‖ ≤ δ) → equation u e f →
      reindexedTrace i T (ExpandedFA.PartIV.SecondTraceFlat.derivativePart i u) = 0 →
      ∀ j k, eLpNorm (u.val (hidx j k)) p (volume.restrict (upper i : Set X)) ≤
        ENNReal.ofReal (C * ‖f‖) := by
  obtain ⟨δ,C,hd,hC,est⟩ := full_estimate hp ht
  have hf : 0 ≤ reflectionFactor p := by unfold reflectionFactor; positivity
  refine ⟨δ,C * reflectionFactor p,hd,mul_nonneg hC hf,?_⟩
  intro i T hT u e f he eq hz j k
  obtain ⟨U,_,hU⟩ := evenSecond (by norm_num) T hT u hz
  have he' (l : I × I) : ‖reflectLp i (parity i l.1 l.2) (e l)‖ ≤ δ := by
    rw [reflectLp_norm i (parity i l.1 l.2) (e l)]
    simpa [reflectionFactor] using he l
  have h := est U _ _ he' (equation_reflect u e f eq U hU) j k
  rw [hU,reflectLp_norm,← mul_assoc] at h
  simp only [fullMeasure,Opens.coe_top,Measure.restrict_univ] at h
  apply le_trans _ h
  have hres : reflectLp i (parity i j k) (u.val (hidx j k)) =ᵐ[
      volume.restrict (upper i : Set X)] u.val (hidx j k) :=
    Filter.EventuallyEq.trans (ae_restrict_of_ae (reflectLp_coe i (parity i j k) (u.val (hidx j k))))
      (reflection_restrict i (parity i j k) (u.val (hidx j k)))
  rw [← eLpNorm_congr_ae hres]
  exact eLpNorm_restrict_le _ _ _ _

end IndexGeometry.GEO12.Neumann.Upgrade.Flat

namespace IndexGeometry.GEO12.Neumann.Upgrade.Flat
open ExpandedFA.Sobolev.HalfSpace Reflection Filter
open ExpandedFA.PartIV.SharpTraceBound ExpandedFA.PartIV.SecondTraceFlat
variable {i : Fin (3+1)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
abbrev Data (i : Fin (3+1)) (p : ℝ≥0∞) [Fact (1 ≤ p)] := DomainLp ℝ (upper i) p
abbrev halfMeasure (i : Fin (3+1)) := volume.restrict (upper i : Set X)

/-- The contribution from a known jet at the stronger exponent. -/
def source (e : I × I → Data i ∞) (l : Half i 2 p) : Data i p :=
  -(∑ j : I, l.val (hidx j j)) -
    ∑ k : I × I, (e k • l.val (hidx k.1 k.2) : Data i p)

theorem source_coe (e : I × I → Data i ∞) (l : Half i 2 p) :
    ∀ᵐ x ∂halfMeasure i, source e l x = residual (fun k => e k x)
      (fun k => l.val (hidx k.1 k.2) x) := by
  let h (j : I) := l.val (hidx j j)
  let g (k : I × I) : Data i p := e k • l.val (hidx k.1 k.2)
  filter_upwards [Lp.coeFn_sub (-(∑ j, h j)) (∑ k, g k),
    Lp.coeFn_neg (∑ j, h j), Lp.coeFn_finsetSum Finset.univ h,
    Lp.coeFn_finsetSum Finset.univ g, ae_all_iff.mpr (fun k : I × I =>
      Lp.coeFn_lpSMul (r := p) (e k) (l.val (hidx k.1 k.2)))] with x h1 h2 h3 h4 h5
  change (-(∑ j, h j) - ∑ k, g k) x = _
  rw [h1,Pi.sub_apply,h2,Pi.neg_apply,h3,h4,Finset.sum_apply,Finset.sum_apply]
  simp only [g,h,h5,Pi.smul_apply',smul_eq_mul,residual]

theorem source_norm (e : I × I → Data i ∞) (he : ∀ k, ‖e k‖ ≤ 1) (l : Half i 2 p) :
    ‖source e l‖ ≤ 20 * ‖l‖ := by
  unfold source
  apply (norm_sub_le _ _).trans
  rw [norm_neg]
  have h (α) : ‖l.val α‖ ≤ ‖l‖ := PiLp.norm_apply_le l.val α
  calc
    _ ≤ (∑ _j : I, ‖l‖) + ∑ _k : I × I, ‖l‖ := by
      apply add_le_add
      · apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro j _
        exact h (hidx j j)
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro k _
      apply (Lp.norm_smul_le (r := p) (e k) (l.val (hidx k.1 k.2))).trans
      simpa using mul_le_mul (he k) (h (hidx k.1 k.2)) (norm_nonneg _) zero_le_one
    _ = _ := by simp [I]; ring

theorem residual_sub (E H G : I × I → ℝ) :
    residual E (H - G) = residual E H - residual E G := by
  simp only [residual, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  ring

theorem equation_sub (e : I × I → Data i ∞) (u w : Half i 2 2)
    (f : Data i p) (l : Half i 2 p) (he : equation u e f)
    (hw : ∀ α, w.val α =ᵐ[halfMeasure i] l.val α) :
    equation (u-w) e (f - source e l) := by
  unfold equation at *
  filter_upwards [he,source_coe e l,Lp.coeFn_sub f (source e l),
    ae_all_iff.mpr hw,ae_all_iff.mpr (fun α => Lp.coeFn_sub (u.val α) (w.val α))]
    with x h1 h2 h3 h4 h5
  rw [h3,Pi.sub_apply,← h1,h2,← residual_sub]
  apply congrArg (residual _)
  funext k
  change (u.val (hidx k.1 k.2) - w.val (hidx k.1 k.2)) x =
    u.val (hidx k.1 k.2) x - l.val (hidx k.1 k.2) x
  rw [h5,Pi.sub_apply,h4]

theorem half_lifted (hp : 1 < p) (ht : p ≠ ∞) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
    ∀ (i : Fin (3+1)) (T : Tr i 2), CoordinateTraceCondition i T →
    ∀ (u w : Half i 2 2) (l : Half i 2 p) (e : I × I → Data i ∞) (f : Data i p),
      (∀ k, ‖e k‖ ≤ δ) → equation u e f →
      (∀ α, w.val α =ᵐ[halfMeasure i] l.val α) →
      reindexedTrace i T (derivativePart i u) = reindexedTrace i T (derivativePart i w) →
      ∀ α : DerivativeIndex 4 2, (∑ j, natIndex α j) = 2 →
        eLpNorm (u.val α) p (halfMeasure i) ≤ ENNReal.ofReal (C * (‖f‖ + ‖l‖)) := by
  obtain ⟨δ,C,hd,hC,est⟩ := half_estimate hp ht
  refine ⟨min δ 1,20*C+1,lt_min hd one_pos,by positivity,?_⟩
  intro i T hT u w l e f he eq hw htr α hα
  obtain ⟨j,k,rfl⟩ := Localization.Volume.second_index α hα
  have hz : reindexedTrace i T (derivativePart i (u-w)) = 0 := by
    have hder : derivativePart i (u-w) = derivativePart i u - derivativePart i w :=
      map_sub (derivativePartCLM ℝ 4 (upper i) 2 i) u w
    rw [hder,map_sub,htr,sub_self]
  have hh := est i T hT (u-w) e (f-source e l) (fun k => (le_min_iff.mp (he k)).1)
    (equation_sub e u w f l eq hw) hz j k
  let β := hidx j k
  have had : u.val β =ᵐ[halfMeasure i] ⇑((u-w).val β) + ⇑(l.val β) := by
    filter_upwards [Lp.coeFn_sub (u.val β) (w.val β),hw β] with x h1 h2
    change u.val β x = (u.val β - w.val β) x + l.val β x
    rw [h1,Pi.sub_apply,h2,sub_add_cancel]
  rw [eLpNorm_congr_ae had]
  apply (eLpNorm_add_le (show 1 ≤ p from Fact.out)).trans
  have hβ : eLpNorm (l.val β) p (halfMeasure i) ≤ ENNReal.ofReal ‖l‖ := by
    rw [← Lp.enorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le l.val β)
  apply (add_le_add hh hβ).trans
  rw [← ENNReal.ofReal_add (by positivity) (norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hs := source_norm e (fun k => (le_min_iff.mp (he k)).2) l
  have h := (norm_sub_le f (source e l)).trans (add_le_add le_rfl hs)
  nlinarith [mul_le_mul_of_nonneg_left h hC, mul_nonneg hC (norm_nonneg f),norm_nonneg f]

open ExpandedFA.Distributions ExpandedFA.PartIV.FractionalSobolev
open TopologicalSpace

/-- Equality in degree zero implies componentwise equality even for two
different Sobolev exponents on the unbounded half-space. -/
theorem same_jet {q : ℝ≥0∞} [Fact (1 ≤ q)] {m : ℕ}
    (u : Half i m p) (v : Half i m q)
    (h : u.val (zeroIndex 4 m) =ᵐ[halfMeasure i] v.val (zeroIndex 4 m)) (α) :
    u.val α =ᵐ[halfMeasure i] v.val α := by
  have h0 := C1Extension.Transport.lpDistribution_eq_of_ae_exponent _ _ h
  have he : lpDistribution (u.val α) = lpDistribution (v.val α) :=
    (u.property α).trans ((congrArg
      (Specs.ExpandedFA.Distributions.DistributionCalculus.multiIndexDerivativeValue ℝ 4
        (upper i) (natIndex α)) h0).trans (v.property α).symm)
  have hu := domainLp_locallyIntegrable (u.val α)
  have hv := domainLp_locallyIntegrable (v.val α)
  have hz := (upper i).isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hu.sub hv)
    (fun g hg hc hs => by
      let φ : Tests ℝ (upper i) := ⟨g,hg,hc,hs⟩
      have heq := congrArg (fun S : ScalarDistribution ℝ (upper i) => S φ) he
      rw [lpDistribution_apply,lpDistribution_apply] at heq
      have h₁ : Integrable (fun x => φ x * u.val α x) (halfMeasure i) :=
        φ.integrable_bilin (ContinuousLinearMap.mul ℝ ℝ) hu
      have h₂ : Integrable (fun x => φ x * v.val α x) (halfMeasure i) :=
        φ.integrable_bilin (ContinuousLinearMap.mul ℝ ℝ) hv
      change (∫ x, φ x * (u.val α x - v.val α x) ∂halfMeasure i) = 0
      simp_rw [mul_sub]
      rw [integral_sub h₁ h₂,heq,sub_self])
  filter_upwards [hz,ae_restrict_mem (upper i).isOpen.measurableSet] with x hx hi
  exact sub_eq_zero.mp (hx hi)

theorem lift_formula (hp : 1 < p) (ht : p ≠ ∞) (i : Fin (3+1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : Tr i p), CoordinateTraceCondition i T →
      ∀ u : Half i 1 p, ∃ l : Half i 2 p, ‖l‖ ≤ C * ‖u‖ ∧
        reindexedTrace i T (derivativePart i l) = reindexedTrace i T u ∧
        l.val (zeroIndex 4 2) =ᵐ[halfMeasure i]
          jetFunction i (fun _ => 0) (reindexedTrace i T u) := by
  have : Fact (p ≠ ∞) := ⟨ht⟩
  obtain ⟨A,ha,hA⟩ := sharp_trace_bound 3 p hp ht
  obtain ⟨B,hb,hB⟩ := bounded_jet_extension 3 p hp ht
  obtain ⟨E,_,_,hE,hf,hj⟩ := (hB ℝ i).2
  refine ⟨B*A,mul_nonneg hb ha,?_⟩
  intro T hT u
  obtain ⟨h,hn⟩ := (hA ℝ i).2 T hT u
  let k : FractionalSpace ℝ 3 (1 - 1 / p.toReal) p := ⟨_,h⟩
  refine ⟨E 0 k,(hE 0 k).trans ?_,((hasBoundaryJets_iff i T _ _ _).mp (hj T hT 0 k)).2,?_⟩
  · have hz : higherFractionalNorm (2 - 1 / p.toReal) p
        (0 : HigherFractionalSpace ℝ 3 (2 - 1 / p.toReal) p) = 0 := by
      change ‖(0 : HigherFractionalSpace ℝ 3 (2 - 1 / p.toReal) p)‖ = 0
      exact norm_zero
    rw [hz,zero_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left hn hb
  · have hz : wholeLp ((0 : HigherFractionalSpace ℝ 3 (2 - 1 / p.toReal) p).val.val
        (zeroIndex 3 1)) = (0 : Lp ℝ p (volume : Measure (Domain 3))) := wholeLp_zero
    refine (hf 0 k).trans (jetFunction_congr_ae i _ _ _ _ ?_ EventuallyEq.rfl)
    rw [hz]
    exact Lp.coeFn_zero _ _ _

/-- A single lift belongs to both spaces by the explicit integral formula.
No global embedding between Lᵖ and L² on the half-space is used. -/
theorem half_neumann (hp : 1 < p) (ht : p ≠ ∞) (i : Fin (3+1)) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
    ∀ (T : Tr i 2) (S : Tr i p), CoordinateTraceCondition i T →
    CoordinateTraceCondition i S →
    ∀ (u : Half i 2 2) (e : I × I → Data i ∞) (f : Data i p) (g : Half i 1 p),
      (∀ k, ‖e k‖ ≤ δ) → equation u e f →
      reindexedTrace i T (derivativePart i u) =ᵐ[volume] reindexedTrace i S g →
      ∀ α : DerivativeIndex 4 2, (∑ j, natIndex α j) = 2 →
        eLpNorm (u.val α) p (halfMeasure i) ≤ ENNReal.ofReal (C * (‖f‖ + ‖g‖)) := by
  obtain ⟨δ,C,hd,hC,est⟩ := half_lifted hp ht
  obtain ⟨A,ha,hA⟩ := lift_formula hp ht i
  obtain ⟨_,_,hB⟩ := lift_formula (by norm_num : (1 : ℝ≥0∞) < 2) (by norm_num) i
  refine ⟨δ,C * (1+A),hd,by positivity,?_⟩
  intro T S hT hS u e f g he eq htr α hα
  obtain ⟨w,_,hw,hw'⟩ := hB T hT (derivativePart i u)
  obtain ⟨l,hl,_,hl'⟩ := hA S hS g
  have H := same_jet w l
    (hw'.trans ((jetFunction_congr_ae i _ _ _ _ EventuallyEq.rfl htr).trans hl'.symm))
  apply (est i T hT u w l e f he eq H hw.symm α hα).trans
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  nlinarith [mul_nonneg ha (norm_nonneg f),norm_nonneg g]

end IndexGeometry.GEO12.Neumann.Upgrade.Flat

namespace IndexGeometry.GEO12.Neumann.Upgrade.Bulk
open ExpandedFA.Distributions ExpandedFA.PartIV.SecondTraceFlat
open ExpandedFA.PartIV.SecondTraceTransport Filter
open IndexGeometry.GEO12.InteriorLp

variable {lam K : ℝ} {g : Cometric}

/-- The coefficient in divergence form, including the volume density. -/
def A (g : Cometric) (i j : I) (x : X) := density g x * g i j x

structure Controlled (a : X → ℝ) (D : ℝ) : Prop where
  reg : ContDiffOn ℝ 1 a ball
  size : ∀ x ∈ (ball : Set X), ‖a x‖ ≤ D
  grad : ∀ j x, x ∈ (ball : Set X) → ‖fderiv ℝ a x (coordinateVector j)‖ ≤ D

theorem uniform (hl : 0 < lam) (hk : 0 ≤ K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ g, MetricBounds g lam K → ∀ i j, Controlled (A g i j) D := by
  let F (k : I × I) (m : SymbolMatrix 4) := weight m * m k.1 k.2
  have hc (k) (m) (hm : m ∈ matrices lam K) : ContDiffAt ℝ 1 (F k) m :=
    (weight_reg hl hm).mul (by fun_prop)
  have bd (k) : ∃ B : ℝ, ∀ m ∈ matrices lam K,
      ‖F k m‖ ≤ B ∧ ‖fderiv ℝ (F k) m‖ ≤ B := by
    have h : ContinuousOn (fun m => (F k m,fderiv ℝ (F k) m)) (matrices lam K) :=
      fun m hm => ((hc k m hm).continuousAt.prodMk
        ((hc k m hm).continuousAt_fderiv (by simp))).continuousWithinAt
    obtain ⟨B,hB⟩ := (compact_matrices lam K).exists_bound_of_continuousOn h
    exact ⟨B,fun m hm => max_le_iff.mp (hB m hm)⟩
  choose B hB using bd
  obtain ⟨M,hM⟩ := (Set.finite_range B).bddAbove
  let N := max 0 M
  have hn : 0 ≤ N := le_max_left _ _
  refine ⟨max N (N*K), hn.trans (le_max_left _ _), ?_⟩
  intro g hg i j
  let k : I × I := (i,j)
  have hb : B k ≤ N := (hM (mem_range_self k)).trans (le_max_right _ _)
  change Controlled (F k ∘ matrixAt g) _
  constructor
  · intro x hx
    exact ((hc k _ (matrix_mem hg (subset_closure hx))).comp x
      (matrix_reg hg (subset_closure hx))).contDiffWithinAt
  · intro x hx
    exact (hB k _ (matrix_mem hg (subset_closure hx))).1.trans (hb.trans (le_max_left _ _))
  · intro l x hx
    have hc' := matrix_mem hg (subset_closure hx)
    rw [fderiv_comp x ((hc k _ hc').differentiableAt one_ne_zero)
      ((matrix_reg hg (subset_closure hx)).differentiableAt one_ne_zero)]
    have hv : ‖coordinateVector l‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro t
      simp [coordinateVector,Pi.single_apply]
      split <;> simp
    apply le_trans _ (le_max_right _ _)
    refine ((fderiv ℝ (F k) _).le_of_opNorm_le ((hB k _ hc').2.trans hb) _).trans ?_
    apply mul_le_mul_of_nonneg_left _ hn
    exact ((fderiv ℝ (matrixAt g) x).le_of_opNorm_le
      (matrix_bound hg hk (subset_closure hx)) _).trans (mul_le_of_le_one_right hk hv)

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

abbrev W₁ (q : ℝ≥0∞) [Fact (1 ≤ q)] := SpaceValue ℝ 4 ball 1 q
abbrev val₁ {q : ℝ≥0∞} [Fact (1 ≤ q)] (w : W₁ q) := w.val (zeroIndex 4 1)
abbrev der₁ {q : ℝ≥0∞} [Fact (1 ≤ q)] (w : W₁ q) (i : I) :=
  w.val (HalfSpace.coordinateIndex i)

def Flux (w : Problem p lam K) (M : I → I → W₁ 2) : Prop :=
  ∀ i j, (val₁ (M i j) =ᵐ[μ] fun x => A w.g i j x * w.z.val (normalIndex j) x) ∧
    (der₁ (M i j) i =ᵐ[μ] fun x =>
      A w.g i j x * w.z.val (hidx j i) x +
      partialTest (A w.g i j) i x * w.z.val (normalIndex j) x)

theorem flux_exists (w : Problem p lam K) {D : ℝ}
    (h : ∀ i j, Controlled (A w.g i j) D) : ∃ M, Flux w M := by
  let M (i j : I) := localC1Multiply (A w.g i j) (h i j).reg D (h i j).size (h i j).grad
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (derivativePart j w.z)
  refine ⟨M,fun i j => ?_⟩
  have h0 := localProductJet_zero_coe (A w.g i j) (h i j).reg D (h i j).size (h i j).grad
    (derivativePart j w.z)
  have h1 := localProductJet_coordinate_coe (A w.g i j) (h i j).reg D (h i j).size (h i j).grad
    (derivativePart j w.z) i
  simp only [derivativePart_apply,derivativePartIndex_zero] at h0 h1
  exact ⟨h0,h1⟩

theorem idx_eq (i : I) :
    _root_.ExpandedFA.Sobolev.coordinateIndex i = HalfSpace.coordinateIndex i := by
  apply Subtype.ext
  funext k
  apply Fin.ext
  by_cases he : k = i <;>
    simp [_root_.ExpandedFA.Sobolev.coordinateIndex,HalfSpace.coordinateIndex,boundedIndex,he]

theorem flux_weak (w : Problem p lam K) {M} (hm : Flux w M) (t : W₁ 2) :
    (∑ i, ∑ j, ∫ x, val₁ (M i j) x * der₁ t i x ∂μ) =
      (∫ x, w.b x * val₁ t x ∂μ) +
      ∑ i, ∫ x, val₁ (w.V i) x * der₁ t i x ∂μ := by
  have h := w.weak (sobolevToHilbert ℝ 4 ball 1 t)
  have hj (i : I) : (sobolevToHilbert ℝ 4 ball 1 t).val
      (_root_.ExpandedFA.Sobolev.coordinateIndex i) = der₁ t i := by rw [idx_eq]; rfl
  simp only [hj,w.gradient] at h
  refine Eq.trans ?_ h
  have hint (i j) : Integrable (fun x => val₁ (M i j) x * der₁ t i x) μ :=
    (Lp.memLp _).integrable_mul (Lp.memLp _)
  simp_rw [← integral_finsetSum _ (fun j _ => hint _ j)]
  rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => (hm i j).1))] with x hx
  simp only [Finset.mul_sum,hx,A,mul_assoc]

theorem test_der (φ : Tests ℝ ball) (i : I) :
    der₁ (testToSobolev (p := 2) 1 φ) i =ᵐ[μ] testPartialCLM [i] φ := by
  change testToDomainLp (p := 2)
    (testPartialCLM (multiIndexWord (natIndex (HalfSpace.coordinateIndex i))).reverse φ)
    =ᵐ[μ] _
  rw [HalfSpace.coordinateIndex,natIndex_boundedIndex,Lines.multiIndexWord_single,
    List.reverse_singleton]
  exact testToDomainLp_coe _

theorem by_parts {q : ℝ≥0∞} [Fact (1 ≤ q)] (v : W₁ q) (i : I)
    (φ : Tests ℝ ball) :
    (∫ x, val₁ v x * der₁ (testToSobolev (p := 2) 1 φ) i x ∂μ) =
      -lpDistribution (der₁ v i) φ := by
  have h := congrArg (fun D : ScalarDistribution ℝ ball => D φ)
    (HalfSpace.coordinate_weak_derivatives_on v i)
  change lpDistribution (der₁ v i) φ = -lpDistribution (val₁ v) (testPartialCLM [i] φ) at h
  rw [h,neg_neg,lpDistribution_apply]
  apply integral_congr_ae
  filter_upwards [test_der φ i] with x hx
  rw [hx,mul_comm]

theorem interior_distribution (w : Problem p lam K) {M} (hm : Flux w M) :
    -(∑ i, ∑ j, lpDistribution (der₁ (M i j) i)) =
      lpDistribution w.b - ∑ i, lpDistribution (der₁ (w.V i) i) := by
  ext φ
  have h := flux_weak w hm (testToSobolev 1 φ)
  have hb : (∫ x, w.b x * val₁ (testToSobolev (p := 2) 1 φ) x ∂μ) = lpDistribution w.b φ := by
    rw [lpDistribution_apply,val₁,testToSobolev_underlying]
    apply integral_congr_ae
    filter_upwards [testToDomainLp_coe (p := 2) φ] with x hx
    rw [hx,mul_comm]
  simp only [by_parts,hb,Finset.sum_neg_distrib] at h
  simpa only [sub_eq_add_neg,ContinuousLinearMap.neg_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sum_apply] using h

def forcing (w : Problem p lam K) : Lp ℝ p μ :=
  w.b - ∑ i, der₁ (w.V i) i

theorem forcing_bound (w : Problem p lam K) : ‖forcing w‖ ≤ 5 * w.R := by
  unfold forcing
  apply (norm_sub_le _ _).trans
  have h : ‖∑ i, der₁ (w.V i) i‖ ≤ ∑ _i : I, w.R := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    exact (PiLp.norm_apply_le (w.V i).val (HalfSpace.coordinateIndex i)).trans (w.hV i)
  apply (add_le_add w.hb h).trans
  simp [I]
  linarith

def minusDivergence (M : I → I → W₁ 2) : Lp ℝ 2 μ :=
  -(∑ i, ∑ j, der₁ (M i j) i)

theorem divergence_eq (hp : 2 ≤ p) (w : Problem p lam K) {M} (hm : Flux w M) :
    minusDivergence M =ᵐ[μ] forcing w := by
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (Support.Trace.geometry 4 (0 : X) 1 one_pos).1.measure_lt_top.ne
  have hf := (Lp.memLp (forcing w)).mono_exponent hp
  have h : lpDistribution (minusDivergence M) = lpDistribution (forcing w) := by
    change lpDistributionLM (minusDivergence M) = lpDistributionLM (forcing w)
    unfold minusDivergence forcing
    rw [map_neg,map_sum,map_sub,map_sum]
    simp only [map_sum]
    exact interior_distribution w hm
  have he : hf.toLp (forcing w) = minusDivergence M :=
    lpDistribution_injective ((C1Extension.Transport.lpDistribution_eq_of_ae_exponent
      _ _ hf.coeFn_toLp).trans h.symm)
  rw [← he]
  exact hf.coeFn_toLp

theorem strong_form (hp : 2 ≤ p) (w : Problem p lam K) {M} (hm : Flux w M) :
    ∀ᵐ x ∂μ, -(∑ i, ∑ j, A w.g i j x * w.z.val (hidx j i) x) =
      forcing w x + ∑ i, ∑ j, partialTest (A w.g i j) i x * w.z.val (normalIndex j) x := by
  let D (i j : I) := der₁ (M i j) i
  have he : (-(∑ i, ∑ j, D i j)) =ᵐ[μ] forcing w := divergence_eq hp w hm
  filter_upwards [he,Lp.coeFn_neg (∑ i, ∑ j, D i j),
    Lp.coeFn_finsetSum Finset.univ (fun i => ∑ j, D i j),
    ae_all_iff.mpr (fun i => Lp.coeFn_finsetSum Finset.univ (D i)),
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => (hm i j).2))] with x hx hn hs ht hv
  rw [← hx,hn,Pi.neg_apply,hs,Finset.sum_apply]
  simp only [ht,Finset.sum_apply,D,hv,Finset.sum_add_distrib]
  abel

open ExpandedFA.Sobolev.C1Extension.Transport

theorem weighted_gradient (a : X → ℝ) {D : ℝ} (ha : Controlled a D) (hd : 0 ≤ D)
    (i j : I) (w : Problem p lam K) {C : ℝ}
    (h : MemLp (w.z.val (normalIndex j)) p μ ∧
      (eLpNorm (w.z.val (normalIndex j)) p μ).toReal ≤ C * ‖w.z‖) :
    ∃ v : Lp ℝ p μ, ‖v‖ ≤ D * (C * ‖w.z‖) ∧
      v =ᵐ[μ] fun x => partialTest a i x * w.z.val (normalIndex j) x := by
  have hm : AEStronglyMeasurable (partialTest a i) μ :=
    (C1Extension.Classical.c1_partial_continuousOn a ha.reg i).aestronglyMeasurable
      ball.isOpen.measurableSet
  have hb : ∀ᵐ x ∂μ, ‖partialTest a i x‖ ≤ D :=
    (ae_restrict_mem ball.isOpen.measurableSet).mono fun x hx => ha.grad i x hx
  let t := h.1.toLp (w.z.val (normalIndex j))
  have ht : ‖t‖ ≤ C * ‖w.z‖ := by rw [show ‖t‖ = _ from Lp.norm_toLp _ h.1]; exact h.2
  refine ⟨aeSmulLp _ hm _ hb t,(aeSmulLp_norm_le _ hm _ hb t).trans
    (mul_le_mul_of_nonneg_left ht hd),?_⟩
  refine (aeSmulLp_coe _ hm _ hb t).trans ?_
  filter_upwards [h.1.coeFn_toLp] with x hx
  exact congrArg (partialTest a i x * ·) hx

theorem four_bound (f : I → Lp ℝ p μ) {B : ℝ} (h : ∀ i, ‖f i‖ ≤ B) :
    ‖∑ i, f i‖ ≤ 4*B := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i : I, B := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by simp [I]

/-- Nondivergence form of the variational equation with uniform Lᵖ source. -/
theorem strong_bound (hp : 2 ≤ p) (ht : p < 4) (hl : 0 < lam) (hk : 0 ≤ K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w : Problem p lam K, ∃ f : Lp ℝ p μ, ‖f‖ ≤ B * w.size ∧
      ∀ᵐ x ∂μ, -(∑ i, ∑ j, A w.g i j x * w.z.val (hidx j i) x) = f x := by
  obtain ⟨D,hd,hD⟩ := uniform hl hk
  obtain ⟨C,hc,hC⟩ := lowOrder ht
  refine ⟨5 + 4*(4*(D*C)),by positivity,fun w => ?_⟩
  obtain ⟨M,hM⟩ := flux_exists w (hD w.g w.hg)
  have ho (j : I) : (∑ k, natIndex (normalIndex j) k) ≤ 1 := by
    simp [normalIndex,natIndex,apply_ite]
  choose V hV hval using fun i j =>
    weighted_gradient _ (hD w.g w.hg i j) hd i j w (hC w.z _ (ho j))
  refine ⟨forcing w + ∑ i, ∑ j, V i j, ?_, ?_⟩
  · have hh := four_bound (fun i => ∑ j, V i j) (fun i => four_bound (V i) (hV i))
    have hr := w.data_le_size
    apply (norm_add_le _ _).trans
    apply (add_le_add (forcing_bound w) hh).trans
    rw [add_mul]
    apply add_le_add (by gcongr)
    simp only [mul_assoc]
    gcongr
    exact w.le_size
  · filter_upwards [strong_form hp w hM,Lp.coeFn_add (forcing w) (∑ i, ∑ j, V i j),
      Lp.coeFn_finsetSum Finset.univ (fun i => ∑ j, V i j),
      ae_all_iff.mpr (fun i => Lp.coeFn_finsetSum Finset.univ (V i)),
      ae_all_iff.mpr (fun i => ae_all_iff.mpr (hval i))] with x hx ha hs ht' hv
    rw [hx,ha,Pi.add_apply,hs,Finset.sum_apply]
    simp only [ht',Finset.sum_apply,hv]

end IndexGeometry.GEO12.Neumann.Upgrade.Bulk

namespace IndexGeometry.GEO12.Neumann.Upgrade.Bulk
open ExpandedFA.Distributions ExpandedFA.PartIV.GreenFormulas
open ExpandedFA.Sobolev.Trace ExpandedFA.Sobolev.C1Extension.Transport
open ExpandedFA.PartIV.SecondTraceTransport
open scoped RealInnerProductSpace

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {lam K : ℝ}

local instance finite_ball : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
  (Support.Trace.geometry 4 (0 : X) 1 one_pos).1.measure_lt_top.ne

def current (hp : 2 ≤ p) (w : Problem p lam K) (M : I → I → W₁ 2) (i : I) : W₁ 2 :=
  (∑ j, M i j) - lowerExponent hp (w.V i)

theorem current_entry (hp : 2 ≤ p) (w : Problem p lam K) (M : I → I → W₁ 2) (i : I)
    (α : DerivativeIndex 4 1) :
    (current hp w M i).val α = (∑ j, (M i j).val α) - (lowerExponent hp (w.V i)).val α := by
  let L := evalOne (Ω := ball) (𝕜 := ℝ) (p := 2) α
  change L ((∑ j, M i j) - lowerExponent hp (w.V i)) = (∑ j, L (M i j)) - _
  rw [map_sub,map_sum]
  rfl

theorem current_div (hp : 2 ≤ p) (w : Problem p lam K) {M} (hm : Flux w M) :
    ⇑(-(∑ i, der₁ (current hp w M i) i)) =ᵐ[μ] w.b := by
  let D (i : I) := der₁ (lowerExponent hp (w.V i)) i
  have he : -(∑ i, der₁ (current hp w M i) i) = minusDivergence M + ∑ i, D i := by
    simp only [der₁,current_entry,Finset.sum_sub_distrib,minusDivergence,D,neg_sub]
    abel
  rw [he]
  have hD (i) : D i =ᵐ[μ] der₁ (w.V i) i := lowerExponent_coe hp _ _
  filter_upwards [Lp.coeFn_add (minusDivergence M) (∑ i, D i),divergence_eq hp w hm,
    Lp.coeFn_finsetSum Finset.univ D,ae_all_iff.mpr hD,
    Lp.coeFn_sub w.b (∑ i, der₁ (w.V i) i),
    Lp.coeFn_finsetSum Finset.univ (fun i => der₁ (w.V i) i)] with x h1 h2 h3 h4 h5 h6
  unfold forcing at h2
  rw [h1,Pi.add_apply,h2,h5,Pi.sub_apply,h6,h3,Finset.sum_apply,Finset.sum_apply]
  simp only [h4,sub_add_cancel]

private theorem pairing (f g : Lp ℝ 2 μ) :
    (∫ x, f x * g x ∂μ) = ⟪g,f⟫ := by
  simpa using integral_mul_conj_eq_inner f g

theorem current_weak (hp : 2 ≤ p) (w : Problem p lam K) {M} (hm : Flux w M)
    (t : W₁ 2) :
    (∑ i, ⟪der₁ t i,val₁ (current hp w M i)⟫) +
      ∑ i, ⟪val₁ t,der₁ (current hp w M i) i⟫ = 0 := by
  have h := flux_weak w hm t
  have hb : (∫ x, w.b x * val₁ t x ∂μ) =
      -⟪val₁ t,∑ i, der₁ (current hp w M i) i⟫ := by
    rw [← inner_neg_right, ← pairing]
    apply integral_congr_ae
    filter_upwards [current_div hp w hm] with x hx
    rw [hx]
  have hV (i : I) : (∫ x, val₁ (w.V i) x * der₁ t i x ∂μ) =
      ⟪der₁ t i, val₁ (lowerExponent hp (w.V i))⟫ := by
    rw [← pairing]
    apply integral_congr_ae
    filter_upwards [lowerExponent_coe hp (w.V i) (zeroIndex 4 1)] with x hx
    unfold val₁
    rw [hx]
  rw [hb] at h
  simp_rw [hV,pairing] at h
  rw [← inner_sum]
  have hj (i : I) : val₁ (current hp w M i) =
      (∑ j, val₁ (M i j)) - val₁ (lowerExponent hp (w.V i)) := current_entry hp w M i _
  simp_rw [hj,inner_sub_right,inner_sum]
  rw [Finset.sum_sub_distrib,h,inner_sum]
  abel

abbrev BallTrace := W₁ 2 →L[ℝ] BoundaryLp ℝ ball 2

theorem green_pair (T : BallTrace) (hT : IsTrace T)
    (ν : I → X → ℝ) (hν : IsOutwardUnitNormal ball ν)
    (u t : W₁ 2) (j : I) :
    ⟪T t,realMultiplier (ν j) (hν.1 j) (hν.2.1 j) (T u)⟫ =
      ⟪der₁ t j,val₁ u⟫ + ⟪val₁ t,der₁ u j⟫ := by
  obtain ⟨hb,hc⟩ := Support.Trace.geometry 4 (0:X) 1 one_pos
  have H := (firstOrder_green ℝ 4 ball hb hc).2.2 ν hν T hT u t j
  have h1 : Integrable (fun x => val₁ u x * der₁ t j x) μ := (Lp.memLp _).integrable_mul (Lp.memLp _)
  have h2 : Integrable (fun x => der₁ u j x * val₁ t x) μ := (Lp.memLp _).integrable_mul (Lp.memLp _)
  rw [← boundary_product_eq_inner,← pairing,← pairing,← integral_add h1 h2]
  simpa only [FirstIdentity,RCLike.conj_to_real,weakPartial,firstIndex_eq_coordinateIndex,
    value,val₁,der₁] using H.symm

theorem trace_orthogonal (T : BallTrace) (hT : IsTrace T) (F : Lp ℝ 2 σ)
    (hF : ∀ t, ⟪T t,F⟫ = 0) : F = 0 := by
  obtain ⟨hb,hc⟩ := Support.Trace.geometry 4 (0:X) 1 one_pos
  have : IsFiniteMeasure σ := ⟨surfaceMeasure_univ_lt_top ball hc.isC1Domain
    (hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure)⟩
  apply Lp.ext
  refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((Lp.memLp F).locallyIntegrable (by norm_num))
  intro φ hφ hc
  let ψ : Tests ℝ (⊤ : TopologicalSpace.Opens X) := ⟨φ,hφ,hc,subset_univ _⟩
  let t : W₁ 2 := C1Extension.restrictSobolev le_top (testToSobolev 1 ψ)
  have hv : val₁ t =ᵐ[μ] φ := by
    refine (C1Extension.restrictSobolev_coe le_top (testToSobolev (p := 2) 1 ψ) _).trans ?_
    rw [testToSobolev_underlying]
    have hv' : testToDomainLp (p := 2) ψ =ᵐ[volume] φ := by
      simpa only [TopologicalSpace.Opens.coe_top,Measure.restrict_univ] using! testToDomainLp_coe (p := 2) ψ
    exact ae_restrict_of_ae hv'
  have ht := hT t φ hφ hv
  apply Eq.trans _ ((integral_mul_conj_eq_inner F (T t)).trans (hF t))
  apply integral_congr_ae
  filter_upwards [ht] with x hx
  simp [hx,mul_comm]

/-- The boundary information follows from the unrestricted tests. -/
theorem normal_current_zero (hp : 2 ≤ p) (w : Problem p lam K) {M} (hm : Flux w M)
    (T : BallTrace) (hT : IsTrace T) (ν : I → X → ℝ) (hν : IsOutwardUnitNormal ball ν) :
    ∀ᵐ x ∂σ, ∑ i, ν i x * T (current hp w M i) x = 0 := by
  let F (i : I) : Lp ℝ 2 σ := realMultiplier (ν i) (hν.1 i) (hν.2.1 i) (T (current hp w M i))
  have h : ∑ i, F i = 0 := by
    apply trace_orthogonal T hT
    intro t
    rw [inner_sum]
    simp only [F,green_pair T hT ν hν,Finset.sum_add_distrib]
    exact current_weak hp w hm t
  have hs : ∀ᵐ x ∂σ, (∑ i, F i) x = 0 := by rw [h]; exact Lp.coeFn_zero _ _ _
  have he (i) : F i =ᵐ[σ] fun x => ν i x * T (current hp w M i) x :=
    realMultiplier_coe _ _ _ _
  filter_upwards [hs,Lp.coeFn_finsetSum Finset.univ F,ae_all_iff.mpr he] with x hx hx' ha
  simpa only [hx',Finset.sum_apply,ha] using hx


theorem sphere {x : X} (hx : x ∈ frontier (ball : Set X)) : ∑ i, (x i)^2 = 1 := by
  have h : (ball : Set X) = {y : X | (∑ i, (y i)^2) < 1} := by
    ext y
    change (∑ i, (y i - (0:X) i)^2 < (1:ℝ)^2) ↔ _
    simp
  rw [h] at hx
  exact frontier_lt_subset_eq (f := fun y : X => ∑ i, (y i)^2) (g := fun _ => (1:ℝ))
    (by fun_prop) continuous_const hx

theorem radial_normal : IsOutwardUnitNormal ball (fun i x => x i) := by
  refine ⟨fun i => (continuous_apply i).aestronglyMeasurable,?_,?_⟩
  · intro i
    filter_upwards [surfaceMeasure_ae_frontier ball] with x hx
    have h : x i ^ 2 ≤ 1 := (Finset.single_le_sum (f := fun j => x j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq (sphere hx)
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  intro x hx
  let q := fun y : X => (∑ k, y k * y k) - 1
  have hd (j : I) : definingPartial q j x = 2 * x j := by
    have h (k : I) := (hasFDerivAt_apply (𝕜 := ℝ) k x).mul (hasFDerivAt_apply k x)
    have he := (HasFDerivAt.fun_sum (u := Finset.univ) (fun k _ => h k)).sub_const 1
    unfold definingPartial q
    simp only [Pi.mul_apply] at he
    rw [he.fderiv,ContinuousLinearMap.sum_apply]
    simp [coordinateVector,Pi.single_apply,two_mul,Finset.sum_add_distrib]
  have hs : ∑ k, (definingPartial q k x)^2 = 4 := by
    simp_rw [hd,mul_pow,← Finset.mul_sum,sphere hx]
    norm_num
  refine ⟨⊤,q,trivial,by unfold q; fun_prop,by simp [q,← sq,sphere hx],?_,by rw [hs]; norm_num,?_⟩
  · intro y _
    change (∑ i, (y i - (0:X) i)^2 < (1:ℝ)^2) ↔ _
    simp [q,← sq]
  · intro j
    rw [hd,hs,show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num]
    ring

end IndexGeometry.GEO12.Neumann.Upgrade.Bulk

namespace IndexGeometry.GEO12.Neumann.Upgrade.Bulk
open ExpandedFA.Distributions ExpandedFA.PartIV.GreenFormulas
open ExpandedFA.PartIV.SecondTraceFlat ExpandedFA.Sobolev.Trace
open ExpandedFA.PartIV.SecondTraceTransport ExpandedFA.Sobolev.C1Extension
open Filter

theorem product_trace (T : BallTrace) (hT : IsTrace T) (a : X → ℝ)
    (ha : ContinuousOn a closedBall) (L : W₁ 2 →L[ℝ] W₁ 2)
    (hL : ∀ v, val₁ (L v) =ᵐ[μ] fun x => a x * val₁ v x) (u : W₁ 2) :
    T (L u) =ᵐ[σ] fun x => a x * T u x := by
  obtain ⟨hb,hc⟩ := Support.Trace.geometry 4 (0:X) 1 one_pos
  obtain ⟨B,hB⟩ := hb.isCompact_closure.exists_bound_of_continuousOn ha
  have hs : ∀ᵐ x ∂σ, x ∈ closedBall :=
    (surfaceMeasure_ae_frontier ball).mono fun x hx => frontier_subset_closure hx
  have hm : AEStronglyMeasurable a σ := by
    have h : AEStronglyMeasurable a (σ.restrict closedBall) :=
      ha.aestronglyMeasurable isClosed_closure.measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem hs] at h
  have hn := hs.mono fun x hx => hB x hx
  let P : Lp ℝ 2 σ →L[ℝ] Lp ℝ 2 σ := Transport.aeSmulLpCLM a hm B hn
  have hP (v : Lp ℝ 2 σ) : P v =ᵐ[σ] fun x => a x * v x :=
    Transport.aeSmulLp_coe a hm B hn v
  have he : EqOn (T.comp L) (P.comp T) (SmoothUpToBoundary (𝕜 := ℝ) ball 2) := by
    rintro v ⟨f,hf,hv⟩
    have hr := Support.Trace.restriction ℝ 4 ball hb hc 2 (by norm_num) (by norm_num)
      T hT (L v) (a*f) (ha.mul hf.continuous.continuousOn)
      (by filter_upwards [hL v,hv] with x h1 h2; exact h1.trans (congrArg (a x * ·) h2))
    apply Lp.ext
    change T (L v) =ᵐ[σ] P (T v)
    filter_upwards [hr,hP (T v),hT v f hf hv] with x hx hy hz
    rw [hx,hy,hz,Pi.mul_apply]
  have hd := C1Extension.smooth_density ℝ 4 ball hc.isC1Domain
    (hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure)
    2 (by norm_num)
  have hh : T (L u) = P (T u) :=
    he.closure (T.comp L).continuous (P.comp T).continuous (hd u)
  rw [hh]
  exact hP _

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {lam K : ℝ}

theorem flux_trace (w : Problem p lam K) {M} (hm : Flux w M)
    {D : ℝ} (hc : ∀ i j, Controlled (A w.g i j) D)
    (hl : 0 < lam) (T : BallTrace) (hT : IsTrace T) (i j : I) :
    T (M i j) =ᵐ[σ] fun x => A w.g i j x * T (derivativePart j w.z) x := by
  have ha : ContinuousOn (A w.g i j) closedBall := by
    intro x hx
    have hd : ContinuousAt (density w.g) x :=
      (weight_reg hl (matrix_mem w.hg hx)).continuousAt.comp
        (matrix_reg w.hg hx).continuousAt
    exact (hd.mul (w.hg.1 i j x hx).continuousAt).continuousWithinAt
  let L : W₁ 2 →L[ℝ] W₁ 2 := localC1Multiply _ (hc i j).reg D (hc i j).size
    (hc i j).grad (by norm_num)
  have hL (v) : val₁ (L v) =ᵐ[μ] fun x => A w.g i j x * val₁ v x :=
    localC1Multiply_coe _ (hc i j).reg D (hc i j).size (hc i j).grad (by norm_num) v
  have he : M i j = L (derivativePart j w.z) := by
    apply sobolev_underlying_injective ℝ 4 ball 1 2
    have he' := hL (derivativePart j w.z)
    simp only [val₁,derivativePart_apply,derivativePartIndex_zero] at he'
    exact Lp.ext ((hm i j).1.trans he'.symm)
  rw [he]
  exact product_trace T hT _ ha L hL _

open C1Extension.Transport
local instance finite_ball' : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
  (Support.Trace.geometry 4 (0 : X) 1 one_pos).1.measure_lt_top.ne

theorem lower_continuous {q : ℝ≥0∞} [Fact (1 ≤ q)] (hp : q ≤ p) (ht : p ≠ ∞) :
    Continuous (lowerExponent hp : W₁ p → W₁ q) := by
  have hq : q ≠ ∞ := ne_of_lt (hp.trans_lt (lt_top_iff_ne_top.mpr ht))
  lift p to ℝ≥0 using ht
  lift q to ℝ≥0 using hq
  have hq' : 1 ≤ q := by exact_mod_cast (show 1 ≤ (q : ℝ≥0∞) from Fact.out)
  have hp' : q ≤ p := by exact_mod_cast hp
  exact (Rellich.lowerExponentCLM (Ω := ball) (m := 1) (𝕜 := ℝ) hq' hp').continuous

theorem lower_trace (hp : 2 ≤ p) (ht : p ≠ ∞) (T : BallTrace) (hT : IsTrace T)
    (S : W₁ p →L[ℝ] Lp ℝ p σ) (hS : IsTrace S) (v : W₁ p) :
    T (lowerExponent hp v) =ᵐ[σ] S v := by
  obtain ⟨hb,hc⟩ := Support.Trace.geometry 4 (0:X) 1 one_pos
  have hd := C1Extension.smooth_density ℝ 4 ball hc.isC1Domain
    (hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure) p ht
  obtain ⟨u,hu,hlim⟩ := mem_closure_iff_seq_limit.mp (hd v)
  have he (n) : T (lowerExponent hp (u n)) =ᵐ[σ] S (u n) := by
    obtain ⟨f,hf,h⟩ := hu n
    exact (hT _ f hf ((lowerExponent_coe hp _ _).trans h)).trans (hS _ f hf h).symm
  have hl := ((T.continuous.comp (lower_continuous hp ht)).tendsto v).comp hlim
  exact tendstoInMeasure_ae_unique
    ((tendstoInMeasure_of_tendsto_Lp hl).congr_left he)
    (tendstoInMeasure_of_tendsto_Lp ((S.continuous.tendsto v).comp hlim))

/-- The normal component of the weighted gradient is the normal component
of the given vector datum. The two traces have different exponents. -/
theorem conormal (hp : 2 ≤ p) (ht : p ≠ ∞) (hl : 0 < lam) (hk : 0 ≤ K)
    (w : Problem p lam K) (T : BallTrace) (hT : IsTrace T)
    (S : W₁ p →L[ℝ] Lp ℝ p σ) (hS : IsTrace S) :
    ∀ᵐ x ∂σ, (∑ i, x i * ∑ j, A w.g i j x * T (derivativePart j w.z) x) =
      ∑ i, x i * S (w.V i) x := by
  obtain ⟨D,_,hc⟩ := uniform hl hk
  obtain ⟨M,hM⟩ := flux_exists w (hc w.g w.hg)
  have he (i : I) : T (current hp w M i) =ᵐ[σ] fun x =>
      (∑ j, A w.g i j x * T (derivativePart j w.z) x) - S (w.V i) x := by
    unfold current
    rw [map_sub,map_sum]
    filter_upwards [Lp.coeFn_sub (∑ j, T (M i j)) (T (lowerExponent hp (w.V i))),
      Lp.coeFn_finsetSum Finset.univ (fun j => T (M i j)),
      lower_trace hp ht T hT S hS (w.V i),
      ae_all_iff.mpr (flux_trace w hM (hc w.g w.hg) hl T hT i)] with x hx hy hz hv
    rw [hx,Pi.sub_apply,hy,Finset.sum_apply,hz]
    simp only [hv]
  filter_upwards [normal_current_zero hp w hM T hT _ radial_normal,ae_all_iff.mpr he]
    with x hx hy
  simpa only [hy,mul_sub,Finset.sum_sub_distrib,sub_eq_zero] using hx

open IndexGeometry.GEO12.InteriorLp

/-- A chart may be chosen for a single reference matrix if its estimates hold
for all nearby values of the cometric at the chart centre. -/
def FrozenEstimate (p : ℝ≥0∞) [Fact (1 ≤ p)] (lam K : ℝ) (a : X)
    (m : SymbolMatrix 4) : Prop :=
  ∃ O : Set (SymbolMatrix 4), IsOpen O ∧ m ∈ O ∧
    ∃ U : Set X, IsOpen U ∧ a ∈ U ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ w : Problem p lam K, matrixAt w.g a ∈ O →
        ∀ α : DerivativeIndex 4 2, (∑ i, natIndex α i) = 2 →
          eLpNorm (w.z.val α) p (μ.restrict U) ≤ ENNReal.ofReal (C * w.size)

theorem of_frozen {a : X} (ha : a ∈ closedBall)
    (h : ∀ m : ↥(matrices lam K), FrozenEstimate p lam K a m) :
    LocalEstimate p lam K a := by
  classical
  unfold FrozenEstimate at h
  choose O ho hm U hu hx C hc he using h
  obtain ⟨s,hs⟩ := (compact_matrices lam K).elim_finite_subcover O ho
    (fun m hmem => mem_iUnion.mpr ⟨⟨m,hmem⟩,hm _⟩)
  refine ⟨⋂ i ∈ s, U i, isOpen_biInter_finset fun i _ => hu i,
    mem_iInter₂.mpr (fun i _ => hx i), ∑ i ∈ s, C i,
    Finset.sum_nonneg (fun i _ => hc i), ?_⟩
  intro w α hα
  obtain ⟨i,hi,hwi⟩ := mem_iUnion₂.mp (hs (matrix_mem w.hg ha))
  have hb : C i ≤ ∑ j ∈ s, C j := Finset.single_le_sum (fun j _ => hc j) hi
  exact (eLpNorm_mono_measure _ (Measure.restrict_mono
    (show (⋂ j ∈ s, U j) ⊆ U i from fun _ hmem => mem_iInter₂.mp hmem i hi) le_rfl)).trans ((he i w hwi α hα).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hb w.size_nonneg)))

end IndexGeometry.GEO12.Neumann.Upgrade.Bulk

namespace IndexGeometry.GEO12.Neumann.Upgrade
open Localization ExpandedFA.PartIV.SharpTraceBound
open IndexGeometry.GEO12.InteriorLp

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {lam K : ℝ}

/-- The smallness threshold precedes the choice of chart. A boundary patch
also incurs the cost of the normal datum, uniform for fixed bounds and cutoff. -/
theorem localized_hessian (hp : 2 < p) (ht : p < 4) (hl : 0 < lam) (hk : 0 < K)
    (b : Bool) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ B : ℝ, 1 ≤ B → ∀ χ : X → ℝ,
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
    ∀ (w : Problem p lam K) (U : Set X) (Φ : OpenPartialHomeomorph X X),
      Patch b w.g δ B χ U Φ →
    ∀ u : S (Ω b) 2 2, Localized b χ Φ w.z u →
    ∀ (e : I × I → Lp ℝ ∞ (ν b)) (F : Lp ℝ p (ν b)),
      (∀ k, ‖e k‖ ≤ δ) → Flat.equation u e F →
      ∀ α, (∑ j, natIndex α j) = 2 →
        eLpNorm (u.val α) p (ν b) ≤ ENNReal.ofReal (C * (‖F‖ + D * w.size)) := by
  have hp1 : 1 < p := lt_trans (by norm_num) hp
  have hfin : p ≠ ∞ := (lt_of_lt_of_le ht le_top).ne
  cases b
  · obtain ⟨δ,C,hd,hC,est⟩ := Flat.full_estimate hp1 hfin
    refine ⟨δ,hd,fun _ _ _ => ⟨C,0,hC,le_rfl,?_⟩⟩
    intro w U Φ _ u _ e F he eq α hα
    obtain ⟨j,k,rfl⟩ := Volume.second_index α hα
    rw [zero_mul,add_zero]
    exact est u e F he eq j k
  · obtain ⟨δ,C,hd,hC,est⟩ := Flat.half_neumann hp1 hfin n
    refine ⟨δ,hd,?_⟩
    intro B hB χ
    obtain ⟨D,hD,flux⟩ := chart_flux p hp ht δ B hd hB χ
    obtain ⟨hb,hc⟩ := Support.Trace.geometry 4 (0 : X) 1 one_pos
    obtain ⟨_,T₂,ht₂,_⟩ := Support.Trace.first ℝ 4 ball hb hc 2 (by norm_num) (by norm_num)
    obtain ⟨_,Tₚ,htₚ,_⟩ := Support.Trace.first ℝ 4 ball hb hc p hp1 hfin
    obtain ⟨S₂,hs₂,_⟩ := coordinate_trace_exists (𝕜 := ℝ) (p := 2) n (by norm_num)
    obtain ⟨Sₚ,hsₚ,_⟩ := coordinate_trace_exists (𝕜 := ℝ) n hfin
    refine ⟨C,D,hC,hD,?_⟩
    intro w U Φ h u hu e F he eq
    have hs : ∀ x ∈ Φ.source ∩ frontier (ball : Set X), ∀ i j, w.g i j x = w.g j i x :=
      fun x hx => (w.hg.2 x (frontier_subset_closure hx.2)).1
    have htr := Bulk.conormal hp.le hfin hl hk.le w T₂ ht₂ Tₚ htₚ
    obtain ⟨G,hG,htrace⟩ := flux w.g U Φ h hs w.z u hu w.size w.size_nonneg w.V
      (fun i => (w.hV i).trans w.data_le_size) T₂ Tₚ ht₂ htₚ htr S₂ Sₚ hs₂ hsₚ
    intro α hα
    apply (est S₂ Sₚ hs₂ hsₚ u e F G he eq htrace α hα).trans
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (add_le_add le_rfl hG) hC)

/-- A common bound for the strong equation and all lower derivatives,
with extended norms on the original H² representative. -/
theorem volume_data (hp : 2 < p) (ht : p < 4) (hl : 0 < lam) (hk : 0 < K) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ w : Problem p lam K,
    ∃ f : Lp ℝ p μ, ‖f‖ ≤ A * w.size ∧
      (∀ α, (∑ j, natIndex α j) ≤ 1 → eLpNorm (w.z.val α) p μ ≤ ENNReal.ofReal (A * w.size)) ∧
      (∀ᵐ x ∂μ, -(∑ i, ∑ j, density w.g x * w.g i j x * w.z.val (hidx j i) x) = f x) := by
  obtain ⟨P,hP,strong⟩ := Bulk.strong_bound hp.le ht hl hk.le
  obtain ⟨L,hL,low⟩ := lowOrder ht
  refine ⟨P+L,add_nonneg hP hL,fun w => ?_⟩
  obtain ⟨f,hf,eq⟩ := strong w
  refine ⟨f,hf.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hL) w.size_nonneg),
    ?_,eq⟩
  intro α hα
  obtain ⟨hm,hn⟩ := low w.z α hα
  rw [← ENNReal.ofReal_toReal hm.eLpNorm_ne_top]
  exact ENNReal.ofReal_le_ofReal (hn.trans (mul_le_mul (le_add_of_nonneg_left hP)
    w.le_size (norm_nonneg _) (add_nonneg hP hL)))

/-- Freeze at a point and a matrix. The chart may vary with the cometric,
while the physical neighborhood and estimate are common to all nearby values. -/
theorem frozen (hp : 2 < p) (ht : p < 4) (hl : 0 < lam) (hk : 0 < K)
    {a : X} (ha : a ∈ closedBall) {m : SymbolMatrix 4} (hm : m ∈ Bulk.matrices lam K) :
    Bulk.FrozenEstimate p lam K a m := by
  classical
  let b := decide (a ∉ (ball : Set X))
  have hb : b = true ↔ a ∉ (ball : Set X) := decide_eq_true_iff
  obtain ⟨δ,hd,hlocal⟩ := localized_hessian hp ht hl hk b
  obtain ⟨O,U,B,χ,ho,hmo,hu,hau,hB,charts⟩ :=
    uniformCharts lam K δ hl hk hd a ha m hm.2
      (fun i j => by simpa only [Real.norm_eq_abs] using hm.1.1 i j) hm.1.2 b hb
  obtain ⟨A,hA,data⟩ := volume_data hp ht hl hk
  obtain ⟨V,hV,transfer⟩ := chartVolume p hp ht δ B hd hB χ
  obtain ⟨C,D,hC,hD,est⟩ := hlocal B hB χ
  refine ⟨O,ho,hmo,U,hu,hau,V * (A + C * (V*A + D)),by positivity,?_⟩
  intro w hw
  obtain ⟨Φ,hΦ⟩ := charts w.g w.hg hw
  obtain ⟨f,hf,hlo,hstrong⟩ := data w
  obtain ⟨u,e,F,hu',he,hF,eq,recover⟩ := transfer b w.g U Φ hΦ (A * w.size)
    (mul_nonneg hA w.size_nonneg) w.z f hf hlo hstrong
  have hh := est w U Φ hΦ u hu' e F he eq
  have hH := mul_nonneg hC (add_nonneg (norm_nonneg F) (mul_nonneg hD w.size_nonneg))
  intro α hα
  apply (recover _ hH hh α hα).trans
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc V,add_mul,mul_assoc C,add_mul,mul_assoc V]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add hF le_rfl) hC)) hV

end IndexGeometry.GEO12.Neumann.Upgrade

namespace IndexGeometry.GEO12.Neumann

/-- Uniform boundary integrability upgrade for any H² representative of
the energy solution of the scalar Neumann problem on the four-ball. -/
theorem upgrade : Specs.IndexGeometry.GEO12.Neumann.upgrade := by
  apply Upgrade.of_local
  intro p _ hp ht lam K hl hk a
  apply Upgrade.Bulk.of_frozen a.property
  intro m
  exact Upgrade.frozen hp ht hl hk a.property m.property

end IndexGeometry.GEO12.Neumann
