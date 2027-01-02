import Mathlib.Tactic.Module
import Mathlib.Topology.UnitInterval
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Sobolev.SobolevCompleteness
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C14ReflexiveExamples
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C14WeakSubsequence
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MetricVariation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MetricTransport
import Mathlib.Tactic.Ring
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ActionMinimum
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ActionChartComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ActionWeakVariation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ActionMomentumSmooth
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ActionChartEquation
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith

noncomputable section
open scoped Manifold ContDiff
open MeasureTheory Set
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
open IndexGeometry.GEO12.ReducedLength
namespace IndexGeometry.GEO12.ActionMinimum
variable {M : Manifold}

private theorem squareDerivative (r : ℝ) (S : Set ℝ) :
    HasDerivWithinAt (fun s : ℝ => s ^ 2) (2 * r) S r := by
  simpa using! ((hasDerivAt_id' r).pow 2).hasDerivWithinAt (s := S)

private theorem squareMaps {τ : ℝ} (h : 0 ≤ τ) :
    MapsTo (fun s : ℝ => s ^ 2) (Icc 0 (Real.sqrt τ)) (Icc 0 τ) := by
  intro r hr
  exact ⟨sq_nonneg r, (pow_le_pow_left₀ hr.1 hr.2 2).trans_eq (Real.sq_sqrt h)⟩

set_option backward.isDefEq.respectTransparency false in
theorem velocity_square (γ : ℝ → M) {τ r : ℝ} (h : 0 < τ)
    (hr : r ∈ Ioc 0 (Real.sqrt τ)) :
    velocity (fun s : ℝ => γ (s ^ 2)) (Icc 0 (Real.sqrt τ)) r =
      (2 * r) • velocity γ (Icc 0 τ) (r ^ 2) := by
  let I := Icc 0 τ
  let J := Icc 0 (Real.sqrt τ)
  let f := fun s : ℝ => s ^ 2
  have hu := uniqueDiffOn_Icc (Real.sqrt_pos.mpr h) r ⟨hr.1.le, hr.2⟩
  change velocity (γ ∘ f) J r = (2 * r) • velocity γ I (f r)
  unfold velocity
  by_cases hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) M.model γ I (f r)
  · have hf := (squareDerivative r J).differentiableWithinAt.mdifferentiableWithinAt
    rw [mfderivWithin_comp r hd hf (squareMaps h.le) hu.uniqueMDiffWithinAt]
    have he : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f J r (1 : ℝ) =
        (2 * r) • (1 : ℝ) := by
      rw [← (squareDerivative r J).derivWithin hu]
      simp only [mfderivWithin_eq_fderivWithin, ← fderivWithin_derivWithin, smul_eq_mul, mul_one]
      rfl
    exact (congrArg (mfderivWithin 𝓘(ℝ, ℝ) M.model γ I (f r)) he).trans (map_smul _ (2 * r) (1 : ℝ))
  · have hn : ¬ MDifferentiableWithinAt 𝓘(ℝ, ℝ) M.model (γ ∘ f) J r := by
      intro hc
      apply hd
      have he : Real.sqrt (f r) = r := Real.sqrt_sq hr.1.le
      have hs := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hr.1.ne')).differentiableAt
      have hm : MapsTo Real.sqrt I J := fun _ hx => ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt hx.2⟩
      have hc' : MDifferentiableWithinAt 𝓘(ℝ, ℝ) M.model (γ ∘ f) J (Real.sqrt (f r)) := he.symm ▸ hc
      exact (hc'.comp (f r) (hs.differentiableWithinAt.mdifferentiableWithinAt) hm).congr
        (fun s hs' => congrArg γ (Real.sq_sqrt hs'.1).symm)
        (congrArg γ (Real.sq_sqrt (sq_nonneg r)).symm)
    rw [mfderivWithin_zero_of_not_mdifferentiableWithinAt hn,
        mfderivWithin_zero_of_not_mdifferentiableWithinAt hd]
    simp; rfl

theorem speedSq_square (γ : ℝ → M) (k : RiemannianMetric M) {τ r : ℝ} (h : 0 < τ)
    (hr : r ∈ Ioc 0 (Real.sqrt τ)) :
    speedSq k (fun s : ℝ => γ (s ^ 2)) (Icc 0 (Real.sqrt τ)) r =
      (2 * r)^2 * speedSq k γ (Icc 0 τ) (r ^ 2) := by
  unfold speedSq
  rw [velocity_square γ h hr]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem action_square (g : ℝ → RiemannianMetric M) (t₀ t : ℝ) (γ : ℝ → M)
    (h : 0 < backwardTime t₀ t) :
    action g t₀ t γ =
      ∫ r in Icc 0 (Real.sqrt (backwardTime t₀ t)),
        speedSq (g (t₀ - r ^ 2)) (fun s : ℝ => γ (s ^ 2))
          (Icc 0 (Real.sqrt (backwardTime t₀ t))) r / 2 +
          2 * r ^ 2 * scalar (g (t₀ - r ^ 2)) (γ (r ^ 2)) := by
  let τ := backwardTime t₀ t
  let S := Ioc 0 (Real.sqrt τ)
  have hm : MonotoneOn (fun r : ℝ => r ^ 2) S :=
    fun _ ha _ _ hab => pow_le_pow_left₀ ha.1.le hab 2
  have him : (fun r : ℝ => r ^ 2) '' S = Ioc 0 τ := by
    ext σ
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨pow_pos hr.1 2, (squareMaps h.le ⟨hr.1.le, hr.2⟩).2⟩
    · intro hs
      exact ⟨Real.sqrt σ, ⟨Real.sqrt_pos.mpr hs.1, Real.sqrt_le_sqrt hs.2⟩, Real.sq_sqrt hs.1.le⟩
  have H := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioc
    (f' := fun r => 2 * r) (fun r _ => squareDerivative r S) hm
    (fun σ => Real.sqrt σ * (scalar (g (t₀ - σ)) (γ σ) +
      speedSq (g (t₀ - σ)) γ (Icc 0 τ) σ))
  rw [him] at H
  unfold action
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc]
  refine H.trans (setIntegral_congr_fun measurableSet_Ioc ?_)
  intro r hr
  dsimp only
  rw [Real.sqrt_sq hr.1.le, speedSq_square γ _ h hr, smul_eq_mul]
  ring

open scoped Topology
private theorem decompose {a x : M} (hx : x ∈ (extChartAt M.model a).source)
    (v : Tangent M x) :
    ∑ i, components a x v i • coordField a i x = v := by
  have hi := isInvertible_mfderiv_extChartAt hx
  apply hi.injective
  rw [map_sum]
  have he (i : Fin M.dim) : components a x (coordField a i x) = Pi.basisFun ℝ (Fin M.dim) i := by
    have h : components a x (coordField a i x) = components a a (basis a i) :=
      (hi.inverse_apply_eq.mp rfl).symm
    rw [h]
    unfold components
    erw [mfderiv_extChartAt_self]
    rfl
  simp only [map_smul]
  change ∑ i, components a x v i • components a x (coordField a i x) = components a x v
  simp_rw [he]
  exact (Pi.basisFun ℝ (Fin M.dim)).sum_repr (components a x v)

set_option backward.isDefEq.respectTransparency false in
theorem continuous_speedSq {g : ℝ → RiemannianMetric M} {I J : Set ℝ}
    (hg : SmoothMetrics g I) {u : ℝ → ℝ} (hu : ContinuousOn u J) (hm : MapsTo u J I)
    {c : ℝ → M} (hc : ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ c J) (hj : UniqueDiffOn ℝ J) :
    ContinuousOn (fun r => speedSq (g (u r)) c J r) J := by
  intro r hr
  let a := c r
  let U := (extChartAt M.model a).source
  have ho : IsOpen U := by simp only [U, extChartAt_source]; exact (chartAt _ a).open_source
  let S := J ∩ c ⁻¹' U
  have hs : r ∈ S := ⟨hr, mem_extChartAt_source a⟩
  have hs' : S ∈ 𝓝[J] r := Filter.inter_mem self_mem_nhdsWithin
    (hc.continuousOn r hr (ho.mem_nhds hs.2))
  have hS : UniqueDiffOn ℝ S := fun s h =>
    (hj s h.1).inter' (hc.continuousOn s h.1 (ho.mem_nhds h.2))
  have hsub : S ⊆ J := inter_subset_left
  let z := (extChartAt M.model a) ∘ c
  have hz : ContDiffOn ℝ ∞ z S := by
    apply contMDiffOn_iff_contDiffOn.mp
    exact contMDiffOn_extChartAt.comp (hc.mono hsub) (fun s h => by simpa [U] using h.2)
  have hv : ContinuousOn (fun s => components a (c s) (velocity c J s)) S := by
    apply (hz.continuousOn_derivWithin hS (by simp)).congr
    intro s h
    have hd := hc.mdifferentiableOn (by simp) s h.1
    have he : MDifferentiableAt M.model 𝓘(ℝ, Model M) (extChartAt M.model a) (c s) :=
      mdifferentiableAt_extChartAt (by simpa [U] using h.2)
    have hq := (hS s h).uniqueMDiffWithinAt
    have e := mfderiv_comp_mfderivWithin s he (hd.mono hsub) hq
    rw [mfderivWithin_subset hsub hq hd, mfderivWithin_eq_fderivWithin] at e
    exact congrArg (fun L => L (1 : ℝ)) e.symm
  have hf (i) : VectorFieldOn M U (coordField a i) := Transport.Native.extend_smooth a _
  have hk (i j) : ContinuousOn (fun s => (g (u s)).g (c s)
      (coordField a i (c s)) (coordField a j (c s))) S :=
    (hg U ho _ _ (hf i) (hf j)).continuousOn.comp
      ((hu.mono hsub).prodMk (hc.continuousOn.mono hsub)) (fun s h => ⟨hm h.1, h.2⟩)
  have hp (i : Fin M.dim) : ContinuousOn (fun s => components a (c s) (velocity c J s) i) S :=
    (continuous_apply i).comp_continuousOn hv
  apply ContinuousWithinAt.mono_of_mem_nhdsWithin _ hs'
  suffices ContinuousOn (fun s => speedSq (g (u s)) c J s) S from this r hs
  apply (continuousOn_finsetSum Finset.univ fun i _ =>
    continuousOn_finsetSum Finset.univ fun j _ => (hp i).mul ((hp j).mul (hk j i))).congr
  intro s h
  unfold speedSq
  dsimp only
  conv_lhs => rw [← decompose (a := a) h.2 (velocity c J s)]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum, Pi.mul_apply]

theorem initialBound_of_smoothRoot {g : ℝ → RiemannianMetric M} {T t₀ t : ℝ}
    (hg : SmoothMetrics g (Ico 0 T)) (ht : 0 ≤ t) (hlt : t < t₀) (hT : t₀ < T)
    {γ : ℝ → M} (hc : SmoothRoot t₀ t γ) : InitialBound g t₀ t γ := by
  let τ := backwardTime t₀ t
  have hτ : 0 < τ := sub_pos.mpr hlt
  let u := fun r : ℝ => t₀ - r ^ 2
  let J := Icc 0 (Real.sqrt τ)
  have hm : MapsTo u J (Ico 0 T) := by
    intro r hr
    have hr' : r ^ 2 ≤ t₀ - t := (squareMaps hτ.le hr).2
    exact ⟨sub_nonneg.mpr (hr'.trans (sub_le_self _ ht)), (sub_le_self _ (sq_nonneg r)).trans_lt hT⟩
  have hu : ContinuousOn u J := (continuous_const.sub (continuous_id.pow 2)).continuousOn
  have h := continuous_speedSq hg hu hm hc (uniqueDiffOn_Icc (Real.sqrt_pos.mpr hτ))
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn h.sqrt
  refine ⟨|B| + 1, τ, by positivity, hτ, ?_⟩
  intro σ hσ _
  have hr : Real.sqrt σ ∈ Ioc 0 (Real.sqrt τ) :=
    ⟨Real.sqrt_pos.mpr hσ.1, Real.sqrt_le_sqrt hσ.2⟩
  have hb := hB (Real.sqrt σ) ⟨hr.1.le, hr.2⟩
  dsimp only [u] at hb
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), speedSq_square γ _ hτ hr,
      Real.sq_sqrt hσ.1.le, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (mul_nonneg (by norm_num) hr.1.le)] at hb
  apply (le_div_iff₀ hr.1).mpr
  dsimp only [τ] at hb
  nlinarith [le_abs_self B, abs_nonneg B]

theorem speedSq_congr {c d : ℝ → M} {J : Set ℝ} (he : EqOn c d J)
    (k : RiemannianMetric M) {r : ℝ} (hr : r ∈ J) :
    speedSq k c J r = speedSq k d J r := by
  let q : TangentBundle M.model M → ℝ := fun v => k.g v.1 v.2 v.2
  exact congrArg q (tangentMapWithin_congr (I := 𝓘(ℝ, ℝ)) (I' := M.model)
    he (⟨r, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) hr)


def RootAdmissible (g : ℝ → RiemannianMetric M) (t₀ : ℝ) (p : M) (t : ℝ) (x : M)
    (c : ℝ → M) : Prop :=
  let b := Real.sqrt (backwardTime t₀ t)
  let J := Icc 0 b
  c 0 = p ∧ c b = x ∧ CurveAC c J ∧ IntegrableOn (speedSq (g t₀) c J) J

def rootAction (g : ℝ → RiemannianMetric M) (t₀ t : ℝ) (c : ℝ → M) : ℝ :=
  let J := Icc 0 (Real.sqrt (backwardTime t₀ t))
  ∫ r in J, speedSq (g (t₀ - r^2)) c J r / 2 +
    2 * r^2 * scalar (g (t₀ - r^2)) (c r)

variable {g : ℝ → RiemannianMetric M} {t₀ t : ℝ} {p x : M}

theorem toRoot {γ : ℝ → M} (h : 0 < backwardTime t₀ t) (ha : Admissible g t₀ p t x γ) :
    RootAdmissible g t₀ p t x (fun r : ℝ => γ (r^2)) ∧
    action g t₀ t γ = rootAction g t₀ t (fun r : ℝ => γ (r^2)) :=
  ⟨⟨by simpa using ha.1, by simpa [Real.sq_sqrt h.le] using ha.2.1, ha.2.2⟩,
   action_square g t₀ t γ h⟩

theorem fromRoot {c : ℝ → M} (h : 0 < backwardTime t₀ t) (ha : RootAdmissible g t₀ p t x c) :
    Admissible g t₀ p t x (c ∘ Real.sqrt) ∧
    action g t₀ t (c ∘ Real.sqrt) = rootAction g t₀ t c := by
  let J := Icc 0 (Real.sqrt (backwardTime t₀ t))
  let d := fun r : ℝ => c (Real.sqrt (r ^ 2))
  have he : EqOn d c J := fun _ hr => congrArg c (Real.sqrt_sq hr.1)
  obtain ⟨hp,hx,⟨hc,hac⟩,hi⟩ := ha
  constructor
  · refine ⟨by simpa using hp, hx, ⟨hc.congr he, ?_⟩, ?_⟩
    · intro a u v hs hm
      have H : MapsTo c (uIcc u v) (extChartAt M.model a).source := by
        intro r hr
        rw [← he (hs hr)]
        exact hm hr
      exact (hac a u v hs H).congr (fun r hr => congrArg _ (he (hs hr)).symm)
    · exact hi.congr_fun (fun r hr => (speedSq_congr he _ hr).symm) measurableSet_Icc
  · rw [action_square g t₀ t _ h]
    apply setIntegral_congr_fun measurableSet_Icc
    intro r hr
    exact congrArg₂ (· + ·) (congrArg (· / 2) (speedSq_congr he _ hr))
      (congrArg (fun y => 2 * r ^ 2 * scalar (g (t₀ - r ^ 2)) y) (he hr))

theorem attainment_of_root_minimum (h : 0 < backwardTime t₀ t)
    {c : ℝ → M} (hc : RootAdmissible g t₀ p t x c)
    (hm : ∀ d, RootAdmissible g t₀ p t x d → rootAction g t₀ t c ≤ rootAction g t₀ t d) :
    ∃ γ, Admissible g t₀ p t x γ ∧ action g t₀ t γ = leastAction g t₀ p t x ∧
      ∀ η, Admissible g t₀ p t x η → action g t₀ t γ ≤ action g t₀ t η := by
  obtain ⟨ha,he⟩ := fromRoot h hc
  have hl : ∀ η, Admissible g t₀ p t x η →
      action g t₀ t (c ∘ Real.sqrt) ≤ action g t₀ t η := by
    intro η hη
    obtain ⟨hd,he'⟩ := toRoot h hη
    rw [he, he']
    exact hm _ hd
  refine ⟨_,ha,?_,hl⟩
  unfold leastAction
  symm
  apply IsLeast.csInf_eq
  refine ⟨⟨_,ha,rfl⟩, ?_⟩
  rintro _ ⟨η,hη,rfl⟩
  exact hl η hη

open Filter

/-- Sequential compactness with lower semicontinuity along the extracted
subsequence suffices. In particular it rules out escape to minus infinity. -/
theorem attainment_of_subsequence (h : 0 < backwardTime t₀ t)
    (hne : ∃ c, RootAdmissible g t₀ p t x c)
    (hsub : ∀ (c : ℕ → ℝ → M) (B : ℝ),
      (∀ n, RootAdmissible g t₀ p t x (c n)) → (∀ n, rootAction g t₀ t (c n) ≤ B) →
      ∃ (d : ℝ → M) (φ : ℕ → ℕ), RootAdmissible g t₀ p t x d ∧ StrictMono φ ∧
        ∀ a < rootAction g t₀ t d, ∀ᶠ n in atTop, a < rootAction g t₀ t (c (φ n))) :
    ∃ γ, Admissible g t₀ p t x γ ∧ action g t₀ t γ = leastAction g t₀ p t x ∧
      ∀ η, Admissible g t₀ p t x η → action g t₀ t γ ≤ action g t₀ t η := by
  let S := rootAction g t₀ t '' {c | RootAdmissible g t₀ p t x c}
  have hn : S.Nonempty := by
    obtain ⟨c,hc⟩ := hne
    exact ⟨_, c, hc, rfl⟩
  have hb : BddBelow S := by
    by_contra! H
    have hh (n : ℕ) : ∃ c, RootAdmissible g t₀ p t x c ∧ rootAction g t₀ t c < -(n : ℝ) := by
      by_contra! hf
      apply H
      refine ⟨-(n : ℝ), ?_⟩
      rintro _ ⟨c,hc,rfl⟩
      exact hf c hc
    choose c hc hc' using hh
    obtain ⟨d,φ,_,hφ,hd⟩ := hsub c 0 hc (fun n => (hc' n).le.trans (neg_nonpos.mpr (by positivity)))
    have ht : Tendsto (fun n => (φ n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
    obtain ⟨n,h₁,h₂⟩ := ((hd _ (sub_one_lt (rootAction g t₀ t d))).and
      (ht.eventually (eventually_gt_atTop (1 - rootAction g t₀ t d)))).exists
    linarith [hc' (φ n)]
  obtain ⟨u,hu,ht,hs⟩ := exists_seq_tendsto_sInf hn hb
  choose c hc hc' using hs
  obtain ⟨d,φ,hd,hφ,hl⟩ := hsub c (u 0) hc (fun n => (hc' n).trans_le (hu (Nat.zero_le n)))
  apply attainment_of_root_minimum h hd
  intro e he
  suffices rootAction g t₀ t d ≤ sInf S from this.trans (csInf_le hb ⟨e,he,rfl⟩)
  by_contra! H
  obtain ⟨a,ha,ha'⟩ := exists_between H
  obtain ⟨n,hn₁,hn₂⟩ := ((hl a ha').and ((ht.comp hφ.tendsto_atTop).eventually
    (gt_mem_nhds ha))).exists
  exact (hn₁.trans_le (hc' (φ n)).le).not_ge (le_of_lt hn₂)


/-- Smooth reachability, with no choice of parametrization outside [0,1]. -/
private def Reach (y z : M) : Prop :=
  ∃ c : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) M.model ∞ c ∧ c 0 = y ∧ c 1 = z

private theorem Reach.symm {y z : M} (h : Reach y z) : Reach z y := by
  obtain ⟨c,hc,h₀,h₁⟩ := h
  refine ⟨c ∘ (fun r : ℝ => 1 - r), hc.comp ?_, by simp [h₁], by simp [h₀]⟩
  rw [contMDiff_iff_contDiff]
  fun_prop

open Real (smoothTransition)
private theorem Reach.trans {y z w : M} (h : Reach y z) (k : Reach z w) : Reach y w := by
  obtain ⟨c,hc,h₀,h₁⟩ := h
  obtain ⟨d,hd,k₀,k₁⟩ := k
  let u := fun s : ℝ => smoothTransition (3*s)
  let v := fun s : ℝ => smoothTransition (3*s-2)
  have hu : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ u := by
    rw [contMDiff_iff_contDiff]
    exact Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun s : ℝ => 3*s))
  have hv : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ v := by
    rw [contMDiff_iff_contDiff]
    exact Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun s : ℝ => 3*s-2))
  have he : c ∘ u =ᶠ[𝓝 (1/2 : ℝ)] d ∘ v := by
    filter_upwards [Ioo_mem_nhds (show (1:ℝ)/3 < 1/2 by norm_num)
      (show (1:ℝ)/2 < 2/3 by norm_num)] with s hs
    dsimp only [Function.comp_apply, u,v]
    rw [Real.smoothTransition.one_of_one_le (by linarith [hs.1]),
        Real.smoothTransition.zero_of_nonpos (by linarith [hs.2]), h₁,k₀]
  exact ⟨_, (hc.comp hu).piecewise_Iic (hd.comp hv) he,
    by norm_num [Set.piecewise, u, h₀], by norm_num [Set.piecewise, v, k₁]⟩

private theorem nearby_reach (h : Closed M) (y : M) : ∀ᶠ z in 𝓝 y, Reach y z := by
  let e := extChartAt M.model y
  have hy : M.model.IsInteriorPoint y := by
    apply (M.model.isInteriorPoint_or_isBoundaryPoint y).resolve_right
    change y ∉ M.model.boundary M
    simp [h.2]
  have ht : e.target ∈ 𝓝 (e y) := mem_interior_iff_mem_nhds.mp
    (M.model.isInteriorPoint_iff.mp hy)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp ht
  have hs : IsOpen e.source := by
    simp only [e, extChartAt_source]
    exact (chartAt _ y).open_source
  have he : ContinuousAt e y := continuousAt_extChartAt y
  filter_upwards [hs.mem_nhds (mem_extChartAt_source y), he (Metric.ball_mem_nhds _ hε)]
    with z hz hz'
  let q := fun r : ℝ => (1 - smoothTransition r) • e y + smoothTransition r • e z
  have hq : ContDiff ℝ ∞ q := by
    have ht' : ContDiff ℝ ∞ smoothTransition := Real.smoothTransition.contDiff
    exact ((contDiff_const.sub ht').smul contDiff_const).add (ht'.smul contDiff_const)
  have hm : MapsTo q univ e.target := by
    intro r _
    exact hball (convex_ball (e y) ε (Metric.mem_ball_self hε) hz'
      (sub_nonneg.mpr (Real.smoothTransition.le_one r)) (Real.smoothTransition.nonneg r)
      (sub_add_cancel _ _))
  refine ⟨e.symm ∘ q, ?_, ?_, ?_⟩
  · rw [← contMDiffOn_univ]
    exact (contMDiffOn_extChartAt_symm y).comp hq.contMDiff.contMDiffOn hm
  · simpa [q] using e.left_inv (mem_extChartAt_source y)
  · simpa [q] using e.left_inv hz

theorem smooth_path (h : Closed M) (hx : x ∈ connectedComponent p) {b : ℝ} (hb : 0 < b) :
    ∃ c : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) M.model ∞ c ∧ c 0 = p ∧ c b = x := by
  let S := {y : M | Reach p y}
  have hs : IsClopen S := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro y hy
      filter_upwards [nearby_reach h y] with z hz
      exact fun h' => hy (Reach.trans h' hz.symm)
    · rw [isOpen_iff_mem_nhds]
      intro y hy
      filter_upwards [nearby_reach h y] with z hz
      exact Reach.trans hy hz
  have hp : p ∈ S := ⟨fun _ => p, contMDiff_const,rfl,rfl⟩
  obtain ⟨c,hc,h₀,h₁⟩ := hs.connectedComponent_subset hp hx
  refine ⟨c ∘ (fun s : ℝ => s/b),hc.comp ?_,by simp [h₀],by simp [hb.ne',h₁]⟩
  rw [contMDiff_iff_contDiff]
  exact contDiff_id.div_const _

theorem curveAC_of_smooth {J : Set ℝ} {c : ℝ → M}
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ c J) : CurveAC c J := by
  refine ⟨hc.continuousOn, ?_⟩
  intro a u v hs hm
  have hz : ContDiffOn ℝ ∞ (extChartAt M.model a ∘ c) (uIcc u v) := by
    apply contMDiffOn_iff_contDiffOn.mp
    exact contMDiffOn_extChartAt.comp (hc.mono hs) (fun s h => by simpa using hm h)
  obtain ⟨K,hK⟩ := hz.exists_lipschitzOnWith (by simp) (convex_Icc _ _) isCompact_uIcc
  exact hK.absolutelyContinuousOnInterval

theorem exists_rootAdmissible {T : ℝ} (h : Closed M) (hg : IsFlow g (Ico 0 T))
    (hd : RegularDomain T t₀ p t x) : ∃ c, RootAdmissible g t₀ p t x c := by
  obtain ⟨ht,hlt,hT,hx⟩ := hd
  have hb : 0 < Real.sqrt (backwardTime t₀ t) := Real.sqrt_pos.mpr (sub_pos.mpr hlt)
  obtain ⟨c,hc,hp,hx'⟩ := smooth_path h hx hb
  refine ⟨c,hp,hx',curveAC_of_smooth hc.contMDiffOn,?_⟩
  have hm : MapsTo (fun _ : ℝ => t₀) (Icc 0 (Real.sqrt (backwardTime t₀ t))) (Ico 0 T) :=
    fun _ _ => ⟨ht.trans hlt.le,hT⟩
  exact (continuous_speedSq hg.1 continuousOn_const hm hc.contMDiffOn
    (uniqueDiffOn_Icc hb)).integrableOn_Icc

/-- Squared norm in a fixed chart, with the model vector as a free argument. -/
def coordQuad (k : RiemannianMetric M) (a y : M) (v : Model M) : ℝ :=
  let w := ∑ i, v i • coordField a i y
  k.g y w w

theorem coordQuad_components (k : RiemannianMetric M) {a y : M}
    (hy : y ∈ (extChartAt M.model a).source) (v : Tangent M y) :
    coordQuad k a y (components a y v) = k.g y v v := by
  simp only [coordQuad, decompose hy]

theorem coordQuad_smul (k : RiemannianMetric M) (a y : M) (v : Model M) (r : ℝ) :
    coordQuad k a y (r • v) = r^2 * coordQuad k a y v := by
  simp only [coordQuad, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum,
    map_smul, LinearMap.smul_apply]
  ring

theorem coordQuad_pos (k : RiemannianMetric M) {a y : M}
    (hy : y ∈ (extChartAt M.model a).source) {v : Model M} (hv : v ≠ 0) :
    0 < coordQuad k a y v := by
  apply k.positive
  intro hz
  apply hv
  have hi := isInvertible_mfderiv_extChartAt hy
  have he (i : Fin M.dim) : components a y (coordField a i y) = Pi.basisFun ℝ (Fin M.dim) i := by
    have h : components a y (coordField a i y) = components a a (basis a i) :=
      (hi.inverse_apply_eq.mp rfl).symm
    rw [h]
    unfold components
    erw [mfderiv_extChartAt_self]
    rfl
  have e : components a y (∑ i, v i • coordField a i y) = 0 := by
    rw [hz]
    exact map_zero _
  unfold components at e
  rw [map_sum] at e
  simp only [map_smul] at e
  change ∑ i, v i • components a y (coordField a i y) = 0 at e
  simp_rw [he] at e
  exact ((Pi.basisFun ℝ (Fin M.dim)).sum_repr v).symm.trans e

theorem continuousOn_coordQuad {I : Set ℝ} (hg : SmoothMetrics g I) (a : M) :
    ContinuousOn (fun z : (ℝ × M) × Model M => coordQuad (g z.1.1) a z.1.2 z.2)
      ((I ×ˢ (extChartAt M.model a).source) ×ˢ univ) := by
  have ho : IsOpen (extChartAt M.model a).source := by
    rw [extChartAt_source]
    exact (chartAt _ a).open_source
  have hf (i) : VectorFieldOn M (extChartAt M.model a).source (coordField a i) :=
    Transport.Native.extend_smooth a _
  have hk (i j) := (hg _ ho _ _ (hf i) (hf j)).continuousOn
  have hp (i : Fin M.dim) : Continuous (fun z : (ℝ × M) × Model M => z.2 i) :=
    (continuous_apply i).comp continuous_snd
  apply (continuousOn_finsetSum Finset.univ fun i _ =>
    continuousOn_finsetSum Finset.univ fun j _ => (hp i).continuousOn.mul
      ((hp j).continuousOn.mul ((hk j i).comp continuous_fst.continuousOn
        (fun _ hz => hz.1)))).congr
  intro z _
  simp only [coordQuad, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum, Pi.mul_apply, Function.comp_apply]

/-- Uniform comparison with the coordinate norm, including empty patches
and the case of zero-dimensional model spaces. -/
theorem coordQuad_bounds {I L : Set ℝ} {K : Set M} {a : M}
    (hg : SmoothMetrics g I) (hl : IsCompact L) (hli : L ⊆ I)
    (hk : IsCompact K) (hka : K ⊆ (extChartAt M.model a).source) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ L, ∀ y ∈ K, ∀ v : Model M,
      coordQuad (g s) a y v ≤ C * ‖v‖^2 ∧ ‖v‖^2 ≤ C * coordQuad (g s) a y v := by
  let S := (L ×ˢ K) ×ˢ Metric.sphere (0 : Model M) 1
  let Q := fun z : (ℝ × M) × Model M => coordQuad (g z.1.1) a z.1.2 z.2
  have hs : IsCompact S := (hl.prod hk).prod (isCompact_sphere _ _)
  have hc : ContinuousOn Q S := (continuousOn_coordQuad hg a).mono
    (fun _ hz => ⟨⟨hli hz.1.1,hka hz.1.2⟩,mem_univ _⟩)
  have hp : ∀ z ∈ S, 0 < Q z := by
    intro z hz
    apply coordQuad_pos _ (hka hz.1.2)
    have h : ‖z.2‖ = 1 := by simpa [Metric.mem_sphere] using hz.2
    exact fun e => by simp [e] at h
  obtain ⟨A,hA⟩ := hs.exists_bound_of_continuousOn hc
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn (hc.inv₀ (fun z hz => (hp z hz).ne'))
  let C := |A| + |B| + 1
  refine ⟨C,by unfold C; positivity,?_⟩
  intro s hs' y hy v
  by_cases hv : v = 0
  · simp [hv,coordQuad]
  let w := ‖v‖⁻¹ • v
  let z := ((s,y),w)
  have hn := norm_ne_zero_iff.mpr hv
  have hz : z ∈ S := ⟨⟨hs',hy⟩,by simp [z,w,norm_smul,hn]⟩
  have hu : Q z ≤ C := by
    have H := hA z hz
    rw [Real.norm_eq_abs] at H
    unfold C
    linarith [le_abs_self (Q z), le_abs_self A, abs_nonneg B]
  have hd : 1 ≤ C * Q z := by
    apply (div_le_iff₀ (hp z hz)).mp
    rw [one_div]
    have H := hB z hz
    change ‖(Q z)⁻¹‖ ≤ B at H
    rw [Real.norm_eq_abs] at H
    unfold C
    linarith [le_abs_self ((Q z)⁻¹), le_abs_self B, abs_nonneg A]
  have he : coordQuad (g s) a y v = ‖v‖^2 * Q z := by
    change _ = ‖v‖^2 * coordQuad (g s) a y w
    rw [← coordQuad_smul, show ‖v‖ • w = v from smul_inv_smul₀ hn v]
  rw [he]
  constructor
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hu (sq_nonneg _)
  · calc
      _ = ‖v‖^2 * 1 := by ring
      _ ≤ ‖v‖^2 * (C * Q z) := mul_le_mul_of_nonneg_left hd (sq_nonneg _)
      _ = _ := by ring

theorem metric_comparison {I L : Set ℝ} (h : Closed M) (hg : SmoothMetrics g I)
    (hl : IsCompact L) (hli : L ⊆ I) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : M, ∀ s ∈ L, ∀ u ∈ L, ∀ v : Tangent M y,
      (g s).g y v v ≤ C * (g u).g y v v := by
  let P := fun K : Set M => ∃ C : ℝ, 0 < C ∧ ∀ y ∈ K, ∀ s ∈ L, ∀ u ∈ L,
    ∀ v : Tangent M y, (g s).g y v v ≤ C * (g u).g y v v
  let _ : CompactSpace M := h.1
  suffices P univ by
    obtain ⟨C,hC,H⟩ := this
    exact ⟨C,hC, fun y => H y (mem_univ _)⟩
  apply isCompact_univ.induction_on (p := P)
  · exact ⟨1,one_pos,by simp⟩
  · rintro A B hab ⟨C,hC,H⟩
    exact ⟨C,hC,fun y hy => H y (hab hy)⟩
  · rintro A B ⟨C,hC,H⟩ ⟨D,hD,G⟩
    refine ⟨max C D, lt_max_of_lt_left hC, ?_⟩
    intro y hy s hs u hu v
    have hn : 0 ≤ (g u).g y v v := by
      by_cases hv : v = 0
      · simp [hv]
      exact ((g u).positive y v hv).le
    rcases hy with ha | hb
    · exact (H y ha s hs u hu v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn)
    · exact (G y hb s hs u hu v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hn)
  · intro a _
    have ho : IsOpen (extChartAt M.model a).source := by
      rw [extChartAt_source]
      exact (chartAt _ a).open_source
    obtain ⟨K,hk,ha,hka⟩ := exists_compact_subset ho (mem_extChartAt_source a)
    obtain ⟨C,hC,H⟩ := coordQuad_bounds hg hl hli hk hka
    refine ⟨K,mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ha),
      C*C,mul_pos hC hC,?_⟩
    intro y hy s hs u hu v
    have h₁ := (H s hs y hy (components a y v)).1
    have h₂ := (H u hu y hy (components a y v)).2
    rw [coordQuad_components _ (hka hy)] at h₁ h₂
    rw [mul_assoc]
    exact h₁.trans (mul_le_mul_of_nonneg_left h₂ hC.le)

open Support.SpatialTimeDerivative
open private chartSmooth pull domain timeRate uniqueDomain from
  MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SpatialTimeDerivative
open ConnectionTimeDerivative
open private detSmooth from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ConnectionTimeDerivative

private theorem timeSmooth {I : Set ℝ} {U : Set M} (ho : IsOpen U)
    (hi : Convex ℝ I) (hn : I.Nontrivial) {F R : ℝ → M → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => F p.1 p.2) (I ×ˢ U))
    (hr : ∀ s ∈ I, ∀ y ∈ U, HasDerivWithinAt (fun t => F t y) (R s y) I s) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => R p.1 p.2) (I ×ˢ U) := by
  have hu := uniqueDomain M hi hn
  have ht := uniqueDiffOn_convex hi (hi.nontrivial_iff_nonempty_interior.mp hn)
  rintro ⟨s,z⟩ ⟨hs,hz⟩
  let e := extChartAt M.model z
  have he : ContMDiffAt M.model 𝓘(ℝ, Model M) ∞ e z :=
    contMDiffAt_extChartAt' (mem_chart_source _ _)
  have hq : ContMDiffAt (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ × Model M) ∞
      (fun p : ℝ × M => (p.1,e p.2)) (s,z) :=
    contMDiffAt_fst.prodMk_space (he.comp (s,z) contMDiffAt_snd)
  have hd := (chartSmooth (F := F) ho hf hs hz (mem_extChartAt_source z)).fderivWithin_right
    (m := ∞) hu (by simp) ⟨hs,mem_range_self _⟩
  have hd' := hd.contMDiffWithinAt.comp (s,z) (hq.contMDiffWithinAt (s := I ×ˢ U))
    (by intro p hp; exact ⟨hp.1,mem_range_self _⟩)
  have eq (t : ℝ) (y : M) (hit : t ∈ I) (hy : y ∈ U) (hey : y ∈ e.source) :
      R t y = fderivWithin ℝ (pull F z) (domain M I) (t,e y) (1,0) := by
    have H := timeRate (S := range M.model) (z := e y) (mem_range_self _)
      ((chartSmooth (F := F) ho hf hit hy hey).differentiableWithinAt (by simp)).hasFDerivWithinAt
    rw [← H.derivWithin (ht _ hit), ← (hr t hit y hy).derivWithin (ht _ hit)]
    simp only [pull, e, (extChartAt M.model z).left_inv hey]
  apply (hd'.clm_apply (contMDiffWithinAt_const (c := ((1:ℝ),(0 : Model M))))).congr_of_eventuallyEq
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (continuous_snd.continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_source (I := M.model) z).mem_nhds (mem_extChartAt_source z)))] with p hp he'
    exact eq _ _ hp.1 hp.2 he'
  · exact eq _ _ hs hz (mem_extChartAt_source z)

private theorem exists_coordFrame (a y : M) (hy : y ∈ (extChartAt M.model a).source) :
    ∃ b : Frame M y, ∀ i, b i = coordField a i y := by
  obtain ⟨A,hA⟩ := isInvertible_mfderiv_extChartAt hy
  refine ⟨(Pi.basisFun ℝ (Fin M.dim)).map A.symm.toLinearEquiv, ?_⟩
  intro i
  apply A.injective
  change A (A.symm (Pi.basisFun ℝ (Fin M.dim) i)) = _
  erw [A.apply_symm_apply]
  change _ = A.toContinuousLinearMap (coordField a i y)
  erw [hA, ← TensorCalculus.coord_basis (x := a) i]
  exact (isInvertible_mfderiv_extChartAt hy).inverse_apply_eq.mp rfl


private theorem scalar_chart {I : Set ℝ} (hg : IsFlow g I) (hi : Convex ℝ I)
    (hn : I.Nontrivial) (a : M) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => scalar (g p.1) p.2) (I ×ˢ (extChartAt M.model a).source) := by
  let U := (extChartAt M.model a).source
  have ho : IsOpen U := isOpen_extChartAt_source a
  let A := fun p : ℝ × M => Matrix.of fun i j =>
    (g p.1).g p.2 (coordField a i p.2) (coordField a j p.2)
  let V := fun s y => Real.sqrt (A (s,y)).det
  have he (y : M) (hy : y ∈ U) :
      ∃ b : Frame M y, ∀ s : ℝ, A (s,y) = gram (g s) y b := by
    obtain ⟨b,hb⟩ := exists_coordFrame a y hy
    refine ⟨b,fun s => ?_⟩
    ext i j
    simp [A,gram,hb]
  have hp (s : ℝ) (y : M) (hy : y ∈ U) : 0 < (A (s,y)).det := by
    obtain ⟨b,hb⟩ := he y hy
    rw [hb]
    exact (Transport.Native.gramPositive (g s) y b).det_pos
  have hf (i) : VectorFieldOn M U (coordField a i) := Transport.Native.extend_smooth a _
  have hv : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => V p.1 p.2) (I ×ˢ U) := by
    have hd := detSmooth (S := I ×ˢ U) A (fun i j => hg.1 _ ho _ _ (hf i) (hf j))
    intro p h
    exact (Real.contDiffAt_sqrt (n := ∞) (hp p.1 p.2 h.2).ne').contMDiffAt.comp_contMDiffWithinAt
      p (hd p h)
  have hr (s : ℝ) (hs : s ∈ I) (y : M) (hy : y ∈ U) :
      HasDerivWithinAt (fun t => V t y) (-scalar (g s) y * V s y) I s := by
    obtain ⟨b,hb⟩ := he y hy
    simp only [V,hb]
    exact MetricVariation.volumeFlow y hg hs b
  have hD := timeSmooth (F := V) (R := fun s y => -scalar (g s) y * V s y) ho hi hn hv hr
  apply (hD.neg.div₀ hv (fun p h => (Real.sqrt_pos.mpr (hp p.1 p.2 h.2)).ne')).congr
  intro p h
  have hne : V p.1 p.2 ≠ 0 := (Real.sqrt_pos.mpr (hp p.1 p.2 h.2)).ne'
  simp [neg_mul, hne]

theorem scalar_smooth {I : Set ℝ} (hg : IsFlow g I) (hi : Convex ℝ I)
    (hn : I.Nontrivial) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => scalar (g p.1) p.2) (I ×ˢ univ) := by
  intro p hp
  apply (scalar_chart hg hi hn p.2 p ⟨hp.1,mem_extChartAt_source _⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (continuous_snd.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := M.model) p.2).mem_nhds (mem_extChartAt_source p.2)))] with q h hq
  exact ⟨h.1,hq⟩

theorem scalar_bound {T : ℝ} (h : Closed M) (hg : IsFlow g (Ico 0 T))
    (hd : RegularDomain T t₀ p t x) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Icc t t₀, ∀ y : M, |scalar (g s) y| ≤ B := by
  obtain ⟨ht,hlt,hT,_⟩ := hd
  let _ : CompactSpace M := h.1
  have hn : (Ico 0 T).Nontrivial := ⟨t,⟨ht,hlt.trans hT⟩,t₀,⟨ht.trans hlt.le,hT⟩,hlt.ne⟩
  have hc := (scalar_smooth hg (convex_Ico _ _) hn).continuousOn
  have hs : Icc t t₀ ×ˢ (univ : Set M) ⊆ Ico 0 T ×ˢ univ :=
    fun _ hz => ⟨⟨ht.trans hz.1.1,hz.1.2.trans_lt hT⟩,hz.2⟩
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn (hc.mono hs)
  exact ⟨|B|,abs_nonneg _,fun s hs y => by
    simpa using (hB (s,y) ⟨hs,mem_univ _⟩).trans (le_abs_self B)⟩

set_option backward.isDefEq.respectTransparency false in
theorem velocity_components {c : ℝ → M} {J : Set ℝ} {a : M} {r : ℝ}
    (hr : J ∈ 𝓝 r) (hc : ContinuousOn c J) (ha : c r ∈ (extChartAt M.model a).source) :
    components a (c r) (velocity c J r) = deriv (extChartAt M.model a ∘ c) r := by
  let e := extChartAt M.model a
  have hd : MDifferentiableAt M.model 𝓘(ℝ, Model M) e (c r) :=
    mdifferentiableAt_extChartAt (by simpa using ha)
  unfold velocity components
  rw [mfderivWithin_of_mem_nhds hr]
  by_cases h : MDifferentiableAt 𝓘(ℝ, ℝ) M.model c r
  · have eq := mfderiv_comp r hd h
    rw [mfderiv_eq_fderiv] at eq
    exact congrArg (fun L => L (1 : ℝ)) eq.symm
  have hn : ¬ DifferentiableAt ℝ (e ∘ c) r := by
    intro he
    apply h
    have hi := mdifferentiableWithinAt_extChartAt_symm (e.map_source ha)
    have hm := hi.comp r he.mdifferentiableAt.mdifferentiableWithinAt
      (show (univ : Set ℝ) ⊆ (e ∘ c) ⁻¹' range M.model from fun _ _ => mem_range_self _)
    apply (hm.mdifferentiableAt univ_mem).congr_of_eventuallyEq
    filter_upwards [(hc.continuousAt hr) ((isOpen_extChartAt_source a).mem_nhds ha)] with s hs
    exact (e.left_inv hs).symm
  rw [deriv_zero_of_not_differentiableAt hn, mfderiv_zero_of_not_mdifferentiableAt h]
  exact map_zero _

theorem speedSq_nonneg (k : RiemannianMetric M) (c : ℝ → M) (J : Set ℝ) (r : ℝ) :
    0 ≤ speedSq k c J r := by
  unfold speedSq
  by_cases hv : velocity c J r = 0
  · simp [hv]
  exact (k.positive _ _ hv).le

private theorem measurable_speed_local {I S : Set ℝ} {b : ℝ} {u : ℝ → ℝ}
    {c : ℝ → M} {a : M} (hg : SmoothMetrics g I)
    (hu : ContinuousOn u S) (hm : MapsTo u S I)
    (hc : ContinuousOn c (Icc 0 b)) (hs : S ⊆ Icc 0 b)
    (ha : MapsTo c S (extChartAt M.model a).source) (hS : MeasurableSet S) :
    AEStronglyMeasurable (fun r => speedSq (g (u r)) c (Icc 0 b) r) (volume.restrict S) := by
  let μ := volume.restrict S
  let D := deriv (extChartAt M.model a ∘ c)
  have hv (i : Fin M.dim) : AEStronglyMeasurable (fun r => D r i) μ :=
    ((measurable_pi_apply i).comp (show Measurable D from measurable_deriv (extChartAt M.model a ∘ c))).aestronglyMeasurable
  have hf (i) : VectorFieldOn M (extChartAt M.model a).source (coordField a i) :=
    Transport.Native.extend_smooth a _
  have hk (i j) : AEStronglyMeasurable (fun r => (g (u r)).g (c r)
      (coordField a i (c r)) (coordField a j (c r))) μ :=
    ((hg _ (isOpen_extChartAt_source a) _ _ (hf i) (hf j)).continuousOn.comp
      (hu.prodMk (hc.mono hs)) (fun _ h => ⟨hm h,ha h⟩)).aestronglyMeasurable hS
  apply (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ =>
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ =>
      (hv i).mul ((hv j).mul (hk j i))).congr
  have hI : ∀ᵐ r ∂μ, r ∈ Ioo 0 b := by
    have hJ : ∀ᵐ r ∂volume.restrict (Icc 0 b), r ∈ Ioo 0 b := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      exact ae_restrict_mem measurableSet_Ioo
    exact ae_mono (Measure.restrict_mono hs le_rfl) hJ
  filter_upwards [hI,ae_restrict_mem hS] with r hr h
  have hd : components a (c r) (velocity c (Icc 0 b) r) = D r :=
    velocity_components (Icc_mem_nhds hr.1 hr.2) hc (ha h)
  unfold speedSq
  rw [← coordQuad_components _ (ha h), hd]
  simp only [coordQuad, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum, Pi.mul_apply]

theorem integrable_speed {I L : Set ℝ} {b : ℝ} {u : ℝ → ℝ} {c : ℝ → M}
    (h : Closed M) (hg : SmoothMetrics g I) (hl : IsCompact L) (hli : L ⊆ I)
    (ht : t₀ ∈ L) (hu : ContinuousOn u (Icc 0 b)) (hm : MapsTo u (Icc 0 b) L)
    (hc : ContinuousOn c (Icc 0 b)) (he : IntegrableOn (speedSq (g t₀) c (Icc 0 b)) (Icc 0 b)) :
    IntegrableOn (fun r => speedSq (g (u r)) c (Icc 0 b) r) (Icc 0 b) := by
  obtain ⟨C,_,hC⟩ := metric_comparison h hg hl hli
  apply isCompact_Icc.induction_on (p := fun S =>
    IntegrableOn (fun r => speedSq (g (u r)) c (Icc 0 b) r) S volume)
  · simp
  · exact fun _ _ hsub hi => hi.mono_set hsub
  · exact fun _ _ h₁ h₂ => h₁.union h₂
  intro r hr
  obtain ⟨O,ho,hro,hO⟩ := mem_nhdsWithin.mp
    (hc r hr ((isOpen_extChartAt_source (I := M.model) (c r)).mem_nhds (mem_extChartAt_source _)))
  refine ⟨O ∩ Icc 0 b,inter_mem (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hro))
    self_mem_nhdsWithin,?_⟩
  have hsub : O ∩ Icc 0 b ⊆ Icc 0 b := inter_subset_right
  have hme := measurable_speed_local (a := c r) hg (hu.mono hsub)
    (fun _ h' => hli (hm (hsub h'))) hc hsub hO (ho.measurableSet.inter measurableSet_Icc)
  apply ((he.mono_set hsub).integrable.const_mul C).mono' hme
  filter_upwards [ae_restrict_mem (ho.measurableSet.inter measurableSet_Icc)] with s hs
  rw [Real.norm_eq_abs,abs_of_nonneg (speedSq_nonneg _ _ _ _)]
  exact hC (c s) _ (hm hs.2) _ ht _

def rootEnergy (k : RiemannianMetric M) (b : ℝ) (c : ℝ → M) :=
  ∫ r in Icc 0 b, speedSq k c (Icc 0 b) r

private theorem numeric_energy {X Y V A C : ℝ} (hC : 0 < C) (h₁ : X ≤ C * Y)
    (h₂ : 0 ≤ V + A) : X ≤ 2*C * (Y / 2 + V + A) := by
  linarith only [h₁,mul_nonneg hC.le h₂]

private theorem integrated_energy {b C A : ℝ} {E K V : ℝ → ℝ}
    (he : IntegrableOn E (Icc 0 b)) (hk : IntegrableOn K (Icc 0 b))
    (hv : ContinuousOn V (Icc 0 b)) (hC : 0 < C)
    (h : ∀ r ∈ Icc 0 b, E r ≤ C * K r ∧ 0 ≤ V r + A) :
    (∫ r in Icc 0 b, E r) ≤ 2*C * ((∫ r in Icc 0 b, K r / 2 + V r) + ∫ _ in Icc 0 b, A) := by
  have hf : IntegrableOn (fun r => K r / 2 + V r) (Icc 0 b) :=
    (hk.integrable.div_const 2).add hv.integrableOn_Icc
  have ha : IntegrableOn (fun _ => A) (Icc 0 b) := continuousOn_const.integrableOn_Icc
  rw [← integral_add hf ha, ← integral_const_mul]
  exact setIntegral_mono_on he ((hf.integrable.add ha).const_mul (2*C)) measurableSet_Icc
    (fun r hr => numeric_energy hC (h r hr).1 (h r hr).2)

set_option maxHeartbeats 400000 in
/-- The kinetic energy in the fixed base metric is bounded on every
action sublevel. Both sides are integrated only after proving integrability. -/
theorem energy_bound {T : ℝ} (h : Closed M) (hg : IsFlow g (Ico 0 T))
    (hd : RegularDomain T t₀ p t x) :
    ∃ C D : ℝ, 0 < C ∧ ∀ c, RootAdmissible g t₀ p t x c →
      rootEnergy (g t₀) (Real.sqrt (backwardTime t₀ t)) c ≤ C * (rootAction g t₀ t c + D) := by
  obtain ⟨B,hB,hR⟩ := scalar_bound h hg hd
  obtain ⟨ht,hlt,hT,_⟩ := hd
  have hn : (Ico 0 T).Nontrivial := ⟨t,⟨ht,hlt.trans hT⟩,t₀,⟨ht.trans hlt.le,hT⟩,hlt.ne⟩
  have hs : Icc t t₀ ⊆ Ico 0 T := fun _ hz => ⟨ht.trans hz.1,hz.2.trans_lt hT⟩
  obtain ⟨C,hC,hgC⟩ := metric_comparison h hg.1 isCompact_Icc hs
  let τ := backwardTime t₀ t
  let J := Icc 0 (Real.sqrt τ)
  let u := fun r : ℝ => t₀ - r^2
  have hu : ContinuousOn u J := (continuous_const.sub (continuous_id.pow 2)).continuousOn
  have hm : MapsTo u J (Icc t t₀) := by
    intro r hr
    have hr' : r^2 ≤ t₀ - t := (squareMaps (sub_nonneg.mpr hlt.le) hr).2
    exact ⟨le_sub_comm.mpr hr', sub_le_self _ (sq_nonneg _)⟩
  let A := 2 * τ * B
  refine ⟨2*C,∫ _ in J, A,by positivity,?_⟩
  intro c hc
  let V := fun r : ℝ => 2 * r^2 * scalar (g (u r)) (c r)
  have hcc : ContinuousOn c J := hc.2.2.1.1
  have hv : ContinuousOn V J := by
    have H := (scalar_smooth hg (convex_Ico _ _) hn).continuousOn.comp
      (hu.prodMk hcc) (fun _ hr => ⟨hs (hm hr),mem_univ _⟩)
    have H₁ : ContinuousOn (fun r : ℝ => 2*r^2) J := by fun_prop
    exact H₁.mul H
  have he : IntegrableOn (speedSq (g t₀) c J) J := hc.2.2.2
  have hk := integrable_speed h hg.1 isCompact_Icc hs (right_mem_Icc.mpr hlt.le)
    hu hm hcc he
  have H := integrated_energy (A := A) (V := V) he hk hv hC
  apply H
  intro r hr
  have h₁ := hgC (c r) t₀ (right_mem_Icc.mpr hlt.le) (u r) (hm hr) (velocity c J r)
  have h₂ := (abs_le.mp (hR (u r) (hm hr) (c r))).1
  have h₃ : 0 ≤ V r + A := by
    have hr' : r^2 ≤ τ := (squareMaps (show 0 ≤ τ from sub_nonneg.mpr hlt.le) hr).2
    unfold V A
    linarith only [mul_le_mul_of_nonneg_left h₂ (sq_nonneg r), mul_le_mul_of_nonneg_right hr' hB]
  exact ⟨h₁,h₃⟩


theorem actions_bddBelow {T : ℝ} (h : Closed M) (hg : IsFlow g (Ico 0 T))
    (hd : RegularDomain T t₀ p t x) :
    BddBelow {a : ℝ | ∃ γ, Admissible g t₀ p t x γ ∧ a = action g t₀ t γ} := by
  obtain ⟨C,D,hC,H⟩ := energy_bound h hg hd
  refine ⟨-D,?_⟩
  rintro _ ⟨γ,hγ,rfl⟩
  obtain ⟨hc,he⟩ := toRoot (sub_pos.mpr hd.2.1) hγ
  rw [he]
  have hn : 0 ≤ rootEnergy (g t₀) (Real.sqrt (backwardTime t₀ t)) (fun r : ℝ => γ (r^2)) :=
    setIntegral_nonneg measurableSet_Icc (fun _ _ => speedSq_nonneg _ _ _ _)
  exact neg_le_iff_add_nonneg.mpr (nonneg_of_mul_nonneg_right (hn.trans (H _ hc)) hC)

theorem root_minimality {T : ℝ} (h : Closed M) (hg : IsFlow g (Ico 0 T))
    (hd : RegularDomain T t₀ p t x) {γ : ℝ → M}
    (he : action g t₀ t γ = leastAction g t₀ p t x)
    {c : ℝ → M} (hc : RootAdmissible g t₀ p t x c) :
    rootAction g t₀ t (fun r : ℝ => γ (r^2)) ≤ rootAction g t₀ t c := by
  have hτ : 0 < backwardTime t₀ t := sub_pos.mpr hd.2.1
  obtain ⟨ha,ha'⟩ := fromRoot hτ hc
  have hmin : leastAction g t₀ p t x ≤ rootAction g t₀ t c :=
    csInf_le (actions_bddBelow h hg hd) ⟨_, ha, ha'.symm⟩
  exact (action_square g t₀ t γ hτ).symm.trans_le (he.trans_le hmin)

/-- Recover chart increments from the manifold velocity on the full interval
even when the coordinate patch only contains a smaller closed subinterval. -/
theorem chart_increment {b l r : ℝ} {c : ℝ → M} {a : M}
    (hc : CurveAC c (Icc 0 b)) (hlr : l ≤ r) (hs : Icc l r ⊆ Icc 0 b)
    (ha : MapsTo c (Icc l r) (extChartAt M.model a).source) (i : Fin M.dim) :
    let v := fun s => components a (c s) (velocity c (Icc 0 b) s) i
    IntegrableOn v (Icc l r) ∧
    (∫ s in Icc l r, v s) = extChartAt M.model a (c r) i - extChartAt M.model a (c l) i := by
  let z := extChartAt M.model a ∘ c
  have hz : AbsolutelyContinuousOnInterval z l r :=
    hc.2 a l r (by rwa [uIcc_of_le hlr]) (by rwa [uIcc_of_le hlr])
  have hcoord (j : Fin M.dim) : AbsolutelyContinuousOnInterval (fun s => z s j) l r :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M.dim => ℝ) j).lipschitzWith.comp_absolutelyContinuousOnInterval hz
  have hd : ∀ᵐ s : ℝ, ∀ j, s ∈ uIcc l r → DifferentiableAt ℝ (fun t => z t j) s :=
    ae_all_iff.mpr fun j => (hcoord j).ae_differentiableAt
  have he : (fun s => components a (c s) (velocity c (Icc 0 b) s) i)
      =ᵐ[volume.restrict (Icc l r)] deriv (fun s => z s i) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae hd] with s h h'
    have h₁ := Ioo_subset_Icc_self h
    have h₂ : Icc 0 b ∈ 𝓝 s := Filter.mem_of_superset (Icc_mem_nhds h.1 h.2) hs
    have h₃ : s ∈ uIcc l r := by rwa [uIcc_of_le hlr]
    have e := deriv_pi (φ := z) (fun j => h' j h₃)
    exact (congrFun (velocity_components h₂ hc.1 (ha h₁)) i).trans (congrFun e i)
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hlr).mp
    (hcoord i).intervalIntegrable_deriv
  refine ⟨hi.congr_fun_ae he.symm, (integral_congr_ae he).trans ?_⟩
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlr]
  exact (hcoord i).integral_deriv_eq_sub

private theorem interval_square_le {v E : ℝ → ℝ} {l r : ℝ}
    (hlr : l ≤ r) (hv : IntegrableOn v (Icc l r)) (he : IntegrableOn E (Icc l r))
    (h : ∀ s ∈ Icc l r, v s ^ 2 ≤ E s) :
    (∫ s in Icc l r, v s)^2 ≤ (r-l) * ∫ s in Icc l r, E s := by
  rcases hlr.eq_or_lt with heq | hlt
  · simp [heq]
  let X := ∫ s in Icc l r, v s
  let k := X / (r-l)
  have hconst : IntegrableOn (fun _ => k^2) (Icc l r) := continuousOn_const.integrableOn_Icc
  have hineq := setIntegral_mono_on (hv.integrable.const_mul (2*k))
    (hconst.integrable.add he) measurableSet_Icc (fun s hs => by
      simp only [Pi.add_apply]
      linarith only [sq_nonneg (k-v s),h s hs])
  simp only [Pi.add_apply] at hineq
  rw [integral_const_mul, integral_add hconst he, setIntegral_const,
    Real.volume_real_Icc_of_le hlt.le, smul_eq_mul] at hineq
  have heq : X = k * (r-l) := (div_mul_cancel₀ X (sub_pos.mpr hlt).ne').symm
  change 2*k*X ≤ _ at hineq
  change X^2 ≤ _
  rw [heq] at hineq ⊢
  linarith only [mul_le_mul_of_nonneg_left hineq (sub_pos.mpr hlt).le]

theorem chart_increment_sq {b l r C : ℝ} {c : ℝ → M} {a : M} {K : Set M}
    (k : RiemannianMetric M) (hc : CurveAC c (Icc 0 b))
    (he : IntegrableOn (speedSq k c (Icc 0 b)) (Icc 0 b))
    (hlr : l ≤ r) (hs : Icc l r ⊆ Icc 0 b)
    (ha : MapsTo c (Icc l r) K) (hk : K ⊆ (extChartAt M.model a).source)
    (hC : 0 < C) (hb : ∀ y ∈ K, ∀ v : Model M, ‖v‖^2 ≤ C * coordQuad k a y v)
    (i : Fin M.dim) :
    (extChartAt M.model a (c r) i - extChartAt M.model a (c l) i)^2 ≤
      (r-l) * (C * rootEnergy k b c) := by
  let E := speedSq k c (Icc 0 b)
  obtain ⟨hv,hv'⟩ := chart_increment hc hlr hs (fun _ h => hk (ha h)) i
  rw [← hv']
  have H (s : ℝ) (h : s ∈ Icc l r) :
      (components a (c s) (velocity c (Icc 0 b) s) i)^2 ≤ C * E s := by
    let v := components a (c s) (velocity c (Icc 0 b) s)
    have h₁ := hb _ (ha h) v
    unfold v at h₁
    rw [coordQuad_components _ (hk (ha h))] at h₁
    exact (sq_le_sq.mpr (by simpa using (norm_le_pi_norm v i))).trans h₁
  apply (interval_square_le hlr hv ((he.mono_set hs).integrable.const_mul C) H).trans
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (setIntegral_mono_set he (ae_of_all _ (fun _ => speedSq_nonneg _ _ _ _))
      (ae_of_all _ (fun _ h => hs h))) hC.le) (sub_nonneg.mpr hlr)

private theorem first_exit {b l r : ℝ} {c : ℝ → M} {K : Set M}
    (hc : ContinuousOn c (Icc 0 b)) (hk : IsClosed K) (hlr : l ≤ r)
    (hs : Icc l r ⊆ Icc 0 b) (hl : c l ∈ interior K) (hr : c r ∉ interior K) :
    ∃ s ∈ Icc l r, MapsTo c (Icc l s) K ∧ c s ∉ interior K := by
  have hclosed := (hc.mono hs).preimage_isClosed_of_isClosed isClosed_Icc
    (isOpen_interior (s := K)).isClosed_compl
  have hcompact := isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
  obtain ⟨s,⟨hs',hs''⟩,hmin⟩ := hcompact.exists_isLeast ⟨r,right_mem_Icc.mpr hlr,hr⟩
  have hlt : l < s := lt_of_le_of_ne hs'.1 (by rintro rfl; exact hs'' hl)
  have hmap : MapsTo c (Ico l s) K := by
    intro z hz
    apply interior_subset
    by_contra h
    exact hz.2.not_ge (hmin ⟨⟨hz.1,hz.2.le.trans hs'.2⟩,h⟩)
  have hcl := hmap.closure_of_continuousOn (hc.mono (by
    rw [closure_Ico hlt.ne]
    exact (Icc_subset_Icc_right hs'.2).trans hs))
  rw [closure_Ico hlt.ne,hk.closure_eq] at hcl
  exact ⟨s,hs',hcl,hs''⟩

private theorem small_chart_step {I : Set ℝ} (hg : SmoothMetrics g I) (ht : t₀ ∈ I)
    (b B : ℝ) {a : M} {K : Set M} (hk : IsCompact K) (ha : a ∈ interior K)
    (hka : K ⊆ (extChartAt M.model a).source) :
    ∃ U ∈ 𝓝 a, ∃ δ : ℝ, 0 < δ ∧ ∀ c : ℝ → M, CurveAC c (Icc 0 b) →
      IntegrableOn (speedSq (g t₀) c (Icc 0 b)) (Icc 0 b) →
      rootEnergy (g t₀) b c ≤ B → ∀ l r : ℝ, l ≤ r → Icc l r ⊆ Icc 0 b →
        r - l < δ → c l ∈ U → c l ∈ K ∧ c r ∈ K := by
  let e := extChartAt M.model a
  have hinv : ContinuousAt e.symm (e a) := continuousAt_extChartAt_symm a
  have hmem : e.symm (e a) ∈ interior K := by rwa [e.left_inv (mem_extChartAt_source a)]
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hinv (isOpen_interior.mem_nhds hmem))
  have he : ContinuousAt e a := continuousAt_extChartAt a
  obtain ⟨C,hC,H⟩ := coordQuad_bounds hg (isCompact_singleton (x := t₀))
    (singleton_subset_iff.mpr ht) hk hka
  let D := C * |B| + 1
  have hd : 0 < D := by unfold D; positivity
  have hε' : 0 < ε/2 := half_pos hε
  refine ⟨interior K ∩ e ⁻¹' Metric.ball (e a) (ε/2),
    inter_mem (isOpen_interior.mem_nhds ha) (he (Metric.ball_mem_nhds _ hε')),
    (ε/2)^2 / D, by positivity, ?_⟩
  intro c hc hi hb l r hlr hs hδ hU
  refine ⟨interior_subset hU.1,interior_subset ?_⟩
  by_contra hr
  obtain ⟨s,hsl,hm,hs'⟩ := first_exit hc.1 hk.isClosed hlr hs hU.1 hr
  have hD : C * rootEnergy (g t₀) b c ≤ D :=
    (mul_le_mul_of_nonneg_left (hb.trans (le_abs_self _)) hC.le).trans (le_add_of_nonneg_right one_pos.le)
  have hsmall : dist (e (c s)) (e (c l)) ≤ ε/2 := by
    rw [dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg hε'.le).mpr
    intro i
    have hq := chart_increment_sq (g t₀) hc hi hsl.1
      ((Icc_subset_Icc_right hsl.2).trans hs) hm hka hC (fun y hy v => (H t₀ rfl y hy v).2) i
    have hq' := hq.trans (mul_le_mul_of_nonneg_left hD (sub_nonneg.mpr hsl.1))
    have hq'' := hq'.trans ((mul_le_mul_of_nonneg_right (sub_le_sub hsl.2 (le_refl l)) hd.le).trans
      ((lt_div_iff₀ hd).mp hδ).le)
    rw [Real.norm_eq_abs]
    exact (sq_le_sq.mp hq'').trans_eq (abs_of_pos hε')
  have hl : dist (e (c l)) (e a) < ε/2 := hU.2
  have hdist := dist_triangle (e (c s)) (e (c l)) (e a)
  have hback : e.symm (e (c s)) ∈ interior K :=
    hball (Metric.mem_ball.mpr (by linarith only [hsmall,hl,hdist]))
  rw [e.left_inv (hka (hm (right_mem_Icc.mpr hsl.1)))] at hback
  exact hs' hback

theorem uniform_step {I : Set ℝ} (h : Closed M) (hg : SmoothMetrics g I) (ht : t₀ ∈ I)
    (b B : ℝ) (V : M → Set M) (hv : ∀ a, V a ∈ 𝓝 a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c : ℝ → M, CurveAC c (Icc 0 b) →
      IntegrableOn (speedSq (g t₀) c (Icc 0 b)) (Icc 0 b) →
      rootEnergy (g t₀) b c ≤ B → ∀ l r : ℝ, l ≤ r → Icc l r ⊆ Icc 0 b →
        r - l < δ → ∃ a, c l ∈ V a ∧ c r ∈ V a := by
  let P := fun S : Set M => ∃ δ : ℝ, 0 < δ ∧ ∀ c : ℝ → M, CurveAC c (Icc 0 b) →
      IntegrableOn (speedSq (g t₀) c (Icc 0 b)) (Icc 0 b) →
      rootEnergy (g t₀) b c ≤ B → ∀ l r : ℝ, l ≤ r → Icc l r ⊆ Icc 0 b →
        r - l < δ → c l ∈ S → ∃ a, c l ∈ V a ∧ c r ∈ V a
  let _ : CompactSpace M := h.1
  suffices P univ by
    obtain ⟨δ,hδ,H⟩ := this
    exact ⟨δ,hδ,fun c hc hi hb l r hlr hs hd => H c hc hi hb l r hlr hs hd (mem_univ _)⟩
  apply isCompact_univ.induction_on (p := P)
  · exact ⟨1,one_pos,by simp⟩
  · rintro A D had ⟨δ,hδ,H⟩
    exact ⟨δ,hδ,fun c hc hi hb l r hlr hs hd hl => H c hc hi hb l r hlr hs hd (had hl)⟩
  · rintro A D ⟨δ,hδ,H⟩ ⟨η,hη,G⟩
    refine ⟨min δ η,lt_min hδ hη,?_⟩
    intro c hc hi hb l r hlr hs hd hl
    rcases hl with ha | hd'
    · exact H c hc hi hb l r hlr hs (lt_min_iff.mp hd).1 ha
    · exact G c hc hi hb l r hlr hs (lt_min_iff.mp hd).2 hd'
  · intro a _
    obtain ⟨K,hk,ha,hka⟩ := exists_compact_subset
      (isOpen_interior.inter (isOpen_extChartAt_source (I := M.model) a))
      ⟨mem_interior_iff_mem_nhds.mpr (hv a),mem_extChartAt_source a⟩
    obtain ⟨U,hu,δ,hδ,H⟩ := small_chart_step hg ht b B hk ha (hka.trans inter_subset_right)
    refine ⟨U,mem_nhdsWithin_of_mem_nhds hu,δ,hδ,?_⟩
    intro c hc hi hb l r hlr hs hd hl
    obtain ⟨h₁,h₂⟩ := H c hc hi hb l r hlr hs hd hl
    exact ⟨a,interior_subset (hka h₁).1,interior_subset (hka h₂).1⟩

open BoundedContinuousFunction
theorem compactness {I : Set ℝ} (h : Closed M) (hg : SmoothMetrics g I) (ht : t₀ ∈ I)
    {b B : ℝ} (c : ℕ → ℝ → M) (hc : ∀ n, CurveAC (c n) (Icc 0 b))
    (hi : ∀ n, IntegrableOn (speedSq (g t₀) (c n) (Icc 0 b)) (Icc 0 b))
    (hb : ∀ n, rootEnergy (g t₀) b (c n) ≤ B) :
    ∃ (φ : ℕ → ℕ) (d : C(↥(Icc 0 b), M)), StrictMono φ ∧
      Tendsto (fun n => (⟨_,continuousOn_iff_continuous_domRestrict.mp (hc (φ n)).1⟩ :
        C(↥(Icc 0 b), M))) atTop (𝓝 d) := by
  let _ : CompactSpace M := h.1
  let _ : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  let J := Icc 0 b
  let F := fun n => mkOfCompact (⟨_,continuousOn_iff_continuous_domRestrict.mp (hc n).1⟩ : C(↥J, M))
  have he : Equicontinuous ((↑) : range F → ↥J → M) := by
    intro x
    apply Metric.equicontinuousAt_iff.mpr
    intro ε hε
    obtain ⟨δ,hδ,H⟩ := uniform_step h hg ht b B (fun a => Metric.ball a (ε/2))
      (fun _ => Metric.ball_mem_nhds _ (half_pos hε))
    refine ⟨δ,hδ,?_⟩
    rintro y hy ⟨_,n,rfl⟩
    have hs (l r : ↥J) (hlr : l.val ≤ r.val) (hd : dist l r < δ) :
        dist (c n l) (c n r) < ε := by
      have hd' : r.val-l.val < δ := by
        rw [dist_comm,Subtype.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hlr)] at hd
        exact hd
      obtain ⟨a,h₁,h₂⟩ := H _ (hc n) (hi n) (hb n) _ _ hlr
        (Icc_subset_Icc l.property.1 r.property.2) hd'
      exact lt_of_le_of_lt (dist_triangle_right _ _ a)
        (by linarith only [Metric.mem_ball.mp h₁,Metric.mem_ball.mp h₂])
    change dist (c n x) (c n y) < ε
    rcases le_total x.val y.val with hxy | hyx
    · exact hs x y hxy (by rwa [dist_comm])
    · rw [dist_comm]
      exact hs y x hyx hy
  have hK := arzela_ascoli univ isCompact_univ (range F) (fun _ _ _ => mem_univ _) he
  obtain ⟨d,_,φ,hφ,htend⟩ := hK.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  refine ⟨φ,d.toContinuousMap,hφ,?_⟩
  rw [ContinuousMap.tendsto_iff_tendstoUniformly]
  exact BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp htend

def potentialTerm (g : ℝ → RiemannianMetric M) (t₀ : ℝ) (c : ℝ → M) (r : ℝ) : ℝ :=
  2 * r^2 * scalar (g (t₀ - r^2)) (c r)

def potentialIntegral (g : ℝ → RiemannianMetric M) (t₀ t : ℝ) (c : ℝ → M) :=
  ∫ r in Icc 0 (Real.sqrt (backwardTime t₀ t)), potentialTerm g t₀ c r

private theorem slab_maps {T : ℝ} (hd : RegularDomain T t₀ p t x) :
    MapsTo (fun r : ℝ => t₀ - r^2) (Icc 0 (Real.sqrt (backwardTime t₀ t))) (Icc t t₀) := by
  intro r hr
  have hr' : r^2 ≤ t₀ - t := (squareMaps (sub_nonneg.mpr hd.2.1.le) hr).2
  exact ⟨le_sub_comm.mpr hr',sub_le_self _ (sq_nonneg _)⟩

theorem potential_continuous {T : ℝ} (hg : IsFlow g (Ico 0 T))
    (hd : RegularDomain T t₀ p t x) {c : ℝ → M}
    (hc : ContinuousOn c (Icc 0 (Real.sqrt (backwardTime t₀ t)))) :
    ContinuousOn (potentialTerm g t₀ c) (Icc 0 (Real.sqrt (backwardTime t₀ t))) := by
  have hm := slab_maps hd
  obtain ⟨ht,hlt,hT,_⟩ := hd
  have hn : (Ico 0 T).Nontrivial := ⟨t,⟨ht,hlt.trans hT⟩,t₀,⟨ht.trans hlt.le,hT⟩,hlt.ne⟩
  have hs : Icc t t₀ ⊆ Ico 0 T := fun _ hz => ⟨ht.trans hz.1,hz.2.trans_lt hT⟩
  have hu : Continuous (fun r : ℝ => t₀ - r^2) := by fun_prop
  have H := (scalar_smooth hg (convex_Ico _ _) hn).continuousOn.comp
    (hu.continuousOn.prodMk hc) (fun _ hr => ⟨hs (hm hr),mem_univ _⟩)
  have H₁ : Continuous (fun r : ℝ => 2*r^2) := by fun_prop
  exact H₁.continuousOn.mul H

theorem potential_tendsto {T : ℝ} (h : Closed M) (hg : IsFlow g (Ico 0 T))
    (hd : RegularDomain T t₀ p t x) {c : ℕ → ℝ → M} {d : ℝ → M}
    (hc : ∀ n, ContinuousOn (c n) (Icc 0 (Real.sqrt (backwardTime t₀ t))))
    (hlim : ∀ r ∈ Icc 0 (Real.sqrt (backwardTime t₀ t)),
      Tendsto (fun n => c n r) atTop (𝓝 (d r))) :
    Tendsto (fun n => potentialIntegral g t₀ t (c n)) atTop (𝓝 (potentialIntegral g t₀ t d)) := by
  let τ := backwardTime t₀ t
  let J := Icc 0 (Real.sqrt τ)
  obtain ⟨B,hB,hR⟩ := scalar_bound h hg hd
  have hm := slab_maps hd
  have hmeas (n) := (potential_continuous hg hd (hc n)).aestronglyMeasurable
    (μ := volume) measurableSet_Icc
  obtain ⟨ht,hlt,hT,_⟩ := hd
  have hn : (Ico 0 T).Nontrivial := ⟨t,⟨ht,hlt.trans hT⟩,t₀,⟨ht.trans hlt.le,hT⟩,hlt.ne⟩
  have hs : Icc t t₀ ⊆ Ico 0 T := fun _ hz => ⟨ht.trans hz.1,hz.2.trans_lt hT⟩
  apply tendsto_integral_of_dominated_convergence (fun r : ℝ => 2*r^2*B) hmeas
    (show IntegrableOn (fun r : ℝ => 2*r^2*B) J volume from
      ContinuousOn.integrableOn_Icc (by fun_prop))
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    rw [Real.norm_eq_abs,potentialTerm,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*r^2)]
    exact mul_le_mul_of_nonneg_left (hR _ (hm hr) _) (by positivity)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    have hm' := hs (hm hr)
    have hf := (scalar_smooth hg (convex_Ico _ _) hn).continuousOn
      (t₀-r^2,d r) ⟨hm',mem_univ _⟩
    have hh : Tendsto (fun n => (t₀-r^2,c n r)) atTop (𝓝[Ico 0 T ×ˢ (univ : Set M)] (t₀-r^2,d r)) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds (hlim r hr),
        Eventually.of_forall fun _ => ⟨hm',mem_univ _⟩⟩
    have H := hf.tendsto.comp hh
    have H₁ : Tendsto (fun _ : ℕ => 2*r^2) atTop (𝓝 (2*r^2)) := tendsto_const_nhds
    exact H₁.mul H

def onInterval {b : ℝ} {d : ℝ → M} (hd : ContinuousOn d (Icc 0 b)) : C(↥(Icc 0 b), M) :=
  ⟨_,hd.domRestrict⟩

theorem action_compactness {T B : ℝ} (h : Closed M) (hg : IsFlow g (Ico 0 T))
    (hd : RegularDomain T t₀ p t x) {c : ℕ → ℝ → M}
    (hc : ∀ n, RootAdmissible g t₀ p t x (c n)) (hb : ∀ n, rootAction g t₀ t (c n) ≤ B) :
    let b := Real.sqrt (backwardTime t₀ t)
    ∃ (φ : ℕ → ℕ) (d : ℝ → M) (hd' : ContinuousOn d (Icc 0 b)),
      StrictMono φ ∧ d 0 = p ∧ d b = x ∧
      Tendsto (fun n => onInterval (hc (φ n)).2.2.1.1) atTop (𝓝 (onInterval hd')) ∧
      Tendsto (fun n => potentialIntegral g t₀ t (c (φ n))) atTop
        (𝓝 (potentialIntegral g t₀ t d)) := by
  let b := Real.sqrt (backwardTime t₀ t)
  let J := Icc 0 b
  obtain ⟨C,D,hC,H⟩ := energy_bound h hg hd
  have ht : t₀ ∈ Ico 0 T := ⟨hd.1.trans hd.2.1.le,hd.2.2.1⟩
  have he (n) : rootEnergy (g t₀) b (c n) ≤ C * (B + D) :=
    (H _ (hc n)).trans (mul_le_mul_of_nonneg_left (add_le_add_left (hb n) D) hC.le)
  obtain ⟨φ,f,hφ,hf⟩ := compactness h hg.1 ht c (fun n => (hc n).2.2.1) (fun n => (hc n).2.2.2) he
  let d : ℝ → M := fun r => if hr : r ∈ J then f ⟨r,hr⟩ else p
  have hdf : J.domRestrict d = f := by
    funext r
    exact dite_eq_left r.property
  have hcont : ContinuousOn d J := continuousOn_iff_continuous_domRestrict.mpr (hdf.symm ▸ f.continuous)
  have hlim (r : ℝ) (hr : r ∈ J) : Tendsto (fun n => c (φ n) r) atTop (𝓝 (d r)) := by
    have heval : Continuous (fun F : C(↥J,M) => F ⟨r,hr⟩) := continuous_eval_const _
    rw [show d r = f ⟨r,hr⟩ from congrFun hdf ⟨r,hr⟩]
    exact (heval.tendsto f).comp hf
  have h₀ : 0 ≤ b := Real.sqrt_nonneg _
  refine ⟨φ,d,hcont,hφ,?_,?_,?_,potential_tendsto h hg hd (fun n => (hc (φ n)).2.2.1.1) hlim⟩
  · exact tendsto_nhds_unique (hlim 0 (left_mem_Icc.mpr h₀))
      (tendsto_const_nhds.congr (fun n => (hc (φ n)).1.symm))
  · exact tendsto_nhds_unique (hlim b (right_mem_Icc.mpr h₀))
      (tendsto_const_nhds.congr (fun n => (hc (φ n)).2.1.symm))
  · rw [show onInterval hcont = f from ContinuousMap.ext (congrFun hdf)]
    exact hf


def kineticTerm (g : ℝ → RiemannianMetric M) (t₀ b : ℝ) (c : ℝ → M) (s : ℝ) :=
  speedSq (g (t₀-s^2)) c (Icc 0 b) s / 2

def kineticIntegral (g : ℝ → RiemannianMetric M) (t₀ t : ℝ) (c : ℝ → M) :=
  let J := Icc 0 (Real.sqrt (backwardTime t₀ t))
  ∫ r in J, speedSq (g (t₀ - r^2)) c J r / 2

theorem root_terms_integrable {T : ℝ} (h : Closed M) (hg : IsFlow g (Ico 0 T))
    (hd : RegularDomain T t₀ p t x) {c : ℝ → M} (hc : RootAdmissible g t₀ p t x c) :
    let b := Real.sqrt (backwardTime t₀ t)
    IntegrableOn (kineticTerm g t₀ b c) (Icc 0 b) ∧
      IntegrableOn (potentialTerm g t₀ c) (Icc 0 b) := by
  have hv := (potential_continuous hg hd hc.2.2.1.1).integrableOn_Icc (μ := volume)
  have hm := slab_maps hd
  obtain ⟨ht,hlt,hT,_⟩ := hd
  have hs : Icc t t₀ ⊆ Ico 0 T := fun _ hz => ⟨ht.trans hz.1,hz.2.trans_lt hT⟩
  have hu : Continuous (fun r : ℝ => t₀ - r^2) := by fun_prop
  have hk := integrable_speed h hg.1 isCompact_Icc hs (right_mem_Icc.mpr hlt.le)
    hu.continuousOn hm hc.2.2.1.1 hc.2.2.2
  exact ⟨hk.integrable.div_const 2, hv⟩

theorem split_action {T : ℝ} (h : Closed M) (hg : IsFlow g (Ico 0 T))
    (hd : RegularDomain T t₀ p t x) {c : ℝ → M} (hc : RootAdmissible g t₀ p t x c) :
    rootAction g t₀ t c = kineticIntegral g t₀ t c + potentialIntegral g t₀ t c := by
  obtain ⟨hk,hv⟩ := root_terms_integrable h hg hd hc
  exact integral_add hk hv

/-- Reduction to the kinetic lower semicontinuity and domain closure statement
on an interval with fixed endpoints and bounded energy. -/
theorem attainment_of_kinetic {T : ℝ} (h : Closed M) (hg : IsFlow g (Ico 0 T))
    (hd : RegularDomain T t₀ p t x)
    (hkin : let b := Real.sqrt (backwardTime t₀ t)
            let J := Icc 0 b
            ∀ (c : ℕ → ℝ → M) (d : ℝ → M)
              (hc : ∀ n, RootAdmissible g t₀ p t x (c n)) (hd' : ContinuousOn d J),
            (∃ B : ℝ, ∀ n, rootEnergy (g t₀) b (c n) ≤ B) →
            Tendsto (fun n => onInterval (hc n).2.2.1.1) atTop (𝓝 (onInterval hd')) →
            CurveAC d J ∧ IntegrableOn (speedSq (g t₀) d J) J ∧
              ∀ a < kineticIntegral g t₀ t d, ∀ᶠ n in atTop, a < kineticIntegral g t₀ t (c n)) :
    ∃ γ, Admissible g t₀ p t x γ ∧ action g t₀ t γ = leastAction g t₀ p t x ∧
      ∀ η, Admissible g t₀ p t x η → action g t₀ t γ ≤ action g t₀ t η := by
  apply attainment_of_subsequence (sub_pos.mpr hd.2.1) (exists_rootAdmissible h hg hd)
  intro c B hc hb
  obtain ⟨φ,d,hc',hφ,hp,hx,hu,hv⟩ := action_compactness h hg hd hc hb
  obtain ⟨C,D,hC,H⟩ := energy_bound h hg hd
  obtain ⟨ha,hi,hl⟩ := hkin (c ∘ φ) d (fun n => hc (φ n)) hc'
    ⟨C*(B+D),fun n => (H _ (hc (φ n))).trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (hb (φ n)) D) hC.le)⟩ hu
  have hd' : RootAdmissible g t₀ p t x d := ⟨hp,hx,ha,hi⟩
  refine ⟨d,φ,hd',hφ,?_⟩
  intro a ha'
  rw [split_action h hg hd hd'] at ha'
  obtain ⟨z,hz,hz'⟩ := exists_between (sub_lt_iff_lt_add.mpr ha')
  have hv' := hv.eventually (lt_mem_nhds (show a-z < potentialIntegral g t₀ t d by linarith only [hz]))
  filter_upwards [hl z hz',hv'] with n hn hn'
  rw [split_action h hg hd (hc (φ n))]
  exact (sub_lt_iff_lt_add'.mp hn').trans (add_lt_add_left hn _)

open ExpandedFA.P1
open scoped RealInnerProductSpace

/-- Weak extraction in all coordinate directions at once, with tests in L². -/
theorem extract_coordinates {ι : Type} [Fintype ι] {μ : Measure ℝ} {B : ℝ}
    (v : ℕ → ι → ℝ → ℝ) (hv : ∀ n i, MemLp (v n i) 2 μ)
    (hb : ∀ n i, (∫ s, (v n i s)^2 ∂μ) ≤ B) :
    ∃ (φ : ℕ → ℕ) (w : ι → Lp ℝ 2 μ), StrictMono φ ∧
      ∀ i (f : ℝ → ℝ), MemLp f 2 μ →
        Tendsto (fun n => ∫ s, f s * v (φ n) i s ∂μ) atTop (𝓝 (∫ s, f s * w i s ∂μ)) := by
  let V := fun n i => (hv n i).toLp (v n i)
  have hV (n i) : ⇑(V n i) =ᵐ[μ] v n i := (hv n i).coeFn_toLp
  have hbound : Bornology.IsBounded (range V) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨Real.sqrt B,?_⟩
    rintro _ ⟨n,rfl⟩
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg B)).mpr
    intro i
    apply Real.le_sqrt_of_sq_le
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (hb n i)
    filter_upwards [hV n i] with s hs
    simp [hs,pow_two]
  have href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (ι → Lp ℝ 2 μ)) :=
    ExpandedFA.Sobolev.finitePi_reflexive (fun _ => C14ReflexiveExamples.hilbert_reflexive ℝ _)
  obtain ⟨φ,hφ,w,hw⟩ := C14WeakSubsequence.reflexive_weak_subsequence ℝ _ href V hbound
  rw [dualPairTopology_evaluation ℝ _, nhds_iInf] at hw
  simp only [tendsto_iInf, nhds_induced, tendsto_comap_iff, Function.comp_def] at hw
  refine ⟨φ,w,hφ,?_⟩
  intro i f hf
  let L : (ι → Lp ℝ 2 μ) →L[ℝ] ℝ :=
    (innerSL ℝ (hf.toLp f)).comp (ContinuousLinearMap.proj i)
  have eq (u : ι → Lp ℝ 2 μ) : L u = ∫ s, f s * u i s ∂μ := by
    change ⟪hf.toLp f, u i⟫ = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with s hs
    simp [hs,mul_comm]
  rw [← eq w]
  apply (hw L).congr
  intro n
  change L (V (φ n)) = _
  rw [eq]
  apply integral_congr_ae
  filter_upwards [hV (φ n) i] with s hs
  rw [hs]


def coordVelocity (a : M) (b : ℝ) (c : ℝ → M) (i : Fin M.dim) (s : ℝ) : ℝ :=
  components a (c s) (velocity c (Icc 0 b) s) i

theorem coordVelocity_l2 {b l r C : ℝ} {c : ℝ → M} {a : M} {K : Set M}
    (k : RiemannianMetric M) (hc : CurveAC c (Icc 0 b))
    (he : IntegrableOn (speedSq k c (Icc 0 b)) (Icc 0 b))
    (hlr : l ≤ r) (hs : Icc l r ⊆ Icc 0 b)
    (ha : MapsTo c (Icc l r) K) (hk : K ⊆ (extChartAt M.model a).source)
    (hC : 0 < C) (hb : ∀ y ∈ K, ∀ v : Model M, ‖v‖^2 ≤ C * coordQuad k a y v)
    (i : Fin M.dim) :
    MemLp (coordVelocity a b c i) 2 (volume.restrict (Icc l r)) ∧
    (∫ s in Icc l r, (coordVelocity a b c i s)^2) ≤ C * rootEnergy k b c := by
  have hv : IntegrableOn (coordVelocity a b c i) (Icc l r) :=
    (chart_increment hc hlr hs (fun _ h => hk (ha h)) i).1
  have H (s : ℝ) (h : s ∈ Icc l r) :
      coordVelocity a b c i s ^ 2 ≤ C * speedSq k c (Icc 0 b) s := by
    let v := components a (c s) (velocity c (Icc 0 b) s)
    have h₁ := hb _ (ha h) v
    unfold v at h₁
    rw [coordQuad_components _ (hk (ha h))] at h₁
    exact (sq_le_sq.mpr (by simpa [v,coordVelocity] using (norm_le_pi_norm v i))).trans h₁
  have hi := (he.mono_set hs).integrable.const_mul C
  have hl : MemLp (coordVelocity a b c i) 2 (volume.restrict (Icc l r)) := by
    apply (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).mpr
    apply hi.mono'
    · exact (hv.aestronglyMeasurable.pow 2)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s h
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact H s h
  refine ⟨hl,(setIntegral_mono_on hl.integrable_sq hi measurableSet_Icc H).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_mono_set he (ae_of_all _ (fun _ => speedSq_nonneg _ _ _ _))
      (ae_of_all _ (fun _ h => hs h))) hC.le

private theorem ac_pi {l r : ℝ} {z : ℝ → Model M}
    (h : ∀ i, AbsolutelyContinuousOnInterval (fun s => z s i) l r) :
    AbsolutelyContinuousOnInterval z l r := by
  let f := fun i => (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin M.dim => ℝ) i)
    ∘ (fun s => z s i)
  have hf (i) : AbsolutelyContinuousOnInterval (f i) l r :=
    (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin M.dim => ℝ) i).lipschitzWith.comp_absolutelyContinuousOnInterval (h i)
  have H (S : Finset (Fin M.dim)) : AbsolutelyContinuousOnInterval (∑ i ∈ S, f i) l r := by
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact contDiffOn_const.absolutelyContinuousOnInterval
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi]
      exact (hf i).add ih
  apply (H Finset.univ).congr
  intro s _
  funext j
  simp [Finset.sum_apply,f,Pi.single_apply]

private theorem indicator_test {l r : ℝ} {v : ℕ → ℝ → ℝ} {w : ℝ → ℝ}
    (h : ∀ f : ℝ → ℝ, MemLp f 2 (volume.restrict (Icc l r)) →
      Tendsto (fun n => ∫ s in Icc l r, f s * v n s) atTop (𝓝 (∫ s in Icc l r, f s * w s)))
    {t : ℝ} (ht : t ∈ Icc l r) :
    Tendsto (fun n => ∫ s in Icc l t, v n s) atTop (𝓝 (∫ s in Icc l t, w s)) := by
  let f := (Icc l t).indicator (fun _ => (1:ℝ))
  have hf : MemLp f 2 (volume.restrict (Icc l r)) :=
    (memLp_const (μ := volume.restrict (Icc l r)) (1 : ℝ)).indicator (show MeasurableSet (Icc l t) from measurableSet_Icc).nullMeasurableSet
  have he (u : ℝ → ℝ) :
      (∫ s in Icc l t, u s) = ∫ s in Icc l r, f s * u s := by
    have he' : (fun s => f s * u s) = (Icc l t).indicator u := by
      ext s
      by_cases hs : s ∈ Icc l t <;> simp [f,hs]
    rw [he',integral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc,
      inter_eq_self_of_subset_left (Icc_subset_Icc_right ht.2)]
  simp_rw [he]
  exact h f hf

private theorem weak_primitive {b l r : ℝ} {a : M} {c : ℕ → ℝ → M} {d : ℝ → M}
    (hlr : l ≤ r) (hs : Icc l r ⊆ Icc 0 b)
    (hc : ∀ n, CurveAC (c n) (Icc 0 b))
    (ha : ∀ n, MapsTo (c n) (Icc l r) (extChartAt M.model a).source)
    (hd : MapsTo d (Icc l r) (extChartAt M.model a).source)
    (ht : ∀ s ∈ Icc l r, Tendsto (fun n => c n s) atTop (𝓝 (d s)))
    (w : Fin M.dim → Lp ℝ 2 (volume.restrict (Icc l r)))
    (hw : ∀ i (f : ℝ → ℝ), MemLp f 2 (volume.restrict (Icc l r)) →
      Tendsto (fun n => ∫ s in Icc l r, f s * coordVelocity a b (c n) i s)
        atTop (𝓝 (∫ s in Icc l r, f s * w i s))) (i : Fin M.dim) :
    ∀ s ∈ Icc l r, extChartAt M.model a (d s) i =
      extChartAt M.model a (d l) i + ∫ t in l..s, w i t := by
  intro s h
  let z := fun y => extChartAt M.model a y i
  have hz (u : ℝ) (hu : u ∈ Icc l r) :
      Tendsto (fun n => z (c n u)) atTop (𝓝 (z (d u))) :=
    ((continuous_apply i).tendsto _).comp ((continuousAt_extChartAt' (hd hu)).tendsto.comp (ht u hu))
  have hlim := (hz s h).sub (hz l (left_mem_Icc.mpr hlr))
  have hm := indicator_test (v := fun n => coordVelocity a b (c n) i) (w := w i) (hw i) h
  have he (n : ℕ) : (∫ t in Icc l s, coordVelocity a b (c n) i t) =
      z (c n s) - z (c n l) :=
    (chart_increment (hc n) h.1 ((Icc_subset_Icc_right h.2).trans hs)
      (fun _ hx => ha n (Icc_subset_Icc_right h.2 hx)) i).2
  have e := tendsto_nhds_unique hlim (hm.congr he)
  rw [intervalIntegral.integral_of_le h.1,← integral_Icc_eq_integral_Ioc]
  exact sub_eq_iff_eq_add'.mp e

private theorem ac_of_primitive {l r : ℝ} {z : ℝ → Model M} (hlr : l ≤ r)
    (w : Fin M.dim → Lp ℝ 2 (volume.restrict (Icc l r)))
    (h : ∀ i, ∀ s ∈ Icc l r, z s i = z l i + ∫ t in l..s, w i t) :
    AbsolutelyContinuousOnInterval z l r ∧
    ∀ᵐ s ∂volume.restrict (Icc l r), deriv z s = fun i => w i s := by
  have hi (i) : IntervalIntegrable (w i) volume l r :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hlr).mpr
      ((Lp.memLp (w i)).integrable (by norm_num))
  constructor
  · apply ac_pi (M := M)
    intro i
    have h₁ : AbsolutelyContinuousOnInterval (fun _ => z l i) l r :=
      contDiffOn_const.absolutelyContinuousOnInterval
    have h₂ := (hi i).absolutelyContinuousOnInterval_intervalIntegral (c := l) (by simp)
    apply (h₁.add h₂).congr
    intro s hs
    exact (h i s (by rwa [uIcc_of_le hlr] at hs)).symm
  · have hh := ae_all_iff.mpr (fun i => (hi i).ae_hasDerivAt_integral)
    have hs₀ : ∀ᵐ s ∂volume.restrict (Icc l r), s ∈ Ioo l r := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hs₀,ae_restrict_of_ae hh] with s hs h'
    apply HasDerivAt.deriv
    apply hasDerivAt_pi.mpr
    intro i
    have he := h' i (by rw [uIcc_of_le hlr]; exact Ioo_subset_Icc_self hs) l (by simp)
    apply (he.const_add (z l i)).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds hs.1 hs.2] with u hu
    exact h i u hu

theorem chart_limit {I : Set ℝ} {b l r B : ℝ} {a : M} {K : Set M}
    {c : ℕ → ℝ → M} {d : ℝ → M}
    (hg : SmoothMetrics g I) (ht : t₀ ∈ I)
    (hlr : l ≤ r) (hs : Icc l r ⊆ Icc 0 b)
    (hk : IsCompact K) (hka : K ⊆ (extChartAt M.model a).source)
    (hc : ∀ n, CurveAC (c n) (Icc 0 b))
    (hi : ∀ n, IntegrableOn (speedSq (g t₀) (c n) (Icc 0 b)) (Icc 0 b))
    (hb : ∀ n, rootEnergy (g t₀) b (c n) ≤ B)
    (ha : ∀ n, MapsTo (c n) (Icc l r) K)
    (hd : ContinuousOn d (Icc 0 b)) (hdK : MapsTo d (Icc l r) K)
    (hlim : ∀ s ∈ Icc l r, Tendsto (fun n => c n s) atTop (𝓝 (d s))) :
    AbsolutelyContinuousOnInterval (extChartAt M.model a ∘ d) l r ∧
    (∀ i, MemLp (coordVelocity a b d i) 2 (volume.restrict (Icc l r))) ∧
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i (f : ℝ → ℝ), MemLp f 2 (volume.restrict (Icc l r)) →
      Tendsto (fun n => ∫ s in Icc l r, f s * coordVelocity a b (c (φ n)) i s) atTop
        (𝓝 (∫ s in Icc l r, f s * coordVelocity a b d i s)) := by
  obtain ⟨C,hC,H⟩ := coordQuad_bounds hg (isCompact_singleton (x := t₀))
    (singleton_subset_iff.mpr ht) hk hka
  have hv (n) := coordVelocity_l2 (g t₀) (hc n) (hi n) hlr hs (ha n) hka hC
    (fun y hy v => (H t₀ rfl y hy v).2)
  obtain ⟨φ,w,hφ,hw⟩ := extract_coordinates (fun n => coordVelocity a b (c n))
    (fun n i => (hv n i).1) (fun n i => (hv n i).2.trans (mul_le_mul_of_nonneg_left (hb n) hC.le))
  have hp := weak_primitive (a := a) (c := c ∘ φ) (d := d) hlr hs (fun n => hc (φ n))
    (fun n _ h => hka (ha (φ n) h)) (fun _ h => hka (hdK h))
    (fun s h => (hlim s h).comp hφ.tendsto_atTop) w hw
  obtain ⟨hac,hder⟩ := ac_of_primitive (M := M) (z := extChartAt M.model a ∘ d) hlr w hp
  have he (i) : ⇑(w i) =ᵐ[volume.restrict (Icc l r)] coordVelocity a b d i := by
    have hmem : ∀ᵐ s ∂volume.restrict (Icc l r), s ∈ Ioo l r := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hmem,hder] with s h h'
    have hm : Icc 0 b ∈ 𝓝 s := mem_of_superset (Icc_mem_nhds h.1 h.2) hs
    exact (congrFun ((velocity_components hm hd (hka (hdK (Ioo_subset_Icc_self h)))).trans h') i).symm
  refine ⟨hac,fun i => (Lp.memLp (w i)).ae_eq (he i),φ,hφ,?_⟩
  intro i f hf
  have he' := integral_congr_ae ((he i).mono (fun s h => congrArg (f s * ·) h))
  rw [← he']
  exact hw i f hf

variable [CompactSpace M]
theorem eventually_in_patch {b l r : ℝ} {a : M} {c : ℕ → ℝ → M} {d : ℝ → M}
    {hc : ∀ n, ContinuousOn (c n) (Icc 0 b)} {hd : ContinuousOn d (Icc 0 b)}
    (hs : Icc l r ⊆ Icc 0 b) (ha : MapsTo d (Icc l r) (extChartAt M.model a).source)
    (hu : Tendsto (fun n => onInterval (hc n)) atTop (𝓝 (onInterval hd))) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ (extChartAt M.model a).source ∧
      MapsTo d (Icc l r) K ∧ ∀ᶠ n in atTop, MapsTo (c n) (Icc l r) K := by
  obtain ⟨K,hK,h₁,h₂⟩ := exists_compact_between (isCompact_Icc.image_of_continuousOn (hd.mono hs))
    (isOpen_extChartAt_source a) ha.image_subset
  have hm : MapsTo d (Icc l r) (interior K) := mapsTo_iff_image_subset.mpr h₁
  refine ⟨K,hK,h₂,hm.mono_right interior_subset,?_⟩
  let S : Set ↥(Icc 0 b) := Subtype.val ⁻¹' Icc l r
  have hS : IsCompact S := (isClosed_Icc.preimage continuous_subtype_val).isCompact
  have he := ContinuousMap.eventually_mapsTo (f := onInterval hd) hS isOpen_interior
    (show MapsTo (onInterval hd) S (interior K) from fun _ h => hm h)
  filter_upwards [hu.eventually he] with n hn
  intro s h
  exact interior_subset (hn (show (⟨s,hs h⟩ : ↥(Icc 0 b)) ∈ S from h))

theorem limit_chart_ac {I : Set ℝ} {b l r B : ℝ} {a : M} {c : ℕ → ℝ → M} {d : ℝ → M}
    (hg : SmoothMetrics g I) (ht : t₀ ∈ I)
    (hc : ∀ n, CurveAC (c n) (Icc 0 b))
    (hi : ∀ n, IntegrableOn (speedSq (g t₀) (c n) (Icc 0 b)) (Icc 0 b))
    (hb : ∀ n, rootEnergy (g t₀) b (c n) ≤ B)
    (hd : ContinuousOn d (Icc 0 b))
    (hu : Tendsto (fun n => onInterval (hc n).1) atTop (𝓝 (onInterval hd)))
    (hlr : l ≤ r) (hs : Icc l r ⊆ Icc 0 b)
    (ha : MapsTo d (Icc l r) (extChartAt M.model a).source) :
    AbsolutelyContinuousOnInterval (extChartAt M.model a ∘ d) l r ∧
    (∀ i, MemLp (coordVelocity a b d i) 2 (volume.restrict (Icc l r))) ∧
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i (f : ℝ → ℝ), MemLp f 2 (volume.restrict (Icc l r)) →
      Tendsto (fun n => ∫ s in Icc l r, f s * coordVelocity a b (c (φ n)) i s) atTop
        (𝓝 (∫ s in Icc l r, f s * coordVelocity a b d i s)) := by
  obtain ⟨K,hk,hka,hdK,hK⟩ := eventually_in_patch (hc := fun n => (hc n).1) hs ha hu
  obtain ⟨N,hN⟩ := eventually_atTop.1 hK
  let ψ := fun n : ℕ => N + n
  have hψ : StrictMono ψ := fun _ _ h => Nat.add_lt_add_left h _
  have htend (s : ℝ) (h : s ∈ Icc l r) : Tendsto (fun n => c (ψ n) s) atTop (𝓝 (d s)) := by
    have he : Continuous (fun F : C(↥(Icc 0 b),M) => F ⟨s,hs h⟩) := continuous_eval_const _
    exact (he.tendsto _).comp (hu.comp hψ.tendsto_atTop)
  obtain ⟨hac,hl,φ,hφ,hw⟩ := chart_limit (c := c ∘ ψ) hg ht hlr hs hk hka
    (fun n => hc (ψ n)) (fun n => hi (ψ n)) (fun n => hb (ψ n))
    (fun n => hN _ (Nat.le_add_right N n)) hd hdK htend
  exact ⟨hac,hl,ψ ∘ φ,hψ.comp hφ,hw⟩

theorem limit_curveAC {I : Set ℝ} {b B : ℝ} {c : ℕ → ℝ → M} {d : ℝ → M}
    (hg : SmoothMetrics g I) (ht : t₀ ∈ I)
    (hc : ∀ n, CurveAC (c n) (Icc 0 b))
    (hi : ∀ n, IntegrableOn (speedSq (g t₀) (c n) (Icc 0 b)) (Icc 0 b))
    (hb : ∀ n, rootEnergy (g t₀) b (c n) ≤ B)
    (hd : ContinuousOn d (Icc 0 b))
    (hu : Tendsto (fun n => onInterval (hc n).1) atTop (𝓝 (onInterval hd))) :
    CurveAC d (Icc 0 b) := by
  refine ⟨hd,?_⟩
  intro a l r hs ha
  rcases le_total l r with h | h
  · rw [uIcc_of_le h] at hs ha
    exact (limit_chart_ac hg ht hc hi hb hd hu h hs ha).1
  · rw [uIcc_of_ge h] at hs ha
    exact (limit_chart_ac hg ht hc hi hb hd hu h hs ha).1.symm

omit [CompactSpace M] in
theorem patch_induction {b : ℝ} {d : ℝ → M} (hb : 0 ≤ b) (hd : ContinuousOn d (Icc 0 b))
    {P : ℝ → ℝ → Prop}
    (local_step : ∀ l r, l ≤ r → Icc l r ⊆ Icc 0 b → ∀ a : M,
      MapsTo d (Icc l r) (extChartAt M.model a).source → P l r)
    (join : ∀ l r, 0 ≤ l → l ≤ r → r ≤ b → P 0 l → P l r → P 0 r) : P 0 b := by
  let U := fun a => (Icc 0 b).domRestrict d ⁻¹' (extChartAt M.model a).source
  have ho (a) : IsOpen (U a) := (isOpen_extChartAt_source a).preimage hd.domRestrict
  have hU : univ ⊆ ⋃ a, U a := by
    intro s _
    exact mem_iUnion.mpr ⟨d s,mem_extChartAt_source (d s)⟩
  obtain ⟨t,h₀,hm,⟨N,hN⟩,ht⟩ := exists_monotone_Icc_subset_open_cover_Icc hb ho hU
  have H (n : ℕ) : P 0 (t n).val := by
    induction n with
    | zero =>
      rw [h₀]
      apply local_step 0 0 le_rfl (Icc_subset_Icc_right hb) (d 0)
      simp
    | succ n ih =>
      have hle : (t n).val ≤ (t (n+1)).val := hm (Nat.le_succ n)
      have hs := Icc_subset_Icc (t n).property.1 (t (n+1)).property.2
      obtain ⟨a,ha⟩ := ht n
      apply join _ _ (t n).property.1 hle (t (n+1)).property.2 ih
      apply local_step _ _ hle hs a
      intro s h
      exact ha (show (⟨s,hs h⟩ : ↥(Icc 0 b)) ∈ Icc (t n) (t (n+1)) from ⟨h.1,h.2⟩)
  simpa only [hN N le_rfl] using H N

theorem limit_energy {I : Set ℝ} {b B : ℝ} {c : ℕ → ℝ → M} {d : ℝ → M}
    (hg : SmoothMetrics g I) (ht : t₀ ∈ I) (hb₀ : 0 ≤ b)
    (hc : ∀ n, CurveAC (c n) (Icc 0 b))
    (hi : ∀ n, IntegrableOn (speedSq (g t₀) (c n) (Icc 0 b)) (Icc 0 b))
    (hb : ∀ n, rootEnergy (g t₀) b (c n) ≤ B)
    (hd : ContinuousOn d (Icc 0 b))
    (hu : Tendsto (fun n => onInterval (hc n).1) atTop (𝓝 (onInterval hd))) :
    IntegrableOn (speedSq (g t₀) d (Icc 0 b)) (Icc 0 b) := by
  apply patch_induction hb₀ hd (P := fun l r =>
    IntegrableOn (speedSq (g t₀) d (Icc 0 b)) (Icc l r) volume)
  · intro l r hlr hs a ha
    have hm := (limit_chart_ac hg ht hc hi hb hd hu hlr hs ha).2.1
    let v := fun s => components a (d s) (velocity d (Icc 0 b) s)
    have hv : MemLp v 2 (volume.restrict (Icc l r)) := memLp_pi_iff.mpr hm
    obtain ⟨C,_,H⟩ := coordQuad_bounds hg (isCompact_singleton (x := t₀))
      (singleton_subset_iff.mpr ht) (isCompact_Icc.image_of_continuousOn (hd.mono hs)) ha.image_subset
    have hme := measurable_speed_local hg (continuousOn_const (c := t₀))
      (fun _ _ => ht) hd hs ha measurableSet_Icc
    apply (((memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv).const_mul C).mono' hme
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s h
    have H' := (H t₀ rfl (d s) (mem_image_of_mem d h) (v s)).1
    unfold v at H'
    rw [coordQuad_components _ (ha h)] at H'
    rw [Real.norm_eq_abs,abs_of_nonneg (speedSq_nonneg _ _ _ _)]
    exact H'
  · intro l r hl hlr _ hi hj
    rw [← Icc_union_Icc_eq_Icc hl hlr]
    exact hi.union hj

omit [CompactSpace M] in
theorem moving_quadratic_comparison {b l r : ℝ} {I : Set ℝ} {a : M}
    {c : ℕ → ℝ → M} {d : ℝ → M}
    (hg : SmoothMetrics g I) (hm : MapsTo (fun s : ℝ => t₀ - s^2) (Icc l r) I)
    {hc : ∀ n, ContinuousOn (c n) (Icc 0 b)} {hd : ContinuousOn d (Icc 0 b)}
    (hs : Icc l r ⊆ Icc 0 b) (ha : MapsTo d (Icc l r) (extChartAt M.model a).source)
    (hu : Tendsto (fun n => onInterval (hc n)) atTop (𝓝 (onInterval hd)))
    {A : ℝ} (hA : 1 < A) :
    ∀ᶠ n in atTop, ∀ s ∈ Icc l r, ∀ v : Model M,
      coordQuad (g (t₀-s^2)) a (d s) v ≤ A * coordQuad (g (t₀-s^2)) a (c n s) v := by
  let J := Icc 0 b
  let Z := ↥(Icc l r) × ↥(Metric.sphere (0 : Model M) 1)
  let X := C(↥J, M)
  let F := onInterval hd
  let U := (extChartAt M.model a).source
  let p := fun z : Z => (⟨z.1,hs z.1.property⟩ : ↥J)
  let q := fun (f : X) (z : Z) => coordQuad (g (t₀-z.1.val^2)) a (f (p z)) z.2.val
  have hp : Continuous p := (continuous_subtype_val.comp continuous_fst).subtype_mk _
  have hq (z : Z) : ContinuousAt (fun y : X × Z => q y.1 y.2) (F,z) := by
    have he : Continuous (fun y : X × Z => y.1 (p y.2)) :=
      continuous_fst.eval (hp.comp continuous_snd)
    have ht : Continuous (fun y : X × Z => t₀ - y.2.1.val^2) := by unfold Z X; fun_prop
    have hv : Continuous (fun y : X × Z => y.2.2.val) := by unfold Z X; fun_prop
    have hmem : ∀ᶠ y : X × Z in 𝓝 (F,z), y.1 (p y.2) ∈ U :=
      he.continuousAt ((isOpen_extChartAt_source a).mem_nhds (ha z.1.property))
    have H := (ht.prodMk he).prodMk hv
    have H' := continuousOn_coordQuad hg a
    have hT : Tendsto (fun y : X × Z => ((t₀-y.2.1.val^2,y.1 (p y.2)),y.2.2.val)) (𝓝 (F,z))
        (𝓝[(I ×ˢ U) ×ˢ univ] ((t₀-z.1.val^2,F (p z)),z.2.val)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨H.tendsto (F,z),?_⟩
      filter_upwards [hmem] with y hy
      exact ⟨⟨hm y.2.1.property,hy⟩,mem_univ _⟩
    have hQ := H' _ (show ((t₀-z.1.val^2,F (p z)),z.2.val) ∈ (I ×ˢ U) ×ˢ univ from
      ⟨⟨hm z.1.property,ha z.1.property⟩,mem_univ _⟩)
    exact hQ.tendsto.comp hT
  have hn : ∀ᶠ f in 𝓝 F, ∀ z ∈ (univ : Set Z), q F z < A * q f z := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro z _
    have hz : z.2.val ≠ 0 := by
      have hnorm : ‖z.2.val‖ = 1 := by simp
      intro h
      simp [h] at hnorm
    have hpos : 0 < q F z := coordQuad_pos _ (ha z.1.property) hz
    have HH : Continuous (fun y : X × Z => (F,y.2)) := continuous_const.prodMk continuous_snd
    have H : ContinuousAt (fun y : X × Z => q F y.2) (F,z) :=
      (hq z).tendsto.comp (HH.tendsto (F,z))
    exact H.eventually_lt (continuousAt_const.mul (hq z)) (lt_mul_of_one_lt_left hpos hA)
  filter_upwards [hu.eventually hn] with n hn'
  intro s h v
  by_cases hv : v = 0
  · simp [hv,coordQuad]
  have hw : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Model M) 1 := by
    simp [norm_smul,norm_ne_zero_iff.mpr hv]
  have H := hn' (⟨s,h⟩,⟨_,hw⟩) (mem_univ _)
  change coordQuad (g (t₀-s^2)) a (d s) (‖v‖⁻¹ • v) <
    A * coordQuad (g (t₀-s^2)) a (c n s) (‖v‖⁻¹ • v) at H
  rw [coordQuad_smul,coordQuad_smul,mul_left_comm A] at H
  exact (lt_of_mul_lt_mul_left H (sq_nonneg _)).le

def dualCoord (k : RiemannianMetric M) (a y : M) (v : Tangent M y) (i : Fin M.dim) :=
  k.g y v (coordField a i y)

omit [CompactSpace M] in
theorem dualCoord_pair (k : RiemannianMetric M) (a y : M) (v : Tangent M y) (w : Model M) :
    (∑ i, dualCoord k a y v i * w i) = k.g y v (∑ i, w i • coordField a i y) := by
  simp only [map_sum,map_smul,smul_eq_mul,dualCoord,mul_comm]

omit [CompactSpace M] in
theorem dualCoord_bound (k : RiemannianMetric M) (a y : M) (v : Tangent M y) (w : Model M) :
    (∑ i, dualCoord k a y v i * w i) - k.g y v v / 2 ≤ coordQuad k a y w / 2 := by
  rw [dualCoord_pair]
  let z := ∑ i, w i • coordField a i y
  have hp : 0 ≤ k.g y (z - v) (z - v) := by
    by_cases hz : z - v = 0
    · simp [hz]
    exact (k.positive _ _ hz).le
  simp only [map_sub, LinearMap.sub_apply,k.symm y z v] at hp
  change k.g y v z - k.g y v v / 2 ≤ k.g y z z / 2
  linarith only [hp]

omit [CompactSpace M] in
theorem dualCoord_mem {I : Set ℝ} {b l r : ℝ} {a : M} {d : ℝ → M}
    (hg : SmoothMetrics g I) (hm : MapsTo (fun s : ℝ => t₀ - s^2) (Icc l r) I)
    (hd : ContinuousOn d (Icc l r)) (ha : MapsTo d (Icc l r) (extChartAt M.model a).source)
    (hv : ∀ j, MemLp (coordVelocity a b d j) 2 (volume.restrict (Icc l r))) (i : Fin M.dim) :
    MemLp (fun s => dualCoord (g (t₀-s^2)) a (d s) (velocity d (Icc 0 b) s) i) 2
      (volume.restrict (Icc l r)) := by
  let G := fun (j : Fin M.dim) (s : ℝ) =>
    (g (t₀-s^2)).g (d s) (coordField a j (d s)) (coordField a i (d s))
  have hf (j) : VectorFieldOn M (extChartAt M.model a).source (coordField a j) :=
    Transport.Native.extend_smooth a _
  have hu : Continuous (fun s : ℝ => t₀ - s^2) := by fun_prop
  have hG (j) : ContinuousOn (G j) (Icc l r) :=
    (hg _ (isOpen_extChartAt_source a) _ _ (hf j) (hf i)).continuousOn.comp
      (hu.continuousOn.prodMk hd) (fun _ h => ⟨hm h,ha h⟩)
  have HP (j) : MemLp (fun s => coordVelocity a b d j s * G j s) 2 (volume.restrict (Icc l r)) := by
    obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hG j)
    apply (hv j).of_le_mul (c := B)
    · exact (hv j).aestronglyMeasurable.mul ((hG j).aestronglyMeasurable measurableSet_Icc)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hB s hs) (norm_nonneg _)
  apply (memLp_finsetSum Finset.univ (fun j _ => HP j)).ae_eq
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  unfold dualCoord
  conv_rhs => rw [← decompose (ha hs) (velocity d (Icc 0 b) s)]
  simp only [G,coordVelocity,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

theorem pairing_integral {ι : Type} [Fintype ι] {μ : Measure ℝ} {f v : ι → ℝ → ℝ}
    (hf : ∀ i, MemLp (f i) 2 μ) (hv : ∀ i, MemLp (v i) 2 μ) :
    Integrable (fun s => ∑ i, f i s * v i s) μ ∧
    (∫ s, ∑ i, f i s * v i s ∂μ) = ∑ i, ∫ s, f i s * v i s ∂μ := by
  have H (i : ι) (_ : i ∈ Finset.univ) : Integrable (fun s => f i s * v i s) μ :=
    (hf i).integrable_mul (hv i)
  exact ⟨integrable_finsetSum _ H,integral_finsetSum _ H⟩

private theorem dual_integral_test {ι : Type} [Fintype ι] {μ : Measure ℝ}
    {f v : ι → ℝ → ℝ} {w : ℕ → ι → ℝ → ℝ} {E : ℝ → ℝ} {F : ℕ → ℝ → ℝ}
    (hf : ∀ i, MemLp (f i) 2 μ) (hv : ∀ i, MemLp (v i) 2 μ)
    (hw : ∀ n i, MemLp (w n i) 2 μ)
    (ht : ∀ i, Tendsto (fun n => ∫ s, f i s * w n i s ∂μ) atTop
      (𝓝 (∫ s, f i s * v i s ∂μ)))
    (he : Integrable E μ) (hF : ∀ n, Integrable (F n) μ)
    (heq : ∀ᵐ s ∂μ, (∑ i, f i s * v i s) = 2 * E s)
    {A Y : ℝ} (hA : 0 < A) (hy : ∀ n, (∫ s, F n s ∂μ) ≤ Y)
    (hpoint : ∀ n, ∀ᵐ s ∂μ, (∑ i, f i s * w n i s) - E s ≤ A * F n s) :
    (∫ s, E s ∂μ) ≤ A * Y := by
  have hlim := tendsto_finsetSum Finset.univ (fun i _ => ht i)
  rw [← (pairing_integral hf hv).2, integral_congr_ae heq,integral_const_mul] at hlim
  have hbound : 2 * (∫ s, E s ∂μ) ≤ A * Y + (∫ s, E s ∂μ) := by
    apply le_of_tendsto hlim
    filter_upwards with n
    rw [← (pairing_integral hf (hw n)).2,← sub_le_iff_le_add,
      ← integral_sub (pairing_integral hf (hw n)).1 he]
    have H := integral_mono_ae (((pairing_integral hf (hw n)).1).sub he)
      ((hF n).const_mul A) (hpoint n)
    rw [integral_const_mul] at H
    exact H.trans (mul_le_mul_of_nonneg_left (hy n) hA.le)
  linarith only [hbound]

omit [CompactSpace M] in
private theorem patch_pairing {I : Set ℝ} {b l r B A Y : ℝ} {a : M} {K : Set M}
    {c : ℕ → ℝ → M} {d : ℝ → M}
    (hg : SmoothMetrics g I) (ht : t₀ ∈ I)
    (hm : MapsTo (fun s : ℝ => t₀ - s^2) (Icc l r) I)
    (hlr : l ≤ r) (hs : Icc l r ⊆ Icc 0 b)
    (hk : IsCompact K) (hka : K ⊆ (extChartAt M.model a).source)
    (hc : ∀ n, CurveAC (c n) (Icc 0 b))
    (hi : ∀ n, IntegrableOn (speedSq (g t₀) (c n) (Icc 0 b)) (Icc 0 b))
    (hb : ∀ n, rootEnergy (g t₀) b (c n) ≤ B)
    (ha : ∀ n, MapsTo (c n) (Icc l r) K)
    (hd : ContinuousOn d (Icc 0 b)) (hdK : MapsTo d (Icc l r) K)
    (hlim : ∀ s ∈ Icc l r, Tendsto (fun n => c n s) atTop (𝓝 (d s)))
    (he : IntegrableOn (kineticTerm g t₀ b d) (Icc l r))
    (hF : ∀ n, IntegrableOn (kineticTerm g t₀ b (c n)) (Icc l r))
    (hA : 0 < A) (hy : ∀ n, (∫ s in Icc l r, kineticTerm g t₀ b (c n) s) ≤ Y)
    (hcomp : ∀ n, ∀ s ∈ Icc l r, ∀ v : Model M,
      coordQuad (g (t₀-s^2)) a (d s) v ≤ A * coordQuad (g (t₀-s^2)) a (c n s) v) :
    (∫ s in Icc l r, kineticTerm g t₀ b d s) ≤ A * Y := by
  obtain ⟨_,hv,φ,hφ,hw⟩ := chart_limit hg ht hlr hs hk hka hc hi hb ha hd hdK hlim
  let f := fun i s => dualCoord (g (t₀-s^2)) a (d s) (velocity d (Icc 0 b) s) i
  have hf := dualCoord_mem hg hm (hd.mono hs) (hdK.mono_right hka) hv
  obtain ⟨C,hC,H⟩ := coordQuad_bounds hg (isCompact_singleton (x := t₀))
    (singleton_subset_iff.mpr ht) hk hka
  have hL (n i) := (coordVelocity_l2 (g t₀) (hc n) (hi n) hlr hs (ha n) hka hC
    (fun y hy v => (H t₀ rfl y hy v).2) i).1
  refine dual_integral_test (f := f) (v := coordVelocity a b d)
    (w := fun n => coordVelocity a b (c (φ n))) (E := kineticTerm g t₀ b d)
    (F := fun n => kineticTerm g t₀ b (c (φ n))) hf hv (fun n => hL (φ n))
    (fun i => hw i (f i) (hf i)) he (fun n => hF (φ n)) ?_ hA (fun n => hy (φ n)) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s h
    have h₁ := dualCoord_pair (g (t₀-s^2)) a (d s) (velocity d (Icc 0 b) s)
      (components a (d s) (velocity d (Icc 0 b) s))
    rw [decompose (hka (hdK h))] at h₁
    exact h₁.trans (by unfold kineticTerm speedSq; ring)
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s h
    let v := components a (c (φ n) s) (velocity (c (φ n)) (Icc 0 b) s)
    have h₁ := dualCoord_bound (g (t₀-s^2)) a (d s) (velocity d (Icc 0 b) s) v
    have h₂ := hcomp (φ n) s h v
    unfold v at h₂
    rw [coordQuad_components _ (hka (ha (φ n) h))] at h₂
    apply h₁.trans
    exact (div_le_div_of_nonneg_right h₂ (by norm_num : (0:ℝ) ≤ 2)).trans_eq (mul_div_assoc _ _ _)

private def IntegralLower (F : ℕ → ℝ → ℝ) (E : ℝ → ℝ) (l r : ℝ) :=
  ∀ a < (∫ s in Icc l r, E s), ∀ᶠ n in atTop, a < ∫ s in Icc l r, F n s

private theorem integral_split {b l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ b)
    {f : ℝ → ℝ} (h : IntegrableOn f (Icc 0 b)) :
    (∫ s in Icc 0 r, f s) = (∫ s in Icc 0 l, f s) + ∫ s in Icc l r, f s := by
  have h₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le hl).mpr
    (h.mono_set (Icc_subset_Icc_right (hlr.trans hr)))
  have h₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le hlr).mpr
    (h.mono_set (Icc_subset_Icc hl hr))
  simpa only [intervalIntegral.integral_of_le hl,intervalIntegral.integral_of_le hlr,
    intervalIntegral.integral_of_le (hl.trans hlr),integral_Icc_eq_integral_Ioc] using
    (intervalIntegral.integral_add_adjacent_intervals h₁ h₂).symm

private theorem IntegralLower.join {b l r : ℝ} {E : ℝ → ℝ} {F : ℕ → ℝ → ℝ}
    (he : IntegrableOn E (Icc 0 b)) (hf : ∀ n, IntegrableOn (F n) (Icc 0 b))
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ b)
    (h₁ : IntegralLower F E 0 l) (h₂ : IntegralLower F E l r) : IntegralLower F E 0 r := by
  intro y hy
  rw [integral_split hl hlr hr he] at hy
  obtain ⟨a,ha,ha'⟩ := exists_between (sub_lt_iff_lt_add.mpr hy)
  filter_upwards [h₁ a ha',h₂ (y-a) (by linarith only [ha])] with n hn hn'
  rw [integral_split hl hlr hr (hf n)]
  linarith only [hn,hn']

private theorem exists_factor {x y : ℝ} (h : x < y) : ∃ A : ℝ, 1 < A ∧ A*x < y := by
  have ht : Continuous (fun a : ℝ => a*x) := by fun_prop
  have hh : ∀ᶠ a in 𝓝[>] (1:ℝ), a*x < y := (ht.continuousWithinAt.tendsto.eventually
    (gt_mem_nhds (by simpa using h : (fun a : ℝ => a*x) 1 < y)))
  exact (eventually_mem_nhdsWithin.and hh).exists

theorem kinetic_lower {I : Set ℝ} {b B : ℝ} {c : ℕ → ℝ → M} {d : ℝ → M}
    (hg : SmoothMetrics g I) (ht : t₀ ∈ I) (hb₀ : 0 ≤ b)
    (hm : MapsTo (fun s : ℝ => t₀ - s^2) (Icc 0 b) I)
    (hc : ∀ n, CurveAC (c n) (Icc 0 b))
    (hi : ∀ n, IntegrableOn (speedSq (g t₀) (c n) (Icc 0 b)) (Icc 0 b))
    (hb : ∀ n, rootEnergy (g t₀) b (c n) ≤ B)
    (hd : ContinuousOn d (Icc 0 b))
    (hu : Tendsto (fun n => onInterval (hc n).1) atTop (𝓝 (onInterval hd)))
    (he : IntegrableOn (kineticTerm g t₀ b d) (Icc 0 b))
    (hF : ∀ n, IntegrableOn (kineticTerm g t₀ b (c n)) (Icc 0 b)) :
    ∀ y < (∫ s in Icc 0 b, kineticTerm g t₀ b d s),
      ∀ᶠ n in atTop, y < ∫ s in Icc 0 b, kineticTerm g t₀ b (c n) s := by
  refine patch_induction hb₀ hd
    (P := IntegralLower (fun n => kineticTerm g t₀ b (c n)) (kineticTerm g t₀ b d))
    ?_ (fun _ _ => IntegralLower.join he hF)
  intro l r hlr hs a ha y hy
  obtain ⟨A,hA,hY⟩ := exists_factor hy
  obtain ⟨K,hk,hka,hdK,hK⟩ := eventually_in_patch (hc := fun n => (hc n).1) hs ha hu
  have hM := moving_quadratic_comparison (hc := fun n => (hc n).1)
    hg (hm.mono_left hs) hs ha hu hA
  by_contra hbad
  obtain ⟨φ,hφ,hsub⟩ := extraction_of_frequently_atTop
    ((not_eventually.mp hbad).and_eventually (hK.and hM))
  have hlim (s : ℝ) (h : s ∈ Icc l r) : Tendsto (fun n => c (φ n) s) atTop (𝓝 (d s)) := by
    have heval : Continuous (fun F : C(↥(Icc 0 b),M) => F ⟨s,hs h⟩) := continuous_eval_const _
    exact (heval.tendsto _).comp (hu.comp hφ.tendsto_atTop)
  exact hY.not_ge (patch_pairing (c := c ∘ φ) hg ht (hm.mono_left hs) hlr hs hk hka
    (fun n => hc (φ n)) (fun n => hi (φ n)) (fun n => hb (φ n))
    (fun n => (hsub n).2.1) hd hdK hlim (he.mono_set hs)
    (fun n => (hF (φ n)).mono_set hs) (zero_lt_one.trans hA)
    (fun n => le_of_not_gt (hsub n).1) (fun n => (hsub n).2.2))

omit [CompactSpace M] in
theorem attainment : Specs.IndexGeometry.GEO12.ActionMinimum.attainment := by
  intro M g T t₀ p t x h hg hd
  let _ : CompactSpace M := h.1
  apply attainment_of_kinetic h hg hd
  intro b J c d hc hd' hb hu
  obtain ⟨B,hB⟩ := hb
  have ht : t₀ ∈ Ico 0 T := ⟨hd.1.trans hd.2.1.le,hd.2.2.1⟩
  have hb₀ : 0 ≤ b := Real.sqrt_nonneg _
  have ha (n) := (hc n).2.2.1
  have hi (n) := (hc n).2.2.2
  have hed := limit_energy hg.1 ht hb₀ ha hi hB hd' hu
  have hs : Icc t t₀ ⊆ Ico 0 T := fun _ hz =>
    ⟨hd.1.trans hz.1,hz.2.trans_lt hd.2.2.1⟩
  have hm := slab_maps hd
  have hu' : Continuous (fun s : ℝ => t₀-s^2) := by fun_prop
  have hk (e : ℝ → M) (he : ContinuousOn e (Icc 0 b))
      (hi' : IntegrableOn (speedSq (g t₀) e (Icc 0 b)) (Icc 0 b)) :
      IntegrableOn (kineticTerm g t₀ b e) (Icc 0 b) :=
    (integrable_speed h hg.1 isCompact_Icc hs (right_mem_Icc.mpr hd.2.1.le)
      hu'.continuousOn hm he hi').integrable.div_const 2
  exact ⟨limit_curveAC hg.1 ht ha hi hB hd' hu,hed,
    kinetic_lower hg.1 ht hb₀ (hm.mono_right hs) ha hi hB hd' hu
      (hk d hd' hed) (fun n => hk _ (ha n).1 (hi n))⟩


end IndexGeometry.GEO12.ActionMinimum

namespace IndexGeometry.GEO12.ActionMinimum
open TensorCalculus Transport.Native
variable {M : Manifold}

private theorem christoffel_scale (k : RiemannianMetric M) (x : M)
    (v : Tangent M x) (c : ℝ) :
    leviCivita k (Geometry.extend x (c • v)) x (c • v) =
      c^2 • leviCivita k (Geometry.extend x v) x v := by
  let f := fun _ : M => c
  let X := Geometry.extend x v
  have he : Geometry.extend x (c • v) = f • X := by
    funext y
    simp only [Geometry.extend,components,map_smul,Pi.smul_apply',f,X]
    erw [map_smul]
  have hf : DiffScalar x f := mdifferentiableAt_const
  have hx : DiffField x X := diff_extend v
  have hX : X x = v := extend_self x v
  have h₀ : act X f x = 0 := by simp [act,d,f,mfderiv_const]; rfl
  have H := nabla_smul_left k hf hx (hf.smul_section hx)
  rw [nabla_leibniz k hf hx hx,h₀,zero_smul,zero_add,smul_smul] at H
  simp only [nabla,Pi.smul_apply',hX] at H
  rw [he,pow_two]
  exact H

private theorem ricciSharp_scale (k : RiemannianMetric M) (x : M)
    (v : Tangent M x) (c : ℝ) :
    sharp k x (ricci k x (c • v)) = c • sharp k x (ricci k x v) := by
  simp only [sharp,Finset.smul_sum,smul_smul,ricci_smul,mul_left_comm c]

private theorem convert_velocity_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ σ : ℝ} (hσ : σ ∈ Ioc 0 τ) {f V : ℝ → E} {Y : E}
    (he : ∀ r ∈ Ioc 0 (Real.sqrt τ), V r = (2*r) • f (r^2))
    (hd : HasDerivWithinAt V ((2 * Real.sqrt σ)^2 • Y + (2:ℝ) • f σ)
      (Icc 0 (Real.sqrt τ)) (Real.sqrt σ)) :
    HasDerivWithinAt f Y (Icc 0 τ) σ := by
  let a := 2 * Real.sqrt σ
  have ha : a ≠ 0 := (mul_pos (by norm_num) (Real.sqrt_pos.mpr hσ.1)).ne'
  have hm : MapsTo Real.sqrt (Icc 0 τ) (Icc 0 (Real.sqrt τ)) :=
    fun _ h => ⟨Real.sqrt_nonneg _,Real.sqrt_le_sqrt h.2⟩
  have hs := (Real.hasDerivAt_sqrt hσ.1.ne').hasDerivWithinAt (s := Icc 0 τ)
  have hV := hd.scomp σ hs hm
  have hq := ((hs.const_mul 2).inv ha).smul hV
  have H (s : ℝ) (h : s ∈ Ioc 0 τ) : V (Real.sqrt s) = (2 * Real.sqrt s) • f s := by
    rw [he _ ⟨Real.sqrt_pos.mpr h.1, Real.sqrt_le_sqrt h.2⟩,Real.sq_sqrt h.1.le]
  have hY : a⁻¹ • ((1/a) • (a^2 • Y + (2:ℝ) • f σ)) +
      (-(2 * (1/a))/a^2) • V (Real.sqrt σ) = Y := by
    rw [H σ hσ]
    change a⁻¹ • ((1/a) • (a^2 • Y + (2:ℝ) • f σ)) +
      (-(2 * (1/a))/a^2) • (a • f σ) = Y
    rw [smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul,smul_smul,
      add_assoc,← add_smul]
    rw [show a⁻¹ * (1/a) * a^2 = 1 by field_simp,
        show a⁻¹ * (1/a) * 2 + -(2 * (1/a))/a^2 * a = 0 by field_simp; ring,
        one_smul,zero_smul,add_zero]
  rw [← hY]
  apply hq.congr_of_eventuallyEq_of_mem _ ⟨hσ.1.le,hσ.2⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Ioi_mem_nhds hσ.1)] with s h hs'
  change f s = (2 * Real.sqrt s)⁻¹ • V (Real.sqrt s)
  rw [H _ ⟨hs',h.2⟩, inv_smul_smul₀ (mul_pos (by norm_num) (Real.sqrt_pos.mpr hs')).ne']

private theorem scale_acceleration {E : Type} [AddCommGroup E] [Module ℝ E] (G R X Z : E)
    {r : ℝ} (hr : 0 < r) :
    (2*r^2) • G - (4*r) • ((2*r) • R) - (2*r)^2 • Z =
      (2*r)^2 • ((1/2 : ℝ) • G - (2 : ℝ) • R - (2*r^2)⁻¹ • X - Z) + (2:ℝ) • X := by
  rw [smul_sub,smul_sub,smul_sub,show (2*r)^2 • ((2*r^2)⁻¹ • X) = (2:ℝ) • X by
    rw [smul_smul,show (2*r)^2 * (2*r^2)⁻¹ = (2:ℝ) by field_simp]]
  module

def RootEquation (g : ℝ → RiemannianMetric M) (t₀ t : ℝ) (c : ℝ → M) : Prop :=
  let b := Real.sqrt (backwardTime t₀ t)
  let J := Icc 0 b
  let V := velocity c J
  ∀ r ∈ Ioc 0 b,
    let y := c r
    let k := g (t₀-r^2)
    HasDerivWithinAt (fun s => components y (c s) (V s))
      (components y y ((2*r^2) • gradient k (scalar k) y -
        (4*r) • sharp k y (ricci k y (V r)) -
        leviCivita k (Geometry.extend y (V r)) y (V r))) J r

set_option backward.isDefEq.respectTransparency false in
theorem equation_of_rootEquation {g : ℝ → RiemannianMetric M} {t₀ t : ℝ}
    {γ : ℝ → M} (ht : t < t₀)
    (h : RootEquation g t₀ t (fun s : ℝ => γ (s^2))) :
    Equation g t₀ t γ := by
  let τ := backwardTime t₀ t
  let b := Real.sqrt τ
  let I := Icc 0 τ
  let J := Icc 0 b
  let c := fun s : ℝ => γ (s^2)
  let X := velocity γ I
  let V := velocity c J
  have hτ : 0 < τ := sub_pos.mpr ht
  intro σ hσ
  obtain ⟨r,hr,rfl⟩ : ∃ r ∈ Ioc 0 b, r^2 = σ :=
    ⟨Real.sqrt σ,⟨Real.sqrt_pos.mpr hσ.1,Real.sqrt_le_sqrt hσ.2⟩,Real.sq_sqrt hσ.1.le⟩
  let y := γ (r^2)
  let k := g (t₀-r^2)
  have hv (s : ℝ) (hs : s ∈ Ioc 0 b) : V s = (2*s) • X (s^2) := velocity_square γ hτ hs
  apply convert_velocity_derivative (V := fun s => components y (c s) (V s)) hσ
  · intro s hs
    rw [hv s hs]
    exact map_smul _ _ _
  · rw [Real.sqrt_sq hr.1.le]
    have H : HasDerivWithinAt (fun s => components y (c s) (V s))
        (components y y ((2*r^2) • gradient k (scalar k) y -
          (4*r) • sharp k y (ricci k y (V r)) -
          leviCivita k (Geometry.extend y (V r)) y (V r))) J r := h r hr
    rw [hv r hr, christoffel_scale,ricciSharp_scale,
      scale_acceleration _ _ _ _ hr.1] at H
    unfold components at H
    rw [map_add,map_smul,map_smul] at H
    exact H


/-- The remaining variational step in square-root time suffices for every
ordinary minimizer, including when the forward endpoint time is zero. -/
theorem regularity_of_root {g : ℝ → RiemannianMetric M} {T t₀ t : ℝ} {p x : M}
    (h : Closed M) (hg : IsFlow g (Ico 0 T)) (hd : RegularDomain T t₀ p t x)
    (hr : ∀ c : ℝ → M, RootAdmissible g t₀ p t x c →
      (∀ d, RootAdmissible g t₀ p t x d → rootAction g t₀ t c ≤ rootAction g t₀ t d) →
      ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ c (Icc 0 (Real.sqrt (backwardTime t₀ t))) ∧
        RootEquation g t₀ t c)
    {γ : ℝ → M} (ha : Admissible g t₀ p t x γ) (he : action g t₀ t γ = leastAction g t₀ p t x) :
    SmoothRoot t₀ t γ ∧ InitialBound g t₀ t γ ∧ Equation g t₀ t γ := by
  obtain ⟨hc,hq⟩ := hr _ (toRoot (sub_pos.mpr hd.2.1) ha).1
    (fun _ hd' => root_minimality h hg hd he hd')
  exact ⟨hc,initialBound_of_smoothRoot hg.1 hd.1 hd.2.1 hd.2.2.1 hc,
    equation_of_rootEquation hd.2.1 hq⟩


/-- An L² momentum satisfying the weak Euler equation has an absolutely
continuous representative on the whole patch. Test with the primitive of
the centered difference between the momentum and a primitive of the force. -/
theorem momentum_primitive {l r : ℝ} (hlr : l < r) {p F : ℝ → ℝ}
    (hp : MemLp p 2 (volume.restrict (Icc l r)))
    (hF : IntervalIntegrable F volume l r)
    (hvar : ∀ z : ℝ → ℝ, AbsolutelyContinuousOnInterval z l r → z l = 0 → z r = 0 →
      MemLp (deriv z) 2 (volume.restrict (Icc l r)) →
      (∫ s in l..r, p s * deriv z s) + (∫ s in l..r, F s * z s) = 0) :
    ∃ C : ℝ, ∀ᵐ s ∂volume.restrict (Icc l r), p s = C + ∫ u in l..s, F u := by
  let P := fun s => ∫ u in l..s, F u
  have hP : AbsolutelyContinuousOnInterval P l r :=
    hF.absolutelyContinuousOnInterval_intervalIntegral (c := l) (by simp)
  have hPc := hP.continuousOn
  rw [uIcc_of_le hlr.le] at hPc
  have hPm : MemLp P 2 (volume.restrict (Icc l r)) := by
    obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hPc
    apply MemLp.of_bound (hPc.aestronglyMeasurable measurableSet_Icc) B
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs using hB s hs
  let C := (∫ s in l..r, p s - P s) / (r-l)
  let w := fun s => p s - P s - C
  have hw : MemLp w 2 (volume.restrict (Icc l r)) := (hp.sub hPm).sub (memLp_const C)
  have hi {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Icc l r))) :
      IntervalIntegrable f volume l r :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hlr.le).mpr (hf.integrable (by norm_num))
  let z := fun s => ∫ u in l..s, w u
  have hz : AbsolutelyContinuousOnInterval z l r :=
    (hi hw).absolutelyContinuousOnInterval_intervalIntegral (c := l) (by simp)
  have hzl : z l = 0 := intervalIntegral.integral_same
  have hzr : z r = 0 := by
    unfold z w C
    rw [intervalIntegral.integral_sub (hi (f := fun s => p s - P s) (hp.sub hPm)) intervalIntegrable_const,
      intervalIntegral.integral_const,smul_eq_mul,mul_div_cancel₀ _ (sub_pos.mpr hlr).ne',sub_self]
  have hzw : ∀ᵐ s ∂volume.restrict (Icc l r), w s = deriv z s := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (hi hw).ae_hasDerivAt_integral] with s hs h
    exact (h (by rwa [uIcc_of_le hlr.le]) l (by simp)).deriv.symm
  have hd := hw.ae_eq hzw
  have H := hvar z hz hzl hzr hd
  have HE := hP.integral_mul_deriv_eq_deriv_mul hz
  have hFP : (∫ s in l..r, deriv P s * z s) = ∫ s in l..r, F s * z s := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hF.ae_hasDerivAt_integral] with s h hs
    rw [(h (uIoc_subset_uIcc hs) l (by simp)).deriv]
  rw [hFP,hzl,hzr,mul_zero,mul_zero] at HE
  have hmul {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Icc l r))) :
      IntervalIntegrable (fun s => f s * deriv z s) volume l r :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hlr.le).mpr (hf.integrable_mul hd)
  have hzero : (∫ s in l..r, w s * deriv z s) = 0 := by
    simp only [w, sub_mul]
    rw [intervalIntegral.integral_sub ((hmul hp).sub (hmul hPm))
        (hmul (memLp_const C)),intervalIntegral.integral_sub (hmul hp) (hmul hPm),
        intervalIntegral.integral_const_mul,hz.integral_deriv_eq_sub,hzr,hzl]
    linarith
  rw [intervalIntegral.integral_of_le hlr.le,← integral_Icc_eq_integral_Ioc] at hzero
  have hnn : 0 ≤ᵐ[volume.restrict (Icc l r)] fun s => w s * deriv z s := by
    filter_upwards [hzw] with s h
    exact h.symm ▸ mul_self_nonneg (w s)
  have hz' := (integral_eq_zero_iff_of_nonneg_ae hnn (hw.integrable_mul hd)).mp hzero
  refine ⟨C,?_⟩
  filter_upwards [hz',hzw] with s h hs
  change w s * deriv z s = 0 at h
  rw [← hs,mul_self_eq_zero] at h
  change p s = C + P s
  unfold w at h
  linarith

variable {g : ℝ → RiemannianMetric M} {T t₀ t : ℝ} {p x : M}

open Filter ActionVariation
open scoped Topology

/-- Intersect a closed interval about s with the full time interval. At its
ends this gives a nondegenerate one-sided neighborhood. -/
private theorem interval_neighborhood {b s : ℝ} {U : Set ℝ} (hb : 0 < b)
    (hs : s ∈ Icc 0 b) (hu : U ∈ 𝓝[Icc 0 b] s) :
    ∃ l r : ℝ, l < r ∧ Icc l r ⊆ Icc 0 b ∧ s ∈ Icc l r ∧
      Icc l r ∈ 𝓝[Icc 0 b] s ∧ Icc l r ⊆ U := by
  obtain ⟨V,hV,hVU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hu
  obtain ⟨u,v,hs',hn,hsub⟩ := exists_Icc_mem_subset_of_mem_nhds hV
  have h := Icc_mem_nhds_iff.mp hn
  refine ⟨u ⊔ 0,v ⊓ b,?_,?_⟩
  · exact sup_lt_iff.mpr ⟨lt_inf_iff.mpr ⟨h.1.trans h.2,h.1.trans_le hs.2⟩,
      lt_inf_iff.mpr ⟨hs.1.trans_lt h.2,hb⟩⟩
  rw [← Icc_inter_Icc]
  exact ⟨inter_subset_right,⟨hs',hs⟩,inter_mem (mem_nhdsWithin_of_mem_nhds hn)
    self_mem_nhdsWithin,(inter_subset_inter_left _ hsub).trans hVU⟩

/-- On the compact image of a chart interval the coordinate norm is
controlled by the base metric. The ordinary derivative is needed only a.e. -/
theorem chart_deriv_memLp {I : Set ℝ} {b l r : ℝ} {a : M} {c : ℝ → M}
    (hg : SmoothMetrics g I) (ht : t₀ ∈ I)
    (hc : CurveAC c (Icc 0 b))
    (he : IntegrableOn (speedSq (g t₀) c (Icc 0 b)) (Icc 0 b))
    (hlr : l ≤ r) (hs : Icc l r ⊆ Icc 0 b)
    (ha : MapsTo c (Icc l r) (extChartAt M.model a).source) :
    MemLp (deriv (extChartAt M.model a ∘ c)) 2 (volume.restrict (Icc l r)) := by
  have hk := isCompact_Icc.image_of_continuousOn (hc.1.mono hs)
  obtain ⟨C,hC,H⟩ := coordQuad_bounds hg (isCompact_singleton (x := t₀))
    (singleton_subset_iff.mpr ht) hk ha.image_subset
  have hv := coordVelocity_l2 (g t₀) hc he hlr hs (mapsTo_image _ _) ha.image_subset hC
    (fun y hy v => (H t₀ rfl y hy v).2)
  apply memLp_pi_iff.mpr
  intro i
  apply (hv i).1.ae_eq
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s h
  have hn := mem_of_superset (Icc_mem_nhds h.1 h.2) hs
  exact congrFun (velocity_components hn hc.1 (ha (Ioo_subset_Icc_self h))) i

/-- Every minimizer in square-root time is smooth on the closed interval.
The momentum equation holds up to the two ends in each local chart. -/
theorem root_regularity (h : Closed M) (hg : IsFlow g (Ico 0 T))
    (hd : RegularDomain T t₀ p t x) (c : ℝ → M) (hc : RootAdmissible g t₀ p t x c)
    (hmin : ∀ d, RootAdmissible g t₀ p t x d → rootAction g t₀ t c ≤ rootAction g t₀ t d) :
    ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ c (Icc 0 (Real.sqrt (backwardTime t₀ t))) ∧
      RootEquation g t₀ t c := by
  let b := Real.sqrt (t₀-t)
  let I := Icc 0 b
  have hb : 0 < b := Real.sqrt_pos.mpr (sub_pos.mpr hd.2.1)
  have ht : t₀ ∈ Ico 0 T := ⟨hd.1.trans hd.2.1.le,hd.2.2.1⟩
  have hn : (Ico 0 T).Nontrivial :=
    ⟨t,⟨hd.1,hd.2.1.trans ht.2⟩,t₀,ht,hd.2.1.ne⟩
  have hR := scalar_smooth hg (convex_Ico _ _) hn
  obtain ⟨hk,hu⟩ := root_terms_integrable h hg hd hc
  have hi : IntegrableOn (ChartComparison.density g t₀ I c) I := hk.integrable.add hu
  obtain ⟨cp,cx,hac,he⟩ := hc
  have hcomp := ChartComparison.comparison (M := M) (@velocity_components M)
    (@coordQuad_components M) g T t₀ p t x h hg hd c cp cx hac he hi
    (fun d dp dx da de => hmin d ⟨dp,dx,da,de⟩)
  have H (s : ℝ) (hs : s ∈ I) :
      ContMDiffWithinAt 𝓘(ℝ, ℝ) M.model ∞ c I s ∧
      let a := c s
      let W := velocity c I
      let k := g (t₀-s^2)
      HasDerivWithinAt (fun u => components a (c u) (W u))
        (components a a ((2*s^2) • gradient k (scalar k) a -
          (4*s) • sharp k a (ricci k a (W s)) -
          leviCivita k (Geometry.extend a (W s)) a (W s))) I s := by
    let a := c s
    let e := extChartAt M.model a
    let O : Set (Model M) := interior e.target
    let q := e ∘ c
    have ha : M.model.IsInteriorPoint a := by
      apply (M.model.isInteriorPoint_or_isBoundaryPoint a).resolve_right
      change a ∉ M.model.boundary M
      simp [h.2]
    have hO : e a ∈ O := M.model.isInteriorPoint_iff.mp ha
    have hpatch : c ⁻¹' (e.source ∩ e ⁻¹' O) ∈ 𝓝[I] s := by
      have hcont : ContinuousAt e a := continuousAt_extChartAt a
      exact hac.1 s hs (inter_mem ((isOpen_extChartAt_source a).mem_nhds
        (mem_extChartAt_source a)) (hcont (isOpen_interior.mem_nhds hO)))
    obtain ⟨l,r,hlr,hJ,hsJ,hnear,hsub⟩ := interval_neighborhood hb hs hpatch
    let J := Icc l r
    have hsource : MapsTo c J e.source := fun _ hy => (hsub hy).1
    have htarget : MapsTo q J O := fun _ hy => (hsub hy).2
    have hq : AbsolutelyContinuousOnInterval q l r :=
      hac.2 a l r (by rwa [uIcc_of_le hlr.le]) (by rwa [uIcc_of_le hlr.le])
    have hL : MemLp (deriv q) 2 (volume.restrict J) :=
      chart_deriv_memLp hg.1 ht hac he hlr.le hJ hsource
    let G := chartMetric g t₀ a
    let U := chartPotential g t₀ a
    obtain ⟨hG,hU,hsym,hpos,heq⟩ :=
      chart_equation g T t₀ p t x h hg hd hR a l r O hlr hJ isOpen_interior interior_subset
    -- Compare with every fixed-endpoint chart competitor, then test the
    -- resulting weak equation with primitives to recover the momentum.
    have hlocal := hcomp l r hlr hJ a O isOpen_interior interior_subset hsource htarget hL
      G U (fun i j => (hG i j).continuousOn) hU.continuousOn
      (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    have hweak := weakVariation M.dim l r O G U q hlr isOpen_interior hsym hG hU
      hq htarget hL hlocal
    obtain ⟨hsmooth,V,hV,hder⟩ :=
      momentumSmooth M.dim l r O G U q hlr isOpen_interior hsym hpos hG hU hq htarget hL
        (fun i => ⟨(hweak i).2.1, momentum_primitive hlr (hweak i).1 (hweak i).2.1
          (hweak i).2.2⟩)
    have hcJ : ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ c J :=
      ((contMDiffOn_extChartAt_symm a).comp hsmooth.contMDiffOn
        (htarget.mono_right interior_subset)).congr (fun _ hy => (e.left_inv (hsource hy)).symm)
    exact ⟨(hcJ s hsJ).mono_of_mem_nhdsWithin hnear,
      heq c V hac.1 hsource htarget hsmooth hV (fun u hu => (hder u hu).1)
        (fun u hu => (hder u hu).2) s hsJ hnear rfl⟩
  exact ⟨fun s hs => (H s hs).1, fun s hs => (H s ⟨hs.1.le,hs.2⟩).2⟩

theorem regularity : Specs.IndexGeometry.GEO12.ActionMinimum.regularity := by
  intro M g T t₀ p t x h hg hd γ ha he
  exact regularity_of_root h hg hd (root_regularity h hg hd) ha he

end IndexGeometry.GEO12.ActionMinimum
