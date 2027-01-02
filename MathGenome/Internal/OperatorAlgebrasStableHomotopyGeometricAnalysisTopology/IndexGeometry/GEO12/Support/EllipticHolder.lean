import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.EllipticHolder
import MathGenome.Internal.LinearPDE.P201.Elliptic.SchauderRegularity
import MathGenome.Internal.LinearPDE.P201.Elliptic.Hopf

noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology ContDiff
open P201Specs P201Specs.Elliptic
open P201Specs.Elliptic.NewtonHessian P201Specs.Elliptic.PoissonSchauder
open P201Specs.Elliptic.VariableSchauder P201Specs.Elliptic.SchauderRegularity
open IndexGeometry.GEO12.EllipticHolder
namespace IndexGeometry.GEO12.Support.EllipticHolder

theorem chartEstimate : chartEstimateType := by
  intro M hn α hα hα' Ω V W hV hVW hW ell K he hK
  obtain ⟨C, hC, h⟩ := P201.Elliptic.SchauderRegularity.interior_estimate
    hn α hα hα' Ω V W hV hVW hW ell K he hK
  refine ⟨C, hC, ?_⟩
  intro E p U _ a b c ha hc hfin hnorm v f u hu hf heq hub hfb
  have H := fun i => h a b c ha hc hfin hnorm (u i) (f i) (hu i) (hf i)
    (heq i) (hub i) (hfb i)
  refine ⟨fun i => (H i).1, ?_⟩
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (H i).2

theorem strongMinimum : strongMinimumType := by
  intro n hn Ω hΩ a b c u ha hc hu hL hpos
  by_cases hz : ∃ x ∈ Ω, u x = 0
  · exact .inr (P201.Elliptic.strongMinimum hn hΩ ha hc hu hL hpos hz)
  · exact .inl fun x hx => lt_of_le_of_ne (hpos x hx) fun h => hz ⟨x, hx, h.symm⟩

theorem hopf : hopfType := by
  intro n hn Ω a b c u y z R hR hB hz hs ha hc hu hcont hL hp hzero
  have hsub : ∀ x ∈ Ω, 0 ≤ nondivergenceOperator a b c (fun t => -u t) x := by
    intro x hx
    simpa using (show 0 ≤ nondivergenceOperator a b c (fun t => 0 - u t) x by
      rw [P201.Elliptic.nondivergenceOperator_const_sub, mul_zero, zero_sub]
      exact neg_nonneg.mpr (hL x hx))
  have H := P201.Elliptic.hopf n hn Ω a b c (fun t => -u t) y z R
    ⟨hR, hB, hz, hs, ha, hc, hu.neg, hcont.neg, hsub,
      fun x hx => neg_lt_neg (hzero.symm ▸ hp x hx : u z < u x)⟩ (by simp [hzero])
  refine ⟨H, fun d hd => neg_pos.mp (H.2 (-d) ?_)⟩
  convert hd.neg using 1
  funext t
  simp only [boundaryQuotient]
  ring

open P201Specs.Elliptic.BallSchauderSolvability
open P201.Elliptic.BallSchauderSolvability
open P201.Elliptic.SchauderRegularity
open P201.Elliptic.PoissonSchauder
variable {n : ℕ} {Ω : Domain n} {α : ℝ} {a : Principal n} {u f : Space n → ℝ}

/-- Uniform closure of the classical operator on a ball, with no bounds
on the Hölder norms of the approximating sources. -/
def Approximable (a : Principal n) (u f : Space n → ℝ) (z : Space n) (r : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ w : Space n → ℝ, ContDiffOn ℝ 2 w (ball z r) ∧
    ContinuousOn w (closedBall z r) ∧
    (∀ x ∈ closedBall z r, ‖w x - u x‖ ≤ ε) ∧
    ∀ x ∈ ball z r, ‖nondivergenceOperator a 0 0 w x - f x‖ ≤ ε

theorem classical_replacement (hn : 1 ≤ n) (hα : 0 < α) (hα' : α < 1)
    {z : Space n} {r ell : ℝ} (hr : 0 < r) (he : 0 < ell)
    (ha : UniformlyEllipticOn ell a (closedBall z r))
    (hac : CoefficientsHolderOn α a 0 0 (closedBall z r))
    (hu : ContinuousOn u (closedBall z r)) (hf : IsHolderOn α f (closedBall z r))
    (h : Approximable a u f z r) :
    ContDiffOn ℝ 2 u (ball z r) ∧
    ∀ x ∈ ball z r, nondivergenceOperator a 0 0 u x = f x := by
  let g : C(sphere z r, ℝ) := ⟨fun x => u x,
    continuousOn_iff_continuous_domRestrict.mp (hu.mono sphere_subset_closedBall)⟩
  obtain ⟨v, hv, _, _⟩ := continuous_solvability hn α hα hα' z r hr a 0 0
    ⟨ell, he, ha⟩ hac (by simp) f hf g
  obtain ⟨C, hC, hest⟩ := uniform_ball_supremum_estimate hn z hr he (le_refl (0 : ℝ))
  have hc : EllipticCoefficients (ballDomain z r) a 0 0 :=
    ellipticCoefficients_of_holder hα he ball_subset_closedBall ha hac
  have huv : EqOn u v (ball z r) := by
    intro x hx
    have hxc := ball_subset_closedBall hx
    by_contra hne
    have hd : 0 < ‖u x - v x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    let ε := ‖u x - v x‖ / (3 + C)
    have hε : 0 < ε := by unfold ε; positivity
    obtain ⟨w, hw, hwc, hwε, hwf⟩ := h ε hε
    have hbound := hest a 0 0 (fun y => w y - v y) hc ha (by simp) (by simp)
      (hw.sub hv.1) (hwc.sub hv.2.1) ε ε hε.le hε.le
      (by
        intro y hy
        have hl := P201.Elliptic.nondivergenceOperator_mul_sub a 0 0
          (Ω := ballDomain z r) hw hv.1 1 hy
        simp only [one_mul] at hl
        rw [hl, hv.2.2.1 y hy]
        exact hwf y hy)
      (by
        intro y hy
        rw [show v y = u y from hv.2.2.2 ⟨y, hy⟩]
        exact hwε y (sphere_subset_closedBall hy)) x hxc
    have hux : ‖u x - w x‖ ≤ ε := by rw [norm_sub_rev]; exact hwε x hxc
    have heq : ε * (3 + C) = ‖u x - v x‖ := div_mul_cancel₀ _ (by positivity)
    have ht := dist_triangle (u x) (w x) (v x)
    simp only [dist_eq_norm] at ht
    nlinarith
  refine ⟨hv.1.congr huv, fun x hx => ?_⟩
  have heq : u =ᶠ[𝓝 x] v := huv.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx)
  have h1 (i : Fin n) : firstPartial u i =ᶠ[𝓝 x] firstPartial v i := by
    filter_upwards [heq.fderiv (𝕜 := ℝ)] with t ht
    simp only [firstPartial, ht]
  rw [← hv.2.2.1 x hx]
  simp only [nondivergenceOperator, secondPartial, firstPartial, heq.fderiv_eq,
    show ∀ j, fderiv ℝ (firstPartial u j) x = fderiv ℝ (firstPartial v j) x from
      fun j => (h1 j).fderiv_eq, heq.eq_of_nhds]

theorem holder_of_c1 (hα : 0 < α) (hα' : α < 1)
    (hu : ContDiffOn ℝ 1 u Ω) : IsHolderLoc α u Ω := by
  intro x hx
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Ω.isOpen.mem_nhds hx)
  exact ⟨r, hr, ball_subset_closedBall.trans hsub,
    isHolderOn_mono (contDiffOn_holder_compact_convex hα.le hα'.le
      (hu.mono hsub) (isCompact_closedBall x r) (convex_closedBall x r)) ball_subset_closedBall⟩

theorem regularity_of_approximation (hn : 1 ≤ n) (hα : 0 < α) (hα' : α < 1)
    (ha : LocallyUniformlyEllipticOn a Ω)
    (hac : ∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) Ω)
    (hu : ContinuousOn u Ω) (hf : IsHolderLoc α f Ω)
    (h : ∀ z r, 0 < r → closedBall z r ⊆ (Ω : Set (Space n)) → Approximable a u f z r) :
    IsC2HolderLocOn α u Ω ∧ ∀ x ∈ Ω, nondivergenceOperator a 0 0 u x = f x := by
  have hlocal (x : Space n) (hx : x ∈ Ω) :
      ContDiffAt ℝ 2 u x ∧ nondivergenceOperator a 0 0 u x = f x := by
    obtain ⟨R, hR, hsub, ell, he, haR⟩ := ha x hx
    obtain ⟨ρ, hρ, _, hfρ⟩ := hf x hx
    let r := min R ρ / 2
    have hr : 0 < r := by unfold r; positivity
    have hR' : closedBall x r ⊆ ball x R :=
      closedBall_subset_ball (by unfold r; linarith [min_le_left R ρ])
    have hρ' : closedBall x r ⊆ ball x ρ :=
      closedBall_subset_ball (by unfold r; linarith [min_le_right R ρ])
    have hs := hR'.trans hsub
    have hc : CoefficientsHolderOn α a 0 0 (closedBall x r) :=
      ⟨fun i j => contDiffOn_holder_compact_convex hα.le hα'.le
        (((hac i j).of_le (by simp)).mono hs)
        (isCompact_closedBall x r) (convex_closedBall x r),
        fun _ => ⟨0,0,le_rfl,le_rfl,by simp,by simp⟩,
        ⟨0,0,le_rfl,le_rfl,by simp,by simp⟩⟩
    obtain ⟨hreg, heq⟩ := classical_replacement hn hα hα' hr he
      ⟨fun y hy => haR.1 y (hR' hy), fun y hy => haR.2 y (hR' hy)⟩
      hc (hu.mono hs) (isHolderOn_mono hfρ hρ') (h x r hr hs)
    exact ⟨hreg.contDiffAt (ball_mem_nhds x hr), heq x (mem_ball_self hr)⟩
  have heq := fun x hx => (hlocal x hx).2
  refine ⟨local_regularity hn α hα hα' Ω a 0 0 u f ha ?_ (fun x hx =>
    (hlocal x hx).1.contDiffWithinAt) hf heq, heq⟩
  exact ⟨fun i j => holder_of_c1 hα hα' ((hac i j).of_le (by simp)),
    fun _ => holder_of_c1 hα hα' contDiffOn_const, holder_of_c1 hα hα' contDiffOn_const⟩

section Composition
variable {E G : Type} [MetricSpace E] [MetricSpace G] {x : Space n}

def HolderNear (α : ℝ) (g : Space n → E) (x : Space n) :=
  ContinuousAt g x ∧ ∃ s ∈ 𝓝 x, ∃ H : ℝ, 0 ≤ H ∧
    ∀ y ∈ s, ∀ z ∈ s, dist (g y) (g z) ≤ H * dist y z ^ α

theorem holderNear_scalar (hα : 0 < α) (hu : IsHolderLoc α u Ω)
    (hx : x ∈ Ω) : HolderNear α u x := by
  obtain ⟨r, hr, _, h⟩ := hu x hx
  refine ⟨(continuousOn_of_isHolderOn hα h).continuousAt (ball_mem_nhds x hr), ?_⟩
  obtain ⟨_, H, _, hH, _, hd⟩ := h
  exact ⟨_, ball_mem_nhds x hr, H, hH, fun y hy z hz => by
    rw [dist_eq_norm]; exact hd y hy z hz⟩

theorem holderNear_pi {ι : Type} [Fintype ι] (g : ι → Space n → E)
    (h : ∀ i, HolderNear α (g i) x) : HolderNear α (fun y i => g i y) x := by
  refine ⟨continuousAt_pi.mpr fun i => (h i).1, ?_⟩
  choose s hs H hH hd using fun i => (h i).2
  refine ⟨⋂ i, s i, Filter.iInter_mem.mpr hs, ∑ i, H i, Finset.sum_nonneg fun i _ => hH i, ?_⟩
  intro y hy z hz
  apply (dist_pi_le_iff (mul_nonneg (Finset.sum_nonneg fun i _ => hH i)
    (Real.rpow_nonneg dist_nonneg _))).mpr
  intro i
  exact (hd i y (mem_iInter.mp hy i) z (mem_iInter.mp hz i)).trans
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ => hH j)
      (Finset.mem_univ i)) (Real.rpow_nonneg dist_nonneg _))

theorem HolderNear.pair {g : Space n → E} {k : Space n → G}
    (hg : HolderNear α g x) (hk : HolderNear α k x) :
    HolderNear α (fun y => (g y, k y)) x := by
  obtain ⟨cg, s, hs, H, hH, dg⟩ := hg
  obtain ⟨ck, t, ht, K, hK, dk⟩ := hk
  refine ⟨cg.prodMk_nhds ck, _, inter_mem hs ht, H + K, add_nonneg hH hK, ?_⟩
  intro y hy z hz
  rw [Prod.dist_eq, add_mul]
  exact max_le ((dg y hy.1 z hz.1).trans (le_add_of_nonneg_right
    (mul_nonneg hK (Real.rpow_nonneg dist_nonneg _))))
    ((dk y hy.2 z hz.2).trans (le_add_of_nonneg_left
    (mul_nonneg hH (Real.rpow_nonneg dist_nonneg _))))

theorem holderNear_id (hα' : α < 1) : HolderNear α (fun y => y) x := by
  refine ⟨continuousAt_id, _, ball_mem_nhds x (show (0:ℝ) < 1/2 by norm_num), 1, zero_le_one, ?_⟩
  intro y hy z hz
  rw [one_mul]
  apply Real.self_le_rpow_of_le_one dist_nonneg _ hα'.le
  linarith [dist_triangle y x z, mem_ball.mp hy, mem_ball.mp hz, dist_comm x z]

theorem holderLoc_of_near (h : ∀ x ∈ Ω, HolderNear α u x) : IsHolderLoc α u Ω := by
  intro x hx
  obtain ⟨hc, s, hs, H, hH, hd⟩ := h x hx
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (Ω.isOpen.mem_nhds hx) (inter_mem hs
      (hc (ball_mem_nhds (u x) zero_lt_one))))
  refine ⟨r, hr, fun _ hy => (hsub hy).1, 1 + ‖u x‖, H, by positivity, hH, ?_, ?_⟩
  · intro y hy
    have hh : dist (u y) (u x) < 1 := (hsub hy).2.2
    exact (norm_le_norm_sub_add (u y) (u x)).trans
      (add_le_add (by rw [← dist_eq_norm]; exact hh.le) le_rfl)
  · intro y hy z hz
    rw [← dist_eq_norm]
    exact hd y (hsub hy).2.1 z (hsub hz).2.1
end Composition

variable {m : ℕ} {v : Fin m → Space n → ℝ}

theorem holderNear_jet (hα : 0 < α) (hα' : α < 1)
    (hv : ∀ i, C1Holder α (v i) Ω) {x : Space n} (hx : x ∈ Ω) :
    HolderNear α (jet v) x :=
  (holderNear_id hα').pair
    ((holderNear_pi v (fun i => holderNear_scalar hα (holder_of_c1 hα hα' (hv i).1) hx)).pair
      (holderNear_pi (fun i y j => firstPartial (v i) j y) fun i =>
        holderNear_pi (firstPartial (v i)) fun j =>
          holderNear_scalar hα ((hv i).2 j) hx))

theorem coupled_source_holder (hα : 0 < α) (hα' : α < 1)
    (hv : ∀ i, C1Holder α (v i) Ω) {F : Jet n m → ℝ}
    (hF : ∀ x ∈ Ω, ContDiffAt ℝ 1 F (jet v x)) :
    IsHolderLoc α (F ∘ jet v) Ω := by
  apply holderLoc_of_near
  intro x hx
  obtain ⟨hc, s, hs, H, hH, hd⟩ := holderNear_jet hα hα' hv hx
  obtain ⟨K, t, ht, hK⟩ := (hF x hx).exists_lipschitzOnWith
  refine ⟨(hF x hx).continuousAt.comp hc, _, inter_mem hs (hc ht),
    K * H, by positivity, ?_⟩
  intro y hy z hz
  rw [mul_assoc]
  exact (hK.dist_le_mul (jet v y) hy.2 (jet v z) hz.2).trans
    (mul_le_mul_of_nonneg_left (hd y hy.1 z hz.1) K.coe_nonneg)

theorem coupled_classical_regularity (hn : 1 ≤ n) (hα : 0 < α) (hα' : α < 1)
    (ha : LocallyUniformlyEllipticOn a Ω)
    (hac : ∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) Ω)
    (hv : ∀ i, ContDiffOn ℝ 2 (v i) Ω) {F : Fin m → Jet n m → ℝ}
    (hF : ∀ i, ∀ x ∈ Ω, ContDiffAt ℝ 1 (F i) (jet v x))
    (heq : ∀ i, ∀ x ∈ Ω, nondivergenceOperator a 0 0 (v i) x = F i (jet v x)) :
    ∀ i, IsC2HolderLocOn α (v i) Ω := by
  have hv' : ∀ i, C1Holder α (v i) Ω := by
    intro i
    refine ⟨(hv i).of_le (by norm_num), fun j => holder_of_c1 hα hα' ?_⟩
    exact ((hv i).fderiv_of_isOpen Ω.isOpen (by norm_num)).clm_apply contDiffOn_const
  intro i
  exact local_regularity hn α hα hα' Ω a 0 0 (v i) (F i ∘ jet v) ha
    ⟨fun p q => holder_of_c1 hα hα' ((hac p q).of_le (by simp)),
     fun _ => holder_of_c1 hα hα' contDiffOn_const, holder_of_c1 hα hα' contDiffOn_const⟩
    (hv i) (coupled_source_holder hα hα' hv' (hF i)) (heq i)

section Cancellation

variable {φ g b : Space n → ℝ}

lemma test_product_smooth (hb : ContDiffOn ℝ ∞ b Ω)
    (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ (Ω : Set (Space n))) :
    ContDiff ℝ ∞ (fun y => b y * φ y) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ tsupport φ
  · exact (hb.contDiffAt (Ω.isOpen.mem_nhds (hs hy))).mul hφ.contDiffAt
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with t ht
    simp [ht]

lemma integrable_test_product (hg : ContinuousOn g Ω)
    (hφ : Continuous φ) (hk : HasCompactSupport φ)
    (hs : tsupport φ ⊆ (Ω : Set (Space n))) :
    Integrable (fun y => g y * φ y) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ (hk.mul_left (f := g))
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ tsupport φ
  · exact (hg.continuousAt (Ω.isOpen.mem_nhds (hs hy))).mul hφ.continuousAt
  · apply (continuousAt_const (y := (0 : ℝ))).congr
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with t ht
    simp [ht]

lemma integrable_partial_test (hg : ContinuousOn g Ω)
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hs : tsupport φ ⊆ (Ω : Set (Space n))) (i : Fin n) :
    Integrable (fun y => g y * firstPartial φ i y) :=
  integrable_test_product hg ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hk.fderiv_apply ℝ (coordinate n i)) ((tsupport_fderiv_apply_subset ℝ _).trans hs)

lemma partial_test_cancel (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (i : Fin n) (c : ℝ) : (∫ y, c * firstPartial φ i y) = 0 := by
  have hs : tsupport φ ⊆ ((⊤ : Domain n) : Set (Space n)) := subset_univ _
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun _ => c) (g := φ) (v := coordinate n i) (μ := volume)
    (by simp) (integrable_partial_test continuousOn_const hφ hk hs i)
    (integrable_test_product continuousOn_const hφ.continuous hk hs)
    (fun _ _ => differentiableAt_const _) (fun x _ => hφ.differentiable (by simp) x)
  simpa [firstPartial] using h

lemma centered_partial_test (hg : ContinuousOn g Ω)
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hs : tsupport φ ⊆ (Ω : Set (Space n))) (i : Fin n) (x : Space n) :
    (∫ y, (g y - g x) * firstPartial φ i y) = ∫ y, g y * firstPartial φ i y := by
  simp only [sub_mul]
  rw [integral_sub (integrable_partial_test hg hφ hk hs i)
    (integrable_partial_test continuousOn_const hφ hk hs i), partial_test_cancel hφ hk, sub_zero]

def commutator (b g φ : Space n → ℝ) (i : Fin n) (x : Space n) :=
  ∫ y, (g y - g x) * firstPartial (fun t => (b t - b x) * φ t) i y

lemma commutator_eq (hg : ContinuousOn g Ω) (hb : ContDiffOn ℝ ∞ b Ω)
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hs : tsupport φ ⊆ (Ω : Set (Space n))) (i : Fin n) (x : Space n) :
    commutator b g φ i x =
      (∫ y, g y * firstPartial (fun t => b t * φ t) i y) -
      b x * ∫ y, g y * firstPartial φ i y := by
  have hψ := test_product_smooth hb hφ hs
  have hd : ∀ y, firstPartial (fun t => (b t - b x) * φ t) i y =
      firstPartial (fun t => b t * φ t) i y - b x * firstPartial φ i y := by
    intro y
    simp only [sub_mul, firstPartial]
    rw [fderiv_fun_sub (hψ.differentiable (by simp) y)
      ((hφ.differentiable (by simp) y).const_mul (b x)),
      (((hφ.differentiable (by simp) y).hasFDerivAt).const_mul (b x)).fderiv]
    rfl
  unfold commutator
  rw [centered_partial_test hg (test_product_smooth (hb.sub contDiffOn_const) hφ hs)
    (hk.mul_left (f := fun t => b t - b x)) (tsupport_mul_subset_right.trans hs)]
  simp only [hd, mul_sub, mul_left_comm (g _) (b x)]
  rw [integral_sub (integrable_partial_test hg hψ (hk.mul_left (f := b))
      (tsupport_mul_subset_right.trans hs) i)
    ((integrable_partial_test hg hφ hk hs i).const_mul (b x)), integral_const_mul]

/-- Evaluating the distributional equation on a translated smoothing kernel
gives the frozen principal term plus errors centered in both factors. -/
theorem weak_frozen_identity (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) Ω)
    (hu : ContDiffOn ℝ 1 u Ω) (hw : WeakEquation Ω a u f)
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hs : tsupport φ ⊆ (Ω : Set (Space n))) (x : Space n) :
    (∑ i, ∑ j, a x i j * (-(∫ y, firstPartial u j y * firstPartial φ i y))) -
      (∫ y, f y * φ y) =
    ∑ i, ∑ j, commutator (fun t => a t i j) (firstPartial u j) φ i x := by
  rw [hw φ hφ hk hs, sub_neg_eq_add, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hc : ContinuousOn (firstPartial u j) Ω :=
    (hu.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).clm_apply continuousOn_const
  rw [commutator_eq hc (ha i j) hφ hk hs]
  ring
end Cancellation

theorem commutator_bound {b g φ : Space n → ℝ} {i : Fin n} {x : Space n}
    {δ A B D P η : ℝ}
    (hs : tsupport φ ⊆ closedBall x δ)
    (hφ : Differentiable ℝ φ)
    (hb : ∀ y ∈ closedBall x δ, DifferentiableAt ℝ b y)
    (hg : ∀ y ∈ closedBall x δ, ‖g y - g x‖ ≤ η)
    (ha : ∀ y ∈ closedBall x δ, ‖b y - b x‖ ≤ A)
    (hb' : ∀ y ∈ closedBall x δ, ‖firstPartial b i y‖ ≤ B)
    (hp : ∀ y ∈ closedBall x δ, ‖φ y‖ ≤ P)
    (hd : ∀ y ∈ closedBall x δ, ‖firstPartial φ i y‖ ≤ D) :
    ‖commutator b g φ i x‖ ≤ η * (A * D + P * B) * volume.real (closedBall x δ) := by
  unfold commutator
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall x δ) (by
    intro y hy
    have ht : y ∉ tsupport (fun t => (b t - b x) * φ t) :=
      fun h => hy (hs (tsupport_mul_subset_right (f := fun t => b t - b x) h))
    simp [firstPartial, fderiv_of_notMem_tsupport ℝ ht])]
  apply norm_setIntegral_le_of_norm_le_const (measure_closedBall_lt_top)
  intro y hy
  have hprod : firstPartial (fun t => (b t - b x) * φ t) i y =
      (b y - b x) * firstPartial φ i y + φ y * firstPartial b i y := by
    unfold firstPartial
    rw [(((hb y hy).hasFDerivAt.sub_const (b x)).fun_mul (hφ y).hasFDerivAt).fderiv]
    rfl
  rw [norm_mul, hprod]
  apply mul_le_mul (hg y hy) _ (norm_nonneg _) ((norm_nonneg _).trans (hg y hy))
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul]
  exact add_le_add (mul_le_mul (ha y hy) (hd y hy) (norm_nonneg _)
    ((norm_nonneg _).trans (ha y hy))) (mul_le_mul (hp y hy) (hb' y hy)
    (norm_nonneg _) ((norm_nonneg _).trans (hp y hy)))

section Smoothing
open scoped Convolution

def smoothWith (u κ : Space n → ℝ) :=
  u ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] κ

variable {κ : Space n → ℝ}

lemma partial_smooth_right (hu : Continuous u) (hk : HasCompactSupport κ)
    (hκ : ContDiff ℝ 1 κ) (i : Fin n) :
    firstPartial (smoothWith u κ) i = smoothWith u (firstPartial κ i) := by
  funext x
  unfold firstPartial smoothWith
  rw [(hk.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
      (hu.locallyIntegrable (μ := volume)) hκ x).fderiv,
    convolution_precompR_apply _ hu.locallyIntegrable (hk.fderiv ℝ)
      (hκ.continuous_fderiv one_ne_zero)]

lemma smoothWith_comm (u κ : Space n → ℝ) : smoothWith u κ = smoothWith κ u := by
  funext x
  unfold smoothWith
  rw [← convolution_flip, convolution_def, convolution_def]
  exact integral_congr_ae (Eventually.of_forall fun t => mul_comm _ _)

lemma second_smooth (hu : ContDiff ℝ 1 u) (hu' : HasCompactSupport u)
    (hk : HasCompactSupport κ) (hκ : ContDiff ℝ 1 κ) (i j : Fin n) (x : Space n) :
    secondPartial (smoothWith u κ) i j x =
      -(∫ y, firstPartial u j y * firstPartial (fun t => κ (x-t)) i y) := by
  unfold secondPartial
  rw [smoothWith_comm u κ, partial_smooth_right hκ.continuous hu' hu,
    smoothWith_comm κ _, partial_smooth_right (u := firstPartial u j)
      ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const) hk hκ,
    ← integral_neg]
  unfold smoothWith
  rw [convolution_def]
  apply integral_congr_ae
  filter_upwards with y
  have hd : firstPartial (fun t => κ (x-t)) i y = -firstPartial κ i (x-y) := by
    unfold firstPartial
    erw [((hκ.differentiable one_ne_zero (x-y)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).const_sub x) : HasFDerivAt (fun t => κ (x-t)) _ y).fderiv]
    simp
  rw [hd, mul_neg, neg_neg]
  rfl

lemma translated_support {δ : ℝ} (hs : tsupport κ ⊆ closedBall 0 δ) (x : Space n) :
    tsupport (fun t => κ (x-t)) ⊆ closedBall x δ := by
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  have ht : x-y ∈ tsupport κ := subset_tsupport κ hy
  rw [mem_closedBall, dist_comm, dist_eq_norm]
  simpa using mem_closedBall.mp (hs ht)

theorem smoothed_residual (hu : ContDiff ℝ 1 u) (hu' : HasCompactSupport u)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) Ω)
    (hw : WeakEquation Ω a u f)
    (hκ : ContDiff ℝ ∞ κ) {δ : ℝ} (hs : tsupport κ ⊆ closedBall 0 δ)
    {x : Space n} (hx : closedBall x δ ⊆ (Ω : Set (Space n))) :
    nondivergenceOperator a 0 0 (smoothWith u κ) x - smoothWith f κ x =
      ∑ i, ∑ j, commutator (fun t => a t i j) (firstPartial u j)
        (fun t => κ (x-t)) i x := by
  have hk : HasCompactSupport κ :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs
  have ht := translated_support hs x
  have hc : ContDiff ℝ ∞ (fun t => κ (x-t)) :=
    hκ.comp (contDiff_const.sub contDiff_id)
  rw [← weak_frozen_identity ha hu.contDiffOn hw hc
    ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) ht) (ht.trans hx)]
  simp only [nondivergenceOperator, second_smooth hu hu' hk (hκ.of_le (by simp)),
    Pi.zero_apply, PiLp.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  rfl
end Smoothing

section Scaling
open Module

def unitKernel (n : ℕ) : Space n → ℝ :=
  (⟨1/2, 1, by norm_num, by norm_num⟩ : ContDiffBump (0 : Space n)).normed volume

def kernel (n : ℕ) (δ : ℝ) (y : Space n) :=
  (δ ^ n)⁻¹ * unitKernel n (δ⁻¹ • y)

theorem kernel_smooth (δ : ℝ) : ContDiff ℝ ∞ (kernel n δ) := by
  have h : ContDiff ℝ ∞ (unitKernel n) := ContDiffBump.contDiff_normed _
  unfold kernel
  fun_prop

theorem kernel_mass {δ : ℝ} (hδ : 0 < δ) : (∫ y, kernel n δ y) = 1 := by
  have h : (∫ y, unitKernel n y) = 1 := ContDiffBump.integral_normed _
  unfold kernel
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume _ hδ.le, h]
  simp [Space, hδ.ne']

theorem kernel_support {δ : ℝ} (hδ : 0 < δ) :
    Function.support (kernel n δ) ⊆ ball 0 δ := by
  intro y hy
  have hm : δ⁻¹ • y ∈ Function.support (unitKernel n) :=
    fun h => hy (by simp [kernel, show unitKernel n (δ⁻¹ • y) = 0 from h])
  unfold unitKernel at hm
  rw [ContDiffBump.support_normed_eq, mem_ball, dist_zero_right, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ), inv_mul_lt_iff₀ hδ] at hm
  simpa using hm

theorem kernel_tsupport {δ : ℝ} (hδ : 0 < δ) :
    tsupport (kernel n δ) ⊆ closedBall 0 δ :=
  closure_minimal ((kernel_support hδ).trans ball_subset_closedBall) isClosed_closedBall

theorem kernel_bounds (i : Fin n) :
    ∃ P D : ℝ, ∀ δ : ℝ, 0 < δ → ∀ x : Space n, ∀ y ∈ closedBall x δ,
      ‖kernel n δ (x - y)‖ ≤ P / δ ^ n ∧
      ‖firstPartial (fun t => kernel n δ (x-t)) i y‖ ≤ D / (δ ^ n * δ) := by
  have h : ContDiff ℝ ∞ (unitKernel n) := ContDiffBump.contDiff_normed _
  obtain ⟨P, hP⟩ := (isCompact_closedBall (0 : Space n) 1).exists_bound_of_continuousOn
    h.continuous.continuousOn
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : Space n) 1).exists_bound_of_continuousOn
    ((h.continuous_fderiv (by simp)).clm_apply (continuous_const (y := coordinate n i))).continuousOn
  refine ⟨P, D, ?_⟩
  intro δ hδ x y hy
  have hm : δ⁻¹ • (x-y) ∈ closedBall (0 : Space n) 1 := by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hδ), inv_mul_le_iff₀ hδ, mul_one, ← dist_eq_norm, dist_comm]
    exact hy
  constructor
  · rw [kernel, norm_mul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hP _ hm) (by positivity)
  · have hd := (((h.differentiable (by simp) (δ⁻¹ • (x-y))).hasFDerivAt.comp y
      (((hasFDerivAt_id y).const_sub x).const_smul (δ⁻¹))).const_mul ((δ ^ n)⁻¹))
    unfold firstPartial kernel
    erw [hd.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      neg_apply, ContinuousLinearMap.id_apply, map_smul, map_neg,
      smul_eq_mul, norm_mul, norm_neg, norm_inv, Real.norm_eq_abs, abs_of_pos hδ,
      abs_of_pos (pow_pos hδ n)]
    convert mul_le_mul_of_nonneg_left (hD _ hm) (show 0 ≤ (δ ^ n * δ)⁻¹ by positivity) using 1 <;> (try simp only [Real.norm_eq_abs]) <;> ring
end Scaling

variable {z : Space n} {r R : ℝ}

lemma nearby_closedBall (hr : r < R) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ x ∈ closedBall z r, closedBall x δ ⊆ closedBall z R := by
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hr)] with δ hδ x hx y hy
  rw [mem_closedBall]
  linarith [mem_closedBall.mp hx, mem_closedBall.mp hy, dist_triangle y x z, hδ.2]

lemma oscillation_small {g : Space n → ℝ} (hr : r < R)
    (hg : ContinuousOn g (closedBall z R)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ x ∈ closedBall z r, ∀ y ∈ closedBall x δ,
      ‖g y - g x‖ ≤ ε := by
  obtain ⟨s, hs, hd⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall z R).uniformContinuousOn_of_continuous hg) ε hε
  filter_upwards [Ioo_mem_nhdsGT hs, nearby_closedBall (z := z) hr] with δ hδ h x hx y hy
  rw [← dist_eq_norm]
  exact (hd y (h x hx hy) x (closedBall_subset_closedBall hr.le hx)
    ((mem_closedBall.mp hy).trans_lt hδ.2)).le

lemma commutator_small {b g : Space n → ℝ} (hr : r < R)
    (hs : closedBall z R ⊆ (Ω : Set (Space n))) (hb : ContDiffOn ℝ ∞ b Ω)
    (hg : ContinuousOn g (closedBall z R)) (i : Fin n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ x ∈ closedBall z r,
      ‖commutator b g (fun t => kernel n δ (x-t)) i x‖ ≤ ε := by
  obtain ⟨P, D, hk⟩ := kernel_bounds i
  obtain ⟨L, hL⟩ := (hb.mono hs).exists_lipschitzOnWith (by simp)
    (convex_closedBall z R) (isCompact_closedBall z R)
  obtain ⟨B, hB⟩ := (isCompact_closedBall z R).exists_bound_of_continuousOn
    (((hb.continuousOn_fderiv_of_isOpen Ω.isOpen (by simp)).clm_apply
      (continuousOn_const (c := coordinate n i))).mono hs)
  let M := (L * D + P * B) * volume.real (ball (0 : Space n) 1)
  let η := ε / (|M| + 1)
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [self_mem_nhdsWithin, nearby_closedBall (z := z) hr,
    oscillation_small hr hg hη] with δ hδ hsub ho x hx
  change 0 < δ at hδ
  have ht := hsub x hx
  have hκ : ContDiff ℝ ∞ (fun t => kernel n δ (x-t)) :=
    (kernel_smooth δ).comp (contDiff_const.sub contDiff_id)
  have ha (y) (hy : y ∈ closedBall x δ) : ‖b y - b x‖ ≤ L * δ := by
    rw [← dist_eq_norm]
    exact (hL.dist_le_mul y (ht hy) x (closedBall_subset_closedBall hr.le hx)).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall.mp hy) L.coe_nonneg)
  apply (commutator_bound (translated_support (kernel_tsupport hδ) x)
    (hκ.differentiable (by simp)) (fun y hy => (hb.contDiffAt
      (Ω.isOpen.mem_nhds (hs (ht hy)))).differentiableAt (by simp))
    (ho x hx) ha (fun y hy => hB y (ht hy)) (fun y hy => (hk δ hδ x y hy).1)
    (fun y hy => (hk δ hδ x y hy).2)).trans
  rw [Measure.addHaar_real_closedBall volume _ hδ.le]
  calc
    _ = η * M := by
      simp only [M, Space, finrank_euclideanSpace_fin]
      field_simp
    _ ≤ η * (|M| + 1) := mul_le_mul_of_nonneg_left (by linarith [le_abs_self M]) hη.le
    _ = ε := div_mul_cancel₀ _ (by positivity)

theorem smooth_small (hr : r < R) (hu : Continuous u) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ x ∈ closedBall z r, ‖smoothWith u (kernel n δ) x - u x‖ ≤ ε := by
  filter_upwards [self_mem_nhdsWithin, oscillation_small (z := z) hr hu.continuousOn hε]
    with δ hδ ho x hx
  change 0 < δ at hδ
  have hnn (y : Space n) : 0 ≤ kernel n δ y :=
    mul_nonneg (by positivity) (ContDiffBump.nonneg_normed _ _)
  rw [smoothWith_comm, ← dist_eq_norm]
  exact dist_convolution_le (μ := volume) hε.le (kernel_support hδ) hnn (kernel_mass hδ)
    hu.aestronglyMeasurable (fun y hy => by
      rw [dist_eq_norm]; exact ho x hx y (ball_subset_closedBall hy))

theorem approximable_compact (hr : r < R) (hs : closedBall z R ⊆ (Ω : Set (Space n)))
    (hu : ContDiff ℝ 1 u) (hu' : HasCompactSupport u) (hf : Continuous f)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) Ω)
    (hw : WeakEquation Ω a u f) : Approximable a u f z r := by
  intro ε hε
  let η := ε / 2 / ((n : ℝ) + 1) / ((n : ℝ) + 1)
  have hη : 0 < η := by unfold η; positivity
  have he : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i j : Fin n, ∀ x ∈ closedBall z r,
      ‖commutator (fun t => a t i j) (firstPartial u j) (fun t => kernel n δ (x-t)) i x‖ ≤ η := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    exact commutator_small hr hs (ha i j)
      ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn i hη
  have hpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioi 0 := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hsub, ho, hfo, hco⟩ := (hpos.and
    ((nearby_closedBall (z := z) hr).and ((smooth_small (z := z) hr hu.continuous hε).and
    ((smooth_small (z := z) hr hf (half_pos hε)).and he)))).exists
  change 0 < δ at hδ
  have hk : HasCompactSupport (kernel n δ) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (kernel_tsupport hδ)
  have hc : ContDiff ℝ 2 (smoothWith u (kernel n δ)) :=
    hk.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hu.continuous.locallyIntegrable
      ((kernel_smooth δ).of_le (by simp))
  refine ⟨_, hc.contDiffOn, hc.continuous.continuousOn, ho, ?_⟩
  intro x hx
  have hxc := ball_subset_closedBall hx
  have ht := dist_triangle (nondivergenceOperator a 0 0 (smoothWith u (kernel n δ)) x)
    (smoothWith f (kernel n δ) x) (f x)
  simp only [dist_eq_norm] at ht
  apply ht.trans
  rw [smoothed_residual hu hu' ha hw (kernel_smooth δ) (kernel_tsupport hδ)
    ((hsub x hxc).trans hs)]
  conv_rhs => rw [← add_halves ε]
  refine add_le_add ?_ (hfo x hxc)
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _i : Fin n, ∑ _j : Fin n, η)
  · exact Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ => hco i j x hxc)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1 : (n : ℝ) * η ≤ ε / 2 / (n + 1 : ℝ) := by
    have hh : η * ((n : ℝ) + 1) = ε / 2 / ((n : ℝ) + 1) := div_mul_cancel₀ _ (by positivity)
    linarith
  apply (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)).trans
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith

lemma weak_restrict {W : Domain n} {v g : Space n → ℝ}
    (hW : W ≤ Ω) (hv : EqOn v u (W : Set (Space n))) (hg : EqOn g f (W : Set (Space n)))
    (hw : WeakEquation Ω a u f) : WeakEquation W a v g := by
  intro φ hφ hk hs
  have he : (fun y => g y * φ y) = fun y => f y * φ y := by
    funext y
    by_cases hy : y ∈ tsupport φ
    · rw [hg (hs hy)]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  rw [he, hw φ hφ hk (hs.trans hW)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ tsupport φ
  · have heq := hv.eventuallyEq_of_mem (W.isOpen.mem_nhds (hs hy))
    simp only [firstPartial, heq.fderiv_eq]
  · have ht : y ∉ tsupport (fun t => a t i j * φ t) :=
      fun h => hy (tsupport_mul_subset_right (f := fun t => a t i j) h)
    simp [firstPartial, fderiv_of_notMem_tsupport ℝ ht]

theorem approximable_local (hr : 0 < r) (hs : closedBall z r ⊆ (Ω : Set (Space n)))
    (hu : ContDiffOn ℝ 1 u Ω) (hf : ContinuousOn f Ω)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) Ω)
    (hw : WeakEquation Ω a u f) : Approximable a u f z r := by
  obtain ⟨χ, W, hc, hW, hzw, hsub, _, ht, h1, hk⟩ :=
    BallLocalApprox.exists_smooth_cutoff_one_near_compact (isCompact_closedBall z r) Ω.isOpen hs
  obtain ⟨δ, hδ, hd⟩ := (isCompact_closedBall z r).exists_cthickening_subset_open hW hzw
  rw [cthickening_closedBall hδ.le hr.le] at hd
  have he (g : Space n → ℝ) : EqOn (fun y => g y * χ y) g W := by
    intro y hy
    simp [h1 y hy]
  have hv : ContDiff ℝ 1 (fun y => u y * χ y) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport χ
    · exact (hu.contDiffAt (Ω.isOpen.mem_nhds (ht hy))).mul
        (hc.of_le (by simp)).contDiffAt
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with t hh
      simp [hh]
  have hg : Continuous (fun y => f y * χ y) := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ tsupport χ
    · exact (hf.continuousAt (Ω.isOpen.mem_nhds (ht hy))).mul hc.continuous.continuousAt
    · apply (continuousAt_const (y := (0 : ℝ))).congr
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with t hh
      simp [hh]
  have h := approximable_compact (Ω := ⟨W,hW⟩) (show r < δ + r by linarith) hd hv
    (hk.mul_left (f := u)) hg (fun i j => (ha i j).mono hsub)
    (weak_restrict hsub (he u) (he f) hw)
  intro ε hε
  obtain ⟨w, hc2, hcont, he1, he2⟩ := h ε hε
  refine ⟨w, hc2, hcont, fun x hx => ?_, fun x hx => ?_⟩
  · simpa only [h1 x (hzw hx), mul_one] using he1 x hx
  · simpa only [h1 x (hzw (ball_subset_closedBall hx)), mul_one] using he2 x hx

theorem weakRegularity : weakRegularityType := by
  intro n hn α hα hα' Ω a u f ha hac hu hf hw
  have hc : ContinuousOn f Ω := fun x hx => (holderNear_scalar hα hf hx).1.continuousWithinAt
  exact regularity_of_approximation hn hα hα' ha hac hu.1.continuousOn hf
    fun _ _ hr hs => approximable_local hr hs hu.1 hc hac hw

section Differentiation
open P201.Elliptic.VariableSchauder
variable {φ : Space n → ℝ}

lemma partial_c1 (hu : ContDiffOn ℝ 2 u Ω) (i : Fin n) :
    ContDiffOn ℝ 1 (firstPartial u i) Ω :=
  ((hu.fderiv_of_isOpen Ω.isOpen (by norm_num)).clm_apply contDiffOn_const)

lemma partial_cont (hu : ContDiffOn ℝ 1 u Ω) (i : Fin n) :
    ContinuousOn (firstPartial u i) Ω :=
  (hu.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).clm_apply continuousOn_const

lemma test_partial_smooth (hφ : ContDiff ℝ ∞ φ) (i : Fin n) :
    ContDiff ℝ ∞ (firstPartial φ i) :=
  (hφ.fderiv_right (by simp)).clm_apply contDiff_const

lemma ibp (hu : ContDiffOn ℝ 1 u Ω) (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hs : tsupport φ ⊆ (Ω : Set (Space n))) (i : Fin n) :
    (∫ y, u y * firstPartial φ i y) = -∫ y, firstPartial u i y * φ y :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (integrable_test_product (partial_cont hu i) hφ.continuous hk hs)
    (integrable_partial_test hu.continuousOn hφ hk hs i)
    (integrable_test_product hu.continuousOn hφ.continuous hk hs)
    (fun x hx => (hu.contDiffAt (Ω.isOpen.mem_nhds (hs hx))).differentiableAt one_ne_zero)
    (fun x _ => hφ.differentiable (by simp) x)

lemma transfer_hessian (hu : ContDiffOn ℝ 2 u Ω)
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hs : tsupport φ ⊆ (Ω : Set (Space n))) (i j k : Fin n) :
    (∫ y, firstPartial (firstPartial u k) j y * firstPartial φ i y) =
      ∫ y, secondPartial u i j y * firstPartial φ k y := by
  have he : (∫ y, firstPartial (firstPartial u k) j y * firstPartial φ i y) =
      ∫ y, firstPartial (firstPartial u j) k y * firstPartial φ i y := by
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ tsupport φ
    · rw [show firstPartial (firstPartial u k) j y = firstPartial (firstPartial u j) k y from
        secondPartial_comm (hu.contDiffAt (Ω.isOpen.mem_nhds (hs hy))) j k]
    · simp [firstPartial, fderiv_of_notMem_tsupport ℝ hy]
  have h1 := ibp (partial_c1 hu j) (test_partial_smooth hφ i)
    (hk.fderiv_apply ℝ (coordinate n i)) ((tsupport_fderiv_apply_subset ℝ _).trans hs) k
  have h2 := ibp (partial_c1 hu j) (test_partial_smooth hφ k)
    (hk.fderiv_apply ℝ (coordinate n k)) ((tsupport_fderiv_apply_subset ℝ _).trans hs) i
  have heq : firstPartial (firstPartial φ i) k = firstPartial (firstPartial φ k) i :=
    funext fun y => secondPartial_comm ((hφ.of_le (by simp)).contDiffAt) k i
  rw [heq] at h1
  exact he.trans (neg_injective (h1.symm.trans h2))

def differentiatedSource (a : Principal n) (u f : Space n → ℝ) (k : Fin n) (x : Space n) :=
  firstPartial f k x - ∑ i, ∑ j,
    firstPartial (fun t => a t i j) k x * secondPartial u i j x

theorem differentiate_equation (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) Ω)
    (hu : ContDiffOn ℝ 2 u Ω) (hf : ContDiffOn ℝ 1 f Ω)
    (he : ∀ x ∈ Ω, nondivergenceOperator a 0 0 u x = f x) (k : Fin n) :
    WeakEquation Ω a (firstPartial u k) (differentiatedSource a u f k) := by
  intro φ hφ hk hs
  let ψ (i j : Fin n) (x : Space n) := a x i j * φ x
  have hc (i j) : ContDiff ℝ ∞ (ψ i j) := test_product_smooth (ha i j) hφ hs
  have hK (i j) : HasCompactSupport (ψ i j) := hk.mul_left (f := fun t => a t i j)
  have hS (i j) : tsupport (ψ i j) ⊆ (Ω : Set (Space n)) :=
    (tsupport_mul_subset_right (f := fun t => a t i j)).trans hs
  let G (i j : Fin n) (y : Space n) := secondPartial u i j y * firstPartial (ψ i j) k y
  have hi (i j) : Integrable (G i j) :=
    integrable_partial_test (partial_cont (partial_c1 hu j) i) (hc i j) (hK i j) (hS i j) k
  have hint (i) : Integrable (fun y => ∑ j, G i j y) :=
    integrable_finsetSum _ fun j _ => hi i j
  have hre : (∑ i, ∑ j, ∫ y, firstPartial (firstPartial u k) j y *
      firstPartial (fun t => a t i j * φ t) i y) = ∫ y, ∑ i, ∑ j, G i j y := by
    rw [integral_finsetSum _ fun i _ => hint i]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ fun j _ => hi i j]
    exact Finset.sum_congr rfl fun j _ => transfer_hessian hu (hc i j) (hK i j) (hS i j) i j k
  rw [hre]
  have heq (y : Space n) : differentiatedSource a u f k y * φ y =
      (firstPartial f k y * φ y + f y * firstPartial φ k y) - ∑ i, ∑ j, G i j y := by
    by_cases hy : y ∈ tsupport φ
    · have hy' := hs hy
      have hprod (i j) : firstPartial (ψ i j) k y =
          a y i j * firstPartial φ k y + φ y * firstPartial (fun t => a t i j) k y := by
        unfold firstPartial ψ
        rw [(((ha i j).contDiffAt (Ω.isOpen.mem_nhds hy')).differentiableAt
          (by simp)).hasFDerivAt.fun_mul (hφ.differentiable (by simp) y).hasFDerivAt |>.fderiv]
        rfl
      have hfy := he y hy'
      simp only [nondivergenceOperator, Pi.zero_apply, PiLp.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero] at hfy
      rw [differentiatedSource, sub_mul, ← hfy, sub_eq_sub_iff_add_eq_add]
      simp only [Finset.sum_mul]
      rw [add_assoc]
      have hg : (∑ i, ∑ j, G i j y) =
          (∑ i, ∑ j, a y i j * secondPartial u i j y * firstPartial φ k y) +
          ∑ i, ∑ j, firstPartial (fun t => a t i j) k y * secondPartial u i j y * φ y := by
        simp only [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          unfold G
          rw [hprod]
          ring
      rw [hg]
    · have hz (i j) : G i j y = 0 := by
        have hn : y ∉ tsupport (ψ i j) := fun h =>
          hy (tsupport_mul_subset_right (f := fun t => a t i j) h)
        simp [G, firstPartial, fderiv_of_notMem_tsupport ℝ hn]
      simp [hz, image_eq_zero_of_notMem_tsupport hy, firstPartial, fderiv_of_notMem_tsupport ℝ hy]
  simp_rw [heq]
  have hi₁ := integrable_test_product (partial_cont hf k) hφ.continuous hk hs
  have hi₂ := integrable_partial_test hf.continuousOn hφ hk hs k
  erw [integral_sub (hi₁.add hi₂) (integrable_finsetSum _ fun i _ => hint i),
    integral_add hi₁ hi₂, ibp hf hφ hk hs k, add_neg_cancel, zero_sub]
end Differentiation

section Higher
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {k : ℕ}

def partialAt (g : Space n → E) (i : Fin n) (x : Space n) :=
  fderiv ℝ g x (coordinate n i)

/-- Recursive local Hölder regularity in coordinates. -/
def Regular (α : ℝ) (Ω : Domain n) : ℕ → (Space n → E) → Prop
  | 0, g => ∀ x ∈ Ω, HolderNear α g x
  | k+1, g => ContDiffOn ℝ 1 g Ω ∧ Regular α Ω k g ∧
      ∀ i, Regular α Ω k (partialAt g i)

variable {g g' : Space n → E} {l : Space n → G}
lemma Regular.congr (h : Regular α Ω k g) (he : EqOn g' g (Ω : Set (Space n))) :
    Regular α Ω k g' := by
  induction k generalizing g g' with
  | zero =>
    intro x hx
    obtain ⟨hc,s,hs,H,hH,hd⟩ := h x hx
    refine ⟨hc.congr (he.symm.eventuallyEq_of_mem (Ω.isOpen.mem_nhds hx)),
      _, inter_mem hs (Ω.isOpen.mem_nhds hx), H,hH,?_⟩
    intro y hy z hz
    rw [he hy.2, he hz.2]
    exact hd y hy.1 z hz.1
  | succ k ih =>
    rw [Regular] at h ⊢
    refine ⟨h.1.congr he, ih h.2.1 he, fun i => ih (h.2.2 i) ?_⟩
    intro x hx
    unfold partialAt
    rw [(he.eventuallyEq_of_mem (Ω.isOpen.mem_nhds hx)).fderiv_eq]

lemma Regular.pair (h : Regular α Ω k g) (hl : Regular α Ω k l) :
    Regular α Ω k (fun x => (g x, l x)) := by
  induction k generalizing g l with
  | zero => exact fun x hx => (h x hx).pair (hl x hx)
  | succ k ih =>
    rw [Regular] at h hl ⊢
    refine ⟨h.1.prodMk hl.1, ih h.2.1 hl.2.1, fun i =>
      (ih (h.2.2 i) (hl.2.2 i)).congr ?_⟩
    intro x hx
    have hh := Ω.isOpen.mem_nhds hx
    unfold partialAt
    rw [((h.1.contDiffAt hh).differentiableAt one_ne_zero).fderiv_prodMk
      ((hl.1.contDiffAt hh).differentiableAt one_ne_zero)]
    rfl

lemma regular_pi {ι : Type} [Fintype ι] (w : ι → Space n → E)
    (hw : ∀ i, Regular α Ω k (w i)) : Regular α Ω k (fun x i => w i x) := by
  induction k generalizing w with
  | zero => exact fun x hx => holderNear_pi w fun i => hw i x hx
  | succ k ih =>
    simp only [Regular] at hw ⊢
    refine ⟨contDiffOn_pi.mpr fun i => (hw i).1, ih w (fun i => (hw i).2.1),
      fun j => (ih (fun i => partialAt (w i) j) fun i => (hw i).2.2 j).congr ?_⟩
    intro x hx
    unfold partialAt
    rw [fderiv_pi (φ := w) (fun i =>
      ((hw i).1.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt one_ne_zero)]
    rfl

lemma Regular.comp (h : Regular α Ω k g) {F : E → G}
    (hF : ∀ x ∈ Ω, ContDiffAt ℝ ∞ F (g x)) : Regular α Ω k (F ∘ g) := by
  induction k generalizing E with
  | zero =>
    intro x hx
    obtain ⟨hc,s,hs,H,hH,hd⟩ := h x hx
    obtain ⟨K,t,ht,hK⟩ := ((hF x hx).of_le (show 1 ≤ ∞ by simp)).exists_lipschitzOnWith
    refine ⟨(hF x hx).continuousAt.comp hc, _, inter_mem hs (hc ht), K * H, by positivity, ?_⟩
    intro y hy z hz
    rw [mul_assoc]
    exact (hK.dist_le_mul (g y) hy.2 (g z) hz.2).trans
      (mul_le_mul_of_nonneg_left (hd y hy.1 z hz.1) K.coe_nonneg)
  | succ k ih =>
    rw [Regular] at h ⊢
    refine ⟨fun x hx => ((hF x hx).of_le (by simp)).comp_contDiffWithinAt x (h.1 x hx),
      ih h.2.1 hF, fun i => ?_⟩
    let D : E × E → G := fun p => fderiv ℝ F p.1 p.2
    have hD (x) (hx : x ∈ Ω) : ContDiffAt ℝ ∞ D (g x, partialAt g i x) :=
      (((hF x hx).fderiv_right (m := ∞) (by simp)).comp (f := @Prod.fst E E) (g x, partialAt g i x) contDiffAt_fst).clm_apply contDiffAt_snd
    apply (ih (h.2.1.pair (h.2.2 i)) hD).congr
    intro x hx
    unfold partialAt
    rw [fderiv_comp x ((hF x hx).differentiableAt (by simp))
      ((h.1.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt one_ne_zero)]
    rfl

lemma regular_smooth (hα' : α < 1) (h : ContDiffOn ℝ ∞ g Ω) : Regular α Ω k g := by
  induction k generalizing g with
  | zero =>
    have hid : Regular α Ω 0 (fun y => y) := fun x _ => holderNear_id hα'
    exact hid.comp (F := g) (fun x hx => h.contDiffAt (Ω.isOpen.mem_nhds hx))
  | succ k ih =>
    rw [Regular]
    exact ⟨h.of_le (by simp), ih h, fun i => ih
      ((h.fderiv_of_isOpen Ω.isOpen (by simp)).clm_apply contDiffOn_const)⟩

lemma regular_sum {ι : Type} [Fintype ι] (w : ι → Space n → ℝ)
    (hw : ∀ i, Regular α Ω k (w i)) : Regular α Ω k (fun x => ∑ i, w i x) :=
  (regular_pi w hw).comp (F := fun p => ∑ i, p i) fun x _ => by fun_prop

lemma Regular.mul {b : Space n → ℝ} (h : Regular α Ω k u) (hb : Regular α Ω k b) :
    Regular α Ω k (fun x => u x * b x) :=
  (h.pair hb).comp (F := fun p => p.1 * p.2) fun x _ => by fun_prop

lemma Regular.sub {b : Space n → ℝ} (h : Regular α Ω k u) (hb : Regular α Ω k b) :
    Regular α Ω k (fun x => u x - b x) :=
  (h.pair hb).comp (F := fun p => p.1 - p.2) fun x _ => by fun_prop

lemma Regular.c1 (h : Regular α Ω (k+1) g) : ContDiffOn ℝ 1 g Ω := by
  rw [Regular] at h
  exact h.1

lemma Regular.lower (h : Regular α Ω (k+1) g) : Regular α Ω k g := by
  rw [Regular] at h
  exact h.2.1

lemma Regular.partial (h : Regular α Ω (k+1) u) (i : Fin n) :
    Regular α Ω k (firstPartial u i) := by
  rw [Regular] at h
  exact h.2.2 i

lemma Regular.contDiff (h : Regular α Ω k u) : ContDiffOn ℝ k u Ω := by
  induction k generalizing u with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx => (h x hx).1.continuousWithinAt
  | succ k ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen Ω.isOpen]
    refine ⟨h.c1.differentiableOn one_ne_zero, by simp, ?_⟩
    let e (i : Fin n) := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i
    have H : ContDiffOn ℝ k (fun x => ∑ i, firstPartial u i x • e i) Ω :=
      ContDiffOn.sum fun i _ => (ih (h.partial i)).smul contDiffOn_const
    apply H.congr
    intro x _
    ext v
    rw [HolderComposition.clm_apply_eq_sum_coordinates (fderiv ℝ u x)]
    simp only [sum_apply, smul_apply]
    rfl

lemma Regular.toZero (h : Regular α Ω k g) : Regular α Ω 0 g := by
  induction k with
  | zero => exact h
  | succ _ ih => exact ih h.lower

lemma Regular.c1Holder (h : Regular α Ω (k+1) u) : C1Holder α u Ω :=
  ⟨h.c1, fun i => holderLoc_of_near (h.partial i).toZero⟩

lemma regular_one (hα : 0 < α) (hα' : α < 1) (hu : C1Holder α u Ω) :
    Regular α Ω 1 u := by
  rw [Regular]
  exact ⟨hu.1, fun _ hx => holderNear_scalar hα (holder_of_c1 hα hα' hu.1) hx,
    fun i _ hx => holderNear_scalar hα (hu.2 i) hx⟩

lemma regular_two (hα : 0 < α) (hα' : α < 1) (hu : IsC2HolderLocOn α u Ω) :
    Regular α Ω 2 u := by
  have hp (i) : Regular α Ω 1 (firstPartial u i) := by
    refine regular_one hα hα' ⟨partial_c1 hu.1 i, ?_⟩
    intro j x hx
    obtain ⟨ρ, hρ, hsub, hh⟩ := hu.2 x hx
    refine ⟨ρ, hρ, hsub, isHolderOn_congr (hh j i) ?_⟩
    intro y hy
    exact P201.Elliptic.VariableSchauder.secondPartial_eq_multiPartial
      (hu.1.contDiffAt (Ω.isOpen.mem_nhds (hsub hy))) j i
  have hc := hu.1.of_le (show 1 ≤ (2 : WithTop ℕ∞) by norm_num)
  rw [Regular]
  exact ⟨hc, regular_one hα hα' ⟨hc, fun i => holderLoc_of_near (hp i).lower⟩, hp⟩

lemma differentiated_regular (hα' : α < 1)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) Ω)
    (hu : Regular α Ω (k+2) u) (hf : Regular α Ω (k+1) f) (p : Fin n) :
    Regular α Ω k (differentiatedSource a u f p) := by
  apply (hf.partial p).sub
  refine regular_sum (fun i x => ∑ j,
    firstPartial (fun t => a t i j) p x * secondPartial u i j x) ?_
  intro i
  refine regular_sum (fun j x =>
    firstPartial (fun t => a t i j) p x * secondPartial u i j x) ?_
  intro j
  exact (regular_smooth hα' (g := firstPartial (fun t => a t i j) p)
    (((ha i j).fderiv_of_isOpen Ω.isOpen (by simp)).clm_apply contDiffOn_const)).mul
      ((hu.partial j).partial i)

theorem gain_two (hn : 1 ≤ n) (hα : 0 < α) (hα' : α < 1)
    (ha : LocallyUniformlyEllipticOn a Ω)
    (hac : ∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) Ω)
    (hu : C1Holder α u Ω) (hf : Regular α Ω k f) (hw : WeakEquation Ω a u f) :
    Regular α Ω (k+2) u := by
  induction k generalizing u f with
  | zero =>
    exact regular_two hα hα' (weakRegularity hn α hα hα' Ω a u f ha hac hu
      (holderLoc_of_near hf) hw).1
  | succ k ih =>
    have hs := ih hu hf.lower hw
    obtain ⟨hc, he⟩ := weakRegularity hn α hα hα' Ω a u f ha hac hu
      (holderLoc_of_near hf.toZero) hw
    rw [Regular]
    exact ⟨hu.1, hs, fun i => ih (hs.partial i).c1Holder
      (differentiated_regular hα' hac hs hf i) (differentiate_equation hac hc.1 hf.c1 he i)⟩

theorem bootstrap : bootstrapType := by
  intro n m hn α hα hα' Ω a u F ha hac hF hu hw
  have H (k : ℕ) : ∀ i, Regular α Ω (k+1) (u i) := by
    induction k with
    | zero => exact fun i => regular_one hα hα' (hu i)
    | succ k ih =>
      have hj : Regular α Ω k (jet u) :=
        (regular_smooth hα' (g := fun y => y) contDiffOn_id).pair
          ((regular_pi u (fun i => (ih i).lower)).pair
            (regular_pi (fun i y j => firstPartial (u i) j y)
              (fun i => regular_pi (firstPartial (u i)) (ih i).partial)))
      exact fun i => gain_two hn hα hα' ha hac (hu i) (hj.comp (hF i)) (hw i)
  exact fun i => contDiffOn_infty.mpr fun k => (H k i).lower.contDiff

end Higher
end IndexGeometry.GEO12.Support.EllipticHolder
