import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Trace
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.SecondTrace
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.SharpTrace
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
open Set MeasureTheory TopologicalSpace
open scoped ENNReal
open ExpandedFA.Distributions ExpandedFA.Sobolev ExpandedFA.Sobolev.Trace
open ExpandedFA.PartIV.SecondTrace ExpandedFA.PartIV.SharpTrace
open Specs.ExpandedFA.Sobolev.WeakDerivativeSpaces
open Specs.IndexGeometry.GEO12.Trace
namespace IndexGeometry.GEO12.Support.Trace

theorem jets : Specs.IndexGeometry.GEO12.Trace.jets := domain_jet_theorem

theorem first : Specs.IndexGeometry.GEO12.Trace.first := by
  intro K _ d Ω hb hc p _ hp ht
  obtain ⟨B, ν, T, J, C, _, hT, _⟩ := jets K d Ω hb hc p hp ht
  have h1 := hc.isC1Domain
  obtain ⟨A, ha, hbound⟩ := domain_sharp_bound K d Ω hb h1 p hp ht B.toBoundaryModel
  obtain ⟨D,E,hd,add,sm,bnd,inv⟩ := domain_right_inverse K d Ω hb h1 p hp ht B.toBoundaryModel
  exact ⟨B,T,hT,domain_kernel K d Ω hb h1 p ht T hT,A,D,E,ha,hd,hbound T hT,
    add,sm,bnd,inv T hT⟩

set_option maxHeartbeats 1000000 in
theorem geometry : Specs.IndexGeometry.GEO12.Trace.geometry := by
  intro d a r hr
  let q := fun y : Domain d => ∑ j, (y j - a j)^2
  constructor
  · apply (Metric.isBounded_closedBall (x := a) (r := r)).subset
    intro y hy
    change q y < r^2 at hy
    rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hr.le]
    intro i
    simp only [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    have h : (y i - a i)^2 ≤ q y :=
      Finset.single_le_sum (f := fun j => (y j - a j)^2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    constructor <;> nlinarith
  intro x hx
  have hxq : q x = r^2 :=
    frontier_lt_subset_eq (f := q) (g := fun _ => r^2)
      (by unfold q; fun_prop) continuous_const hx
  obtain ⟨i,hi⟩ : ∃ i, x i - a i ≠ 0 := by
    by_contra! he
    have : q x = 0 := by simp [q, he]
    nlinarith
  obtain ⟨s,hs,hxpos⟩ : ∃ s : ℝ, s^2 = 1 ∧ 0 < s * (x i - a i) := by
    rcases lt_or_gt_of_ne hi with h|h
    · exact ⟨-1, by norm_num, by linarith⟩
    · exact ⟨1, by norm_num, by linarith⟩
  let R := fun y : Domain d => r^2 - ∑ j ∈ Finset.univ.erase i, (y j - a j)^2
  have splitq (y : Domain d) : r^2 - q y = R y - (y i - a i)^2 := by
    unfold q R
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    ring
  have stable (y : Domain d) (t : ℝ) : R (Function.update y i t) = R y := by
    unfold R
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  let F := fun y : Domain d => Function.update y i (r^2 - q y)
  let G := fun z : Domain d => Function.update z i (a i + s * √(R z - z i))
  let U := {y : Domain d | 0 < s * (y i - a i)}
  let V := {z : Domain d | 0 < R z - z i}
  have hf : ContDiffOn ℝ 2 F U := by
    apply contDiffOn_pi.mpr
    intro j
    by_cases h : j = i
    · subst j
      simp only [F, Function.update_self, q]
      fun_prop
    · simp only [F, Function.update_of_ne h]
      fun_prop
  have hg : ContDiffOn ℝ 2 G V := by
    apply contDiffOn_pi.mpr
    intro j
    by_cases h : j = i
    · subst j
      simp only [G, Function.update_self]
      exact contDiffOn_const.add (contDiffOn_const.mul
        ((show ContDiffOn ℝ 2 (fun z => R z - z i) V by unfold R; fun_prop).sqrt
          (fun z hz => ne_of_gt hz)))
    · simp only [G, Function.update_of_ne h]
      fun_prop
  have rad (y : Domain d) : R (F y) - F y i = (s * (y i - a i))^2 := by
    simp only [F, stable, Function.update_self, splitq, mul_pow, hs]
    ring
  have gi (z : Domain d) : s * (G z i - a i) = √(R z - z i) := by
    simp only [G, Function.update_self]
    linear_combination √(R z - z i) * hs
  let Φ : OpenPartialHomeomorph (Domain d) (Domain d) := {
    toFun := F
    invFun := G
    source := U
    target := V
    map_source' := by
      intro y hy
      change 0 < R (F y) - F y i
      rw [rad]
      exact sq_pos_of_pos hy
    map_target' := by
      intro z hz
      change 0 < s * (G z i - a i)
      rw [gi]
      exact Real.sqrt_pos.2 hz
    left_inv' := by
      intro y hy
      change G (F y) = y
      have h : 0 < s * (y i - a i) := hy
      unfold G
      rw [rad, Real.sqrt_sq h.le]
      have he : a i + s * (s * (y i - a i)) = y i := by
        linear_combination (y i - a i) * hs
      simp [he, F]
    right_inv' := by
      intro z hz
      change F (G z) = z
      have he : r^2 - q (G z) = z i := by
        rw [splitq]
        have h := congrArg (fun t : ℝ => t^2) (gi z)
        rw [mul_pow, hs, one_mul, Real.sq_sqrt (le_of_lt (show 0 < R z - z i from hz))] at h
        rw [h]
        simp only [G, stable]
        ring
      unfold F
      rw [he]
      simp [G]
    continuousOn_toFun := hf.continuousOn
    continuousOn_invFun := hg.continuousOn
    open_source := isOpen_lt continuous_const (by fun_prop)
    open_target := isOpen_lt continuous_const (by unfold R; fun_prop)
  }
  refine ⟨i, Φ, hxpos, ?_, hf, hg, ?_⟩
  · change F x i = 0
    simp [F, hxq]
  · intro y _
    change q y < r^2 ↔ 0 < F y i
    simp [F]

open Filter C1Extension C1Extension.Classical HalfSpace
open scoped Topology
open ExpandedFA.PartIV.SharpTraceExtension

variable {K : Type} [RCLike K] {d : ℕ} {Ω : Opens (Domain d)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma jet_limit {v : ℕ → SpaceValue K d Ω 1 p} {u : SpaceValue K d Ω 1 p}
    (hv : Tendsto v atTop (𝓝 u)) (α : DerivativeIndex d 1) :
    Tendsto (fun n => (v n).val α) atTop (𝓝 (u.val α)) :=
  ((PiLp.continuous_apply 1 _ α).comp continuous_subtype_val).continuousAt.tendsto.comp hv

private lemma graph_zero {v : ℕ → SpaceValue ℝ d Ω 1 p}
    (h : ∀ α, Tendsto (fun n => eLpNorm ((v n).val α) p
        (volume.restrict (Ω : Set (Domain d)))) atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  change Tendsto (fun n => ‖(v n).val‖) _ _
  simp only [PiLp.norm_eq_of_L1, Lp.norm_def]
  simpa using tendsto_finsetSum Finset.univ (fun α _ =>
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h α))


private lemma derivative_limit {μ : Measure (Domain d)} [IsFiniteMeasure μ]
    (hp : p ≠ ∞) (A : ℕ → Domain d → (Domain d × K →L[ℝ] ℝ))
    (ha : ∀ n, Continuous (A n)) (M : ℝ) (hm : ∀ n x, ‖A n x‖ ≤ M)
    (hz : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, A n x = 0)
    (b : Domain d) (w : ℕ → Lp K p μ) (v : Lp K p μ)
    (hw : Tendsto w atTop (𝓝 v)) :
    Tendsto (fun n => eLpNorm (fun x => A n x (b, w n x)) p μ) atTop (𝓝 0) := by
  have meas (n : ℕ) (c : Domain d) (f : Domain d → K) (hf : AEStronglyMeasurable f μ) :
      AEStronglyMeasurable (fun x => A n x (c, f x)) μ := by
    exact Continuous.comp_aestronglyMeasurable₂
      (g := fun (L : Domain d × K →L[ℝ] ℝ) (y : Domain d × K) => L y)
      (by unfold Function.uncurry; fun_prop) (ha n).aestronglyMeasurable
      (aestronglyMeasurable_const.prodMk hf)
  let g := fun n x => A n x (b, v x)
  let e := fun n x => A n x (0, w n x - v x)
  have hg : Tendsto (fun n => eLpNorm (g n) p μ) atTop (𝓝 0) := by
    apply eLpNorm_tendsto_zero_of_dominated μ p hp g (fun x => M * ‖(b, v x)‖)
    · intro n
      exact meas n b _ (Lp.aestronglyMeasurable v)
    · apply MemLp.const_mul
      apply ((memLp_const ‖b‖).add (Lp.memLp v).norm).mono
      · exact (aestronglyMeasurable_const.prodMk (Lp.aestronglyMeasurable v)).norm
      filter_upwards with x
      change ‖‖(b, v x)‖‖ ≤ ‖‖b‖ + ‖v x‖‖
      rw [norm_norm, Prod.norm_def]
      apply le_trans _ (Real.le_norm_self _)
      exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    · intro n
      filter_upwards with x
      exact ((A n x).le_of_opNorm_le (hm n x) _).trans (Real.le_norm_self _)
    · filter_upwards [hz] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [hx] with n hn
      simp [g, hn]
  have he : Tendsto (fun n => eLpNorm (e n) p μ) atTop (𝓝 0) := by
    have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' w v).mp hw
    have ht' := ENNReal.Tendsto.const_mul (a := ‖M‖ₑ) ht (Or.inr enorm_ne_top)
    rw [mul_zero] at ht'
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht' (fun _ => bot_le)
    intro n
    dsimp only
    rw [← eLpNorm_const_smul]
    apply eLpNorm_mono_ae
    · exact meas n 0 _ ((Lp.aestronglyMeasurable (w n)).sub (Lp.aestronglyMeasurable v))
    filter_upwards with x
    simp only [e, Pi.smul_apply, Pi.sub_apply, norm_smul]
    apply ((A n x).le_of_opNorm_le (hm n x) _).trans
    simp only [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Real.le_norm_self _) (norm_nonneg _)
  have ht := hg.add he
  rw [add_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le)
  intro n
  have eq : (fun x => A n x (b, w n x)) = g n + e n := by
    funext x
    simp only [Pi.add_apply, g, e, ← map_add, Prod.mk_add_mk, add_zero, add_sub_cancel]
  dsimp only
  rw [eq]
  exact eLpNorm_add_le Fact.out

open private exists_coordinate_of_ne_zero from MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Sobolev.HalfSpaceExtension

omit [Fact (1 ≤ p)] in
private lemma bounded_mem (hb : Bornology.IsBounded (Ω : Set (Domain d)))
    {g : Domain d → ℝ} (hg : Continuous g) :
    MemLp g p (volume.restrict (Ω : Set (Domain d))) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Domain d))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  obtain ⟨C,hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hg.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable C
    ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx => hC x (subset_closure hx))

set_option maxHeartbeats 1000000 in
private lemma bump_limit (hb : Bornology.IsBounded (Ω : Set (Domain d))) (hp : p ≠ ∞)
    (v : ℕ → SpaceValue K d Ω 1 p) (u : SpaceValue K d Ω 1 p)
    (hv : Tendsto v atTop (𝓝 u)) (f : ℕ → Domain d → K)
    (hf : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (f n))
    (hrep : ∀ n, (v n).val (zeroIndex d 1) =ᵐ[volume.restrict (Ω : Set (Domain d))] f n)
    (ψ : Domain d × K → ℝ) (hc : HasCompactSupport ψ)
    (hd : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hz : ∀ᵐ x ∂volume.restrict (Ω : Set (Domain d)), ∀ᶠ n in atTop, (x,f n x) ∉ tsupport ψ) :
    ∃ w : ℕ → SpaceValue ℝ d Ω 1 p, Tendsto w atTop (𝓝 0) ∧
      ∀ n, (w n).val (zeroIndex d 1) =ᵐ[volume.restrict (Ω : Set (Domain d))]
        fun x => ψ (x, f n x) := by
  let μ := volume.restrict (Ω : Set (Domain d))
  have : IsFiniteMeasure μ := ⟨by unfold μ; rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  let F := fun n (x : Domain d) => (x, f n x)
  have hF (n) : ContDiff ℝ (⊤ : ℕ∞) (F n) := contDiff_id.prodMk (hf n)
  have hD (n) := hd.comp (hF n)
  choose w hw hwd using fun n =>
    c1_mem_sobolev (p := p) (ψ ∘ F n) ((hD n).of_le (by simp : (1 : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞))).contDiffOn
      (bounded_mem hb (hD n).continuous)
      (fun j => bounded_mem hb (((hD n).continuous_fderiv (by simp)).clm_apply continuous_const))
  refine ⟨w, graph_zero ?_, hw⟩
  intro α
  by_cases hα : α = zeroIndex d 1
  · subst α
    simp_rw [eLpNorm_congr_ae (hw _)]
    obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hd.continuous
    apply eLpNorm_tendsto_zero_of_dominated μ p hp _ (fun _ => C)
    · exact fun n => (hD n).continuous.aestronglyMeasurable
    · exact memLp_const _
    · exact fun n => Eventually.of_forall fun x => (hC _).trans (Real.le_norm_self _)
    filter_upwards [hz] with x hx
    exact tendsto_const_nhds.congr' (hx.mono fun n hn => (image_eq_zero_of_notMem_tsupport hn).symm)
  obtain ⟨j,rfl⟩ := exists_coordinate_of_ne_zero α hα
  let A := fun n => fderiv ℝ ψ ∘ F n
  have ha (n) : Continuous (A n) := (hd.continuous_fderiv (by simp)).comp (hF n).continuous
  obtain ⟨M,hM⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hd.continuous_fderiv (by simp))
  have hzero : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, A n x = 0 :=
    hz.mono fun x hx => hx.mono fun n hn => fderiv_of_notMem_tsupport ℝ hn
  apply (derivative_limit hp A ha M (fun n x => hM _) hzero (coordinateVector j)
    _ _ (jet_limit hv (coordinateIndex j))).congr'
  filter_upwards with n
  apply eLpNorm_congr_ae
  filter_upwards [hwd n j, c1_representative_derivative (v n) (f n)
    ((hf n).of_le (by simp : (1 : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞))).contDiffOn (hrep n) j] with x hx hy
  rw [hx, hy]
  have h := ((hd.differentiable (by simp) (F n x)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk ((hf n).differentiable (by simp) x).hasFDerivAt)).fderiv
  change _ = fderiv ℝ (ψ ∘ F n) x _
  rw [show fderiv ℝ (ψ ∘ F n) x = _ from h]
  rfl

private lemma graph_membership {μ : Measure (Domain d)} (g : Domain d → K)
    {S : Set (Domain d × K)} (hs : IsClosed S)
    (h : ∀ ψ : Domain d × K → ℝ, HasCompactSupport ψ → ContDiff ℝ (⊤ : ℕ∞) ψ →
      tsupport ψ ⊆ Sᶜ → ∀ᵐ x ∂μ, ψ (x, g x) = 0) :
    ∀ᵐ x ∂μ, (x, g x) ∈ S := by
  classical
  have ex (y : Domain d × K) : ∃ U ∈ 𝓝 y, y ∈ Sᶜ → ∀ᵐ x ∂μ, (x, g x) ∉ U := by
    by_cases hy : y ∈ Sᶜ
    · obtain ⟨ψ, ht, hc, hd, _, h1⟩ :=
        exists_contDiff_tsupport_subset (n := ⊤) (hs.isOpen_compl.mem_nhds hy)
      exact ⟨{z | ψ z ≠ 0}, (isOpen_ne_fun hd.continuous continuous_const).mem_nhds
        (show ψ y ≠ 0 by simp [h1]), fun _ => (h ψ hc hd ht).mono fun x hx => not_not.mpr hx⟩
    exact ⟨univ, univ_mem, fun hy' => (hy hy').elim⟩
  choose U hu he using ex
  obtain ⟨t,ht,hsub,hcov⟩ := (HereditarilyLindelofSpace.isLindelof Sᶜ).elim_nhds_subcover
    U (fun y _ => hu y)
  have ha : ∀ᵐ x ∂μ, ∀ y ∈ t, (x,g x) ∉ U y :=
    (ae_ball_iff ht).mpr fun y hy => he y (hsub y hy)
  filter_upwards [ha] with x hx
  by_contra hn
  obtain ⟨y,hy⟩ := mem_iUnion.mp (hcov hn)
  obtain ⟨hty,hxy⟩ := mem_iUnion.mp hy
  exact hx y hty hxy

set_option maxHeartbeats 1200000 in
theorem restriction : Specs.IndexGeometry.GEO12.Trace.restriction := by
  intro K _ d Ω hb hc p _ _ hp T hT u f hf hu
  let S := (fun x => (x, f x)) '' closure (Ω : Set (Domain d))
  have hs : IsClosed S :=
    (hb.isCompact_closure.image_of_continuousOn (continuousOn_id.prodMk hf)).isClosed
  suffices h : ∀ᵐ x ∂surfaceMeasure Ω, (x,T u x) ∈ S by
    filter_upwards [h] with x hx
    obtain ⟨y,_,hy⟩ := hx
    obtain ⟨rfl,he⟩ := Prod.mk.inj hy
    exact he.symm
  apply graph_membership _ hs
  intro ψ hcψ hd ht
  have dense := C1Extension.smooth_density K d Ω hc.isC1Domain
    (hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure) p hp
  obtain ⟨v,hv,hlim⟩ := mem_closure_iff_seq_limit.mp (dense u)
  unfold SmoothUpToBoundary at hv
  simp only [mem_ofPred_eq] at hv
  choose F hF hrep using hv
  obtain ⟨σ,hσ,ha⟩ := (tendstoInMeasure_of_tendsto_Lp
    (jet_limit hlim (zeroIndex d 1))).exists_seq_tendsto_ae
  have hz : ∀ᵐ x ∂volume.restrict (Ω : Set (Domain d)),
      ∀ᶠ n in atTop, (x,F (σ n) x) ∉ tsupport ψ := by
    have hall : ∀ᵐ x ∂volume.restrict (Ω : Set (Domain d)),
        ∀ n, (v n).val (zeroIndex d 1) x = F n x := ae_all_iff.mpr hrep
    filter_upwards [hall,ha,hu,ae_restrict_mem Ω.isOpen.measurableSet] with x hx hl he hxΩ
    have hpair : Tendsto (fun n => (x,F (σ n) x)) atTop (𝓝 (x,f x)) := by
      rw [← he]
      exact tendsto_const_nhds.prodMk_nhds (hl.congr' (Eventually.of_forall fun n => hx _))
    exact hpair.eventually (isClosed_tsupport ψ |>.isOpen_compl.mem_nhds
      (show (x,f x) ∉ tsupport ψ from fun h => ht h ⟨x,subset_closure hxΩ,rfl⟩))
  obtain ⟨w,hw,hwr⟩ := bump_limit hb hp (v ∘ σ) u (hlim.comp hσ.tendsto_atTop)
    (F ∘ σ) (fun n => hF _) (fun n => hrep _) ψ hcψ hd hz
  obtain ⟨R,hR,_⟩ := trace_exists ℝ d Ω hb hc.isC1Domain p hp
  obtain ⟨τ,hτ,hbdy⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((T.continuous.tendsto u).comp (hlim.comp hσ.tendsto_atTop))).exists_seq_tendsto_ae
  obtain ⟨ρ,hρ,hr⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((R.continuous.tendsto 0).comp (hw.comp hτ.tendsto_atTop))).exists_seq_tendsto_ae
  have h1 : ∀ᵐ x ∂surfaceMeasure Ω, ∀ n, T (v n) x = F n x :=
    ae_all_iff.mpr fun n => hT _ _ (hF n) (hrep n)
  have h2 : ∀ᵐ x ∂surfaceMeasure Ω, ∀ n, R (w n) x = ψ (x,F (σ n) x) :=
    ae_all_iff.mpr fun n => hR _ _ (hd.comp (contDiff_id.prodMk (hF (σ n)))) (hwr n)
  rw [map_zero] at hr
  filter_upwards [h1,h2,hbdy,hr,Lp.coeFn_zero ℝ p (surfaceMeasure Ω)] with x hx hy hl hm h0
  have H : Tendsto (fun n => F (σ (τ (ρ n))) x) atTop (𝓝 (T u x)) :=
    (hl.comp hρ.tendsto_atTop).congr' (Eventually.of_forall fun n => hx _)
  rw [← show (0 : Lp ℝ p (surfaceMeasure Ω)) x = 0 from h0]
  exact tendsto_nhds_unique (((hd.continuous.tendsto (x,T u x)).comp
    (tendsto_const_nhds.prodMk_nhds H)).congr' (Eventually.of_forall fun n =>
      (hy (τ (ρ n))).symm)) hm


open ExpandedFA.Sobolev.Lines ExpandedFA.Sobolev.C1Extension.Transport
open ExpandedFA.PartIV.FractionalSobolev ExpandedFA.PartIV.SharpTraceBound
open ExpandedFA.PartIV.SecondTraceFlat ExpandedFA.PartIV.SecondTraceTransport
open scoped NNReal

set_option maxHeartbeats 1400000 in
private theorem flatNormal {n : ℕ} [Fact (p ≠ ∞)] (hp1 : 1 < p)
    (Φ : OpenPartialHomeomorph (Domain (n+1)) (Domain (n+1))) (i : Fin (n+1))
    (hΦ : ContDiffOn ℝ 2 Φ Φ.source) (hi : ContDiffOn ℝ 2 Φ.symm Φ.target)
    (D : Set (Domain n)) (hd : IsCompact D) (hv : D ⊆ boundaryChartDomain Φ i)
    (S : SpaceValue K (n+1) (upper i) 1 p →L[K] Lp K p (volume : Measure (Transverse i)))
    (hS : CoordinateTraceCondition i S) :
    ∃ L : FractionalSpace K n (1 - 1 / p.toReal) p →L[K] SpaceValue K (n+1) (upper i) 2 p,
      ∀ h, (∀ᵐ z ∂volume, z ∉ D → h.val z = 0) →
        reindexedTrace i S (orderOnePart (L h)) = 0 ∧
        (∀ᵐ z ∂volume,
          (chartNormalCoefficient Φ (chartOutwardNormal Φ i) i
            (Φ.symm (boundaryEmbedding i z)) : K) *
              reindexedTrace i S (derivativePart i (L h)) z +
          ∑ j : Fin n, (chartTangentialCoefficient Φ (chartOutwardNormal Φ i) i j
            (Φ.symm (boundaryEmbedding i z)) : K) *
              reindexedTrace i S (derivativePart (i.succAbove j) (L h)) z = h.val z) ∧
        (∀ j, ∀ᵐ z ∂volume, z ∉ D → reindexedTrace i S (derivativePart j (L h)) z = 0) := by
  have hp : p ≠ ∞ := Fact.out
  obtain ⟨a, _, δ, A, _, _, hδ, ha, hl, he, _⟩ :=
    exists_boundary_chart_coefficients Φ i hΦ hi D hd hv
  let c := fun x => (a x : K)
  have hc (x) : δ ≤ ‖c x‖ := by
    rw [show c x = (a x : K) from rfl, RCLike.norm_ofReal,
      abs_of_neg ((ha x).trans_lt (neg_neg_of_pos hδ))]
    linarith [ha x]
  have hcl (x y) : ‖c x - c y‖ ≤ A * euclideanLength (x-y) := by
    unfold c
    rw [← RCLike.ofReal_sub, RCLike.norm_ofReal]
    exact hl x y
  obtain ⟨hm,hlip⟩ := inverse_coefficient_bounds c δ A hδ hc hcl
  let M : ℝ≥0 := ⟨δ⁻¹, by positivity⟩
  let B : ℝ≥0 := ⟨(A : ℝ)/(δ*δ), by positivity⟩
  obtain ⟨hs,hs'⟩ := endpoint_exponent hp1 hp
  let R := boundedLipschitzMultiplier _ p hs hs' (fun x => (c x)⁻¹) M B hm hlip
  obtain ⟨_, _, hE⟩ := bounded_jet_extension_clm n p hp1 hp
  obtain ⟨E, _, hsm, hj⟩ := hE K i
  refine ⟨E.comp ((0 : _ →L[K] HigherFractionalSpace K n (2 - 1 / p.toReal) p).prod R), ?_⟩
  intro h hh
  let u := E (0,R h)
  have hz (α : DerivativeIndex n 1) :
      wholeLp ((0 : HigherFractionalSpace K n (2 - 1 / p.toReal) p).val.val α) =
        (0 : Lp K p (volume : Measure (Domain n))) := wholeLp_zero
  have hjets := (hasBoundaryJets_iff i S _ _ _).mp (hj S hS 0 (R h))
  rw [hz] at hjets
  have ht (j : Fin n) : reindexedTrace i S (derivativePart (i.succAbove j) u) = 0 :=
    (jet_extension_tangential_trace p hp1 i E hsm S hS 0 (R h) j).trans (hz _)
  have hr : (R h).val =ᵐ[volume] fun z => (c z)⁻¹ * h.val z :=
    boundedLipschitzMultiplier_representative _ p hs hs' _ M B hm hlip h
  have hout : ∀ᵐ z ∂volume, z ∉ D → (R h).val z = 0 := by
    filter_upwards [hr,hh] with z h1 h2 h3
    rw [h1,h2 h3,mul_zero]
  have ht0 : ∀ᵐ z ∂volume, ∀ j : Fin n,
      reindexedTrace i S (derivativePart (i.succAbove j) u) z = 0 := by
    apply ae_all_iff.mpr
    intro j
    rw [ht]
    exact Lp.coeFn_zero _ _ _
  refine ⟨hjets.1, ?_, ?_⟩
  · change ∀ᵐ z ∂volume, _ * reindexedTrace i S (derivativePart i u) z + _ = h.val z
    filter_upwards [ht0,hr,hh,hout] with z ht' hr' hh' ho
    have hn : reindexedTrace i S (derivativePart i u) = (R h).val := hjets.2
    change ∀ j : Fin n, reindexedTrace i S (derivativePart (i.succAbove j)
      ((E.comp ((0 : _ →L[K] HigherFractionalSpace K n (2 - 1 / p.toReal) p).prod R)) h)) z = 0 at ht'
    simp only [hn, ht', mul_zero, Finset.sum_const_zero, add_zero]
    by_cases hzd : z ∈ D
    · have eq : (chartNormalCoefficient Φ (chartOutwardNormal Φ i) i
          (Φ.symm (boundaryEmbedding i z)) : K) = c z := congrArg (fun t : ℝ => (t : K)) (he hzd).symm
      rw [eq,hr',mul_inv_cancel_left₀ (norm_pos_iff.mp (hδ.trans_le (hc z)))]
    · rw [ho hzd, hh' hzd, mul_zero]
  · intro j
    change ∀ᵐ z ∂volume, z ∉ D → reindexedTrace i S (derivativePart j u) z = 0
    refine Fin.succAboveCases i ?_ (fun l => ?_) j
    · exact (show reindexedTrace i S (derivativePart i u) = (R h).val from hjets.2).symm ▸ hout
    · exact ht0.mono fun z hz _ => hz l


set_option maxHeartbeats 1800000 in
private theorem chartNormal {n : ℕ} {Ω : Opens (Domain (n+1))} [Fact (p ≠ ∞)]
    (hb : Bornology.IsBounded (Ω : Set (Domain (n+1)))) (hc : IsC2Domain Ω) (hp1 : 1 < p)
    (B : C2BoundaryModel K Ω p) (ν : Domain (n+1) → Domain (n+1)) (hν : IsOutwardNormal Ω ν)
    (T : SpaceValue K (n+1) Ω 1 p →L[K] BoundaryLp K Ω p) (hT : IsTrace T)
    (j : Fin B.chartCount) :
    ∃ L : FractionalSpace K n (1 - 1 / p.toReal) p →L[K] SpaceValue K (n+1) Ω 2 p,
      ∀ h : B.toBoundaryModel.Data (1 - 1 / p.toReal),
        HasDomainJets ν T (L (B.fractionalPiece _ h j))
          (B.boundaryPiece j 0) (B.boundaryPiece j h.val) := by
  have hp : p ≠ ∞ := Fact.out
  obtain ⟨θ, hθ, _, hone, hd⟩ := exists_compact_cutoff_with_zero_gradient (𝕜 := K)
    _ _ (B.test j).hasCompactSupport (B.ambient j).open_source (B.test_subordinate j)
  obtain ⟨Φ,C,J,_,_,he,hei,hθΦ,hsub,_,hΦ,hi,hC,hf,hfi,_,_,_,hs,ht,hl,hli,_⟩ :=
    exists_c2_subchart_full_bounds (B.ambient j) (B.regular j).1 (B.regular j).2
      _ θ.hasCompactSupport hθ
  have hcut : tsupport (B.test j) ⊆ Φ.source := by
    intro x hx
    exact hθΦ (subset_tsupport θ (show θ x ≠ 0 by rw [hone x hx]; exact one_ne_zero))
  let i := B.normal j
  have side (x) (hx : x ∈ Φ.source) : x ∈ Ω ↔ 0 < Φ x i := by
    rw [he]
    exact B.side j x (hsub hx)
  obtain ⟨S,hS,_⟩ := coordinate_upper_trace_exists (𝕜 := K) (i := i) hp
  obtain ⟨L,hL⟩ := flatNormal hp1 Φ i hΦ hi _ (B.coordinateSupport_compact hb j)
    (B.coordinateSupport_subset_subchart j Φ he hcut) S hS
  obtain ⟨P,hP⟩ := exists_domain_chart_pullback_two Ω p hp1 hp Φ i hΦ hi side θ hθΦ
  refine ⟨P.comp L, fun h => ?_⟩
  let t := B.fractionalPiece _ h j
  let u := L t
  have hh := B.fractionalPiece_supported _ h j
  obtain ⟨hv,hn,hsup⟩ := hL t hh
  have rep (w : SpaceValue K (n+1) (upper i) 2 p) :=
    hP w (w.val (zeroIndex (n+1) 2)) EventuallyEq.rfl
  have hsupp : ∀ᵐ x ∂volume.restrict (Ω : Set (Domain (n+1))),
      x ∉ tsupport θ → (P u).val (zeroIndex (n+1) 2) x = 0 := by
    filter_upwards [rep u] with x hx hx'
    rw [hx,image_eq_zero_of_notMem_tsupport hx',zero_mul]
  have dense := C1Extension.smooth_density K (n+1) Ω hc.isC1Domain
    (hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure) p hp
  obtain ⟨vo,do'⟩ := domain_chart_pullback_two_component_trace_supported dense T hT
    ⟨Φ.source,Φ.open_source⟩ θ hθΦ (P u) hsupp
  have hem := B.localizedLp_eq_boundaryPiece_subchart j Φ he hei hsub 0
  rw [map_zero, show B.atlas.localizedLp p j (0 : Lp K p B.atlas.atlasMeasure) = 0 from
    (B.atlas.localizer p j).map_zero] at hem
  refine hasDomainJets_of_compact_chart_formulas ν hν T (P u) _ _ Φ i side hΦ hi hl hli
    (B.coordinateSupport j) θ (B.cutoff_one_on_coordinateSupport j Φ hei θ hone)
    (fun k z hz => hd k _ (B.coordinateSupport_param_in_test_support j Φ hei hz))
    0 t.val (fun k => reindexedTrace i S (derivativePart k u))
    ((Lp.coeFn_zero K p volume).mono fun z hz _ => hz) hh hsup hn hem
    (B.fractionalPiece_eq_boundaryPiece_subchart _ h j Φ he hei hsub)
    ?_ ?_ vo do' (B.boundaryPiece_supported_subchart j Φ hcut 0)
    (B.boundaryPiece_supported_subchart j Φ hcut h.val)
  · have hv' := domain_chart_pullback_two_value_trace hp dense Φ i
      (hΦ.of_le (by norm_num)) (hi.of_le (by norm_num)) C hC hf hfi hs ht side hl θ hθΦ
      P rep T hT S hS u
    change reindexedTrace i S (orderOnePart u) = 0 at hv
    rw [hv] at hv'
    exact hv'
  · intro k
    have hder := domain_chart_pullback_two_derivative_trace hp dense Φ i hΦ hi C hC hf hfi
      hs ht side hl θ hθΦ P rep T hT S hS u k
    change reindexedTrace i S (orderOnePart u) = 0 at hv
    filter_upwards [hder] with z hz
    rw [hz,hv]
    simp only [Finset.mul_sum, chartCoefficient, mul_assoc]
    exact add_comm _ _

/- Sum the bounded local normal lifts. The boundary norm is exactly
the sum of the fractional norms of the localized data. -/
set_option maxHeartbeats 1000000 in
theorem normalLift : Specs.IndexGeometry.GEO12.Trace.normalLift := by
  intro K _ d Ω hb hc p _ hp1 hp B ν hν T hT
  let : Fact (p ≠ ∞) := ⟨hp⟩
  cases d with
  | zero =>
    refine ⟨0,fun _ => 0,le_rfl,by simp,by simp,by simp,?_⟩
    intro g
    refine ⟨0,fun _ => 0,rfl,fun j => Fin.elim0 j,map_zero T,?_⟩
    have hz : ae (surfaceMeasure Ω) = ⊥ := by simp [surfaceMeasure_zero_dim Ω]
    rw [EventuallyEq,hz]
    simp
  | succ n =>
    let s := 1 - 1 / p.toReal
    choose L hL using chartNormal hb hc hp1 B ν hν T hT
    let E (g : B.toBoundaryModel.Data s) := ∑ j, L j (B.fractionalPiece s g j)
    let C := ∑ j, ‖L j‖
    refine ⟨C,E,Finset.sum_nonneg (fun j _ => (L j).opNorm_nonneg),?_,?_,?_,?_⟩
    · intro g h k he
      unfold E
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [← map_add]
      apply congrArg (L j)
      apply Subtype.ext
      change B.atlas.localizedLp p j (B.identify k.val) =
        B.atlas.localizedLp p j (B.identify g.val) + B.atlas.localizedLp p j (B.identify h.val)
      rw [he,map_add,B.atlas.localizedLp_add]
    · intro c g h he
      unfold E
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← map_smul]
      apply congrArg (L j)
      apply Subtype.ext
      change B.atlas.localizedLp p j (B.identify h.val) =
        c • B.atlas.localizedLp p j (B.identify g.val)
      rw [he,map_smul,B.atlas.localizedLp_smul]
    · intro g
      change ‖∑ j, L j (B.fractionalPiece s g j)‖ ≤ C * ∑ j, ‖B.fractionalPiece s g j‖
      rw [Finset.mul_sum]
      apply (norm_sum_le _ _).trans
      refine Finset.sum_le_sum fun j hj => (L j).le_of_opNorm_le ?_ _
      exact Finset.single_le_sum (f := fun k => ‖L k‖) (fun j _ => (L j).opNorm_nonneg) hj
    · intro g
      exact hasDomainJets_sum_of_boundaryPieces B ν T 0 g.val _ (fun j => hL j g)

end IndexGeometry.GEO12.Support.Trace
