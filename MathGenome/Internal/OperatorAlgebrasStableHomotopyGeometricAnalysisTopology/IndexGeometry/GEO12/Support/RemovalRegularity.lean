import Mathlib.Analysis.Normed.Module.Connected
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD03_02
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.RemovalSemilinear
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.RemovalRegularity

noncomputable section
open scoped Manifold ContDiff Topology
open MeasureTheory Metric Set Filter
namespace IndexGeometry.GEO12.HarmonicDisk
open Geometry Extrinsic

section Limit
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : Plane → E} {c : Plane} {K γ R : ℝ}

private lemma rayDist (c v : Plane) (hv : ‖v‖ = 1) {t : ℝ} (ht : 0 < t) :
    dist (c + t • v) c = t := by
  simp [dist_eq_norm,norm_smul,hv,abs_of_pos ht]

private lemma radialEstimate (hk : 0 < K) (hg : 0 < γ)
    (h : ∀ x, 0 < dist x c → dist x c < R →
      DifferentiableAt ℝ f x ∧ ‖fderiv ℝ f x‖ ≤ K * dist x c ^ (γ-1))
    {v : Plane} (hv : ‖v‖ = 1) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < R) :
    dist (f (c + b • v)) (f (c + a • v)) ≤ K/γ * b^γ := by
  let p := fun t : ℝ => c + t • v
  let g := fun t => f (p t) - f (p a)
  let B := fun t : ℝ => K/γ * t^γ
  have hh (t) (ht : t ∈ Icc a b) := h (p t)
    (by rw [show dist (p t) c = t from rayDist c v hv (ha.trans_le ht.1)]; exact ha.trans_le ht.1)
    (by rw [show dist (p t) c = t from rayDist c v hv (ha.trans_le ht.1)]; exact ht.2.trans_lt hb)
  have hd (t) (ht : t ∈ Icc a b) : HasDerivAt g (fderiv ℝ f (p t) v) t := by
    have hp : HasDerivAt p v t := by
      simpa [p] using (((hasDerivAt_id' t).smul_const v).const_add c)
    exact (((hh t ht).1.hasFDerivAt.comp_hasDerivAt t hp).sub_const _)
  have hdB (t) (ht : t ∈ Icc a b) : HasDerivAt B (K * t^(γ-1)) t := by
    convert (((hasDerivAt_id' t).rpow_const (p := γ)
      (Or.inl (ha.trans_le ht.1).ne')).const_mul (K/γ)) using 1
    field_simp
  rw [dist_eq_norm]
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := g) (B := B)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [g,B]; positivity)
    (fun t ht => (hdB t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hdB t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    ?_ (right_mem_Icc.mpr hab)
  intro t ht
  apply ((fderiv ℝ f (p t)).le_opNorm v).trans
  rw [hv,mul_one]
  simpa only [p,rayDist c v hv (ha.trans_le ht.1)] using (hh t (Ico_subset_Icc_self ht)).2

private lemma radialLimit (hk : 0 < K) (hg : 0 < γ) (hr : 0 < R)
    (h : ∀ x, 0 < dist x c → dist x c < R →
      DifferentiableAt ℝ f x ∧ ‖fderiv ℝ f x‖ ≤ K * dist x c ^ (γ-1))
    {v : Plane} (hv : ‖v‖ = 1) :
    ∃ y, Tendsto (fun t : ℝ => f (c + t • v)) (𝓝[>] 0) (𝓝 y) ∧
      ∀ t : ℝ, 0 < t → t < R → dist (f (c + t • v)) y ≤ K/γ * t^γ := by
  let g := fun t : ℝ => f (c + t • v)
  have hc : Cauchy (map g (𝓝[>] (0:ℝ))) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
    intro ε hε
    have ht : Tendsto (fun t : ℝ => K/γ * t^γ) (𝓝 0) (𝓝 0) := by
      simpa [Pi.mul_def,Real.zero_rpow hg.ne'] using
        ((continuous_const.mul (Real.continuous_rpow_const hg.le) :
          Continuous (fun t : ℝ => K/γ * t^γ)).tendsto 0)
    let S := {t : ℝ | 0 < t ∧ t < R ∧ K/γ*t^γ < ε}
    have hs : S ∈ 𝓝[>] (0:ℝ) := inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (inter_mem (gt_mem_nhds hr) (ht (gt_mem_nhds hε))))
    refine ⟨g '' S, image_mem_map hs,?_⟩
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    rcases le_total b a with hab|hab
    · exact (radialEstimate hk hg h hv hb.1 hab ha.2.1).trans_lt ha.2.2
    rw [dist_comm]
    exact (radialEstimate hk hg h hv ha.1 hab hb.2.1).trans_lt hb.2.2
  obtain ⟨y,hy⟩ := CompleteSpace.complete hc
  have hy' : Tendsto g (𝓝[>] (0:ℝ)) (𝓝 y) := hy
  refine ⟨y,hy',fun t ht htR => le_of_tendsto (tendsto_const_nhds.dist hy') ?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with s hs hs'
  exact radialEstimate hk hg h hv hs (le_of_lt hs') htR

private lemma nearbyRays (hk : 0 < K) (hg : 0 < γ)
    (h : ∀ x, 0 < dist x c → dist x c < R →
      DifferentiableAt ℝ f x ∧ ‖fderiv ℝ f x‖ ≤ K * dist x c ^ (γ-1))
    {v w : Plane} (hv : ‖v‖ = 1) (hw : dist w v < 1/2)
    {t : ℝ} (ht : 0 < t) (htR : t < R/2) :
    dist (f (c + t • w)) (f (c + t • v)) ≤ K * (2*t)^γ := by
  let x := c + t • v
  let y := c + t • w
  have hx : dist x c = t := rayDist c v hv ht
  have hy : dist y x < t/2 := by
    rw [show dist y x = t * dist w v by
      simp [x,y,dist_eq_norm,← smul_sub,norm_smul,abs_of_pos ht]]
    nlinarith
  have hz (z) (hz : z ∈ ball x (t/2)) : t/2 < dist z c ∧ dist z c < 2*t := by
    rw [mem_ball] at hz
    constructor <;> linarith [dist_triangle z x c,dist_triangle x z c,dist_comm x z]
  have H (z) (hz' : z ∈ ball x (t/2)) :=
    h z (by linarith [(hz z hz').1]) (by linarith [(hz z hz').2])
  have bound (z) (hz' : z ∈ ball x (t/2)) :
      ‖fderiv ℝ f z‖ ≤ K * (2*t)^γ / (t/2) := by
    obtain ⟨hl,hu⟩ := hz z hz'
    have hp : 0 < dist z c := by linarith
    apply (H z hz').2.trans
    rw [Real.rpow_sub_one hp.ne',← mul_div_assoc]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp.le hu.le hg.le) hk.le)
      (by positivity) hl.le
  rw [dist_eq_norm]
  apply (Convex.norm_image_sub_le_of_norm_fderiv_le (fun z hz => (H z hz).1) bound
    (convex_ball x _) (mem_ball_self (by positivity)) (mem_ball.mpr hy)).trans
  rw [← dist_eq_norm]
  exact (mul_le_mul_of_nonneg_left hy.le (by positivity)).trans_eq
    (div_mul_cancel₀ _ (by positivity))

theorem limitOfPowerBound (hk : 0 < K) (hg : 0 < γ)
    (h : ∀ᶠ x in 𝓝[≠] c, DifferentiableAt ℝ f x ∧
      ‖fderiv ℝ f x‖ ≤ K * dist x c ^ (γ-1)) :
    ∃ y, Tendsto f (𝓝[≠] c) (𝓝 y) := by
  obtain ⟨R,hr,hs⟩ := Metric.mem_nhdsWithin_iff.mp h
  have H (x) (hx : 0 < dist x c) (hx' : dist x c < R) :=
    hs (show x ∈ ball c R ∩ {c}ᶜ from ⟨hx',dist_pos.mp hx⟩)
  choose! L hL hB using fun v (hv : ‖v‖ = 1) => radialLimit hk hg hr H hv
  have hc := isConnected_sphere (E := Plane)
    (Module.one_lt_rank_of_one_lt_finrank (by simp [Plane,Ambient])) 0 (zero_le_one' ℝ)
  obtain ⟨v,hv⟩ := hc.nonempty
  have he (w) (hw : w ∈ sphere (0:Plane) 1) : L w = L v := by
    refine hc.isPreconnected.induction₂ (fun a b => L a = L b) ?_
      (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) hw hv
    intro a ha
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (ball_mem_nhds a (by norm_num : (0:ℝ) < 1/2))] with b hb hd
    rw [mem_sphere_zero_iff_norm] at ha hb
    have ht : Tendsto (fun t : ℝ => K * (2*t)^γ) (𝓝[>] 0) (𝓝 0) := by
      have ht' : Continuous (fun t : ℝ => K * (2*t)^γ) :=
        continuous_const.mul ((Real.continuous_rpow_const hg.le).comp
          (continuous_const.mul continuous_id'))
      simpa [Real.zero_rpow hg.ne'] using ht'.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
    apply Eq.symm
    apply dist_le_zero.mp
    refine le_of_tendsto_of_tendsto ((hL b hb).dist (hL a ha)) ht ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (half_pos hr))] with t ht ht'
    exact nearbyRays hk hg H ha hd ht ht'
  refine ⟨L v,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  have ht : Continuous (fun x => K/γ * dist x c ^ γ) :=
    continuous_const.mul ((Real.continuous_rpow_const hg.le).comp
      (continuous_id'.dist continuous_const))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds c hr),
    mem_nhdsWithin_of_mem_nhds (ht.continuousAt (x := c) (gt_mem_nhds
      (by simpa [Real.zero_rpow hg.ne'] using hε : K/γ * dist c c ^ γ < ε)))] with x hx hxR hxε
  have hp : 0 < dist x c := dist_pos.mpr hx
  let w := (dist x c)⁻¹ • (x-c)
  have hw : ‖w‖ = 1 := by
    unfold w; rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
      ← dist_eq_norm,inv_mul_cancel₀ hp.ne']
  have hb := hB w hw _ hp hxR
  rw [he w (mem_sphere_zero_iff_norm.mpr hw), show c + dist x c • w = x by
    simp [w,smul_inv_smul₀ hp.ne']] at hb
  exact hb.trans_lt hxε

end Limit

open P201Specs P201Specs.Elliptic EllipticHolder Support.EllipticHolder
open RemovalSemilinear TensorCalculus Transport.Native
open Specs.IndexGeometry.GEO12.MeanValue
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Imm
variable {N : Manifold} {n : ℕ} (e : Imm N n) {v : Plane → N}
  {c : Plane} {Ω : Domain 2} {W : Set N}

def obs (v : Plane → N) (i : Fin n) := e.coord i ∘ v

structure Patch (v : Plane → N) (c : Plane) (Ω : Domain 2) : Prop where
  center : c ∈ Ω
  cont : ContinuousOn v Ω
  smooth : ∀ x ∈ Ω, x ≠ c → ContMDiffAt 𝓘(ℝ, Plane) N.model ∞ v x

private lemma fillDerivative {g : Plane → ℝ} (hc : c ∈ Ω) (hg : ContinuousOn g Ω)
    (A : Plane → Plane →L[ℝ] ℝ) (hA : ContinuousOn A Ω)
    (hd : ∀ x ∈ Ω, x ≠ c → HasFDerivAt g (A x) x) :
    ∀ x ∈ Ω, HasFDerivAt g (A x) x := by
  intro x hx
  by_cases hn : x = c
  · subst x
    obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Ω.isOpen.mem_nhds hc)
    let b : ContDiffBump c := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
    have hb : Continuous (fun x => b x • A x) := by
      apply continuous_of_tsupport
      intro y hy
      have hm := tsupport_smul_subset_left (⇑b) A hy
      rw [b.tsupport_eq] at hm
      exact b.continuous.continuousAt.smul (hA.continuousAt (Ω.isOpen.mem_nhds (hs hm)))
    let U : Domain 2 := ⟨ball c (r/2),isOpen_ball⟩
    have hu : U ≤ Ω := (ball_subset_ball (half_lt_self hr).le).trans
      (ball_subset_closedBall.trans hs)
    have h := extendDerivative (Ω := U) (mem_ball_self (half_pos hr)) (hg.mono hu)
      _ hb (by
        intro y hy hne
        rw [b.one_of_mem_closedBall (ball_subset_closedBall hy),one_smul]
        exact hd y (hu hy) hne)
    rwa [b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le),one_smul] at h
  exact hd x hx hn

theorem scalarChain (P : Patch v c Ω) (ho : IsOpen W) (hm : MapsTo v (Ω : Set Plane) W)
    (hw : ∀ i, ContDiffOn ℝ 1 (e.obs v i) Ω) {b : N → ℝ} (hb : ScalarOn N W b) :
    ContDiffOn ℝ 1 (b ∘ v) Ω ∧ ∀ a, EqOn (firstPartial (b ∘ v) a)
      (fun x => ∑ j, firstPartial (e.obs v j) a x * d b (v x) (e.frame j (v x))) Ω := by
  let B := fun j y => d b y (e.frame j y)
  have hB (j) : ScalarOn N W (B j) := directional_smooth ho hb
    ((e.smoothFrame j).mono (subset_univ W))
  let A := fun x => ∑ j, B j (v x) • fderiv ℝ (e.obs v j) x
  have hA : ContinuousOn A Ω := continuousOn_finsetSum _ fun j _ =>
    ((hB j).continuousOn.comp P.cont hm).smul
      ((hw j).continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl)
  have hd : ∀ x ∈ Ω, HasFDerivAt (b ∘ v) (A x) x := by
    apply fillDerivative P.center (hb.continuousOn.comp P.cont hm) A hA
    intro x hx hn
    have hv := (P.smooth x hx hn).mdifferentiableAt (by simp)
    have hbx := (hb.contMDiffAt (ho.mem_nhds (hm hx))).mdifferentiableAt (by simp)
    have he : fderiv ℝ (b ∘ v) x = A x := by
      ext z
      have hd := mfderiv_comp_apply x hbx hv z
      rw [mfderiv_eq_fderiv] at hd
      refine hd.trans ?_
      rw [← e.resolve (v x) (mfderiv 𝓘(ℝ, Plane) N.model v x z)]
      have hj (j) : fderiv ℝ (e.obs v j) x z =
          e.form j (v x) (mfderiv 𝓘(ℝ, Plane) N.model v x z) := by
        have hj := mfderiv_comp_apply x ((e.smoothCoord j _).mdifferentiableAt (by simp)) hv z
        rw [mfderiv_eq_fderiv] at hj
        exact hj
      simp only [A,sum_apply,smul_apply,
        map_sum,map_smul,smul_eq_mul,hj]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_comm]
      rfl
    rw [← he]
    exact (((hb.contMDiffAt (ho.mem_nhds (hm hx))).comp x
      (P.smooth x hx hn)).contDiffAt.differentiableAt (by simp)).hasFDerivAt
  constructor
  · rw [show (1 : ℕ∞ω) = 0 + 1 by simp,contDiffOn_succ_iff_fderiv_of_isOpen Ω.isOpen,contDiffOn_zero]
    exact ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt,
      by simp, hA.congr fun x hx => (hd x hx).fderiv⟩
  intro a x hx
  unfold firstPartial
  rw [(hd x hx).fderiv]
  simp only [A,B,sum_apply,smul_apply,smul_eq_mul,mul_comm]

local notation "α₀" => ((1:ℝ)-2/3)

theorem scalarRegular (P : Patch v c Ω) (ho : IsOpen W) (hm : MapsTo v (Ω : Set Plane) W)
    {k : ℕ} (hw : ∀ i, Regular α₀ Ω (k+1) (e.obs v i))
    {b : N → ℝ} (hb : ScalarOn N W b) :
    Regular α₀ Ω k (b ∘ v) := by
  induction k generalizing b with
  | zero =>
    have h := (e.scalarChain P ho hm (fun i => (hw i).c1) hb).1
    exact fun _ hx => holderNear_scalar (by norm_num : 0 < α₀)
      (holder_of_c1 (by norm_num) (by norm_num) h) hx
  | succ k ih =>
    obtain ⟨hc,he⟩ := e.scalarChain P ho hm (fun i => (hw i).c1) hb
    have hl := fun i => (hw i).lower
    rw [Regular]
    refine ⟨hc,ih hl hb,fun a => ?_⟩
    let B := fun j y => d b y (e.frame j y)
    have hB (j) : ScalarOn N W (B j) := directional_smooth ho hb
      ((e.smoothFrame j).mono (subset_univ W))
    exact (regular_sum (fun j x => firstPartial (e.obs v j) a x * B j (v x))
      (fun j => ((hl j).partial a).mul (ih hl (hB j)))).congr (he a)

def rhs (h : RiemannianMetric N) (v : Plane → N) (i : Fin n) (x : Plane) :=
  ∑ a, ∑ j, ∑ k, firstPartial (e.obs v j) a x *
      (firstPartial (e.obs v k) a x * e.Q h i j k (v x))

theorem boot (P : Patch v c Ω) (h : RiemannianMetric N)
    (hw : ∀ i, C1Holder α₀ (e.obs v i) Ω)
    (he : ∀ i, balance Ω (e.obs v i) (e.rhs h v i)) :
    ∀ i, Regular α₀ Ω (m+1) (e.obs v i) := by
  induction m with
  | zero => exact fun i => regular_one (by norm_num) (by norm_num) (hw i)
  | succ m ih =>
    have hq (i j k) : Regular α₀ Ω m (e.Q h i j k ∘ v) :=
      e.scalarRegular P isOpen_univ (mapsTo_univ _ _) ih (e.smoothQ h i j k).contMDiffOn
    intro i
    have hf : Regular α₀ Ω m (e.rhs h v i) :=
      regular_sum _ fun a => regular_sum _ fun j => regular_sum _ fun k =>
        ((ih j).partial a).mul (((ih k).partial a).mul (hq i j k))
    apply gain_two (by decide : 1 ≤ 2) (by norm_num) (by norm_num)
      (a := fun _ => 1) _ (fun _ _ => contDiffOn_const) (hw i) hf
    · intro ψ hψ hk ht
      rw [he i ψ hψ hk ht]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        simp [Ne.symm hkj, firstPartial]
      · simp
    · intro x hx
      obtain ⟨r,hr,hrx⟩ := Metric.mem_nhds_iff.mp (Ω.isOpen.mem_nhds hx)
      refine ⟨r,hr,hrx,1,one_pos,fun _ _ i j => by simp [Matrix.one_apply,eq_comm],?_⟩
      intro y hy ξ
      rw [EuclideanSpace.norm_sq_eq]
      simp [Matrix.one_apply,← sq]

theorem smoothOfBoot (P : Patch v c Ω) (h : RiemannianMetric N)
    (hw : ∀ i, C1Holder α₀ (e.obs v i) Ω)
    (he : ∀ i, balance Ω (e.obs v i) (e.rhs h v i)) :
    ContMDiffOn 𝓘(ℝ, Plane) N.model ∞ v Ω := by
  intro x hx
  apply ContMDiffAt.contMDiffWithinAt
  rw [contMDiffAt_iff_target,contMDiffAt_iff_contDiffAt]
  refine ⟨P.cont.continuousAt (Ω.isOpen.mem_nhds hx),?_⟩
  let φ := extChartAt N.model (v x)
  let W := φ.source
  have ho : IsOpen W := isOpen_extChartAt_source _
  have hh : IsOpen ((Ω : Set Plane) ∩ v ⁻¹' W) :=
    P.cont.isOpen_inter_preimage Ω.isOpen ho
  let U : Domain 2 := ⟨_,hh⟩
  have hxU : x ∈ U := ⟨hx,mem_extChartAt_source _⟩
  by_cases hn : c ∈ U
  · have hs : U ≤ Ω := inter_subset_left
    have pu : Patch v c U := ⟨hn,P.cont.mono hs,fun y hy => P.smooth y (hs hy)⟩
    have hu (i) : C1Holder α₀ (e.obs v i) U := by
      refine ⟨(hw i).1.mono hs,fun j => holderLoc_of_near ?_⟩
      exact fun y hy => holderNear_scalar (by norm_num) ((hw i).2 j) (hs hy)
    have hu' (i) : balance U (e.obs v i) (e.rhs h v i) :=
      fun ψ hψ hk ht => he i ψ hψ hk (ht.trans hs)
    apply ContDiffOn.contDiffAt _ (U.isOpen.mem_nhds hxU)
    apply contDiffOn_pi.mpr
    intro j
    have hb : ScalarOn N W (fun y => φ y j) := by
      intro y hy
      exact ((ContinuousLinearMap.proj j : Model N →L[ℝ] ℝ).contMDiff _
        |>.comp y (contMDiffAt_extChartAt' (by simpa [W,φ] using hy))).contMDiffWithinAt
    exact contDiffOn_infty.mpr fun k =>
      (e.scalarRegular pu ho (fun _ hy => hy.2) (e.boot pu h hu hu' (m := k)) hb).contDiff
  exact ((contMDiffAt_iff_target.mp (P.smooth x hx (by rintro rfl; contradiction))).2).contDiffAt

set_option maxHeartbeats 600000 in
theorem equation (h : RiemannianMetric N) {s : Set Plane} (ho : IsOpen s)
    (hv : ContMDiffOn 𝓘(ℝ, Plane) N.model ∞ v s) (z : Plane) (hz : z ∈ s) (i : Fin n) :
    (∑ j, secondPartial (e.obs v i) j j z) =
      mvfderiv N.model e.val (v z) (tension h v z) i + e.rhs h v i z := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hz)
  obtain ⟨M,p,hp⟩ := diskParam z hr
  have hm (y) : p.val y ∈ s := hs (hp ▸ mem_range_self y)
  have hsm (y) := hv.contMDiffAt (ho.mem_nhds (hm y))
  have hf : Smooth M N (v ∘ p.val) := fun y => (hsm y).comp y (p.smooth y)
  obtain ⟨x,rfl⟩ := (show z ∈ range p.val by rw [hp]; exact mem_ball_self hr)
  have H : Δ (e.val ∘ v) (p.val x) =
      mvfderiv N.model e.val (v (p.val x)) (tension h v (p.val x)) +
      ∑ a, hessian h e.val (v (p.val x)) (partialMap v a (p.val x)) (partialMap v a (p.val x)) := by
    have hg : gram p.flat.euclidean x (basis x) = 1 := p.flat.ortho x
    rw [← p.vectorLaplaceEq (fun y => ((e.smooth _).comp _ (hsm y)).contDiffAt),
      Function.comp_assoc, composition _ _ _ h _ _ _ e.smooth hf x,
      p.tensionEq h ho hm hv x, contract]
    simp only [hg,inv_one,Matrix.one_apply,ite_smul,one_smul,zero_smul,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true,Function.comp_apply]
    congr 1
    rw [← Equiv.sum_comp p.index]
    apply Finset.sum_congr rfl
    intro a _
    exact congrArg₂ (hessian h e.val (v (p.val x))) (p.columnMap hsm x a) (p.columnMap hsm x a)
  have hl : flatLap (e.obs v i) (p.val x) = Δ (e.val ∘ v) (p.val x) i :=
    projectLap (((e.smooth _).comp _ (hsm x)).contDiffAt) i
  rw [H,PiLp.add_apply] at hl
  have hsum (F : Fin 2 → Ambient n) : (∑ a, F a) i = ∑ a, F a i :=
    map_sum (EuclideanSpace.proj i : Ambient n →L[ℝ] ℝ) F Finset.univ
  simp only [hsum,e.hessianSum,← e.coordDir (hsm x)] at hl
  have hpEq (g : Plane → ℝ) (a : Fin 2) : firstPartial g a = dir g (EuclideanSpace.single a 1) := by
    funext y; simp [firstPartial,dir,coordinate,P102.U4.coordinateVector]
  simpa [rhs,flatLap,obs,secondPartial,hpEq,
    EuclideanSpace.basisFun_apply] using hl

theorem quadratic [CompactSpace N] (h : RiemannianMetric N) :
    ∃ B : ℝ, ∀ i x, ‖e.rhs h v i x‖ ≤ B * (∑ k, ‖fderiv ℝ (e.obs v k) x‖)^2 := by
  choose C hC using fun i j k => isCompact_univ.exists_bound_of_continuousOn
    (e.smoothQ h i j k).continuous.continuousOn
  let S := fun i => ∑ _a : Fin 2, ∑ j, ∑ k, C i j k
  obtain ⟨B,hB⟩ := (finite_range S).bddAbove
  refine ⟨B,fun i x => ?_⟩
  let T := ∑ k, ‖fderiv ℝ (e.obs v k) x‖
  have hd (j a) : ‖firstPartial (e.obs v j) a x‖ ≤ T := by
    apply ((fderiv ℝ (e.obs v j) x).le_opNorm (coordinate 2 a)).trans
    simpa [coordinate,P102.U4.coordinateVector] using
      (Finset.single_le_sum (f := fun k => ‖fderiv ℝ (e.obs v k) x‖)
        (fun k _ => norm_nonneg _) (Finset.mem_univ j))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hB (mem_range_self i)) (sq_nonneg T))
  unfold S rhs
  simp only [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)))
  rw [norm_mul,norm_mul,← mul_assoc,mul_comm (C i j k),sq]
  exact mul_le_mul (mul_le_mul (hd j a) (hd k a) (norm_nonneg _) (by positivity))
    (hC i j k _ (mem_univ _)) (norm_nonneg _) (by positivity)

open P201Specs.Elliptic.LocalW2p
open scoped ENNReal

/-- Use the weak removal and Morrey estimates on the actual embedded system.
Its coefficients are evaluated only on the target, including at boundary points. -/
theorem smoothAtCenter [CompactSpace N] (h : RiemannianMetric N) {r K γ : ℝ}
    (hr : 0 < r) (hg : 0 < γ) (hv : ContinuousOn v (closedBall c r))
    (hs : ContMDiffOn 𝓘(ℝ, Plane) N.model ∞ v (ball c r \ {c}))
    (ht : ∀ x ∈ ball c r \ {c}, tension h v x = 0)
    (hb : ∀ i, ∀ x ∈ ball c r \ {c}, ‖fderiv ℝ (e.obs v i) x‖ ≤ K * dist x c ^ (γ-1)) :
    ∃ U : Domain 2, c ∈ U ∧ U ≤ (⟨ball c r,isOpen_ball⟩ : Domain 2) ∧
      ContMDiffOn 𝓘(ℝ, Plane) N.model ∞ v U := by
  let D : Domain 2 := ⟨ball c r,isOpen_ball⟩
  let O : Domain 2 := ⟨ball c r \ {c},isOpen_ball.sdiff isClosed_singleton⟩
  let w := e.obs v
  let F := e.rhs h v
  have hc : c ∈ D := mem_ball_self hr
  have hu (i) : ContinuousOn (w i) (closedBall c r) :=
    (e.smoothCoord i).continuous.comp_continuousOn hv
  have hD (i) : ContinuousOn (w i) D := (hu i).mono ball_subset_closedBall
  have hw (i) : ContDiffOn ℝ ∞ (w i) O := fun x hx =>
    (((e.smoothCoord i _).comp x (hs.contMDiffAt (O.isOpen.mem_nhds hx))).contDiffAt).contDiffWithinAt
  have he (i) (x) (hx : x ∈ O) : (∑ j, secondPartial (w i) j j x) = F i x := by
    simpa [ht x hx,w,F] using e.equation h O.isOpen hs x hx i
  obtain ⟨B,hB⟩ := e.quadratic (v := v) h
  obtain ⟨q,hq,hpow⟩ := chooseExponent hg
  let _ : IsFiniteMeasure (domainMeasure D) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hp (i j) : ContinuousOn (firstPartial (w i) j) O :=
    partial_cont ((hw i).of_le (by simp)) j
  have hpb (i j x) (hx : x ∈ ball c r \ {c}) :
      ‖firstPartial (w i) j x‖ ≤ K * dist x c ^ (γ-1) := by
    apply ((fderiv ℝ (w i) x).le_opNorm (coordinate 2 j)).trans
    simpa [w,coordinate,P102.U4.coordinateVector] using hb i x hx
  have hl (i j) := powerLp (by linarith : 0 < 2*q) hpow (hp i j) (hpb i j)
  have hi (i j) : IntegrableOn (firstPartial (w i) j) D :=
    (show MemLp _ _ (domainMeasure D) from hl i j).integrable
      (by simpa using ENNReal.ofReal_le_ofReal (by linarith : 1 ≤ 2*q))
  have hf (i) : MemLp (F i) (.ofReal q) (domainMeasure D) := by
    refine quadraticLp (c := c) (w := w) (B := B) (fun x _ _ => hB i x) (measPunctured ?_) hl
    apply ContinuousOn.congr (f := fun x => ∑ j, secondPartial (w i) j j x) _
      (fun x hx => (he i x hx).symm)
    exact continuousOn_finsetSum _ fun j _ =>
      partial_cont (Ω := O) (partial_c1 ((hw i).of_le (by simp)) j) j
  have hfi (i) : IntegrableOn (F i) D :=
    (hf i).integrable (by simpa using ENNReal.ofReal_le_ofReal hq.le)
  have hbal (i) : balance D (w i) (F i) :=
    weakSecond (hfi i) (hi i) (fun j => powerWeighted hg (hp i j) (hpb i j)) (hw i) (he i)
  have hd (i j) : distributionDerivative {j} (regularDistribution D (w i)) =
      regularDistribution D (firstPartial (w i) j) := by
    have hu' : IntegrableOn (w i) (closedBall c r) :=
      (hu i).integrableOn_compact (isCompact_closedBall c r)
    refine weakFirst (c := c) (hu'.mono_set ball_subset_closedBall) ?_ j (hi i j) (hw i)
    obtain ⟨M,hM⟩ := (isCompact_closedBall c r).exists_bound_of_continuousOn (hu i)
    apply powerWeighted (K := M) (γ := 1) one_pos ((hD i).mono sdiff_subset)
    intro x hx
    simpa using hM x (ball_subset_closedBall hx.1)
  have heq (i) := poisson (hfi i) (hi i) (hd i) (hbal i)
  have hloc (i j) := (hi i j).locallyIntegrableOn
  have h3 := improve (c := c) (B := B) (F := fun i => -F i) hq hD
    (fun i _ H => (hf i).neg.mono_measure (Measure.restrict_mono (subset_closure.trans H.2) le_rfl))
    (fun i x _ _ => by simpa [F,w] using hB i x) heq hloc hd
  obtain ⟨U,hU,hcu⟩ := P102.U4.DifferenceQuotient.exists_relativelyCompact_open
    (isCompact_singleton (x := c)) (singleton_subset_iff.mpr hc)
  have sub : U ≤ D := subset_closure.trans hU.2
  have hcu' := hcu (mem_singleton _)
  have P : Patch v c U := ⟨hcu',hv.mono (fun _ hy => ball_subset_closedBall (sub hy)),
    fun x hx hn => hs.contMDiffAt (O.isOpen.mem_nhds ⟨sub hx,hn⟩)⟩
  refine ⟨U,hcu',sub,e.smoothOfBoot P h ?_
    (fun i ψ hψ hk ht' => hbal i ψ hψ hk (ht'.trans sub))⟩
  intro i
  choose A hA ha hL using fun j => morreyGain
    (fun _ H => P201.Elliptic.LocalW2p.memLp_on_interior H (hD i) _)
    (h3 i) (heq i) j _ (hloc i j) (hd i j) hU
  exact holderAtPuncture hcu' ((hD i).mono sub)
    ((hw i).mono (sdiff_subset_sdiff_left sub)) A hA ha hL

theorem harmonicIff (h : RiemannianMetric N) {s : Set Plane} (ho : IsOpen s)
    (hv : ContMDiffOn 𝓘(ℝ, Plane) N.model ∞ v s) {x : Plane} (hx : x ∈ s) :
    tension h v x = 0 ↔ ∀ i, (∑ j, secondPartial (e.obs v i) j j x) = e.rhs h v i x := by
  constructor
  · intro ht i
    simpa [ht] using e.equation h ho hv x hx i
  intro he
  apply e.inj (v x)
  rw [map_zero]
  change mvfderiv N.model e.val (v x) (tension h v x) = (0 : Ambient n)
  ext i
  have hi := e.equation h ho hv x hx i
  rw [he i] at hi
  exact add_right_cancel (hi.symm.trans (zero_add _).symm)

include e in
theorem transfer (h : RiemannianMetric N) {s : Set Plane} (ho : IsOpen s)
    {u : Plane → N} (hu : ContMDiffOn 𝓘(ℝ, Plane) N.model ∞ u s)
    (ht : ∀ x ∈ s, tension h u x = 0) (he : EqOn v u s) :
    ∀ x ∈ s, tension h v x = 0 := by
  have hd (i a) : EqOn (firstPartial (e.obs v i) a) (firstPartial (e.obs u i) a) s := by
    intro x hx
    have eq : e.obs v i =ᶠ[𝓝 x] e.obs u i :=
      (he.eventuallyEq_of_mem (ho.mem_nhds hx)).fun_comp (e.coord i)
    unfold firstPartial
    rw [eq.fderiv_eq]
  intro x hx
  apply (e.harmonicIff h ho (hu.congr he) hx).mpr
  intro i
  have hh := (e.harmonicIff h ho hu hx).mp (ht x hx) i
  refine Eq.trans (Finset.sum_congr rfl ?_) (hh.trans ?_)
  · intro a _
    unfold secondPartial
    exact congrArg (fun L : Plane →L[ℝ] ℝ => L (coordinate 2 a))
      ((hd i a).eventuallyEq_of_mem (ho.mem_nhds hx)).fderiv_eq
  simp only [rhs,he hx,fun j a => hd j a hx]

include e in
theorem harmonicCenter (h : RiemannianMetric N) (hc : c ∈ Ω)
    (hv : ContMDiffOn 𝓘(ℝ, Plane) N.model ∞ v Ω)
    (ht : ∀ᶠ x in 𝓝[≠] c, tension h v x = 0) : tension h v c = 0 := by
  have hw (i) : ContDiffOn ℝ ∞ (e.obs v i) Ω := fun x hx =>
    (((e.smoothCoord i _).comp x (hv.contMDiffAt (Ω.isOpen.mem_nhds hx))).contDiffAt).contDiffWithinAt
  have hp (i j) : ContinuousOn (firstPartial (e.obs v i) j) Ω :=
    partial_cont ((hw i).of_le (by simp)) j
  apply (e.harmonicIff h Ω.isOpen hv hc).mpr
  intro i
  have hl : ContinuousOn (fun x => ∑ j, secondPartial (e.obs v i) j j x) Ω :=
    continuousOn_finsetSum _ fun j _ =>
      partial_cont (Ω := Ω) (partial_c1 ((hw i).of_le (by simp)) j) j
  have hr : ContinuousOn (e.rhs h v i) Ω :=
    continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun j _ =>
      continuousOn_finsetSum _ fun k _ => (hp j a).mul ((hp k a).mul
        ((e.smoothQ h i j k).continuous.comp_continuousOn hv.continuousOn))
  have hn := Ω.isOpen.mem_nhds hc
  refine tendsto_nhds_unique_of_eventuallyEq
    ((hl.continuousAt hn).continuousWithinAt (s := {c}ᶜ)).tendsto
    ((hr.continuousAt hn).continuousWithinAt (s := {c}ᶜ)).tendsto ?_
  filter_upwards [ht,mem_nhdsWithin_of_mem_nhds hn] with x hx hx'
  exact (e.harmonicIff h Ω.isOpen hv hx').mp hx i

theorem obsBound {x : Plane} (hv : ContMDiffAt 𝓘(ℝ, Plane) N.model ∞ v x) (i : Fin n) :
    ‖fderiv ℝ (e.obs v i) x‖ ≤ ‖fderiv ℝ (e.val ∘ v) x‖ := by
  let L : Ambient n →L[ℝ] ℝ := EuclideanSpace.proj i
  change ‖fderiv ℝ (L ∘ (e.val ∘ v)) x‖ ≤ _
  rw [fderiv_comp _ L.differentiable.differentiableAt
    (((e.smooth _).comp x hv).contDiffAt.differentiableAt (by simp)),L.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro y
  exact (PiLp.norm_apply_le _ i).trans ((fderiv ℝ (e.val ∘ v) x).le_opNorm y)

end Imm

/-- The power bound alone supplies the integrability needed for the local system. -/
theorem removalRegularity : removalRegularityType := by
  classical
  intro N _ h u c r hr hs ht _ K γ hk hg hb
  obtain ⟨n,f,hf,hcl,hinj⟩ := Support.existsEuclideanEmbedding N
  let e : Imm N n := ⟨f,hf,hinj⟩
  obtain ⟨D,hd,hD⟩ := comparison N h n f hf hinj
  let A := 2 * D * K
  have ha : 0 < A := by unfold A; positivity
  let S := ball c r \ {c}
  have ho : IsOpen S := isOpen_ball.sdiff isClosed_singleton
  have hn : S ∈ 𝓝[≠] c :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds c hr)) self_mem_nhdsWithin
  have hest : ∀ᶠ x in 𝓝[≠] c, DifferentiableAt ℝ (f ∘ u) x ∧
      ‖fderiv ℝ (f ∘ u) x‖ ≤ A * dist x c ^ (γ-1) := by
    filter_upwards [hb,hn] with x hx hx'
    have hu := hs.contMDiffAt (ho.mem_nhds hx')
    refine ⟨((hf _).comp x hu).contDiffAt.differentiableAt (by simp),
      (embeddedBound h hf hd (fun y z => (hD y z).1) u x hu).trans ?_⟩
    unfold A
    simp only [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx hd.le) (by norm_num)
  obtain ⟨z,hz⟩ := limitOfPowerBound ha hg hest
  obtain ⟨y,rfl⟩ := hcl.isClosed_range.mem_of_tendsto hz
    (Eventually.of_forall fun x => mem_range_self (u x))
  let v := Function.update u c y
  have he : EqOn v u S := fun x hx => Function.update_of_ne hx.2 _ _
  have hv : ContMDiffOn 𝓘(ℝ, Plane) N.model ∞ v S := hs.congr he
  have heq := e.transfer h ho hs ht he
  have hvc : ContinuousAt v c := continuousAt_update_same.mpr (hcl.tendsto_nhds_iff.mpr hz)
  have hcont : ContinuousOn v (ball c r) := by
    intro x hx
    by_cases hxc : x = c
    · exact hxc.symm ▸ hvc.continuousWithinAt
    exact (hv.continuousOn x ⟨hx,hxc⟩).continuousAt
      (ho.mem_nhds ⟨hx,hxc⟩) |>.continuousWithinAt
  obtain ⟨T,hT,hT'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hest
  obtain ⟨ρ,hρ,hρ'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (ball_mem_nhds c hr) hT)
  have sub : ball c ρ \ {c} ⊆ S := fun _ hx => ⟨(hρ' (ball_subset_closedBall hx.1)).1,hx.2⟩
  have obs (i) (x) (hx : x ∈ ball c ρ \ {c}) :
      ‖fderiv ℝ (e.obs v i) x‖ ≤ A * dist x c ^ (γ-1) := by
    have hm := ho.mem_nhds (sub hx)
    apply (e.obsBound (hv.contMDiffAt hm) i).trans
    rw [((he.eventuallyEq_of_mem hm).fun_comp e.val).fderiv_eq]
    exact (hT' ⟨(hρ' (ball_subset_closedBall hx.1)).2,hx.2⟩).2
  obtain ⟨U,hU,_,hu⟩ := e.smoothAtCenter h hρ hg (hcont.mono (fun _ hx => (hρ' hx).1))
    (hv.mono sub) (fun x hx => heq x (sub hx)) obs
  refine ⟨v,he,?_,?_⟩
  · intro x hx
    by_cases hxc : x = c
    · subst x
      exact (hu.contMDiffAt (U.isOpen.mem_nhds hU)).contMDiffWithinAt
    exact (hv.contMDiffAt (ho.mem_nhds ⟨hx,hxc⟩)).contMDiffWithinAt
  intro x hx
  by_cases hxc : x = c
  · subst x
    exact e.harmonicCenter h hU hu (Eventually.mono hn (fun x hx => heq x hx))
  exact heq x ⟨hx,hxc⟩

end IndexGeometry.GEO12.HarmonicDisk
