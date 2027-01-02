import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import MathGenome.Internal.LinearPDE.P201.Elliptic.Hopf
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.DiskUniformization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Isothermal

noncomputable section
open Set Metric Filter
open scoped ContDiff Topology
open P201Specs P201Specs.Elliptic P201Specs.Elliptic.NewtonHessian
namespace IndexGeometry.GEO12.DiskUniformization
open DiskDirichlet

def punctured : Set Plane := D ∩ ({0} : Set Plane)ᶜ

lemma punctured_d {f : Scalar} (hf : ContDiffOn ℝ ∞ f punctured) (i : I) :
    ContDiffOn ℝ ∞ (d i f) punctured := by
  have ho : IsOpen ({0} : Set Plane)ᶜ := isClosed_singleton.isOpen_compl
  refine (((hf.fderivWithin (uniqueD.inter ho) (by simp : ∞ + 1 ≤ ∞)).clm_apply
    (contDiffOn_const (c := coordinate 2 i)))).congr ?_
  intro x hx
  dsimp only [punctured]
  rw [fderivWithin_inter (ho.mem_nhds hx.2)]
  rfl

lemma punctured_L (g : MetricData) {f : Scalar} (hf : ContDiffOn ℝ ∞ f punctured) :
    ContDiffOn ℝ ∞ (L g f) punctured := by
  apply ContDiffOn.add
  · exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      ((g.smooth i j).mono inter_subset_left).mul (punctured_d (punctured_d hf j) i)
  · exact ContDiffOn.sum fun i _ =>
      ((drift_smooth g i).mono inter_subset_left).mul (punctured_d hf i)

lemma d_local {f h : Scalar} {x : Plane} (he : f =ᶠ[𝓝 x] h) (i : I) :
    d i f =ᶠ[𝓝 x] d i h := by
  filter_upwards [eventually_eventually_nhds.mpr he] with y hy
  unfold d ConstantSchauder.firstPartialWithin
  rw [EventuallyEq.fderivWithin_eq_of_nhds hy]

lemma L_local (g : MetricData) {f h : Scalar} {x : Plane} (he : f =ᶠ[𝓝 x] h) :
    L g f x = L g h x := by
  simp only [L, fun i j => (d_local (d_local he j) i).eq_of_nhds,
    fun i => (d_local he i).eq_of_nhds]

lemma L_diff (g : MetricData) {f u : Scalar} (hf : ContDiffOn ℝ ∞ f punctured)
    (hu : ContDiffOn ℝ ∞ u D) {x : Plane} (hx : x ∈ disk) (hn : x ≠ 0) :
    L g (f-u) x = L g f x - L g u x := by
  have ha {y : Plane} (hy : y ∈ disk) (h : y ≠ 0) : punctured ∈ 𝓝 y :=
    inter_mem (mem_of_superset (disk.isOpen.mem_nhds hy) disk_subset)
      (isClosed_singleton.isOpen_compl.mem_nhds h)
  have sub {a b : Scalar} (hs : ContDiffOn ℝ ∞ a punctured)
      (ht : ContDiffOn ℝ ∞ b D) {y : Plane} (hy : y ∈ disk) (h : y ≠ 0) (i : I) :
      d i (a-b) y = d i a y - d i b y := by
    rw [d_interior hy, d_interior hy, d_interior hy]
    unfold firstPartial
    rw [fderiv_sub ((hs.contDiffAt (ha hy h)).differentiableAt (by simp))
      (IntSmooth.da (ht.mono disk_subset) hy)]
    rfl
  have e (j : I) : d j (f-u) =ᶠ[𝓝 x] d j f - d j u := by
    filter_upwards [disk.isOpen.mem_nhds hx, ha hx hn] with y hy hz
    exact sub hf hu hy hz.2 j
  have e' (i j : I) : d i (d j (f-u)) x = d i (d j f) x - d i (d j u) x :=
    (d_local (e j) i).eq_of_nhds.trans (sub (punctured_d hf j) (d_smooth hu j) hx hn i)
  simp only [L, e', sub hf hu hx hn, mul_sub, Finset.sum_sub_distrib]
  ring

/-- Remove the smooth forcing of a cutoff pole without changing its trace. -/
theorem correct_pole (g : MetricData) {f : Scalar} (hf : ContDiffOn ℝ ∞ f punctured)
    (hb : ∀ x ∈ sphere (0 : Plane) 1, f x = 0)
    (hz : ∀ᶠ x in 𝓝 (0 : Plane), x ≠ 0 → L g f x = 0) :
    ∃ u : Scalar, ContDiffOn ℝ ∞ u D ∧
      (∀ x ∈ sphere (0 : Plane) 1, (f-u) x = 0) ∧
      ∀ x ∈ disk, x ≠ 0 → L g (f-u) x = 0 := by
  let F : Scalar := fun x => if x = 0 then 0 else L g f x
  have he : F =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hz] with x hx
    exact ite_eq_left_iff.mpr hx
  have hF : ContDiffOn ℝ ∞ F D := by
    intro x hx
    by_cases h : x = 0
    · subst x
      exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt
    · have hs := punctured_L g hf
      have ht : ContDiffOn ℝ ∞ F punctured :=
        hs.congr (fun y hy => ite_eq_right hy.2)
      exact (ht x ⟨hx,h⟩).mono_of_mem_nhdsWithin
        (inter_mem_nhdsWithin _ (isClosed_singleton.isOpen_compl.mem_nhds h))
  have ha : (0:ℝ) < 1/2 := by norm_num
  have hc : (1:ℝ)/2 < 1 := by norm_num
  obtain ⟨_,_,hs⟩ := solvability g _ ha hc
  obtain ⟨u,hu,_⟩ := hs F (holder_of_smooth ha hc hF)
  have hU := smoothness g _ ha hc F u hF hu
  refine ⟨u,hU,fun x hx => ?_,fun x hx hn => ?_⟩
  · have h : x ∈ frontier (disk : Set Plane) := by
      change x ∈ frontier (ball (0 : Plane) 1)
      rw [frontier_ball (0 : Plane) one_ne_zero]
      exact hx
    rw [Pi.sub_apply, hb x hx, hu.2.2 x h]
    exact sub_self _
  · rw [L_diff g hf hU hx hn, L_eq g hx u, hu.2.1 x hx, show F x = L g f x from ite_eq_right hn,
      sub_self]

theorem green_of_germ (g : MetricData) (p : Scalar)
    (hp : ∀ᶠ x in 𝓝 (0 : Plane), x ≠ 0 → ContDiffAt ℝ ∞ p x ∧ L g p x = 0) :
    ∃ G u : Scalar, ContDiffOn ℝ ∞ G punctured ∧ ContDiffOn ℝ ∞ u D ∧
      G =ᶠ[𝓝 0] p - u ∧ (∀ x ∈ sphere (0 : Plane) 1, G x = 0) ∧
      ∀ x ∈ disk, x ≠ 0 → L g G x = 0 := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (disk.isOpen.mem_nhds center_mem) hp)
  let c : ContDiffBump (0 : Plane) := ⟨r/4, r/2, by linarith, by linarith⟩
  let f : Scalar := fun x => c x * p x
  have he : f =ᶠ[𝓝 0] p := by
    filter_upwards [c.eventuallyEq_one] with x hx
    exact (congrArg (· * p x) (show c x = 1 from hx)).trans (one_mul _)
  have hf : ContDiffOn ℝ ∞ f punctured := by
    intro x hx
    by_cases h : x ∈ ball (0 : Plane) r
    · exact (c.contDiffAt.mul ((hs h).2 hx.2).1).contDiffWithinAt
    have ht : c.rOut < dist x 0 :=
      lt_of_lt_of_le (show r/2 < r by linarith) (le_of_not_gt h)
    have hz : f =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
        (lt_mem_nhds ht)] with y hy
      exact (congrArg (· * p y) (c.zero_of_le_dist (le_of_lt hy))).trans (zero_mul _)
    exact (contDiffAt_const.congr_of_eventuallyEq hz).contDiffWithinAt
  have hb (x : Plane) (hx : x ∈ sphere (0 : Plane) 1) : f x = 0 := by
    have h : x ∉ ball (0 : Plane) r := fun h =>
      (ne_of_lt (show dist x 0 < 1 from (hs h).1)) (mem_sphere.mp hx)
    unfold f
    rw [c.zero_of_le_dist (le_trans (show r/2 ≤ r by linarith) (le_of_not_gt h)), zero_mul]
  have hl : ∀ᶠ x in 𝓝 (0 : Plane), x ≠ 0 → L g f x = 0 := by
    filter_upwards [eventually_eventually_nhds.mpr he, hp] with x hx hy hn
    exact (L_local g hx).trans (hy hn).2
  obtain ⟨u,hu,hb',hl'⟩ := correct_pole g hf hb hl
  exact ⟨f-u,u,hf.sub (hu.mono inter_subset_left),hu,he.sub (EventuallyEq.refl _ _),hb',hl'⟩

def radiusSq (e : Plane → Flat) (x : Plane) := e x 0 ^ 2 + e x 1 ^ 2

def pole (e : Plane → Flat) (x : Plane) := Real.log (radiusSq e x) * (-1/2)

variable {e : OpenPartialHomeomorph Plane Flat}

lemma radiusSq_smooth (hs : ContDiffOn ℝ ∞ e e.source) {x : Plane} (hx : x ∈ e.source) :
    ContDiffAt ℝ ∞ (radiusSq e) x := by
  have h := contDiffAt_pi.mp (hs.contDiffAt (e.open_source.mem_nhds hx))
  exact ((h 0).pow 2).add ((h 1).pow 2)

lemma radiusSq_pos (h0 : 0 ∈ e.source) (he : e 0 = 0) {x : Plane}
    (hx : x ∈ e.source) (hn : x ≠ 0) : 0 < radiusSq e x := by
  by_contra! h
  unfold radiusSq at h
  apply hn
  apply e.injOn hx h0
  rw [he]
  ext i
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (e x 0), sq_nonneg (e x 1)]

lemma pole_limit (h0 : 0 ∈ e.source) (he : e 0 = 0)
    (hs : ContDiffOn ℝ ∞ e e.source) : Tendsto (pole e) (𝓝[≠] 0) atTop := by
  have ht : Tendsto (radiusSq e) (𝓝[≠] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h := (radiusSq_smooth hs h0).continuousAt.tendsto
      rw [show radiusSq e 0 = 0 by simp [radiusSq,he]] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds h0),
        self_mem_nhdsWithin] with x hx hn
      exact radiusSq_pos h0 he hx hn
  exact (Real.tendsto_log_nhdsGT_zero.comp ht).atBot_mul_const_of_neg (by norm_num : (-1:ℝ)/2 < 0)

theorem green_of_chart (g : MetricData) (h0 : 0 ∈ e.source) (he : e 0 = 0)
    (hs : ContDiffOn ℝ ∞ e e.source)
    (hl : ∀ᶠ x in 𝓝 (0 : Plane), x ≠ 0 → L g (pole e) x = 0) :
    ∃ G u : Scalar, ContDiffOn ℝ ∞ G punctured ∧ ContDiffOn ℝ ∞ u D ∧
      G =ᶠ[𝓝 0] pole e - u ∧ Tendsto G (𝓝[≠] 0) atTop ∧
      (∀ x ∈ sphere (0 : Plane) 1, G x = 0) ∧
      ∀ x ∈ disk, x ≠ 0 → L g G x = 0 := by
  have hp : ∀ᶠ x in 𝓝 (0 : Plane), x ≠ 0 → ContDiffAt ℝ ∞ (pole e) x ∧ L g (pole e) x = 0 := by
    filter_upwards [e.open_source.mem_nhds h0,hl] with x hx h hn
    exact ⟨((radiusSq_smooth hs hx).log (radiusSq_pos h0 he hx hn).ne').mul
      contDiffAt_const,h hn⟩
  obtain ⟨G,u,hG,hu,hgu,hb,ha⟩ := green_of_germ g _ hp
  refine ⟨G,u,hG,hu,hgu,?_,hb,ha⟩
  have ht := hu.continuousOn.continuousAt (closedBall_mem_nhds (0 : Plane) zero_lt_one)
  apply Filter.tendsto_atTop.mpr
  intro b
  filter_upwards [(pole_limit h0 he hs).eventually (eventually_ge_atTop (b + (u 0 + 1))),
    mem_nhdsWithin_of_mem_nhds (ht.eventually (gt_mem_nhds (lt_add_one (u 0)))),
    mem_nhdsWithin_of_mem_nhds hgu] with x hx hu' he'
  rw [show G x = pole e x - u x from he']
  exact le_sub_iff_add_le.mpr ((add_le_add_right (le_of_lt hu') b).trans hx)

lemma extend_local {x : Plane} {f : Scalar}
    (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) :
    ∃ a : Scalar, IntSmooth a ∧ a =ᶠ[𝓝 x] f := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp h
  let c : ContDiffBump x := ⟨r/4,r/2,by linarith,by linarith⟩
  refine ⟨fun y => c y * f y, ?_, ?_⟩
  · intro y _
    by_cases hy : y ∈ ball x r
    · exact (c.contDiffAt.mul (hs hy)).contDiffWithinAt
    have ht : c.rOut < dist y x :=
      lt_of_lt_of_le (show r/2 < r by linarith) (le_of_not_gt hy)
    have hz : (fun z => c z * f z) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
        (lt_mem_nhds ht)] with z hz
      change c.rOut < dist z x at hz
      rw [c.zero_of_le_dist (le_of_lt hz), zero_mul]
    exact (contDiffAt_const.congr_of_eventuallyEq hz).contDiffWithinAt
  · filter_upwards [c.eventuallyEq_one] with y hy
    rw [show c y = 1 from hy, one_mul]

def CR (g : MetricData) (a b : Scalar) (x : Plane) :=
  d 0 b x = -flux g a 1 x ∧ d 1 b x = flux g a 0 x

lemma CR.rotate {g : MetricData} {a b : Scalar} {x : Plane} (hx : x ∈ disk)
    (h : CR g a b x) :
    flux g b 0 x = -d 1 a x ∧ flux g b 1 x = d 0 a x := by
  have hp := (g.positive x (disk_subset hx)).det_pos
  have hs : g.a x 1 0 = g.a x 0 1 := by
    simpa using (g.positive x (disk_subset hx)).isHermitian.apply 0 1
  have ht : density g x ^ 2 * (g.a x 0 0 * g.a x 1 1 - g.a x 0 1 * g.a x 0 1) = 1 := by
    rw [← hs, show g.a x 1 0 * g.a x 1 0 = g.a x 0 1 * g.a x 1 0 by rw [hs],
      ← Matrix.det_fin_two, density, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  simp only [flux, A, h.1, h.2, hs]
  constructor
  · linear_combination -d 1 a x * ht
  · linear_combination d 0 a x * ht

def R (a b : Scalar) : Scalar := fun x => a x * a x + b x * b x

lemma dR {a b : Scalar} (ha : IntSmooth a) (hb : IntSmooth b)
    {x : Plane} (hx : x ∈ disk) (i : I) :
    d i (R a b) x = 2 * (a x * d i a x + b x * d i b x) := by
  unfold R
  rw [d_add hx (ha.mul ha) (hb.mul hb), d_mul hx ha ha, d_mul hx hb hb]
  ring

lemma pole_flux {g : MetricData} {a b p : Scalar} (ha : IntSmooth a) (hb : IntSmooth b)
    {x : Plane} (hx : x ∈ disk) (hr : R a b x ≠ 0)
    (he : p =ᶠ[𝓝 x] fun y => Real.log (R a b y) * (-1/2))
    (hc : CR g a b x) :
    R a b x * flux g p 0 x = b x * d 1 a x - a x * d 1 b x ∧
    R a b x * flux g p 1 x = a x * d 0 b x - b x * d 0 a x := by
  have hs : IntSmooth (R a b) := (ha.mul ha).add (hb.mul hb)
  have ht (i : I) : R a b x * d i p x = -(a x * d i a x + b x * d i b x) := by
    rw [← show d i (R a b) x / 2 = a x * d i a x + b x * d i b x by rw [dR ha hb hx]; ring,
      d_interior hx, d_interior hx, firstPartial, firstPartial, he.fderiv_eq,
      (((hs.da hx).hasFDerivAt.log hr).mul_const (-1/2)).fderiv]
    simp only [smul_apply, smul_eq_mul]
    field_simp
  have hf (i : I) : R a b x * flux g p i x =
      -(a x * flux g a i x + b x * flux g b i x) := by
    unfold flux
    linear_combination density g x * A g i 0 x * ht 0 + density g x * A g i 1 x * ht 1
  rw [hf, hf, (hc.rotate hx).1, (hc.rotate hx).2, hc.1, hc.2]
  constructor <;> ring

set_option maxHeartbeats 1200000 in
lemma angular_div {a b : Scalar} {W : I → Scalar} (ha : IntSmooth a) (hb : IntSmooth b)
    (hf : ∀ i, IntSmooth (W i)) {x : Plane} (hx : x ∈ disk) (hr : R a b x ≠ 0)
    (h₀ : (fun y => R a b y * W 0 y) =ᶠ[𝓝 x] fun y => b y * d 1 a y - a y * d 1 b y)
    (h₁ : (fun y => R a b y * W 1 y) =ᶠ[𝓝 x] fun y => a y * d 0 b y - b y * d 0 a y) :
    d 0 (W 0) x + d 1 (W 1) x = 0 := by
  have hs : IntSmooth (R a b) := (ha.mul ha).add (hb.mul hb)
  have h₂ := (d_local h₀ 0).eq_of_nhds
  have h₃ := (d_local h₁ 1).eq_of_nhds
  rw [d_mul hx hs (hf 0), dR ha hb hx, d_sub hx (hb.mul (ha.dif 1)) (ha.mul (hb.dif 1)),
    d_mul hx hb (ha.dif 1), d_mul hx ha (hb.dif 1), d_comm hx ha 0 1, d_comm hx hb 0 1] at h₂
  rw [d_mul hx hs (hf 1), dR ha hb hx, d_sub hx (ha.mul (hb.dif 0)) (hb.mul (ha.dif 0)),
    d_mul hx ha (hb.dif 0), d_mul hx hb (ha.dif 0)] at h₃
  have t₀ := h₀.eq_of_nhds
  have t₁ := h₁.eq_of_nhds
  apply (mul_eq_zero.mp (show R a b x ^ 2 * _ = 0 from ?_)).resolve_left (pow_ne_zero 2 hr)
  unfold R at *
  linear_combination
    (a x * a x + b x * b x) * h₂ + (a x * a x + b x * b x) * h₃ -
    2 * (a x * d 0 a x + b x * d 0 b x) * t₀ -
    2 * (a x * d 1 a x + b x * d 1 b x) * t₁

set_option maxHeartbeats 1200000 in
lemma harmonic_log {g : MetricData} {a b p : Scalar} (ha : IntSmooth a) (hb : IntSmooth b)
    (hp : IntSmooth p) {x : Plane} (hx : x ∈ disk)
    (hr : R a b x ≠ 0) (he : p =ᶠ[𝓝 x] fun y => Real.log (R a b y) * (-1/2))
    (hc : ∀ᶠ y in 𝓝 x, CR g a b y) : L g p x = 0 := by
  have hs : IntSmooth (R a b) := (ha.mul ha).add (hb.mul hb)
  have hf := flux_smooth g hp
  have h := ((hs.da hx).continuousAt.eventually_ne hr)
  have h₀ : (fun y => R a b y * flux g p 0 y) =ᶠ[𝓝 x]
      fun y => b y * d 1 a y - a y * d 1 b y := by
    filter_upwards [disk.isOpen.mem_nhds hx,h,eventually_eventually_nhds.mpr he,hc]
      with y hy hn hy' hcy
    exact (pole_flux ha hb hy hn hy' hcy).1
  have h₁ : (fun y => R a b y * flux g p 1 y) =ᶠ[𝓝 x]
      fun y => a y * d 0 b y - b y * d 0 a y := by
    filter_upwards [disk.isOpen.mem_nhds hx,h,eventually_eventually_nhds.mpr he,hc]
      with y hy hn hy' hcy
    exact (pole_flux ha hb hy hn hy' hcy).2
  apply (mul_eq_zero.mp (show density g x * L g p x = 0 from ?_)).resolve_left
    (density_pos g (disk_subset hx)).ne'
  rw [← divergence_flux g hp hx]
  exact angular_div ha hb hf hx hr h₀ h₁

lemma harmonic_pole (g : MetricData) (h0 : 0 ∈ e.source) (he : e 0 = 0)
    (hs : ContDiffOn ℝ ∞ e e.source)
    (hc : ∀ y ∈ e.source, CR g (fun z => e z 0) (fun z => e z 1) y) :
    ∀ᶠ x in 𝓝 (0 : Plane), x ≠ 0 → L g (pole e) x = 0 := by
  filter_upwards [e.open_source.mem_nhds h0, disk.isOpen.mem_nhds center_mem] with x hx hy hn
  have ht : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ e y := by
    filter_upwards [e.open_source.mem_nhds hx] with y hey
    exact hs.contDiffAt (e.open_source.mem_nhds hey)
  obtain ⟨a,ha,ea⟩ := extend_local (f := fun z => e z 0)
    (ht.mono fun y h => contDiffAt_pi.mp h 0)
  obtain ⟨b,hb,eb⟩ := extend_local (f := fun z => e z 1)
    (ht.mono fun y h => contDiffAt_pi.mp h 1)
  obtain ⟨p,hp,ep⟩ := extend_local (f := pole e) (x := x) (by
    filter_upwards [e.open_source.mem_nhds hx, isClosed_singleton.isOpen_compl.mem_nhds hn]
      with y hey hny
    exact ((radiusSq_smooth hs hey).log (radiusSq_pos h0 he hey hny).ne').mul contDiffAt_const)
  have er : R a b =ᶠ[𝓝 x] radiusSq e := by
    filter_upwards [ea,eb] with y hya hyb
    simp only [R, radiusSq, pow_two, show a y = e y 0 from hya, show b y = e y 1 from hyb]
  rw [← L_local g ep]
  refine harmonic_log ha hb hp hy (er.eq_of_nhds.symm ▸ (radiusSq_pos h0 he hx hn).ne') ?_ ?_
  · filter_upwards [ep,er] with y hpy hry
    rw [hpy,hry]
    rfl
  · filter_upwards [e.open_source.mem_nhds hx,d_local ea 0,d_local ea 1,d_local eb 0,d_local eb 1]
      with y hey ha₀ ha₁ hb₀ hb₁
    unfold CR flux
    rw [ha₀,ha₁,hb₀,hb₁]
    exact hc y hey

theorem oriented_chart (g : MetricData) :
    ∃ e : OpenPartialHomeomorph Plane Flat, 0 ∈ e.source ∧ e 0 = 0 ∧
      ContDiffOn ℝ ∞ e e.source ∧
      (∃ T : Plane ≃L[ℝ] Flat, HasFDerivAt e (T : Plane →L[ℝ] Flat) 0) ∧
      ∀ y ∈ e.source, CR g (fun z => e z 0) (fun z => e z 1) y := by
  obtain ⟨h,b,hh,hd,hb⟩ := local_pair g
  have hi := hh.mono disk_subset
  obtain ⟨U,hU,ho,h0⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (disk.isOpen.mem_nhds center_mem) hb)
  let F := pairMap h b 1
  have hs (x : Plane) (hx : x ∈ U) : ContDiffAt ℝ ∞ F x := by
    have hh' := hi.contDiffAt (disk.isOpen.mem_nhds (hU hx).1)
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · exact hh'.sub contDiffAt_const
    · exact contDiffAt_const.mul ((hU hx).2.1.sub contDiffAt_const)
  obtain ⟨T,hT⟩ := pair_regular hi center_mem (hU h0).2.2 (show (1:ℝ)^2 = 1 by norm_num) hd
  let A := (hs 0 h0).toOpenPartialHomeomorph F hT (by simp)
  let E := A.restrOpen U ho
  refine ⟨E, ⟨(hs 0 h0).mem_toOpenPartialHomeomorph_source hT (by simp),h0⟩,?_,
    fun x hx => (hs x hx.2).contDiffWithinAt,⟨T,hT⟩,?_⟩
  · change pairMap h b 1 0 = 0
    ext i
    fin_cases i <;> simp [pairMap]
  intro y hy
  obtain ⟨hy',_,hby⟩ := hU hy.2
  have h₁ (i : I) : d i (fun z => E z 0) y = d i h y := by
    change d i (fun z => h z - h 0) y = _
    rw [d_interior hy', d_interior hy', firstPartial, firstPartial,
      ((IntSmooth.da hi hy').hasFDerivAt.sub_const _).fderiv]
  have h₂ (i : I) : d i (fun z => E z 1) y = conjugateForm g h y (coordinate 2 i) := by
    change d i (fun z => 1 * (b z - b 0)) y = _
    simp only [one_mul, d_interior hy', firstPartial, (hby.sub_const (b 0)).fderiv]
  unfold CR flux
  rw [h₁,h₁,h₂,h₂]
  have hcf (v : Plane) : conjugateForm g h y v = flux g h 0 y * v 1 - flux g h 1 y * v 0 := rfl
  simp [hcf,flux,coordinate,P102.U4.coordinateVector]

/-- A Dirichlet Green function normalized by a simple logarithmic pole. -/
theorem green (g : MetricData) :
    ∃ (e : OpenPartialHomeomorph Plane Flat) (G u : Scalar),
      0 ∈ e.source ∧ e 0 = 0 ∧ ContDiffOn ℝ ∞ e e.source ∧
      (∃ T : Plane ≃L[ℝ] Flat, HasFDerivAt e (T : Plane →L[ℝ] Flat) 0) ∧
      (∀ y ∈ e.source, CR g (fun z => e z 0) (fun z => e z 1) y) ∧
      ContDiffOn ℝ ∞ G punctured ∧ ContDiffOn ℝ ∞ u D ∧
      G =ᶠ[𝓝 0] pole e - u ∧ Tendsto G (𝓝[≠] 0) atTop ∧
      (∀ x ∈ sphere (0 : Plane) 1, G x = 0) ∧
      ∀ x ∈ disk, x ≠ 0 → L g G x = 0 := by
  obtain ⟨E,h0,he,hs,hT,hc⟩ := oriented_chart g
  obtain ⟨G,u,hG⟩ := green_of_chart g h0 he hs (harmonic_pole g h0 he hs hc)
  exact ⟨E,G,u,h0,he,hs,hT,hc,hG⟩


lemma elliptic (g : MetricData) (Ω : Domain 2) (hΩ : (Ω : Set Plane) ⊆ D) :
    EllipticCoefficients Ω g.a (drift g) 0 := by
  obtain ⟨k,hk,hA,hB⟩ := uniform g
  refine ⟨?_,?_,continuousOn_const,fun x hx => hA x (hΩ hx),k,hk,fun x hx => hB x (hΩ hx)⟩
  · exact continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j =>
      (g.smooth i j).continuousOn.mono hΩ
  · exact (PiLp.continuous_toLp 2 (fun _ : I => ℝ)).comp_continuousOn
      (continuousOn_pi.mpr fun i => (drift_smooth g i).continuousOn.mono hΩ)

lemma positive (g : MetricData) {G : Scalar} (hs : ContDiffOn ℝ ∞ G punctured)
    (ht : Tendsto G (𝓝[≠] 0) atTop) (hb : ∀ x ∈ sphere (0 : Plane) 1, G x = 0)
    (hl : ∀ x ∈ disk, x ≠ 0 → L g G x = 0)
    (x : Plane) (hx : x ∈ disk) (hn : x ≠ 0) : 0 < G x := by
  by_contra! h
  obtain ⟨r,hr,hsr⟩ := Metric.mem_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (ht.eventually (eventually_gt_atTop 0)))
  let K := D \ ball (0 : Plane) r
  have hk : K ⊆ punctured := by
    rintro y ⟨hy,hy'⟩
    exact ⟨hy,fun he => hy' ((show y = 0 from he).symm ▸ mem_ball_self hr)⟩
  have hxk : x ∈ K := ⟨disk_subset hx,fun hx' => h.not_gt (hsr hx' hn)⟩
  have hc : IsCompact K := (isCompact_closedBall (0 : Plane) 1).diff isOpen_ball
  obtain ⟨z,hz,hmin⟩ := hc.exists_isMinOn ⟨x,hxk⟩ (hs.continuousOn.mono hk)
  have hmin' (y : Plane) (hy : y ∈ punctured) : G z ≤ G y := by
    by_cases hy' : y ∈ ball (0 : Plane) r
    · exact ((hmin hxk).trans h).trans (hsr hy' hy.2).le
    exact hmin (show y ∈ K from ⟨hy.1,hy'⟩)
  obtain ⟨y,hy,hy0,hym⟩ : ∃ y ∈ disk, y ≠ 0 ∧ G y = G z := by
    rcases (mem_closedBall.mp hz.1).lt_or_eq with hz'|hz'
    · exact ⟨z,hz',(hk hz).2,rfl⟩
    · exact ⟨x,hx,hn,le_antisymm (h.trans (hb z hz').ge) (hmin hxk)⟩
  let Ω : Domain 2 := ⟨ball y ‖y‖ ∩ (disk : Set Plane),isOpen_ball.inter disk.isOpen⟩
  have hΩ : (Ω : Set Plane) ⊆ punctured := by
    rintro w ⟨hw,hw'⟩
    refine ⟨disk_subset hw',?_⟩
    change w ≠ 0
    rintro rfl
    simpa using (mem_ball.mp hw)
  have hp : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have hconn : IsPreconnected (Ω : Set Plane) :=
    ((convex_ball y ‖y‖).inter (convex_ball (0 : Plane) 1)).isPreconnected
  let u : Scalar := fun w => G z - G w
  let v : Scalar := fun w => 0 - u w
  have hv : ContDiffOn ℝ 2 v Ω :=
    (contDiffOn_const.sub (contDiffOn_const.sub (hs.mono hΩ))).of_le (by simp)
  have hvL (w : Plane) (hw : w ∈ Ω) : nondivergenceOperator g.a (drift g) 0 v w ≤ 0 := by
    unfold v u
    rw [P201.Elliptic.nondivergenceOperator_const_sub,
      P201.Elliptic.nondivergenceOperator_const_sub, ← L_eq g hw.2, hl w hw.2 (hΩ hw).2]
    simp
  have he := P201.Elliptic.strongMinimum (by decide : 1 ≤ 2) hconn
    (elliptic g Ω (hΩ.trans inter_subset_left)) (fun _ _ => le_rfl) hv hvL
    (fun w hw => sub_nonneg.mpr (sub_nonpos.mpr (hmin' w (hΩ hw))))
    ⟨y,⟨mem_ball_self hp,hy⟩,by simp [v,u,hym]⟩
  have hcl : (0 : Plane) ∈ closure (Ω : Set Plane) := by
    apply disk.isOpen.closure_inter
    rw [closure_ball y hp.ne']
    exact ⟨by simp, center_mem⟩
  obtain ⟨w,hw,hw'⟩ := mem_closure_iff.mp hcl _ isOpen_ball (mem_ball_self hr)
  have hw0 := hsr hw (hΩ hw').2
  have hw1 := he w hw'
  unfold v u at hw1
  linarith [show G z ≤ G x from hmin hxk]

attribute [local instance] Matrix.seminormedAddCommGroup

theorem hopf_slope (g : MetricData) {G : Scalar} (hs : ContDiffOn ℝ ∞ G punctured)
    (ht : Tendsto G (𝓝[≠] 0) atTop) (hb : ∀ x ∈ sphere (0 : Plane) 1, G x = 0)
    (hl : ∀ x ∈ disk, x ≠ 0 → L g G x = 0)
    (z : Plane) (hz : z ∈ sphere (0 : Plane) 1) :
    HopfConclusion (fun x => 0 - G x) z z := by
  obtain ⟨q,r,hr,hsub,hcap,hzq,hν⟩ :=
    P201.Elliptic.exists_smaller_tangent_ball zero_lt_one zero_lt_one hz
  let Ω : Domain 2 := ⟨ball q r,isOpen_ball⟩
  have hΩ : (Ω : Set Plane) ⊆ D := hsub.trans disk_subset
  have hk : closure (Ω : Set Plane) ⊆ punctured := by
    intro x hx
    have hd : x ∈ D := closure_minimal hΩ isClosed_closedBall hx
    refine ⟨hd,?_⟩
    change x ≠ 0
    rintro rfl
    have he : (0 : Plane) ∈ closedBall q r := by
      rwa [← closure_ball q hr.ne']
    exact (mem_ball.mp (hcap he)).ne ((dist_comm _ _).trans (mem_sphere.mp hz))
  have hh : (Ω : Set Plane) ⊆ punctured := subset_closure.trans hk
  have hcoeff : LocalHopfCoefficients Ω g.a (drift g) 0 q z r := by
    obtain ⟨ha,hb',hc,hsy,k,hk',he⟩ := elliptic g Ω hΩ
    have hD : IsCompact D := isCompact_closedBall _ _
    have hA : ContinuousOn g.a D := continuousOn_pi.mpr fun i => continuousOn_pi.mpr
      fun j => (g.smooth i j).continuousOn
    have hB : ContinuousOn (drift g) D :=
      (PiLp.continuous_toLp 2 (fun _ : I => ℝ)).comp_continuousOn
        (continuousOn_pi.mpr fun i => (drift_smooth g i).continuousOn)
    obtain ⟨A,hA'⟩ := hD.exists_bound_of_continuousOn hA
    obtain ⟨B,hB'⟩ := hD.exists_bound_of_continuousOn hB
    refine ⟨ha,hb',hc,1,max 0 (max A B),k,zero_lt_one,le_max_left _ _,hk',?_⟩
    intro x hx
    refine ⟨hsy x hx.1,he x hx.1,fun i j => ?_,fun i => ?_,by simp⟩
    · exact (Matrix.norm_entry_le_entrywise_sup_norm (g.a x)).trans
        ((hA' x (hΩ hx.1)).trans ((le_max_left _ _).trans (le_max_right _ _)))
    · exact (PiLp.norm_apply_le (drift g x) i).trans
        ((hB' x (hΩ hx.1)).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have H : HopfHypotheses Ω g.a (drift g) 0 (fun x => 0 - G x) q z r := by
    refine ⟨hr,Subset.rfl,?_,hzq,hcoeff,fun _ _ => le_rfl,
      (contDiffOn_const.sub (hs.mono hh)).of_le (by simp),
      continuousOn_const.sub (hs.continuousOn.mono hk),?_,?_⟩
    · change z ∈ frontier (ball q r)
      rwa [frontier_ball q hr.ne']
    · intro x hx
      rw [P201.Elliptic.nondivergenceOperator_const_sub, ← L_eq g (hsub hx),
        hl x (hsub hx) (hh hx).2]
      simp
    · intro x hx
      rw [hb z hz]
      exact sub_lt_sub_left (positive g hs ht hb hl x (hsub hx) (hh hx).2) _
  have h := P201.Elliptic.hopf_of_sign H (.inr fun _ _ => rfl)
  rw [hν,show outwardRadial 0 z 1 = z by simp [outwardRadial]] at h
  exact h

theorem outward_negative (g : MetricData) {G : Scalar} (hs : ContDiffOn ℝ ∞ G punctured)
    (ht : Tendsto G (𝓝[≠] 0) atTop) (hb : ∀ x ∈ sphere (0 : Plane) 1, G x = 0)
    (hl : ∀ x ∈ disk, x ≠ 0 → L g G x = 0)
    (z : Plane) (hz : z ∈ sphere (0 : Plane) 1) : fderivWithin ℝ G D z z < 0 := by
  have hn : z ≠ 0 := by
    intro he
    simp [he] at hz
  have hd := (hs.differentiableOn (by simp) z ⟨sphere_subset_closedBall hz,hn⟩).hasFDerivWithinAt
  unfold punctured at hd
  rw [fderivWithin_inter (isClosed_singleton.isOpen_compl.mem_nhds hn)] at hd
  let f : ℝ → Plane := fun t => z - t • z
  have hf : HasDerivAt f (-z) 0 := by
    simpa [f] using ((hasDerivAt_id' (0:ℝ)).smul_const z).const_sub z
  have hm : MapsTo f (Ioo 0 1) punctured := by
    intro t ht'
    have h := P201.Elliptic.inward_segment_mem_ball zero_lt_one hz ht'.1 ht'.2
    rw [show outwardRadial 0 z 1 = z by simp [outwardRadial]] at h
    refine ⟨disk_subset h,?_⟩
    change z - t • z ≠ 0
    rw [show z - t • z = (1 - t) • z by rw [sub_smul,one_smul]]
    exact smul_ne_zero (sub_pos.mpr ht'.2).ne' hn
  have h := hd.comp_hasDerivWithinAt_of_eq 0 hf.hasDerivWithinAt hm (by simp [f])
  have h' := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0:ℝ) ∉ Ioo 0 1)).mp h
  rw [nhdsWithin_Ioo_eq_nhdsGT zero_lt_one,map_neg] at h'
  apply neg_pos.mp
  apply (hopf_slope g hs ht hb hl z hz).2
  refine h'.congr ?_
  intro t
  simp [slope_def_field, boundaryQuotient,f,div_eq_mul_inv,mul_comm] <;> ring_nf <;> simp


/-- Integrate a smooth form after removal of the angular singularity.
Checking closedness in the punctured interior suffices. -/
theorem primitive (form : Plane → Plane →L[ℝ] ℝ) (hs : ContDiffOn ℝ ∞ form D)
    (hc : ∀ x ∈ disk, x ≠ 0 → ∀ v w, fderiv ℝ form x v w = fderiv ℝ form x w v) :
    ∃ b : Scalar, ContDiffOn ℝ ∞ b D ∧ ∀ x ∈ D, fderivWithin ℝ b D x = form x := by
  have hd := (hs.fderivWithin uniqueD (by simp : ∞ + 1 ≤ ∞))
  have h (v w : Plane) : EqOn (fun x => fderivWithin ℝ form D x v w)
      (fun x => fderivWithin ℝ form D x w v) D := by
    have h₁ : EqOn (fun x => fderivWithin ℝ form D x v w)
        (fun x => fderivWithin ℝ form D x w v) ((disk : Set Plane) ∩ {0}ᶜ) := by
      intro x hx
      dsimp only
      rw [fderivWithin_of_mem_nhds (mem_of_superset (disk.isOpen.mem_nhds hx.1) disk_subset)]
      exact hc x hx.1 hx.2 v w
    have h₂ : (disk : Set Plane) ⊆ closure ((disk : Set Plane) ∩ {0}ᶜ) := by
      rw [inter_comm]
      intro x hx
      apply disk.isOpen.closure_inter
      simp [hx]
    have ht (a b : Plane) : ContinuousOn (fun x => fderivWithin ℝ form D x a b) D :=
      ((hd.clm_apply contDiffOn_const).clm_apply contDiffOn_const).continuousOn
    exact h₁.of_subset_closure (ht v w) (ht w v) (inter_subset_left.trans disk_subset)
      (disk_closure ▸ closure_minimal h₂ isClosed_closure)
  obtain ⟨b,hb⟩ := (convex_closedBall (0 : Plane) 1
    ).exists_forall_hasFDerivWithinAt_of_fderivWithin_symmetric
      (hs.differentiableOn (by simp)) (fun x hx v _ w _ => h v w hx)
  have he : EqOn (fderivWithin ℝ b D) form D :=
    fun x hx => (hb x hx).fderivWithin (uniqueD x hx)
  exact ⟨b,(contDiffOn_infty_iff_fderivWithin uniqueD).mpr
    ⟨fun x hx => (hb x hx).differentiableWithinAt,hs.congr he⟩,he⟩

/-- Compress the disk into a chart without altering the germ at its center. -/
lemma compress (h0 : 0 ∈ e.source) :
    ∃ k : Plane → Plane, ContDiff ℝ ∞ k ∧ MapsTo k D e.source ∧
      k =ᶠ[𝓝 0] id ∧ ∀ x, x ≠ 0 → k x ≠ 0 := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds h0)
  let t := min (r/2) (1/2)
  have ht : 0 < t := by unfold t; positivity
  have htr : t < r := (min_le_left _ _).trans_lt (by linarith)
  have ht1 : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let c : ContDiffBump (0 : Plane) := ⟨t/2,t,by linarith,by linarith⟩
  let s : Scalar := fun x => t + (1-t) * c x
  have hp (x : Plane) : 0 < s x :=
    add_pos_of_pos_of_nonneg ht (mul_nonneg (sub_nonneg.mpr ht1.le) c.nonneg)
  refine ⟨fun x => s x • x,
    (contDiff_const.add (contDiff_const.mul c.contDiff)).smul contDiff_id,?_,?_,
    fun x hx => smul_ne_zero (hp x).ne' hx⟩
  · intro x hx
    apply hs
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hp x)]
    by_cases h : ‖x‖ < t
    · have hu : s x ≤ 1 := by
        unfold s
        nlinarith [show c x ≤ 1 from c.le_one]
      exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans_lt (h.trans htr)
    · have hz : c x = 0 := c.zero_of_le_dist (by rw [dist_zero_right]; exact le_of_not_gt h)
      simp only [s,hz,mul_zero,add_zero]
      exact (mul_le_of_le_one_right ht.le (mem_closedBall_zero_iff.mp hx)).trans_lt htr
  · filter_upwards [c.eventuallyEq_one] with x hx
    simp [s, show c x = 1 from hx]

lemma extend_chart (h0 : 0 ∈ e.source) (he : e 0 = 0)
    (hs : ContDiffOn ℝ ∞ e e.source) :
    ∃ a b : Scalar, ContDiffOn ℝ ∞ a D ∧ ContDiffOn ℝ ∞ b D ∧
      a =ᶠ[𝓝 0] (fun x => e x 0) ∧ b =ᶠ[𝓝 0] (fun x => e x 1) ∧
      ∀ x ∈ punctured, 0 < R a b x := by
  obtain ⟨k,hk,hm,hi,hn⟩ := compress h0
  have hd := contDiffOn_pi.mp (hs.comp hk.contDiffOn hm)
  refine ⟨_,_,hd 0,hd 1,?_,?_,?_⟩
  · filter_upwards [hi] with x hx
    simp [hx]
  · filter_upwards [hi] with x hx
    simp [hx]
  · intro x hx
    simpa [R,radiusSq,pow_two] using radiusSq_pos h0 he (hm hx.1) (hn x hx.2)

lemma primitive_flux (W : I → Scalar) (hs : ∀ i, ContDiffOn ℝ ∞ (W i) D)
    (hd : ∀ x ∈ disk, x ≠ 0 → d 0 (W 0) x + d 1 (W 1) x = 0) :
    ∃ V : Scalar, ContDiffOn ℝ ∞ V D ∧ ∀ x ∈ D,
      d 0 V x = -W 1 x ∧ d 1 V x = W 0 x := by
  let B (x : Plane) : Plane →L[ℝ] ℝ :=
    W 0 x • EuclideanSpace.proj 1 - W 1 x • EuclideanSpace.proj 0
  have hB : ContDiffOn ℝ ∞ B D :=
    ((hs 0).smul contDiffOn_const).sub ((hs 1).smul contDiffOn_const)
  have hc (x : Plane) (hx : x ∈ disk) (hn : x ≠ 0) (v w : Plane) :
      fderiv ℝ B x v w = fderiv ℝ B x w v := by
    have he (i : I) (z : Plane) : fderiv ℝ (W i) x z =
        z 0 * d 0 (W i) x + z 1 * d 1 (W i) x := by
      rw [P201.Elliptic.BallSchauderSolvability.HolderComposition.clm_apply_eq_sum_coordinates, Fin.sum_univ_two]
      simp [d_interior hx, firstPartial, mul_comm]
    have ha (i : I) := IntSmooth.da ((hs i).mono disk_subset) hx
    unfold B
    rw [fderiv_fun_sub ((ha 0).smul_const (EuclideanSpace.proj (𝕜 := ℝ) (ι := I) 1))
      ((ha 1).smul_const (EuclideanSpace.proj (𝕜 := ℝ) (ι := I) 0)),
      fderiv_smul_const (ha 0), fderiv_smul_const (ha 1)]
    simp only [sub_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
      (show ∀ (i : I) (u : Plane), EuclideanSpace.proj (𝕜 := ℝ) i u = u i from fun _ _ => rfl), he]
    linear_combination (v 0 * w 1 - v 1 * w 0) * hd x hx hn
  obtain ⟨V,hV,h⟩ := primitive B hB hc
  refine ⟨V,hV,fun x hx => ?_⟩
  unfold d ConstantSchauder.firstPartialWithin
  rw [h x hx]
  have hb (v : Plane) : B x v = W 0 x * v 1 - W 1 x * v 0 := rfl
  simp [hb,coordinate,P102.U4.coordinateVector]

def logPole (a b : Scalar) : Scalar := fun y => Real.log (R a b y) * (-1/2)

def angular (a b : Scalar) : I → Scalar :=
  ![fun y => (b y * d 1 a y - a y * d 1 b y) / R a b y,
    fun y => (a y * d 0 b y - b y * d 0 a y) / R a b y]

lemma flux_germ (g : MetricData) {f h : Scalar} {x : Plane} (he : f =ᶠ[𝓝 x] h)
    (i : I) : flux g f i x = flux g h i x := by
  unfold flux
  rw [(d_local he 0).eq_of_nhds,(d_local he 1).eq_of_nhds]

lemma flux_reg (g : MetricData) {u : Scalar} (hu : ContDiffOn ℝ ∞ u D) (i : I) :
    ContDiffOn ℝ ∞ (flux g u i) D :=
  ((((density_smooth g).mul (g.smooth i 0)).mul (d_smooth hu 0))).add
    (((density_smooth g).mul (g.smooth i 1)).mul (d_smooth hu 1))

lemma smooth_fill {f u : Scalar} (hf : ContDiffOn ℝ ∞ f punctured) (hu : ContDiffOn ℝ ∞ u D)
    (he : ∀ᶠ x in 𝓝 (0 : Plane), x ≠ 0 → f x = u x) :
    ContDiffOn ℝ ∞ (fun x => if x = 0 then u x else f x) D := by
  intro x hx
  by_cases h : x = 0
  · subst x
    have eq : (fun y => if y = 0 then u y else f y) =ᶠ[𝓝 0] u :=
      he.mono fun y hy => ite_eq_left_iff.mpr hy
    exact ((hu.contDiffAt (closedBall_mem_nhds _ zero_lt_one)).congr_of_eventuallyEq eq).contDiffWithinAt
  · have ht : ContDiffOn ℝ ∞ (fun x => if x = 0 then u x else f x) punctured :=
      hf.congr (fun _ hy => ite_eq_right hy.2)
    exact (ht x ⟨hx,h⟩).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin _ (isClosed_singleton.isOpen_compl.mem_nhds h))

lemma phase_closed (g : MetricData) {a b G : Scalar} {W : I → Scalar}
    (ha : IntSmooth a) (hb : IntSmooth b) (hG : ContDiffOn ℝ ∞ G punctured)
    (hr : ∀ y ∈ punctured, 0 < R a b y)
    (hs : ∀ i, ContDiffOn ℝ ∞ (W i) D)
    (hw : ∀ y ≠ (0 : Plane), ∀ i, W i y = angular a b i y - flux g G i y)
    {x : Plane} (hx : x ∈ disk) (hn : x ≠ 0) (hl : L g G x = 0) :
    d 0 (W 0) x + d 1 (W 1) x = 0 := by
  have near : ∀ᶠ y in 𝓝 x, y ∈ disk ∧ y ≠ 0 :=
    inter_mem (disk.isOpen.mem_nhds hx) (isClosed_singleton.isOpen_compl.mem_nhds hn)
  obtain ⟨f,hf,ef⟩ := extend_local (f := G) (x := x) (by
    filter_upwards [near] with y hy
    exact hG.contDiffAt (inter_mem (mem_of_superset (disk.isOpen.mem_nhds hy.1) disk_subset)
      (isClosed_singleton.isOpen_compl.mem_nhds hy.2)))
  let Z (i : I) : Scalar := fun y => W i y + flux g f i y
  have hz (i : I) : IntSmooth (Z i) := ((hs i).mono disk_subset).add (flux_smooth g hf i)
  have he (i : I) : (fun y => R a b y * Z i y) =ᶠ[𝓝 x]
      fun y => R a b y * angular a b i y := by
    filter_upwards [near,eventually_eventually_nhds.mpr ef] with y hy hfy
    unfold Z
    rw [hw y hy.2, flux_germ g hfy,sub_add_cancel]
  have h := angular_div ha hb hz hx (hr x ⟨disk_subset hx,hn⟩).ne' (by
    filter_upwards [he 0,near] with y hy hm
    rw [hy]
    exact mul_div_cancel₀ _ (hr y ⟨disk_subset hm.1,hm.2⟩).ne') (by
    filter_upwards [he 1,near] with y hy hm
    rw [hy]
    exact mul_div_cancel₀ _ (hr y ⟨disk_subset hm.1,hm.2⟩).ne')
  unfold Z at h
  rw [d_add hx ((hs 0).mono disk_subset) (flux_smooth g hf 0),
    d_add hx ((hs 1).mono disk_subset) (flux_smooth g hf 1)] at h
  have ht := divergence_flux g hf hx
  rw [L_local g ef,hl,mul_zero] at ht
  linarith

/-- Subtract the angular differential of a single zero before integrating.
The remainder agrees with the conjugate differential of u near the pole. -/
theorem integrate_phase (g : MetricData) {a b G u : Scalar}
    (ha : ContDiffOn ℝ ∞ a D) (hb : ContDiffOn ℝ ∞ b D)
    (hr : ∀ y ∈ punctured, 0 < R a b y)
    (hg : ContDiffOn ℝ ∞ G punctured) (hu : ContDiffOn ℝ ∞ u D)
    (he : G =ᶠ[𝓝 0] logPole a b - u)
    (hc : ∀ᶠ y in 𝓝 (0 : Plane), CR g a b y)
    (hl : ∀ x ∈ disk, x ≠ 0 → L g G x = 0) :
    ∃ U V : Scalar, ContDiffOn ℝ ∞ U D ∧ ContDiffOn ℝ ∞ V D ∧
      U = logPole a b - G ∧ ∀ x ∈ punctured,
      d 0 V x = flux g G 1 x - angular a b 1 x ∧
      d 1 V x = angular a b 0 x - flux g G 0 x := by
  let W (i : I) : Scalar := fun x =>
    if x = 0 then flux g u i x else angular a b i x - flux g G i x
  have hw (x : Plane) (hx : x ≠ 0) (i : I) :
      W i x = angular a b i x - flux g G i x := ite_eq_right hx
  have hR : ContDiffOn ℝ ∞ (R a b) punctured :=
    ((ha.mul ha).add (hb.mul hb)).mono inter_subset_left
  have hU : ContDiffOn ℝ ∞ (logPole a b - G) D := by
    have h : logPole a b - G =ᶠ[𝓝 0] u := by
      filter_upwards [he] with y hy
      simp [hy]
    have hp : ContDiffOn ℝ ∞ (logPole a b - G) punctured :=
      ((hR.log fun y hy => (hr y hy).ne').mul contDiffOn_const).sub hg
    intro x hx
    by_cases hn : x = 0
    · subst x
      exact ((hu.contDiffAt (closedBall_mem_nhds _ zero_lt_one)).congr_of_eventuallyEq h).contDiffWithinAt
    exact (hp x ⟨hx,hn⟩).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin _ (isClosed_singleton.isOpen_compl.mem_nhds hn))
  have hang (i : I) : ContDiffOn ℝ ∞ (angular a b i) punctured := by
    have h₀ := (hb.mul (d_smooth ha 1)).sub (ha.mul (d_smooth hb 1))
    have h₁ := (ha.mul (d_smooth hb 0)).sub (hb.mul (d_smooth ha 0))
    fin_cases i
    · exact (h₀.mono inter_subset_left).div hR (fun y hy => (hr y hy).ne')
    · exact (h₁.mono inter_subset_left).div hR (fun y hy => (hr y hy).ne')
  have hs (i : I) : ContDiffOn ℝ ∞ (W i) D := by
    have hF : ContDiffOn ℝ ∞ (flux g G i) punctured := by
      have hA (j : I) := ((density_smooth g).mul (g.smooth i j)).mono
        (show punctured ⊆ D from inter_subset_left)
      exact ((hA 0).mul (punctured_d hg 0)).add ((hA 1).mul (punctured_d hg 1))
    refine smooth_fill ((hang i).sub hF) (flux_reg g hu i) ?_
    filter_upwards [disk.isOpen.mem_nhds center_mem, hc, eventually_eventually_nhds.mpr he]
      with x hx hcx hex hn
    have hn' := (hr x ⟨disk_subset hx,hn⟩).ne'
    have hp := pole_flux (p := logPole a b) (ha.mono disk_subset) (hb.mono disk_subset)
      hx hn' (EventuallyEq.refl _ _) hcx
    have hA : angular a b i x = flux g (logPole a b) i x := by
      fin_cases i
      · exact (div_eq_iff hn').mpr (hp.1.symm.trans (mul_comm _ _))
      · exact (div_eq_iff hn').mpr (hp.2.symm.trans (mul_comm _ _))
    have hdiff (j : I) : d j G x = d j (logPole a b) x - d j u x := by
      rw [(d_local hex j).eq_of_nhds, d_interior hx, d_interior hx, d_interior hx]
      have hnear : punctured ∈ 𝓝 x :=
        inter_mem (mem_of_superset (disk.isOpen.mem_nhds hx) disk_subset)
          (isClosed_singleton.isOpen_compl.mem_nhds hn)
      have hP : ContDiffAt ℝ ∞ (logPole a b) x :=
        ((hR.contDiffAt hnear).log hn').mul contDiffAt_const
      unfold firstPartial
      rw [fderiv_sub (hP.differentiableAt (by simp)) (IntSmooth.da (hu.mono disk_subset) hx)]
      rfl
    rw [hA]
    simp only [flux, hdiff]
    ring
  obtain ⟨V,hV,hv⟩ := primitive_flux W hs fun x hx hn =>
    phase_closed g (ha.mono disk_subset) (hb.mono disk_subset) hg hr hs hw hx hn (hl x hx hn)
  refine ⟨_,V,hU,hV,rfl,fun x hx => ?_⟩
  rw [(hv x hx.1).1,(hv x hx.1).2,hw x hx.2,hw x hx.2,neg_sub]
  exact ⟨rfl,rfl⟩

def realPart (a b U V : Scalar) : Scalar := fun x =>
  Real.exp (U x) * (a x * Real.cos (V x) - b x * Real.sin (V x))

def imagPart (a b U V : Scalar) : Scalar := fun x =>
  Real.exp (U x) * (a x * Real.sin (V x) + b x * Real.cos (V x))

lemma parts_R (a b U V : Scalar) (x : Plane) :
    R (realPart a b U V) (imagPart a b U V) x = Real.exp (2 * U x) * R a b x := by
  unfold R realPart imagPart
  rw [two_mul, Real.exp_add]
  linear_combination Real.exp (U x)^2 * (a x ^ 2 + b x ^ 2) * Real.sin_sq_add_cos_sq (V x)

lemma parts_modulus {a b G : Scalar} {x : Plane} (hr : 0 < R a b x) (V : Scalar) :
    R (realPart a b (logPole a b - G) V) (imagPart a b (logPole a b - G) V) x =
      Real.exp (-2 * G x) := by
  rw [parts_R,Pi.sub_apply,show 2 * (logPole a b x - G x) = -2 * G x - Real.log (R a b x)
    by unfold logPole; ring, Real.exp_sub,Real.exp_log hr,div_mul_cancel₀ _ hr.ne']

lemma parts_d {a b U V : Scalar} (ha : IntSmooth a) (hb : IntSmooth b)
    (hu : IntSmooth U) (hv : IntSmooth V) {x : Plane} (hx : x ∈ disk) (i : I) :
    let X := realPart a b U V
    let Y := imagPart a b U V
    let c := Real.exp (U x) * Real.cos (V x)
    let s := Real.exp (U x) * Real.sin (V x)
    d i X x = X x * d i U x - Y x * d i V x + c * d i a x - s * d i b x ∧
    d i Y x = Y x * d i U x + X x * d i V x + s * d i a x + c * d i b x := by
  have h₁ : d i (fun y => Real.exp (U y)) x = Real.exp (U x) * d i U x := by
    simp only [d_interior hx,firstPartial,(hu.da hx).hasFDerivAt.exp.fderiv,smul_apply,smul_eq_mul]
  have h₂ : d i (fun y => Real.cos (V y)) x = -Real.sin (V x) * d i V x := by
    simp only [d_interior hx,firstPartial,(hv.da hx).hasFDerivAt.cos.fderiv,smul_apply,smul_eq_mul]
  have h₃ : d i (fun y => Real.sin (V y)) x = Real.cos (V x) * d i V x := by
    simp only [d_interior hx,firstPartial,(hv.da hx).hasFDerivAt.sin.fderiv,smul_apply,smul_eq_mul]
  dsimp only
  unfold realPart imagPart
  rw [d_mul hx hu.exp ((ha.mul hv.cos).sub (hb.mul hv.sin)),
      d_mul hx hu.exp ((ha.mul hv.sin).add (hb.mul hv.cos)),
      d_sub hx (ha.mul hv.cos) (hb.mul hv.sin),d_add hx (ha.mul hv.sin) (hb.mul hv.cos),
      d_mul hx ha hv.cos,d_mul hx hb hv.sin,d_mul hx ha hv.sin,d_mul hx hb hv.cos,h₁,h₂,h₃]
  constructor <;> ring

def turn (g : MetricData) (G : Scalar) : I → Scalar := ![flux g G 1, -flux g G 0]

lemma radial_d {a b G : Scalar} (ha : IntSmooth a) (hb : IntSmooth b)
    (hg : ContDiffOn ℝ ∞ G punctured) {x : Plane} (hx : x ∈ disk) (hn : x ≠ 0)
    (hr : R a b x ≠ 0) (i : I) :
    d i (logPole a b - G) x =
      -(a x * d i a x + b x * d i b x) / R a b x - d i G x := by
  have hs : IntSmooth (R a b) := (ha.mul ha).add (hb.mul hb)
  have hP := (((hs.da hx).hasFDerivAt.log hr).mul_const (-1/2))
  have hnear : punctured ∈ 𝓝 x :=
    inter_mem (mem_of_superset (disk.isOpen.mem_nhds hx) disk_subset)
      (isClosed_singleton.isOpen_compl.mem_nhds hn)
  have hG := (hg.contDiffAt hnear).differentiableAt (by simp)
  rw [← show d i (R a b) x / 2 = a x * d i a x + b x * d i b x by rw [dR ha hb hx]; ring]
  unfold logPole
  simp only [d_interior hx, firstPartial, fderiv_sub hP.differentiableAt hG, hP.fderiv,
    sub_apply,smul_apply,smul_eq_mul]
  ring

lemma phase_d {a b G V : Scalar} {g : MetricData} {x : Plane}
    (hv : d 0 V x = flux g G 1 x - angular a b 1 x ∧
      d 1 V x = angular a b 0 x - flux g G 0 x) (i : I) :
    d i V x = turn g G i x - (a x * d i b x - b x * d i a x) / R a b x := by
  fin_cases i
  · exact hv.1
  · refine hv.2.trans ?_
    change (b x * d 1 a x - a x * d 1 b x) / R a b x - flux g G 0 x =
      -flux g G 0 x - (a x * d 1 b x - b x * d 1 a x) / R a b x
    ring

def PolarDeriv (g : MetricData) (G X Y : Scalar) (x : Plane) : Prop :=
  ∀ i, d i X x = -(X x * d i G x) - Y x * turn g G i x ∧
       d i Y x = -(Y x * d i G x) + X x * turn g G i x

set_option maxHeartbeats 800000 in
lemma polar_deriv {g : MetricData} {a b G V : Scalar}
    (ha : IntSmooth a) (hb : IntSmooth b) (hg : ContDiffOn ℝ ∞ G punctured)
    (hu : IntSmooth (logPole a b - G)) (hv : IntSmooth V)
    {x : Plane} (hx : x ∈ disk) (hn : x ≠ 0) (hr : R a b x ≠ 0)
    (hd : d 0 V x = flux g G 1 x - angular a b 1 x ∧
      d 1 V x = angular a b 0 x - flux g G 0 x) :
    PolarDeriv g G (realPart a b (logPole a b - G) V) (imagPart a b (logPole a b - G) V) x := by
  intro i
  obtain ⟨h₁,h₂⟩ := parts_d ha hb hu hv hx i
  rw [h₁,h₂,radial_d ha hb hg hx hn hr,phase_d hd]
  unfold realPart imagPart
  constructor <;> field_simp <;> unfold R <;> ring

set_option maxHeartbeats 800000 in
lemma PolarDeriv.cr {g : MetricData} {G X Y : Scalar} {x : Plane}
    (hx : x ∈ disk) (hd : PolarDeriv g G X Y x) : CR g X Y x := by
  have hp := (g.positive x (disk_subset hx)).det_pos
  have hs : g.a x 1 0 = g.a x 0 1 := by
    simpa using (g.positive x (disk_subset hx)).isHermitian.apply 0 1
  have ht : density g x ^ 2 * (g.a x 0 0 * g.a x 1 1 - g.a x 0 1 * g.a x 0 1) = 1 := by
    rw [← hs, show g.a x 1 0 * g.a x 1 0 = g.a x 0 1 * g.a x 1 0 by rw [hs],
      ← Matrix.det_fin_two, density, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  unfold CR flux
  rw [(hd 0).1,(hd 1).1,(hd 0).2,(hd 1).2]
  simp [turn,flux,A,hs]
  constructor
  · linear_combination Y x * d 0 G x * ht
  · linear_combination Y x * d 1 G x * ht

lemma dense_punctured : D ⊆ closure ((disk : Set Plane) ∩ {0}ᶜ) := by
  rw [← disk_closure, inter_comm]
  apply closure_minimal _ isClosed_closure
  intro x hx
  apply disk.isOpen.closure_inter
  simp [hx]

lemma cr_closure (g : MetricData) {X Y : Scalar} (hX : ContDiffOn ℝ ∞ X D)
    (hY : ContDiffOn ℝ ∞ Y D) (hc : ∀ x ∈ disk, x ≠ 0 → CR g X Y x) :
    ∀ x ∈ D, CR g X Y x := by
  have he : EqOn (d 0 Y) (-flux g X 1) ((disk : Set Plane) ∩ {0}ᶜ) :=
    fun x hx => (hc x hx.1 hx.2).1
  have hf : EqOn (d 1 Y) (flux g X 0) ((disk : Set Plane) ∩ {0}ᶜ) :=
    fun x hx => (hc x hx.1 hx.2).2
  intro x hx
  exact ⟨he.of_subset_closure (d_smooth hY 0).continuousOn (flux_reg g hX 1).continuousOn.neg
      (inter_subset_left.trans disk_subset) dense_punctured hx,
    hf.of_subset_closure (d_smooth hY 1).continuousOn (flux_reg g hX 0).continuousOn
      (inter_subset_left.trans disk_subset) dense_punctured hx⟩

lemma simple_parts {a b U V : Scalar} (ha : IntSmooth a) (hb : IntSmooth b)
    (hu : IntSmooth U) (hv : IntSmooth V) (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (hne : d 0 a 0 ≠ 0 ∨ d 0 b 0 ≠ 0) :
    d 0 (realPart a b U V) 0 ≠ 0 ∨ d 0 (imagPart a b U V) 0 ≠ 0 := by
  obtain ⟨h₁,h₂⟩ := parts_d ha hb hu hv center_mem 0
  have hx : realPart a b U V 0 = 0 := by simp [realPart,ha0,hb0]
  have hy : imagPart a b U V 0 = 0 := by simp [imagPart,ha0,hb0]
  rw [hx,hy] at h₁ h₂
  by_contra! h
  rw [h.1] at h₁
  rw [h.2] at h₂
  have he := Real.sin_sq_add_cos_sq (V 0)
  rcases hne with hn | hn
  · apply (mul_ne_zero (Real.exp_pos (U 0)).ne' hn)
    linear_combination -Real.cos (V 0) * h₁ - Real.sin (V 0) * h₂ -
      Real.exp (U 0) * d 0 a 0 * he
  · apply (mul_ne_zero (Real.exp_pos (U 0)).ne' hn)
    linear_combination Real.sin (V 0) * h₁ - Real.cos (V 0) * h₂ -
      Real.exp (U 0) * d 0 b 0 * he

lemma chart_nonzero {a b : Scalar}
    (ea : a =ᶠ[𝓝 0] (fun x => e x 0)) (eb : b =ᶠ[𝓝 0] (fun x => e x 1))
    (hT : ∃ T : Plane ≃L[ℝ] Flat, HasFDerivAt e (T : Plane →L[ℝ] Flat) 0) :
    d 0 a 0 ≠ 0 ∨ d 0 b 0 ≠ 0 := by
  obtain ⟨T,ht⟩ := hT
  have hd (i : I) : d 0 (fun x => e x i) 0 = T (coordinate 2 0) i := by
    let pr : Flat →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hp : HasFDerivAt (fun x => e x i) (pr.comp (T : Plane →L[ℝ] Flat)) 0 :=
      pr.hasFDerivAt.comp 0 ht
    rw [d_interior center_mem,firstPartial,hp.fderiv]
    rfl
  rw [(d_local ea 0).eq_of_nhds,(d_local eb 0).eq_of_nhds,hd,hd]
  by_contra! h
  have h0 : T (coordinate 2 0) = 0 := by
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  have hc := T.injective (h0.trans (map_zero T).symm)
  have := congrArg (fun v : Plane => v 0) hc
  simp [coordinate,P102.U4.coordinateVector] at this

/-- A smooth pair of conjugate functions with exactly one simple common zero. -/
structure DiskPair (g : MetricData) (X Y : Scalar) : Prop where
  smoothX : ContDiffOn ℝ ∞ X D
  smoothY : ContDiffOn ℝ ∞ Y D
  cr : ∀ x ∈ D, CR g X Y x
  zeroX : X 0 = 0
  zeroY : Y 0 = 0
  simple : d 0 X 0 ≠ 0 ∨ d 0 Y 0 ≠ 0
  interior : ∀ x ∈ disk, R X Y x < 1
  only : ∀ x ∈ punctured, 0 < R X Y x
  boundary : ∀ x ∈ sphere (0 : Plane) 1, R X Y x = 1
  normal : ∀ x ∈ sphere (0 : Plane) 1, 0 < fderivWithin ℝ (R X Y) D x x

lemma boundary_radial {G X Y : Scalar} (hg : ContDiffOn ℝ ∞ G punctured)
    (hm : ∀ x ∈ punctured, R X Y x = Real.exp (-2 * G x))
    {x : Plane} (hx : x ∈ sphere (0 : Plane) 1) (hd : fderivWithin ℝ G D x x < 0) :
    0 < fderivWithin ℝ (R X Y) D x x := by
  have hn : x ≠ 0 := by intro he; simp [he] at hx
  have ho : IsOpen ({0} : Set Plane)ᶜ := isClosed_singleton.isOpen_compl
  have hp : x ∈ punctured := ⟨sphere_subset_closedBall hx,hn⟩
  have h₁ := (hg.differentiableOn (by simp) x hp).hasFDerivWithinAt
  have h₂ := (h₁.const_mul (-2)).exp
  have h₃ := h₂.congr hm (hm x hp)
  have he := h₃.fderivWithin ((uniqueD.inter ho) x hp)
  unfold punctured at he
  rw [fderivWithin_inter (ho.mem_nhds hn),fderivWithin_inter (ho.mem_nhds hn)] at he
  rw [he]
  simp only [smul_apply,smul_eq_mul]
  exact mul_pos (Real.exp_pos _) (mul_pos_of_neg_of_neg (by norm_num) hd)

theorem disk_pair (g : MetricData) : ∃ X Y, DiskPair g X Y := by
  obtain ⟨E,G,u,h0,he,hs,hT,hc,hG,hu,heu,ht,hbdy,hl⟩ := green g
  obtain ⟨a,b,ha,hb,ea,eb,hr⟩ := extend_chart h0 he hs
  have he' : G =ᶠ[𝓝 0] logPole a b - u := by
    filter_upwards [ea,eb,heu] with x hax hbx hx
    simp only [hx,Pi.sub_apply,logPole,pole,R,radiusSq,pow_two,hax,hbx]
  have hc' : ∀ᶠ x in 𝓝 (0 : Plane), CR g a b x := by
    filter_upwards [E.open_source.mem_nhds h0,d_local ea 0,d_local ea 1,d_local eb 0,d_local eb 1]
      with x hx ha₀ ha₁ hb₀ hb₁
    unfold CR flux
    rw [ha₀,ha₁,hb₀,hb₁]
    exact hc x hx
  obtain ⟨U,V,hU,hV,rfl,hv⟩ := integrate_phase g ha hb hr hG hu he' hc' hl
  let X := realPart a b (logPole a b - G) V
  let Y := imagPart a b (logPole a b - G) V
  have hX : ContDiffOn ℝ ∞ X D := hU.exp.mul ((ha.mul hV.cos).sub (hb.mul hV.sin))
  have hY : ContDiffOn ℝ ∞ Y D := hU.exp.mul ((ha.mul hV.sin).add (hb.mul hV.cos))
  have ha0 : a 0 = 0 := by simpa [he] using ea.eq_of_nhds
  have hb0 : b 0 = 0 := by simpa [he] using eb.eq_of_nhds
  have hx0 : X 0 = 0 := by simp [X,realPart,ha0,hb0]
  have hy0 : Y 0 = 0 := by simp [Y,imagPart,ha0,hb0]
  have hm (x : Plane) (hx : x ∈ punctured) : R X Y x = Real.exp (-2 * G x) :=
    parts_modulus (hr x hx) V
  refine ⟨X,Y,hX,hY,cr_closure g hX hY ?_,hx0,hy0,?_,?_,?_,?_,?_⟩
  · intro x hx hn
    have hp : x ∈ punctured := ⟨disk_subset hx,hn⟩
    exact (polar_deriv (ha.mono disk_subset) (hb.mono disk_subset) hG
      (hU.mono disk_subset) (hV.mono disk_subset) hx hn (hr x hp).ne' (hv x hp)).cr hx
  · exact simple_parts (ha.mono disk_subset) (hb.mono disk_subset) (hU.mono disk_subset)
      (hV.mono disk_subset) ha0 hb0 (chart_nonzero ea eb hT)
  · intro x hx
    by_cases hn : x = 0
    · simp [hn,R,hx0,hy0]
    rw [hm x ⟨disk_subset hx,hn⟩,Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (by norm_num) (positive g hG ht hbdy hl x hx hn)
  · intro x hx
    rw [hm x hx]
    exact Real.exp_pos _
  · intro x hx
    have hn : x ≠ 0 := by intro he'; simp [he'] at hx
    rw [hm x ⟨sphere_subset_closedBall hx,hn⟩,hbdy x hx,mul_zero,Real.exp_zero]
  · exact fun x hx => boundary_radial hG hm hx (outward_negative g hG ht hbdy hl x hx)

section Inverse
variable {F : Plane → Plane}

lemma inverse_field (hs : ContDiffOn ℝ ∞ F D)
    (hi : ∀ x ∈ D, (fderivWithin ℝ F D x).IsInvertible) :
    ContDiffOn ℝ ∞ (fun x => (fderivWithin ℝ F D x).inverse) D := by
  have hd := hs.fderivWithin uniqueD (by simp : ∞ + 1 ≤ ∞)
  intro x hx
  exact (hi x hx).contDiffAt_map_inverse.comp_contDiffWithinAt x (hd x hx)

lemma interior_inverse_derivative (hs : ContDiffOn ℝ ∞ F D)
    (hi : ∀ x ∈ D, (fderivWithin ℝ F D x).IsInvertible)
    {P : Plane → Plane} (hm : MapsTo P (disk : Set Plane) disk)
    (hP : InvOn P F (disk : Set Plane) disk)
    (x : Plane) (hx : x ∈ disk) :
    HasFDerivWithinAt P (fderivWithin ℝ F D (P x)).inverse disk x := by
    have hn := disk.isOpen.mem_nhds (hm hx)
    have hn' : D ∈ 𝓝 (P x) := mem_of_superset hn disk_subset
    obtain ⟨T,hT⟩ := hi _ (disk_subset (hm hx))
    rw [fderivWithin_of_mem_nhds hn'] at hT
    have hF : HasFDerivAt F (T : Plane →L[ℝ] Plane) (P x) := by
      rw [hT]
      exact ((hs.contDiffAt hn').differentiableAt (by simp)).hasFDerivAt
    have h := (hs.contDiffAt hn').hasStrictFDerivAt' hF (by simp)
    have hcont : ContinuousAt P x := by
      change Tendsto P (𝓝 x) (𝓝 (P x))
      have he := h.map_nhds_eq_of_equiv
      rw [hP.2 hx] at he
      rw [← he, tendsto_map'_iff]
      exact tendsto_id.congr' (show id =ᶠ[𝓝 (P x)] P ∘ F from
        Filter.eventually_of_mem hn fun y hy => (hP.1 hy).symm)
    have he : ∀ᶠ y in 𝓝 x, F (P y) = y :=
      Filter.eventually_of_mem (disk.isOpen.mem_nhds hx) fun y hy => hP.2 hy
    rw [fderivWithin_of_mem_nhds hn',← hT,ContinuousLinearMap.inverse_equiv]
    exact (HasFDerivAt.of_local_left_inverse hcont hF he).hasFDerivWithinAt

lemma extend_bound (hc : ContinuousOn F D) (C : ℝ) (z : Plane)
    (h : ∀ y ∈ disk, ‖y-z‖ ≤ C * ‖F y - F z‖) :
    ∀ y ∈ D, ‖y-z‖ ≤ C * ‖F y - F z‖ := by
  have hf : ContinuousOn (fun y => ‖y-z‖) (closure (disk : Set Plane)) :=
    (continuous_id.sub continuous_const).norm.continuousOn
  have hg : ContinuousOn (fun y => C * ‖F y - F z‖) (closure (disk : Set Plane)) := by
    rw [disk_closure]
    exact continuousOn_const.mul (hc.sub continuousOn_const).norm
  intro y hy
  exact le_on_closure (f := fun y => ‖y-z‖) (g := fun y => C * ‖F y - F z‖)
    h hf hg (disk_closure.ge hy)

/-- A uniform lower Lipschitz bound in the interior extends to the closed disk.
This avoids choosing extensions of the metric or the map across the circle. -/
lemma inverse_bound (hs : ContDiffOn ℝ ∞ F D)
    (hi : ∀ x ∈ D, (fderivWithin ℝ F D x).IsInvertible)
    (hb : BijOn F (disk : Set Plane) disk) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ D, ∀ y ∈ D, ‖x-y‖ ≤ C * ‖F x - F y‖ := by
  let P := Function.invFunOn F (disk : Set Plane)
  have hm : MapsTo P (disk : Set Plane) disk := hb.surjOn.mapsTo_invFunOn
  have hP : InvOn P F (disk : Set Plane) disk := hb.invOn_invFunOn
  let B := fun x => (fderivWithin ℝ F D x).inverse
  obtain ⟨C,hC⟩ := (show IsCompact D from isCompact_closedBall _ _).exists_bound_of_continuousOn
    (inverse_field hs hi).continuousOn
  have hd := interior_inverse_derivative hs hi hm hP
  have hbound (x : Plane) (hx : x ∈ disk) : ‖B (P x)‖ ≤ C := hC _ (disk_subset (hm hx))
  have hh {x y : Plane} (hx : x ∈ disk) (hy : y ∈ disk) := (convex_ball (0 : Plane) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le (f' := fun x => B (P x)) hd hbound hx hy
  have ht (x : Plane) (hx : x ∈ disk) (y : Plane) (hy : y ∈ D) :
      ‖y-x‖ ≤ C * ‖F y - F x‖ := by
    refine extend_bound hs.continuousOn C x ?_ y hy
    intro z hz
    have he := hh (hb.mapsTo hx) (hb.mapsTo hz)
    rwa [hP.1 hx,hP.1 hz] at he
  refine ⟨C,(norm_nonneg _).trans (hbound 0 center_mem),fun x hx y hy => ?_⟩
  refine extend_bound hs.continuousOn C y ?_ x hx
  intro z hz
  rw [norm_sub_rev,norm_sub_rev (F z)]
  exact ht z hz y hy

lemma smooth_inverse (hs : ContDiffOn ℝ ∞ F D)
    (hi : ∀ x ∈ D, (fderivWithin ℝ F D x).IsInvertible)
    (hm : MapsTo F D D) (hb : BijOn F (disk : Set Plane) disk) :
    ∃ P, ContDiffOn ℝ ∞ P D ∧ MapsTo P D D ∧ InvOn F P D D := by
  obtain ⟨C,hC,hle⟩ := inverse_bound hs hi hb
  have hinj : InjOn F D := by
    intro x hx y hy he
    have h := hle x hx y hy
    rw [he,sub_self,norm_zero,mul_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  have hsur : SurjOn F D D := by
    have hcl := ((show IsCompact D from isCompact_closedBall _ _).image_of_continuousOn
      hs.continuousOn).isClosed
    have hsub : (disk : Set Plane) ⊆ F '' D := hb.surjOn.trans (Set.image_mono disk_subset)
    exact disk_closure.ge.trans (closure_minimal hsub hcl)
  let P := Function.invFunOn F D
  have hp : MapsTo P D D := hsur.mapsTo_invFunOn
  have hv : InvOn P F D D := (show BijOn F D D from ⟨hm,hinj,hsur⟩).invOn_invFunOn
  have hc : ContinuousOn P D := by
    apply LipschitzOnWith.continuousOn (K := ⟨C,hC⟩)
    apply lipschitzOnWith_iff_norm_sub_le.mpr
    intro x hx y hy
    have h := hle _ (hp hx) _ (hp hy)
    rwa [hv.2 hx,hv.2 hy] at h
  have hd (x : Plane) (hx : x ∈ D) :
      HasFDerivWithinAt P (fderivWithin ℝ F D (P x)).inverse D x := by
    obtain ⟨T,hT⟩ := hi _ (hp hx)
    have hF := (hs.differentiableOn (by simp) (P x) (hp hx)).hasFDerivWithinAt
    rw [← hT] at hF ⊢
    rw [ContinuousLinearMap.inverse_equiv]
    exact HasFDerivWithinAt.of_local_left_inverse ((hc x hx).tendsto_nhdsWithin hp) hF hx
      (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy => hv.2 hy)
  refine ⟨P,contDiffOn_infty.mpr ?_,hp,hv.symm⟩
  intro n
  induction n with
  | zero => exact contDiffOn_zero.mpr hc
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderivWithin uniqueD]
    refine ⟨fun x hx => (hd x hx).differentiableWithinAt,by simp,?_⟩
    exact (((inverse_field hs hi).of_le (by simp)).comp ih hp).congr fun x hx =>
      (hd x hx).fderivWithin (uniqueD x hx)
end Inverse

def planeMap (X Y : Scalar) (x : Plane) : Plane := WithLp.toLp 2 ![X x,Y x]

lemma planeMap_norm (X Y : Scalar) (x : Plane) : ‖planeMap X Y x‖ ^ 2 = R X Y x := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,pow_two,pow_two]
  rfl

namespace DiskPair
variable {g : MetricData} {X Y : Scalar} (h : DiskPair g X Y)
include h

lemma smooth : ContDiffOn ℝ ∞ (planeMap X Y) D := by
  apply (contDiffOn_piLp 2).mpr
  intro i
  fin_cases i
  · exact h.smoothX
  · exact h.smoothY

lemma maps_open : MapsTo (planeMap X Y) (disk : Set Plane) disk := by
  intro x hx
  apply mem_ball_zero_iff.mpr
  nlinarith [planeMap_norm X Y x,h.interior x hx]

lemma maps_circle : MapsTo (planeMap X Y) (sphere 0 1) (sphere 0 1) := by
  intro x hx
  apply mem_sphere_zero_iff_norm.mpr
  nlinarith [planeMap_norm X Y x,h.boundary x hx,norm_nonneg (planeMap X Y x)]

lemma maps : MapsTo (planeMap X Y) D D := by
  intro x hx
  rcases (mem_closedBall.mp hx).lt_or_eq with ho|hc
  · exact disk_subset (h.maps_open ho)
  · exact sphere_subset_closedBall (h.maps_circle hc)

lemma components {x : Plane} (hx : x ∈ D) (v : Plane) :
    fderivWithin ℝ (planeMap X Y) D x v 0 = fderivWithin ℝ X D x v ∧
    fderivWithin ℝ (planeMap X Y) D x v 1 = fderivWithin ℝ Y D x v := by
  have hd := (hasFDerivWithinAt_piLp 2).mp
    (h.smooth.differentiableOn (by simp) x hx).hasFDerivWithinAt
  exact ⟨congrArg (fun A : Plane →L[ℝ] ℝ => A v) ((hd 0).fderivWithin (uniqueD x hx)).symm,
    congrArg (fun A : Plane →L[ℝ] ℝ => A v) ((hd 1).fderivWithin (uniqueD x hx)).symm⟩

lemma jacobian {x : Plane} (hx : x ∈ D) :
    (Matrix.of fun i j : Fin 2 => fderivWithin ℝ (planeMap X Y) D x (coordinate 2 j) i).det =
      density g x * speedSq g X x := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply,fun v => (h.components hx v).1,fun v => (h.components hx v).2]
  change d 0 X x * d 1 Y x - d 1 X x * d 0 Y x = _
  rw [(h.cr x hx).1,(h.cr x hx).2]
  simp only [speedSq,flux,A,Fin.sum_univ_two]
  ring

lemma components_cr {x : Plane} (hx : x ∈ D) (v : Plane) :
    fderivWithin ℝ Y D x v = conjugateForm g X x v := by
  rw [P201.Elliptic.BallSchauderSolvability.HolderComposition.clm_apply_eq_sum_coordinates,
    Fin.sum_univ_two]
  change d 0 Y x * v 0 + d 1 Y x * v 1 = flux g X 0 x * v 1 - flux g X 1 x * v 0
  rw [(h.cr x hx).1,(h.cr x hx).2]
  ring

lemma metric {x : Plane} (hx : x ∈ D) (v w : Plane) :
    (∑ i, fderivWithin ℝ (planeMap X Y) D x v i * fderivWithin ℝ (planeMap X Y) D x w i) =
      speedSq g X x * (∑ i, ∑ j, (g.a x)⁻¹ i j * v i * w j) := by
  have ha : ContinuousOn g.a D := continuousOn_pi.mpr fun i => continuousOn_pi.mpr
    fun j => (g.smooth i j).continuousOn
  have hi : ContinuousOn (fun y => (g.a y)⁻¹) D := by
    intro y hy
    have hi : ContinuousAt Ring.inverse (g.a y).det := by
      simp_rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (g.positive y hy).det_pos.ne'
    exact (continuousAt_matrix_inv _ hi).comp_continuousWithinAt (ha y hy)
  let F := planeMap X Y
  let lhs : Scalar := fun y => ∑ i, fderivWithin ℝ F D y v i * fderivWithin ℝ F D y w i
  let rhs : Scalar := fun y => speedSq g X y * (∑ i, ∑ j, (g.a y)⁻¹ i j * v i * w j)
  have h₀ : EqOn lhs rhs disk := by
    intro y hy
    have hm := disk_subset hy
    have hn : D ∈ 𝓝 y := mem_of_superset (disk.isOpen.mem_nhds hy) disk_subset
    unfold lhs rhs F
    rw [Fin.sum_univ_two,(h.components hm v).1,(h.components hm v).2,
      (h.components hm w).1,(h.components hm w).2,h.components_cr hm,h.components_cr hm,
      fderivWithin_of_mem_nhds hn,conjugate_metric g X hy]
  have hc (z : Plane) (i : I) : ContinuousOn (fun y => fderivWithin ℝ F D y z i) D :=
    (PiLp.continuous_apply 2 _ i).comp_continuousOn
      (((h.smooth.fderivWithin uniqueD (by simp : ∞ + 1 ≤ ∞)).clm_apply contDiffOn_const).continuousOn)
  have h₁ : ContinuousOn lhs D :=
    by
      unfold lhs
      apply continuousOn_finsetSum
      exact fun i _ => (hc v i).mul (hc w i)
  have h₂ : ContinuousOn rhs D := by
    apply (speed_smooth g h.smoothX).continuousOn.mul
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j _
    exact (((continuous_apply_apply i j).comp_continuousOn hi).mul continuousOn_const).mul
      continuousOn_const
  exact h₀.of_subset_closure h₁ h₂ disk_subset disk_closure.ge hx

lemma boundary_nonzero {x : Plane} (hx : x ∈ sphere (0 : Plane) 1) :
    fderivWithin ℝ (planeMap X Y) D x ≠ 0 := by
  intro hz
  have hm : x ∈ D := sphere_subset_closedBall hx
  have hX := (h.smoothX.differentiableOn (by simp) x hm).hasFDerivWithinAt
  have hY := (h.smoothY.differentiableOn (by simp) x hm).hasFDerivWithinAt
  have hr := ((hX.mul hX).add (hY.mul hY)).fderivWithin (uniqueD x hm)
  have ht := h.normal x hx
  change 0 < fderivWithin ℝ (X * X + Y * Y) D x x at ht
  rw [hr] at ht
  simp [← (h.components hm x).1, ← (h.components hm x).2, hz] at ht

lemma center_nonzero : fderivWithin ℝ (planeMap X Y) D 0 ≠ 0 := by
  intro hz
  have hc := h.components (disk_subset center_mem) (coordinate 2 0)
  rw [hz] at hc
  exact h.simple.elim (fun hne => hne hc.1.symm) (fun hne => hne hc.2.symm)

lemma speed_positive {x : Plane} (hx : x ∈ D)
    (hn : fderivWithin ℝ (planeMap X Y) D x ≠ 0) :
    0 < speedSq g X x := by
  have hne : (fun i => d i X x) ≠ 0 := by
    intro he
    apply hn
    ext v i
    have hd (j : I) : d j X x = 0 := congrFun he j
    fin_cases i
    · refine (h.components hx v).1.trans ?_
      rw [P201.Elliptic.BallSchauderSolvability.HolderComposition.clm_apply_eq_sum_coordinates]
      change (∑ i, d i X x * v i) = 0
      simp [hd]
    · refine (h.components hx v).2.trans ((h.components_cr hx v).trans ?_)
      simp [conjugateForm,flux,hd]
  have hp := (g.positive x hx).dotProduct_mulVec_pos hne
  simpa only [speedSq,dotProduct,Matrix.mulVec,Pi.star_apply,star_trivial,Finset.mul_sum,
    mul_comm,mul_left_comm,mul_assoc] using hp

lemma regular {x : Plane} (hx : x ∈ D)
    (hn : fderivWithin ℝ (planeMap X Y) D x ≠ 0) :
    (fderivWithin ℝ (planeMap X Y) D x).IsInvertible := by
  let A := fderivWithin ℝ (planeMap X Y) D x
  have hk : A.toLinearMap.ker = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    change A v = 0 at hv
    change v = 0
    by_contra hne
    have hp := (g.positive x hx).inv.dotProduct_mulVec_pos
      (show v.ofLp ≠ 0 from fun e => hne (congrArg (WithLp.toLp 2) e))
    have hpos : 0 < ∑ i, ∑ j, (g.a x)⁻¹ i j * v i * v j := by
      simpa only [dotProduct,Matrix.mulVec,Pi.star_apply,star_trivial,Finset.mul_sum,
        mul_comm,mul_left_comm,mul_assoc] using hp
    have ht := mul_pos (h.speed_positive hx hn) hpos
    rw [← h.metric hx] at ht
    change 0 < ∑ i, A v i * A v i at ht
    simp [hv] at ht
  have hr : A.toLinearMap.range = ⊤ :=
    LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      rfl).mp (LinearMap.ker_eq_bot.mp hk))
  exact ⟨ContinuousLinearEquiv.ofBijective A hk hr,rfl⟩

theorem parametrization
    (hb : BijOn (planeMap X Y) (disk : Set Plane) disk)
    (hr : ∀ x ∈ disk, fderivWithin ℝ (planeMap X Y) D x ≠ 0) :
    ∃ P r, Parametrization g (planeMap X Y) P r := by
  have hn (x : Plane) (hx : x ∈ D) : fderivWithin ℝ (planeMap X Y) D x ≠ 0 := by
    rcases (mem_closedBall.mp hx).lt_or_eq with ho|hc
    · exact hr x ho
    · exact h.boundary_nonzero hc
  have hp (x : Plane) (hx : x ∈ D) := h.speed_positive hx (hn x hx)
  obtain ⟨P,hs,hm,hv⟩ := smooth_inverse h.smooth (fun x hx => h.regular hx (hn x hx)) h.maps hb
  refine ⟨P,fun x => (speedSq g X x)⁻¹,h.smooth,hs,h.maps,hm,hv,h.maps_circle,?_,
    (speed_smooth g h.smoothX).inv (fun x hx => (hp x hx).ne'),fun x hx =>
      ⟨inv_pos.mpr (hp x hx),?_,fun v w => ?_⟩⟩
  · intro x hx
    have hd : x ∈ D := sphere_subset_closedBall hx
    rcases (mem_closedBall.mp (hm hd)).lt_or_eq with ho|hc
    · have he := h.maps_open ho
      rw [hv.1 hd] at he
      exact False.elim ((mem_ball.mp he).ne (mem_sphere.mp hx))
    · exact hc
  · rw [h.jacobian hx]
    exact mul_pos (density_pos g hx) (hp x hx)
  · rw [h.metric hx,inv_mul_cancel_left₀ (hp x hx).ne']

end DiskPair

def Multiple (F : Plane → Plane) (y : Plane) : Prop :=
  ∃ x ∈ disk, ∃ z ∈ disk, F x = y ∧ F z = y ∧ x ≠ z

def RegularValues (F : Plane → Plane) : Set Plane :=
  {y | y ∈ disk ∧ ∃ x ∈ disk, F x = y ∧ (fderivWithin ℝ F D x).IsInvertible ∧
    ∀ z ∈ D, F z = y → z = x}

lemma regular_open {F : Plane → Plane} (hs : ContDiffOn ℝ ∞ F D) :
    IsOpen (RegularValues F) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨hy,x,hx,rfl,hi,hu⟩
  have hn := disk.isOpen.mem_nhds hx
  have hn' : D ∈ 𝓝 x := mem_of_superset hn disk_subset
  have hd : ∀ᶠ z in 𝓝 x, (fderivWithin ℝ F D z).IsInvertible :=
    ((hs.fderivWithin uniqueD (by simp : ∞ + 1 ≤ ∞)).continuousOn.continuousAt hn').eventually
      hi.eventually_nhds
  obtain ⟨T,hT⟩ := hi
  rw [fderivWithin_of_mem_nhds hn'] at hT
  have hF : HasFDerivAt F (T : Plane →L[ℝ] Plane) x := by
    rw [hT]
    exact ((hs.contDiffAt hn').differentiableAt (by simp)).hasFDerivAt
  have h := (hs.contDiffAt hn').hasStrictFDerivAt' hF (by simp)
  let E := h.toOpenPartialHomeomorph F
  have hE : x ∈ E.source := h.mem_toOpenPartialHomeomorph_source
  have hm : ∀ᶠ y in 𝓝 (F x), ∃ z ∈ disk, F z = y ∧
      (fderivWithin ℝ F D z).IsInvertible ∧ z ∈ E.source := by
    rw [← h.map_nhds_eq_of_equiv, eventually_map]
    filter_upwards [hn,hd,E.open_source.mem_nhds hE] with z hz hz' hze
    exact ⟨z,hz,rfl,hz',hze⟩
  have hc := (((show IsCompact D from isCompact_closedBall _ _).diff E.open_source
    ).image_of_continuousOn (hs.continuousOn.mono diff_subset)).isClosed
  have hnot : F x ∉ F '' (D \ E.source) := by
    rintro ⟨z,hz,he⟩
    exact hz.2 ((hu z hz.1 he).symm ▸ hE)
  filter_upwards [disk.isOpen.mem_nhds hy,hm,hc.isOpen_compl.mem_nhds hnot]
    with y hy' hm' hn''
  obtain ⟨z,hz,hzy,hiz,hze⟩ := hm'
  refine ⟨hy',z,hz,hzy,hiz,fun w hw he => E.injOn ?_ hze (he.trans hzy.symm)⟩
  exact by_contra fun hwe => hn'' ⟨w,⟨hw,hwe⟩,he⟩

lemma multiple_near {F : Plane → Plane}
    (ho : ∀ x ∈ disk, map F (𝓝 x) = 𝓝 (F x))
    {y : Plane} (h : Multiple F y) : ∀ᶠ z in 𝓝 y, Multiple F z := by
  obtain ⟨x,hx,w,hw,rfl,he,hne⟩ := h
  obtain ⟨U,V,hU,hV,hxu,hwv,hd⟩ := t2_separation hne
  have h₁ : F '' (U ∩ (disk : Set Plane)) ∈ 𝓝 (F x) := by
    rw [← ho x hx]
    exact image_mem_map (inter_mem (hU.mem_nhds hxu) (disk.isOpen.mem_nhds hx))
  have h₂ : F '' (V ∩ (disk : Set Plane)) ∈ 𝓝 (F x) := by
    rw [← he,← ho w hw]
    exact image_mem_map (inter_mem (hV.mem_nhds hwv) (disk.isOpen.mem_nhds hw))
  filter_upwards [h₁,h₂] with z hz hz'
  obtain ⟨u,hu,hu'⟩ := hz
  obtain ⟨v,hv,hv'⟩ := hz'
  exact ⟨u,hu.2,v,hv.2,hu',hv',fun huv => Set.disjoint_left.mp hd hu.1 (huv.symm ▸ hv.1)⟩

theorem DiskPair.of_branching {g : MetricData} {X Y : Scalar} (h : DiskPair g X Y)
    (ho : ∀ x ∈ disk, map (planeMap X Y) (𝓝 x) = 𝓝 (planeMap X Y x))
    (hb : ∀ x ∈ disk, fderivWithin ℝ (planeMap X Y) D x = 0 →
      ∀ᶠ y in 𝓝[≠] (planeMap X Y x), Multiple (planeMap X Y) y) :
    ∃ P r, Parametrization g (planeMap X Y) P r := by
  let F := planeMap X Y
  have h0 : F 0 = 0 := by
    ext i
    fin_cases i <;> simp [F,planeMap,h.zeroX,h.zeroY]
  have hz : (0 : Plane) ∈ RegularValues F := by
    refine ⟨center_mem,0,center_mem,h0,h.regular (disk_subset center_mem) h.center_nonzero,?_⟩
    intro z hz he
    by_contra hn
    have hp := h.only z ⟨hz,hn⟩
    rw [← planeMap_norm,show planeMap X Y z = 0 from he] at hp
    simp at hp
  have no (y : Plane) (hy : y ∈ RegularValues F) : ¬ Multiple F y := by
    obtain ⟨_,x,_,_,_,hu⟩ := hy
    rintro ⟨a,ha,b,hb',ha',hb'',hne⟩
    exact hne ((hu a (disk_subset ha) ha').trans (hu b (disk_subset hb') hb'').symm)
  have hull : closure (RegularValues F) ⊆ F '' D :=
    closure_minimal (by
      rintro y ⟨_,x,hx,he,_⟩
      exact ⟨x,disk_subset hx,he⟩)
      ((show IsCompact D from isCompact_closedBall _ _).image_of_continuousOn h.smooth.continuousOn).isClosed
  have hi (x : Plane) (hx : x ∈ D) (hy : F x ∈ disk) : x ∈ disk := by
    rcases (mem_closedBall.mp hx).lt_or_eq with hx'|hx'
    · exact hx'
    exact False.elim ((mem_ball.mp hy).ne (mem_sphere.mp (h.maps_circle hx')))
  have hall : (disk : Set Plane) ⊆ RegularValues F := by
    apply (convex_ball (0 : Plane) 1).isPreconnected.subset_of_closure_inter_subset
      (regular_open h.smooth) ⟨0,center_mem,hz⟩
    rintro y ⟨hy,hyd⟩
    by_contra hbad
    obtain ⟨x,hx,rfl⟩ := hull hy
    have hxd := hi x hx hyd
    have hn : ¬Multiple F (F x) := by
      intro hm
      obtain ⟨z,hmz,hz'⟩ := ((multiple_near ho hm).and_frequently
        (mem_closure_iff_frequently.mp hy)).exists
      exact no z hz' hmz
    have hu (z : Plane) (hz : z ∈ D) (he : F z = F x) : z = x := by
      by_contra hne
      exact hn ⟨z,hi z hz (he.symm ▸ hyd),x,hxd,he,rfl,hne⟩
    have hc : fderivWithin ℝ F D x = 0 := by
      by_contra hne
      exact hbad ⟨hyd,x,hxd,rfl,h.regular hx hne,hu⟩
    obtain ⟨z,hmz,hz'⟩ := ((eventually_nhdsWithin_iff.mp (hb x hxd hc)).and_frequently
      (mem_closure_iff_frequently.mp hy)).exists
    exact no z hz' (hmz (show z ≠ F x from fun e => hbad (e ▸ hz')))
  refine h.parametrization ⟨h.maps_open,?_,?_⟩ ?_
  · intro x hx z hz' he
    obtain ⟨_,w,_,_,_,hu⟩ := hall (h.maps_open hx)
    exact (hu x (disk_subset hx) rfl).trans (hu z (disk_subset hz') he.symm).symm
  · intro y hy
    obtain ⟨_,x,hx,he,_⟩ := hall hy
    exact ⟨x,hx,he⟩
  · intro x hx
    obtain ⟨_,w,hw,he,hi',hu⟩ := hall (h.maps_open hx)
    have he' := hu x (disk_subset hx) rfl
    subst w
    intro ht
    obtain ⟨T,hT⟩ := hi'
    rw [show fderivWithin ℝ F D x = 0 from ht] at hT
    have hz' : ∀ z, T z = 0 := fun z => congrArg (fun A : Plane →L[ℝ] Plane => A z) hT
    obtain ⟨z,hz''⟩ := exists_ne (0 : Plane)
    exact hz'' (T.injective ((hz' z).trans (map_zero T).symm))

/-- At a critical point of a nonconstant analytic germ every sufficiently
close value other than the central one has at least two nearby preimages. -/
lemma analytic_branch {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hn : ¬ ∀ᶠ z in 𝓝 0, f z = f 0) (hd : HasDerivAt f 0 0)
    {S : Set ℂ} (hs : S ∈ 𝓝 0) :
    ∀ᶠ y in 𝓝[≠] (f 0), ∃ z ∈ S, ∃ w ∈ S, f z = y ∧ f w = y ∧ z ≠ w := by
  have ho := hf.eventually_constant_or_nhds_le_map_nhds.resolve_left hn
  have ha : AnalyticAt ℂ (fun z => f z - f 0) 0 := hf.sub analyticAt_const
  obtain ⟨n,g,hg,hg0,he⟩ := ha.exists_eventuallyEq_pow_smul_nonzero_iff.mpr
    (fun h => hn (h.mono fun _ hz => sub_eq_zero.mp hz))
  have hfac : ∀ᶠ z in 𝓝 (0 : ℂ), f z - f 0 = z^n * g z := by
    simpa only [sub_zero,smul_eq_mul] using he
  have hn0 : n ≠ 0 := by
    intro h
    have ht := hfac.self_of_nhds
    simp [h] at ht; exact hg0 ht.symm
  have hn1 : 1 < n := by
    by_contra! h
    have h₁ : n = 1 := by omega
    have ht : HasDerivAt (fun z => f z - f 0) (g 0) 0 := by
      have hh := (hasDerivAt_id' (0 : ℂ)).mul hg.differentiableAt.hasDerivAt
      simp only [one_mul,zero_mul,add_zero] at hh
      exact hh.congr_of_eventuallyEq (by simpa only [h₁,pow_one] using! hfac)
    exact hg0 (ht.unique (hd.sub_const _))
  let q : ℂ → ℂ := fun z => (g z / g 0) ^ ((n : ℂ)⁻¹)
  have hq : AnalyticAt ℂ q 0 :=
    (hg.div analyticAt_const hg0).cpow analyticAt_const (by simp [hg0])
  have hq0 : q 0 = 1 := by simp [q,hg0]
  let T : ℂ → ℂ := fun z => z * q z
  have ht : HasStrictDerivAt T 1 0 := by
    have ha' : AnalyticAt ℂ T 0 := analyticAt_id.mul hq
    apply (ha'.contDiffAt (n := 1)).hasStrictDerivAt' _ one_ne_zero
    simpa [hq0] using! (hasDerivAt_id' (0 : ℂ)).mul hq.differentiableAt.hasDerivAt
  have hT : map T (𝓝 0) = 𝓝 0 := by
    simpa [T] using ht.map_nhds_eq one_ne_zero
  have he' : ∀ᶠ z in 𝓝 (0 : ℂ), f z - f 0 = T z ^ n * g 0 := by
    filter_upwards [hfac] with z hz
    rw [hz,show T z = z * q z from rfl,mul_pow,show q z ^ n = g z / g 0 from
      Complex.cpow_nat_inv_pow _ hn0,mul_assoc,div_mul_cancel₀ _ hg0]
  let ξ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hξ : IsPrimitiveRoot ξ n := Complex.isPrimitiveRoot_exp n hn0
  have hu : T '' (S ∩ {z | f z - f 0 = T z ^ n * g 0}) ∈ 𝓝 (0 : ℂ) := by
    rw [← hT]
    exact image_mem_map (inter_mem hs he')
  have hm : ∀ᶠ z in 𝓝 (0 : ℂ), ξ * T z ∈ T '' (S ∩ {z | f z - f 0 = T z ^ n * g 0}) := by
    have hc : ContinuousAt (fun z => ξ * T z) 0 := continuousAt_const.mul ht.hasDerivAt.continuousAt
    exact hc.preimage_mem_nhds (by simpa [T] using hu)
  apply eventually_nhdsWithin_iff.mpr
  apply Filter.Eventually.filter_mono ho
  rw [eventually_map]
  filter_upwards [hs,he',hm] with z hz hz' hm' hnz
  obtain ⟨w,⟨hw,hw'⟩,heq⟩ := hm'
  have ht0 : T z ≠ 0 := by
    intro he0
    rw [he0,zero_pow hn0,zero_mul] at hz'
    exact hnz (sub_eq_zero.mp hz')
  refine ⟨z,hz,w,hw,rfl,?_,?_⟩
  · suffices f w - f 0 = f z - f 0 from sub_left_injective this
    change f w - f 0 = _ at hw'
    rw [hw',hz',heq,mul_pow,hξ.pow_eq_one,one_mul]
  · rintro rfl
    exact hξ.ne_one hn1 (mul_right_cancel₀ ht0 (heq.symm.trans (one_mul _).symm))

def flatC : Flat ≃L[ℝ] ℂ :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).trans Complex.equivRealProdCLM.symm

def planeC : Plane ≃L[ℝ] ℂ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).trans flatC

def ChartAt (F : Plane → Plane) (x : Plane) : Prop :=
  ∃ (k : ℂ → Plane) (S : Set ℂ), S ∈ 𝓝 0 ∧ InjOn k S ∧ k 0 = x ∧
    map k (𝓝 0) = 𝓝 x ∧ DifferentiableAt ℝ k 0 ∧ AnalyticAt ℂ (planeC ∘ F ∘ k) 0

lemma chart_nonconstant {g : MetricData} {X Y : Scalar} (h : DiskPair g X Y)
    (ha : ∀ x ∈ disk, ChartAt (planeMap X Y) x) (y : Plane) :
    ∀ x ∈ disk, ¬ ∀ᶠ z in 𝓝 x, planeMap X Y z = y := by
  let F := planeMap X Y
  let U := interior {z | F z = y}
  intro x hx he
  have hxu : x ∈ U := mem_interior_iff_mem_nhds.mpr he
  have hs : (disk : Set Plane) ⊆ U := by
    apply (convex_ball (0 : Plane) 1).isPreconnected.subset_of_closure_inter_subset
      isOpen_interior ⟨x,hx,hxu⟩
    rintro z ⟨hz,hzd⟩
    obtain ⟨k,S,hS,hki,hk,hm,_,hf⟩ := ha z hzd
    change AnalyticAt ℂ (planeC ∘ F ∘ k) 0 at hf
    by_contra hn
    have hc : ∃ᶠ w in 𝓝 (0 : ℂ), k w ∈ U := by
      rw [← frequently_map,hm]
      exact mem_closure_iff_frequently.mp hz
    have heq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), (planeC ∘ F ∘ k) w = planeC y := by
      intro hne
      obtain ⟨w,hw,hw'⟩ := ((eventually_nhdsWithin_iff.mp hne).and_frequently hc).exists
      have hw0 : w ≠ 0 := fun he => hn (by rwa [he,hk] at hw')
      exact hw hw0 (congrArg planeC (show k w ∈ {z | F z = y} from interior_subset hw'))
    have ht := (hf.frequently_eq_iff_eventually_eq (analyticAt_const (v := planeC y))).mp heq
    apply hn
    apply mem_interior_iff_mem_nhds.mpr
    rw [← hm]
    exact ht.mono fun w hw => planeC.injective hw
  have h₀ : F =ᶠ[𝓝 0] fun _ => y := mem_interior_iff_mem_nhds.mp (hs center_mem)
  apply h.center_nonzero
  rw [fderivWithin_of_mem_nhds (show D ∈ 𝓝 (0 : Plane) from closedBall_mem_nhds _ zero_lt_one)]
  exact h₀.fderiv_eq.trans (fderiv_const_apply y)

theorem DiskPair.of_charts {g : MetricData} {X Y : Scalar} (h : DiskPair g X Y)
    (ha : ∀ x ∈ disk, ChartAt (planeMap X Y) x) :
    ∃ P r, Parametrization g (planeMap X Y) P r := by
  let F := planeMap X Y
  have hn {x : Plane} (hx : x ∈ disk) {k : ℂ → Plane} (hm : map k (𝓝 0) = 𝓝 x) :
      ¬ ∀ᶠ w in 𝓝 0, (planeC ∘ F ∘ k) w = (planeC ∘ F ∘ k) 0 := by
    intro he
    apply chart_nonconstant h ha (F (k 0)) x hx
    rw [← hm,eventually_map]
    exact he.mono fun w hw => planeC.injective hw
  apply h.of_branching
  · intro x hx
    obtain ⟨k,S,hS,hki,hk,hm,_,hf⟩ := ha x hx
    have he := le_antisymm hf.continuousAt (hf.eventually_constant_or_nhds_le_map_nhds.resolve_left (hn hx hm))
    have ht := congrArg (map planeC.symm) he
    simp only [map_map,Function.comp_def,ContinuousLinearEquiv.symm_apply_apply,hk] at ht
    have hp : map planeC.symm (𝓝 (planeC (F x))) = 𝓝 (F x) :=
      planeC.toHomeomorph.symm_map_nhds_eq _
    rw [← hm, map_map]
    exact ht.trans hp
  · intro x hx hd
    obtain ⟨k,S,hS,hki,hk,hm,hdK,hf⟩ := ha x hx
    have hdF := (h.smooth.differentiableOn (by simp) x (disk_subset hx)).hasFDerivWithinAt
    rw [hd] at hdF
    have hdF' : HasFDerivAt F (0 : Plane →L[ℝ] Plane) (k 0) := by
      rw [hk]
      exact hdF.hasFDerivAt (mem_of_superset (disk.isOpen.mem_nhds hx) disk_subset)
    have hzero : HasFDerivAt (planeC ∘ F ∘ k) (0 : ℂ →L[ℝ] ℂ) 0 := by
      simpa using planeC.hasFDerivAt.comp 0 (hdF'.comp 0 hdK.hasFDerivAt)
    have hzero' : HasDerivAt (planeC ∘ F ∘ k) 0 0 := by
      have ht := hzero.complexOfReal_hasFDerivAt (by simp)
      simpa using ht.hasDerivAt
    have hs : S ∩ k ⁻¹' (disk : Set Plane) ∈ 𝓝 0 :=
      inter_mem hS (show (disk : Set Plane) ∈ map k (𝓝 0) by rw [hm]; exact disk.isOpen.mem_nhds hx)
    have hb := eventually_nhdsWithin_iff.mp (analytic_branch hf (hn hx hm) hzero' hs)
    have hc : Tendsto planeC (𝓝 (F x)) (𝓝 ((planeC ∘ F ∘ k) 0)) := by
      simp only [Function.comp_apply,hk]
      exact planeC.continuousAt
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [hc.eventually hb] with y hy hy'
    obtain ⟨z,hz,w,hw,hz',hw',hne⟩ := hy (by
      change planeC y ≠ planeC (F (k 0))
      rw [hk]
      exact planeC.injective.ne hy')
    exact ⟨k z,hz.2,k w,hw.2,planeC.injective hz',planeC.injective hw',
      fun e => hne (hki hz.1 hw.1 e)⟩

def differentialRatio (g : MetricData) (x : Plane) : ℂ :=
  ((-(density g x * A g 1 0 x) : ℝ) + Complex.I) / (density g x * A g 1 1 x : ℝ)

/-- For every pair satisfying the metric Cauchy–Riemann equations the
second partial is the same complex multiple of the first partial. -/
lemma cr_ratio {g : MetricData} {a b : Scalar} {x : Plane} (hx : x ∈ disk)
    (hc : CR g a b x) (f : Plane → ℂ) (hf : DifferentiableAt ℝ f x)
    (ha : (fun y => (f y).re) = a) (hb : (fun y => (f y).im) = b) :
    ∀ v : Plane, fderiv ℝ f x v =
      ((v 0 : ℂ) + v 1 * differentialRatio g x) * fderiv ℝ f x (coordinate 2 0) := by
  let T := fderiv ℝ f x
  have he (v : Plane) : (T v).re = fderiv ℝ a x v ∧ (T v).im = fderiv ℝ b x v := by
    rw [← ha,← hb]
    have hr : HasFDerivAt (fun y => (f y).re) (Complex.reCLM.comp T) x :=
      Complex.reCLM.hasFDerivAt.comp x hf.hasFDerivAt
    have hi : HasFDerivAt (fun y => (f y).im) (Complex.imCLM.comp T) x :=
      Complex.imCLM.hasFDerivAt.comp x hf.hasFDerivAt
    rw [hr.fderiv,hi.fderiv]
    exact ⟨rfl,rfl⟩
  have hr (i : I) : (T (coordinate 2 i)).re = d i a x :=
    (he _).1.trans (d_interior hx i a).symm
  have hi (i : I) : (T (coordinate 2 i)).im = d i b x :=
    (he _).2.trans (d_interior hx i b).symm
  have hpos : 0 < A g 1 1 x := (g.positive x (disk_subset hx)).diag_pos
  have hn : (↑(density g x * A g 1 1 x) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos (density_pos g (disk_subset hx)) hpos).ne'
  have ht : T (coordinate 2 1) = differentialRatio g x * T (coordinate 2 0) := by
    rw [differentialRatio,div_mul_eq_mul_div,eq_div_iff hn]
    apply Complex.ext
    · simp only [Complex.mul_re,Complex.add_re,Complex.add_im,Complex.ofReal_re,
        Complex.ofReal_im,Complex.I_re,Complex.I_im,hr,hi]
      have h := hc.1
      unfold flux at h
      linear_combination h
    · simp only [Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,
        Complex.ofReal_im,Complex.I_re,Complex.I_im,hr,hi]
      have h := (hc.rotate hx).2
      unfold flux at h
      linear_combination h
  intro v
  have hv : v = v 0 • coordinate 2 0 + v 1 • coordinate 2 1 := by
    ext i
    fin_cases i <;> simp [coordinate,P102.U4.coordinateVector]
  change T v = _ * T _
  conv_lhs => rw [hv,map_add,map_smul,map_smul,ht]
  simp only [Complex.real_smul]
  ring

lemma analytic_change {g : MetricData} {f E : Plane → ℂ} {k : ℂ → Plane} {z : ℂ}
    (hx : k z ∈ disk) (hk : DifferentiableAt ℝ k z)
    (he : DifferentiableAt ℝ E (k z)) (hf : DifferentiableAt ℝ f (k z))
    (hc : CR g (fun y => (E y).re) (fun y => (E y).im) (k z))
    (hd : CR g (fun y => (f y).re) (fun y => (f y).im) (k z))
    (hi : E ∘ k =ᶠ[𝓝 z] id) : DifferentiableAt ℂ (f ∘ k) z := by
  have ha := cr_ratio hx hc E he rfl rfl
  have hb := cr_ratio hx hd f hf rfl rfl
  have h (u v : Plane) : fderiv ℝ f (k z) u * fderiv ℝ E (k z) v =
      fderiv ℝ E (k z) u * fderiv ℝ f (k z) v := by
    rw [ha v,hb u,ha u,hb v]
    ring
  have h₁ (v : ℂ) : fderiv ℝ E (k z) (fderiv ℝ k z v) = v := by
    have ht := hi.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp z he hk, fderiv_id] at ht
    exact congrArg (fun L : ℂ →L[ℝ] ℂ => L v) ht
  refine differentiableAt_complex_iff_differentiableAt_real.mpr ⟨hf.comp z hk,?_⟩
  have ht := h (fderiv ℝ k z Complex.I) (fderiv ℝ k z 1)
  rw [h₁,h₁,mul_one] at ht
  rw [fderiv_comp z hf hk]
  exact ht

/-- The inverse of an oriented isothermal chart, in complex coordinates. -/
theorem centered_param (g : MetricData) :
    ∃ (k : ℂ → Plane) (S : Set ℂ),
      S ∈ 𝓝 0 ∧ InjOn k S ∧ k 0 = 0 ∧ map k (𝓝 0) = 𝓝 0 ∧ DifferentiableAt ℝ k 0 ∧
      ∀ f : Plane → ℂ, (∀ x ∈ disk, DifferentiableAt ℝ f x ∧
        CR g (fun y => (f y).re) (fun y => (f y).im) x) →
      AnalyticAt ℂ (f ∘ k) 0 := by
  obtain ⟨E,h0,he,hs,⟨T,hT⟩,hc⟩ := oriented_chart g
  let k := E.symm ∘ flatC.symm
  have ht : (0 : Flat) ∈ E.target := he ▸ E.map_source h0
  have hk : k 0 = 0 := by simp [k,show E.symm 0 = 0 by rw [← he,E.left_inv h0]]
  have hm : map k (𝓝 0) = 𝓝 0 := by
    unfold k
    have hmap : map flatC.symm (𝓝 0) = 𝓝 (flatC.symm 0) := flatC.symm.toHomeomorph.map_nhds_eq _
    rw [← map_map,hmap,map_zero]
    simpa [he] using E.symm_map_nhds_eq h0
  have hn : ∀ᶠ z in 𝓝 (0 : ℂ), flatC.symm z ∈ E.target :=
    flatC.symm.continuousAt.preimage_mem_nhds (E.open_target.mem_nhds (by simpa using ht))
  have hd : ∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℝ k z := by
    have hi : (fderiv ℝ E 0).IsInvertible := ⟨T,hT.fderiv.symm⟩
    have hh : ContinuousAt (fderiv ℝ E) 0 :=
      (hs.fderiv_of_isOpen E.open_source (by simp : ∞ + 1 ≤ ∞)).continuousOn.continuousAt
        (E.open_source.mem_nhds h0)
    have hinv : ∀ᶠ z in 𝓝 (0 : ℂ), (fderiv ℝ E (k z)).IsInvertible := by
      have htend : Tendsto k (𝓝 0) (𝓝 0) := hm.le
      exact htend.eventually (hh.eventually hi.eventually_nhds)
    filter_upwards [hn,hinv] with z hz hz'
    obtain ⟨A,hA⟩ := hz'
    have hh' : HasFDerivAt E (A : Plane →L[ℝ] Flat) (k z) := by
      rw [hA]
      exact ((hs.contDiffAt (E.open_source.mem_nhds (E.map_target hz))).differentiableAt
        (by simp)).hasFDerivAt
    exact (E.hasFDerivAt_symm hz hh').differentiableAt.comp z flatC.symm.differentiableAt
  refine ⟨k,flatC.symm ⁻¹' E.target,hn,?_,hk,hm,hd.self_of_nhds,?_⟩
  · intro u hu v hv eq
    exact flatC.symm.injective (E.symm.injOn hu hv eq)
  intro f hf
  have hi : (flatC ∘ E) ∘ k =ᶠ[𝓝 0] id := by
    filter_upwards [hn] with z hz
    simp only [Function.comp_apply,k,E.right_inv hz,ContinuousLinearEquiv.apply_symm_apply,id]
  have hu : ∀ᶠ z in 𝓝 (0 : ℂ), k z ∈ disk := by
    exact (show (disk : Set Plane) ∈ map k (𝓝 0) by rw [hm]; exact disk.isOpen.mem_nhds center_mem)
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [hn,hd,hu,eventually_eventually_nhds.mpr hi] with z hz hdz huz hiz
  have hse : k z ∈ E.source := E.map_target hz
  have he' := (hs.contDiffAt (E.open_source.mem_nhds hse)).differentiableAt (by simp)
  exact analytic_change (E := flatC ∘ E) huz hdz (flatC.differentiableAt.comp _ he')
    (hf _ huz).1 (hc _ hse) (hf _ huz).2 hiz

lemma rescale_d (p : Plane) (r : ℝ) {x : Plane} (hx : x ∈ disk)
    (hy : p + r • x ∈ disk) {f : Scalar} (hf : IntSmooth f) (i : I) :
    d i (fun z => f (p + r • z)) x = r * d i f (p + r • x) := by
  let A := fun z : Plane => p + r • z
  have ha : HasFDerivAt A (r • ContinuousLinearMap.id ℝ Plane) x :=
    ((hasFDerivAt_id x).const_smul r).const_add p
  have h : HasFDerivAt (fun z => f (p + r • z))
      ((fderiv ℝ f (p + r • x)).comp (r • ContinuousLinearMap.id ℝ Plane)) x :=
    (hf.da hy).hasFDerivAt.comp x ha
  rw [d_interior hx,d_interior hy,firstPartial,firstPartial,h.fderiv]
  simp

/-- Translate and rescale the dual metric to apply the centered coordinate lemma.
A constant scalar factor in the metric cancels from the rotated flux. -/
theorem DiskPair.charts {g : MetricData} {X Y : Scalar} (h : DiskPair g X Y)
    (p : Plane) (hp : p ∈ disk) : ChartAt (planeMap X Y) p := by
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (disk.isOpen.mem_nhds hp)
  let A := fun z : Plane => p + r • z
  have hs : ContDiff ℝ ∞ A := by unfold A; fun_prop
  have hm : MapsTo A D disk := by
    intro x hx
    apply hsub
    rw [mem_closedBall,dist_eq_norm,show A x = p + r • x from rfl,add_sub_cancel_left,
      norm_smul,Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.mp hx)
  have hD : MapsTo A D D := fun _ hx => disk_subset (hm hx)
  let G : MetricData :=
    { a := fun x => g.a (A x)
      positive := fun x hx => g.positive _ (hD hx)
      smooth := fun i j => (g.smooth i j).comp hs.contDiffOn hD }
  obtain ⟨k,S,hS,hk,h0,hmap,hd,ha⟩ := centered_param G
  let B : Plane ≃ₜ Plane := (Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addLeft p)
  have he : A 0 = p := by simp [A]
  refine ⟨A ∘ k,S,hS,fun u hu v hv he => hk hu hv (B.injective he),?_,?_,?_,?_⟩
  · rw [Function.comp_apply,h0,he]
  · have hab : map A (𝓝 0) = 𝓝 (A 0) := B.map_nhds_eq _
    rw [← map_map,hmap,hab,he]
  · exact (hs.differentiable (by simp) _).comp 0 hd
  apply ha (planeC ∘ planeMap X Y ∘ A)
  intro x hx
  have hy := hm (disk_subset hx)
  constructor
  · have hF := (h.smooth.contDiffAt (mem_of_superset (disk.isOpen.mem_nhds hy) disk_subset)).differentiableAt (by simp)
    exact planeC.differentiableAt.comp _ (hF.comp _ (hs.differentiable (by simp) _))
  · change CR G (fun z => X (p + r • z)) (fun z => Y (p + r • z)) x
    have hf (i : I) : flux G (fun z => X (p + r • z)) i x = r * flux g X i (A x) := by
      unfold flux
      rw [rescale_d p r hx hy (h.smoothX.mono disk_subset),
        rescale_d p r hx hy (h.smoothX.mono disk_subset)]
      simp only [DiskDirichlet.A, density, G, A]
      ring
    unfold CR
    rw [hf,hf,rescale_d p r hx hy (h.smoothY.mono disk_subset),
      rescale_d p r hx hy (h.smoothY.mono disk_subset)]
    change r * d 0 Y (A x) = _ ∧ r * d 1 Y (A x) = _
    rw [(h.cr _ (disk_subset hy)).1,(h.cr _ (disk_subset hy)).2,mul_neg]
    exact ⟨rfl,rfl⟩

theorem uniformization : uniformizationType := by
  intro g
  obtain ⟨X,Y,h⟩ := disk_pair g
  exact ⟨planeMap X Y,h.of_charts h.charts⟩

end IndexGeometry.GEO12.DiskUniformization
