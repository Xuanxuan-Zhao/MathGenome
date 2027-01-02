import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.MapEnergy
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD04_01
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Deturck
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.D04GammaSmooth
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.D04JetChain
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.D04TensionChart

noncomputable section
open Set
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.D04_01
open Geometry RicciFlow Deturck Deturck.MetricBundle Parabolic Transport.Native
variable {M : Manifold} {I : Set ℝ} {g k : ℝ → RiemannianMetric M}

theorem existence : Spec.existence := prove_shortTime
theorem principalPart : Spec.principalPart := prove_principal

theorem section_injective : Function.Injective (sectionOf (M := M)) := by
  intro a b he
  have e : a.g = b.g := congrArg asTensor he
  cases a
  cases b
  cases e
  rfl

theorem smooth_path (hg : SmoothMetrics g I) :
    Systems.SmoothPath (E := bundle M) I (fun t => sectionOf (g t)) := by
  intro c
  apply contDiffOn_pi.mpr
  intro l
  obtain ⟨i,j,rfl⟩ := entry_surj (M := M) l
  have hs := hg _ (isOpen_extChartAt_source (I := M.model) c) _ _
    (extend_smooth c (basis c i)) (extend_smooth c (basis c j))
  let D := Sobolev.domain (bundle M) c univ ×ˢ I
  have ht (p : Model M × ℝ) (hp : p ∈ D) : p.1 ∈ (Sobolev.chart c).target := by
    obtain ⟨x,hx,e⟩ := hp.1
    rw [← e]
    exact (Sobolev.chart c).map_source hx.1.1
  have hc : ContMDiffOn 𝓘(ℝ, Model M × ℝ) (𝓘(ℝ, ℝ).prod M.model) ∞
      (fun p => (p.2,(Sobolev.chart c).symm p.1)) D :=
    contDiffOn_snd.contMDiffOn.prodMk ((contMDiffOn_extChartAt_symm c).comp contDiffOn_fst.contMDiffOn ht)
  apply (hs.comp hc (fun p hp => ⟨hp.2,(Sobolev.chart c).map_target (ht p hp)⟩)).contDiffOn.congr
  intro p hp
  exact coord_apply ((Sobolev.chart c).map_target (ht p hp)) (sectionOf (g p.2) _) i j

theorem to_system {A : Systems.Background (bundle M)} {B : Lower M}
    {h : RiemannianMetric M} (hr : Realizes A h B) (hu : UniqueDiffOn ℝ I)
    (hg : Solution h g I) :
    C06_05.SmoothSolution A (system B) 0 I (fun t => sectionOf (g t)) := by
  have hs := smooth_path hg.1
  refine ⟨hs, fun t ht => ⟨(admissible_iff A B t _).mpr (g t).positive, ?_⟩⟩
  funext x
  change Systems.timeDerivative I (fun t => sectionOf (g t)) t x =
    Systems.quasiAt A (system B) x t (sectionOf (g t)) x + 0
  rw [add_zero]
  apply ext_form
  intro u w
  rw [hr.2 (g t) t x x (mem_extChartAt_source x)]
  exact ((eval_time hs ht x u w).derivWithin (hu t ht)).symm.trans
    ((hg.2 t ht x u w).derivWithin (hu t ht))

theorem gauge_unique (hM : Closed M) {h : RiemannianMetric M} {s : ℝ}
    (hI : I.OrdConnected) (hs : IsLeast I s) (hu : UniqueDiffOn ℝ I)
    (hg : Solution h g I) (hk : Solution h k I) (he : g s = k s) : EqOn g k I := by
  obtain ⟨P⟩ := Sobolev.Scale.partition_exists hM (bundle M)
  obtain ⟨B,hr⟩ := coefficients hM h P
  have eq := C06_05.smooth_uniqueness _ _ 0 hr.isSystem (Or.inl rfl) I s hI hs
    _ _ (to_system hr hu hg) (to_system hr hu hk) (congrArg sectionOf he)
  exact fun _ ht => section_injective (eq ht)

open IndexGeometry.GEO12.Pullback

theorem pull_eq {f : Auto M} {a b : RiemannianMetric M} (hp : IsPull f a b) :
    b = pulled f a := by
  apply section_injective
  funext x
  exact ext_form (hp x)

theorem generated_unique (hM : Closed M) {b : ℝ} (hb : 0 < b) {h : RiemannianMetric M}
    {φ ψ : ℝ → Auto M} (hg : Solution h g (Icc 0 b))
    (hf : Generates (Icc 0 b) (fun t => -Deturck.W (g t) h) φ)
    (hk : Generates (Icc 0 b) (fun t => -Deturck.W (g t) h) ψ)
    (he : ∀ x, φ 0 x = ψ 0 x) : EqOn φ ψ (Icc 0 b) := by
  let X := fun t => -Deturck.W (g t) h
  have traj (F : ℝ → Auto M) (hF : Generates (Icc 0 b) X F) (x : M) :
      Solves (Icc 0 b) X (fun t => F t x) := by
    refine ⟨?_, fun t ht => hF.2 t ht x⟩
    exact hF.1.comp (f := fun t => (t,x)) (contMDiffOn_id.prodMk contMDiffOn_const)
      (fun _ ht => ⟨ht,mem_univ _⟩)
  let : BoundarylessManifold M.model M := ModelWithCorners.Boundaryless.of_boundary_eq_empty hM.2
  have hu := local_uniqueness hM.2 hb (Strip.gauge_strip hb hg.1 h).within
  have hz := left_mem_Icc.mpr hb.le
  intro t ht
  ext x
  exact ((traj φ hf x).patch ordConnected_Icc).agree ((traj ψ hk x).patch ordConnected_Icc)
    hu (s := 0) ⟨hz,hz⟩ (he x) ⟨ht,ht⟩

/-- A reverse gauge over elapsed time starting at s. -/
structure GaugeData (h : RiemannianMetric M) (G : ℝ → RiemannianMetric M) (s b : ℝ) where
  metric : ℝ → RiemannianMetric M
  motion : ℝ → Auto M
  initial : metric 0 = G s
  start : ∀ x, motion 0 x = x
  solution : Solution h metric (Icc 0 b)
  generates : Generates (Icc 0 b) (fun t => -Deturck.W (metric t) h) motion
  pull : ∀ t ∈ Icc 0 b, IsPull (motion t) (metric t) (G (s+t))

theorem compare (hM : Closed M) {s b : ℝ} (hb : 0 < b) {h : RiemannianMetric M}
    (A : GaugeData h g s b) (B : GaugeData h k s b) (e : g s = k s) :
    ∀ t ∈ Icc 0 b, g (s+t) = k (s+t) := by
  have eq := gauge_unique hM ordConnected_Icc (isLeast_Icc hb.le) (uniqueDiffOn_Icc hb)
    A.solution B.solution (A.initial.trans (e.trans B.initial.symm))
  have gen : Generates (Icc 0 b) (fun t => -Deturck.W (A.metric t) h) B.motion := by
    refine ⟨B.generates.1, fun t ht x => ?_⟩
    dsimp only
    rw [eq ht]
    exact B.generates.2 t ht x
  have ef := generated_unique hM hb A.solution A.generates gen
    (fun x => (A.start x).trans (B.start x).symm)
  intro t ht
  rw [pull_eq (A.pull t ht),pull_eq (B.pull t ht),eq ht,ef ht]

def ReverseGauge : Prop :=
  ∀ {N : Manifold}, Closed N → ∀ (h : RiemannianMetric N) (G : ℝ → RiemannianMetric N)
    (s c : ℝ), s < c → IsFlow G (Icc s c) →
      ∃ d : ℝ, 0 < d ∧ ∀ b ∈ Ioc 0 d, Nonempty (GaugeData h G s b)

theorem restrict_flow {J : Set ℝ} (sub : J ⊆ I) (hg : IsFlow g I) : IsFlow g J :=
  ⟨fun U ho X Y hx hy => (hg.1 U ho X Y hx hy).mono (prod_mono_left sub),
    fun t ht x u v => (hg.2 t (sub ht) x u v).mono sub⟩

theorem uniqueness_of_reverse (rev : ReverseGauge) : Spec.uniqueness := by
  intro N hN J s hJ hs G K hG hK h0 b hb
  have hi := hJ.out hs.1 hb
  let S := {t | G t = K t}
  have hc : IsClosed (S ∩ Icc s b) := by
    let f := fun (z : ℝ → RiemannianMetric N) (t : ℝ) (x : N) =>
      coord x x (sectionOf (z t) x)
    have hcont (z : ℝ → RiemannianMetric N) (hz : IsFlow z J) :
        ContinuousOn (f z) (Icc s b) := by
      apply continuousOn_pi.mpr
      intro x
      have hh : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec N) ∞ (fun t => f z t x) J :=
        (path_coord (smooth_path hz.1) x).comp (contMDiffOn_id.prodMk contMDiffOn_const)
          (fun _ ht => ⟨ht,mem_extChartAt_source x⟩)
      exact hh.continuousOn.mono hi
    have eq : S ∩ Icc s b = {t | t ∈ Icc s b ∧ f G t = f K t} := by
      ext t
      constructor
      · rintro ⟨e,ht⟩
        change G t = K t at e
        exact ⟨ht,by unfold f; rw [e]⟩
      rintro ⟨ht,e⟩
      exact ⟨section_injective (funext fun x => (coord x x).injective (congrFun e x)),ht⟩
    rw [eq]
    exact isClosed_Icc.isClosed_eq (hcont G hG) (hcont K hK)
  apply hc.Icc_subset_of_forall_exists_gt h0 _ (right_mem_Icc.mpr (hs.2 hb))
  intro x hx y hy
  let c := min y b
  have hxc : x < c := lt_min hy hx.2.2
  have sub : Icc x c ⊆ J := (Icc_subset_Icc hx.2.1 (min_le_right y b)).trans hi
  obtain ⟨d,hd,H⟩ := rev hN (G x) G x c hxc (restrict_flow sub hG)
  obtain ⟨e,he,L⟩ := rev hN (G x) K x c hxc (restrict_flow sub hK)
  let r := min (min d e) (c-x)
  have hr : 0 < r := lt_min (lt_min hd he) (sub_pos.mpr hxc)
  obtain ⟨A⟩ := H r ⟨hr,(min_le_left _ _).trans (min_le_left _ _)⟩
  obtain ⟨B⟩ := L r ⟨hr,(min_le_left _ _).trans (min_le_right _ _)⟩
  exact ⟨x+r,compare hN hr A B hx.1 r (right_mem_Icc.mpr hr.le),by linarith,
    by linarith [show r ≤ c-x from min_le_right _ _,show c ≤ y from min_le_left _ _]⟩


/-- Reverse the pullback calculation. The first slot of the two-time
pairing is differentiated using the smooth metric path alone. -/
theorem reverse_variation (hM : Closed M) {b : ℝ} (hb : 0 < b)
    {h : RiemannianMetric M} {φ : ℝ → Auto M}
    (hg : SmoothMetrics g (Icc 0 b))
    (hf : Generates (Icc 0 b) (fun t => -Deturck.W (g t) h) φ)
    (hk : IsFlow k (Icc 0 b))
    (hp : ∀ t ∈ Icc 0 b, IsPull (φ t) (g t) (k t)) :
    Solution h g (Icc 0 b) := by
  let : BoundarylessManifold M.model M :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty hM.2
  obtain ⟨_,hd,hv⟩ := Motion.variation hb hg h hf
  refine ⟨hg,?_⟩
  intro t ht
  have hu := uniqueDiffOn_Icc hb t ht
  suffices H : ∀ (x : M) (v w : Tangent M x),
      HasDerivWithinAt (fun u => Deturck.pairing g φ x v w (u,t))
        (rhs (g t) h (φ t x) (push (φ t) x v) (push (φ t) x w)) (Icc 0 b) t by
    intro y
    obtain ⟨x,rfl⟩ := (φ t).surjective y
    intro v w
    obtain ⟨v,rfl⟩ := (push (φ t) x).surjective v
    obtain ⟨w,rfl⟩ := (push (φ t) x).surjective w
    exact H x v w
  intro x v w
  have hdiag := diagonal_derivative (Deturck.pairing g φ x v w) _ _ hu ht (hd x v w (t,t) ⟨ht,ht⟩)
  have htau : HasDerivWithinAt (fun u => Deturck.pairing g φ x v w (u,u))
      (-2 * ricci (k t) x v w) (Icc 0 b) t :=
    (hk.2 t ht x v w).congr_of_mem (fun u hu' => (hp u hu' x v w).symm) ht
  have he := (hdiag.derivWithin hu).symm.trans (htau.derivWithin hu)
  rw [(hv t ht x v w).derivWithin hu, ← (hp t ht).ricci_eq, ← sub_eq_add_neg] at he
  have hfirst := eval_time (smooth_path hg) ht (φ t x) (push (φ t) x v) (push (φ t) x w)
  have hf' : HasDerivWithinAt (fun u => Deturck.pairing g φ x v w (u,t))
      (derivWithin (fun u => Deturck.pairing g φ x v w (u,t)) (Icc 0 b) t) (Icc 0 b) t :=
    hfirst.differentiableWithinAt.hasDerivWithinAt
  rw [sub_eq_iff_eq_add.mp he] at hf'
  exact hf'

open TensorCalculus (secondForm alongD contraction raiseEnd raise_pair)

/-- Express the target trace in an isometrically transported domain frame. -/
theorem trace_push {f : Auto M} {a b : RiemannianMetric M} (hp : IsPull f a b)
    (B : TensorCalculus.BilinearField M) (x : M) :
    contraction a B (f x) = ∑ i, ∑ j, (gram b x (basis x))⁻¹ i j *
      B (f x) (push f x (basis x i)) (push f x (basis x j)) := by
  let e := (push f x).toLinearEquiv
  let A := raiseEnd a B (f x)
  have ht : contraction a B (f x) = LinearMap.trace ℝ _ A := by
    rw [LinearMap.trace_eq_matrix_trace ℝ (basis (f x)), Matrix.trace, contraction, traceMetric]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    change _ = (basis (f x)).coord i (A (basis (f x) i))
    rw [TensorCalculus.coord_inverse a]
    simp only [A,raise_pair]
  rw [ht, ← LinearMap.trace_conj' A e.symm, LinearMap.trace_eq_matrix_trace ℝ (basis x),
    Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  change (basis x).coord i (e.symm (A (e (basis x i)))) = _
  rw [TensorCalculus.coord_inverse b]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hp]
  change _ * a.g (f x) (e (e.symm (A (e (basis x i))))) _ = _
  rw [LinearEquiv.apply_symm_apply,raise_pair]
  rfl

/-- Intrinsic tension via the pullback connection. -/
def tensionOf (b h : RiemannianMetric M) (f : Auto M) (x : M) : Tangent M (f x) :=
  ∑ i, ∑ j, (gram b x (basis x))⁻¹ i j •
    secondForm h b f (coordField x i) (coordField x j) x

theorem second_difference {f : Auto M} {a b : RiemannianMetric M} (hp : IsPull f a b)
    (h : RiemannianMetric M) (x : M) (u v : Tangent M x) :
    secondForm h b f (extend x u) (extend x v) x =
      leviCivita h (extend (f x) (push f x v)) (f x) (push f x u) -
      leviCivita a (extend (f x) (push f x v)) (f x) (push f x u) := by
  let X := extend x u
  let Y := extend x v
  let S := TensorCalculus.push f Y
  let Z := extend (f x) (push f x v)
  have hs : S x = TensorCalculus.pull f Z x := by
    change mfderiv M.model M.model f x (extend x v x) = extend (f x) (push f x v) (f x)
    rw [extend_self,extend_self]
    rfl
  have hd (m : RiemannianMetric M) :
      alongD f m X (TensorCalculus.pull f Z) x =
        leviCivita m Z (f x) (push f x u) := by
    rw [TensorCalculus.alongD_pull m (immersion f).1 (isOpen_extChartAt_source _)
      (mem_extChartAt_source _) (extend_smooth _ _)]
    unfold TensorCalculus.push Transport.pushed X
    rw [extend_self]
    rfl
  rw [← sub_zero (secondForm h b f _ _ _), ← hp.second_zero x u v]
  change (alongD f h X S x - _) - (alongD f a X S x - _) = _
  rw [sub_sub_sub_cancel_right, ← hd h, ← hd a]
  apply TensorCalculus.coframe_ext
  intro i
  rw [map_sub,map_sub]
  simp only [TensorCalculus.coframe_alongD,hs]
  abel

theorem tension_sign {f : Auto M} {a b : RiemannianMetric M} (hp : IsPull f a b)
    (h : RiemannianMetric M) (x : M) :
    tensionOf b h f x = -Deturck.W a h (f x) := by
  apply metric_ext a (f x)
  intro l
  let Z := coordField (f x) l
  have hz : Z (f x) = basis (f x) l := extend_self _ _
  rw [map_neg, ← hz, Gauge.pairing_eq, trace_push hp]
  simp only [tensionOf, map_sum, map_smul, smul_eq_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he := Gauge.form_eval a h Z (f x) (TensorCalculus.diff_extend (push f x (basis x i)))
    (TensorCalculus.diff_extend (push f x (basis x j)))
  simp only [Gauge.B,nabla,extend_self] at he
  rw [he,coordField,coordField,second_difference hp,← neg_sub, map_neg,mul_neg]

open scoped Topology
open Filter

theorem along_eq (f : Auto M) (h : RiemannianMetric M) (x : M) (u v : Tangent M x) :
    alongD f h (extend x u) (TensorCalculus.push f (extend x v)) x =
      MapEnergy.pullbackDerivative h f (TensorCalculus.push f (extend x v)) x u := by
  let S := TensorCalculus.push f (extend x v)
  let X := extend x u
  let Z := extend (f x) (S x)
  let C : M → Model M := fun y => components (f x) (f y) (S y)
  let D := mfderiv M.model 𝓘(ℝ, Model M) (extChartAt M.model (f x)) (f x)
  have hc : MDifferentiableAt M.model 𝓘(ℝ, Model M) C x := by
    apply mdifferentiableAt_pi_space.mpr
    intro i
    exact TensorCalculus.coeff_diff (immersion f).1 (isOpen_extChartAt_source x)
      (mem_extChartAt_source x) (TensorCalculus.along_push (immersion f).1
        (isOpen_extChartAt_source x) (extend_smooth x v)) i
  have hv : alongD f h X (TensorCalculus.pull f Z) x =
      leviCivita h Z (f x) (MapEnergy.differential f x u) := by
    rw [TensorCalculus.alongD_pull h (immersion f).1 (isOpen_extChartAt_source _)
      (mem_extChartAt_source _) (extend_smooth _ _)]
    unfold TensorCalculus.push Transport.pushed X
    rw [extend_self]
    rfl
  change alongD f h X S x =
    D.inverse (mfderiv M.model 𝓘(ℝ, Model M) C x u) +
      leviCivita h Z (f x) (MapEnergy.differential f x u)
  rw [← hv]
  apply TensorCalculus.coframe_ext
  intro i
  let π : Model M →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hp : MDifferentiableAt 𝓘(ℝ, Model M) 𝓘(ℝ, ℝ) π (C x) :=
    π.differentiable.differentiableAt.mdifferentiableAt
  have h1 : d (TensorCalculus.coeff f S (f x) i) x (X x) =
      TensorCalculus.coframe (f x) i (f x)
        (D.inverse (mfderiv M.model 𝓘(ℝ, Model M) C x u)) := by
    have hi : D.IsInvertible := isInvertible_mfderiv_extChartAt (mem_extChartAt_source _)
    change mfderiv M.model _ (π ∘ C) x (extend x u x) =
      π (D (D.inverse (mfderiv M.model 𝓘(ℝ, Model M) C x u)))
    rw [extend_self,mfderiv_comp_apply x hp hc,mfderiv_eq_fderiv,π.fderiv]
    have e (z : Model M) : z = D (D.inverse z) := hi.inverse_apply_eq.mp rfl
    exact congrArg π (e _) 
  have h2 : d (TensorCalculus.coeff f (TensorCalculus.pull f Z) (f x) i) x (X x) = 0 := by
    have eq : TensorCalculus.coeff f (TensorCalculus.pull f Z) (f x) i =ᶠ[𝓝 x]
        fun _ => TensorCalculus.coframe (f x) i (f x) (S x) := by
      filter_upwards [(f.continuous.continuousAt (x := x)) ((isOpen_extChartAt_source (I := M.model) (f x)).mem_nhds (mem_extChartAt_source _))] with y hy
      exact Motion.coframe_extend (f x) (f y) hy (S x) i
    rw [TensorCalculus.d_congr eq,d,mfderiv_const]
    rfl
  have hz : TensorCalculus.pull f Z x = S x := extend_self _ _
  rw [map_add,TensorCalculus.coframe_alongD,TensorCalculus.coframe_alongD,h1,h2,hz]
  ring

theorem intrinsic_tension (f : Auto M) (b h : RiemannianMetric M) (x : M) :
    MapEnergy.tension b h f x = tensionOf b h f x := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold secondForm
  rw [Pi.sub_apply,coordField,coordField,along_eq]
  simp only [TensorCalculus.push,Transport.pushed,nabla,extend_self]
  rfl

theorem pull_inverse (f : Auto M) (a : RiemannianMetric M) :
    IsPull f (pulled f.symm a) a := by
  have e : pulled f (pulled f.symm a) = pulled (f.trans f.symm) a := by
    apply section_injective
    funext x
    apply ext_form
    intro u v
    change _ = a.g ((f.trans f.symm) x) (push (f.trans f.symm) x u)
      (push (f.trans f.symm) x v)
    rw [push_trans]
    rfl
  have eq := e.trans (pulled_start (fun x => f.symm_apply_apply x) a)
  intro x u v
  exact congrArg (fun m : RiemannianMetric M => m.g x u v) eq.symm

/-- Harmonic map heat for the time-dependent domain metric. -/
def HeatMotion (h : RiemannianMetric M) (G : ℝ → RiemannianMetric M) (b : ℝ)
    (F : ℝ → Auto M) : Prop :=
  Family (Icc 0 b) F ∧ Family (Icc 0 b) (fun t => (F t).symm) ∧
    (∀ x, F 0 x = x) ∧ ∀ t ∈ Icc 0 b, ∀ x,
      velocity (fun u => F u x) (Icc 0 b) t = MapEnergy.tension (G t) h (F t) x

theorem gauge_of_heat (hM : Closed M) {s b : ℝ} (hb : 0 < b) {h : RiemannianMetric M}
    {F : ℝ → Auto M} (hk : IsFlow (fun t => k (s+t)) (Icc 0 b))
    (hf : HeatMotion h (fun t => k (s+t)) b F) :
    Nonempty (GaugeData h k s b) := by
  let K := fun t => k (s+t)
  let G := fun t => pulled (F t).symm (K t)
  have hs : SmoothMetrics G (Icc 0 b) :=
    Motion.smooth_pull (uniqueDiffOn_Icc hb) hk.1 hf.2.1
  have hp (t : ℝ) : IsPull (F t) (G t) (K t) := pull_inverse _ _
  have he : Generates (Icc 0 b) (fun t => -Deturck.W (G t) h) F := by
    refine ⟨hf.1,fun t ht x => ?_⟩
    rw [hf.2.2.2 t ht x,intrinsic_tension]
    exact tension_sign (hp t) h x
  have h0 : G 0 = k s := by
    have hid (x : M) : (F 0).symm x = x := (F 0).injective
      (((F 0).apply_symm_apply x).trans (hf.2.2.1 x).symm)
    exact (pulled_start hid (K 0)).trans (by simp [K])
  exact ⟨⟨G,F,h0,hf.2.2.1,reverse_variation hM hb hs he hk (fun t _ => hp t),
    he,fun t _ => hp t⟩⟩

theorem translate_flow {s c : ℝ} (hk : IsFlow k (Icc s c)) :
    IsFlow (fun t => k (s+t)) (Icc 0 (c-s)) := by
  have hm : MapsTo (fun t => s+t) (Icc 0 (c-s)) (Icc s c) := by
    rintro t ⟨h1,h2⟩
    exact ⟨by dsimp; linarith,by dsimp; linarith⟩
  constructor
  · intro U ho X Y hX hY
    have ha : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => s+p.1) (Icc 0 (c-s) ×ˢ U) := contMDiffOn_const.add contMDiffOn_fst
    exact (hk.1 U ho X Y hX hY).comp (ha.prodMk contMDiffOn_snd)
      (fun p hp => ⟨hm hp.1,hp.2⟩)
  · intro t ht x v w
    have hd : HasDerivWithinAt (fun u => s+u) 1 (Icc 0 (c-s)) t :=
      (hasDerivWithinAt_id t _).const_add s
    simpa only [mul_one, Function.comp_def] using
      (hk.2 _ (hm ht) x v w).comp t hd hm

def HeatExistence : Prop :=
  ∀ {N : Manifold}, Closed N → ∀ (h : RiemannianMetric N) (G : ℝ → RiemannianMetric N)
    (T : ℝ), 0 < T → SmoothMetrics G (Icc 0 T) →
      ∃ d ∈ Ioc 0 T, ∃ F, HeatMotion h G d F

theorem reverse_of_heat (exist : HeatExistence) : ReverseGauge := by
  intro N hN h G s c hsc hg
  have hk := translate_flow hg
  obtain ⟨d,hd,F,hF⟩ := exist hN h _ _ (sub_pos.mpr hsc) hk.1
  refine ⟨d,hd.1,?_⟩
  intro b hb
  have sub : Icc 0 b ⊆ Icc 0 d := Icc_subset_Icc_right hb.2
  refine gauge_of_heat hN hb.1 (restrict_flow (Icc_subset_Icc_right (hb.2.trans hd.2)) hk)
    (F := F) ⟨hF.1.mono (prod_mono_left sub),hF.2.1.mono (prod_mono_left sub),hF.2.2.1,?_⟩
  intro t ht x
  have hc : ContMDiffOn 𝓘(ℝ, ℝ) N.model ∞ (fun u => F u x) (Icc 0 d) :=
    hF.1.comp (f := fun u => (u,x)) (contMDiffOn_id.prodMk contMDiffOn_const)
      (fun _ hu => ⟨hu,mem_univ _⟩)
  rw [← hF.2.2.2 t (sub ht) x, velocity, velocity,
    mfderivWithin_subset sub (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr
      (uniqueDiffOn_Icc hb.1 t ht)) (hc.mdifferentiableOn (by simp) t (sub ht))]

theorem uniqueness_of_heat (exist : HeatExistence) : Spec.uniqueness :=
  uniqueness_of_reverse (reverse_of_heat exist)

theorem uniform_near_zero {X : Type} [TopologicalSpace X] [CompactSpace X]
    {P : ℝ × X → Prop} (h : ∀ x : X, ∀ᶠ p in 𝓝 ((0:ℝ),x), P p) :
    ∃ b : ℝ, 0 < b ∧ ∀ t ∈ Icc 0 b, ∀ x, P (t,x) := by
  obtain ⟨U,V,hU,_,h0,hV,hsub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0:ℝ))) (isCompact_univ (X := X))
    (isOpen_interior (s := {p | P p})) (by
      rintro ⟨t,x⟩ ⟨ht,_⟩
      change t = 0 at ht
      subst t
      exact mem_interior_iff_mem_nhds.mpr (h x))
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp hU 0 (h0 rfl)
  refine ⟨r/2,by positivity,fun t ht x => interior_subset (hsub (a := (t,x)) ⟨hs ?_,hV trivial⟩)⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
  linarith [ht.2]

section Inverse
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem graph_inverse {A : ℝ × E → E} {x : E}
    (ha : ∀ᶠ p in 𝓝 ((0:ℝ),x), ContDiffAt ℝ ∞ A p)
    (he : ∀ᶠ y in 𝓝 x, A (0,y) = y) :
    ∃ K : ℝ × E → E, (∀ᶠ p in 𝓝 ((0:ℝ),x), ContDiffAt ℝ ∞ K p) ∧
      (∀ᶠ p in 𝓝 ((0:ℝ),x), K (p.1,A p) = p.2) ∧
      (∀ᶠ p in 𝓝 ((0:ℝ),x), A (p.1,K p) = p.2) := by
  let B : ℝ × E → ℝ × E := fun z => (z.1,A z)
  let p := ((0:ℝ),x)
  have bp : B p = p := Prod.ext rfl he.self_of_nhds
  have hs : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ B q :=
    ha.mono fun _ h => contDiffAt_fst.prodMk h
  have hb := hs.self_of_nhds
  let D := fderiv ℝ B p
  have hd : HasFDerivAt B D p := (hb.differentiableAt (by simp)).hasFDerivAt
  let L := ContinuousLinearMap.inr ℝ ℝ E
  have hl : D.comp L = L := by
    have eq : B ∘ L =ᶠ[𝓝 x] L := he.mono fun y hy => Prod.ext rfl hy
    exact (hd.comp x L.hasFDerivAt).unique (L.hasFDerivAt.congr_of_eventuallyEq eq)
  have hi : Function.Injective D := by
    intro a b e
    have ef : a.1 = b.1 := by
      have hfst := hd.fst.unique (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
      exact (DFunLike.congr_fun hfst a).symm.trans
        ((congrArg Prod.fst e).trans (DFunLike.congr_fun hfst b))
    have hz : a-b = L (a.2-b.2) := Prod.ext (sub_eq_zero.mpr ef) rfl
    have hd' : D (a-b) = a-b := by
      rw [hz]
      exact DFunLike.congr_fun hl _
    rw [map_sub,e,sub_self] at hd'
    exact sub_eq_zero.mp hd'.symm
  have bij : Function.Bijective D.toLinearMap :=
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  let e := (LinearEquiv.ofBijective D.toLinearMap bij).toContinuousLinearEquiv
  have hde : HasFDerivAt B (e : (ℝ × E) →L[ℝ] ℝ × E) p := hd
  let g := hb.toOpenPartialHomeomorph B hde (by simp)
  have hp : p ∈ g.source := hb.mem_toOpenPartialHomeomorph_source hde (by simp)
  have ht : p ∈ g.target := bp ▸ (show B p ∈ g.target from g.map_source hp)
  have heg : g.symm p = p := by
    have h : g.symm (B p) = p := g.left_inv hp
    rwa [bp] at h
  have hi' : D.IsInvertible := ⟨e,rfl⟩
  have hn : Tendsto g.symm (𝓝 p) (𝓝 p) := by simpa only [heg] using (g.symm.continuousAt ht).tendsto
  refine ⟨fun q => (g.symm q).2, ?_, ?_, ?_⟩
  · have hi'' := (hb.continuousAt_fderiv (by simp)).eventually hi'.eventually_nhds
    filter_upwards [g.open_target.mem_nhds ht,hn.eventually hs,hn.eventually hi''] with q hq hq' he'
    obtain ⟨e',he'⟩ := he'
    have hdq : HasFDerivAt B (e' : (ℝ × E) →L[ℝ] ℝ × E) (g.symm q) := by
      rw [he']
      exact (hq'.differentiableAt (by simp)).hasFDerivAt
    exact (g.contDiffAt_symm hq hdq hq').snd
  · filter_upwards [g.open_source.mem_nhds hp] with q hq
    exact congrArg Prod.snd (g.left_inv hq)
  · filter_upwards [g.open_target.mem_nhds ht] with q hq
    have h : B (g.symm q) = q := g.right_inv hq
    have h1 := congrArg Prod.fst h
    change (g.symm q).1 = q.1 at h1
    change A (q.1,(g.symm q).2) = q.2
    rw [← h1,Prod.mk.eta]
    exact congrArg Prod.snd h

end Inverse

/-- Smooth chart coordinates localized by a scalar cutoff. -/
theorem cut_chart (hM : Closed M) (x : M) :
    ∃ f : M → Model M, ContMDiff M.model 𝓘(ℝ, Model M) ∞ f ∧
      f =ᶠ[𝓝 x] Sobolev.chart x := by
  let := hM.1
  let e := Sobolev.chart x
  have ho : IsOpen e.source := isOpen_extChartAt_source x
  have hx : x ∈ e.source := mem_extChartAt_source x
  obtain ⟨f,h0,h1,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed M.model (n := ⊤)
    ho.isClosed_compl (isClosed_singleton (x := x))
    (disjoint_compl_left.mono_right (singleton_subset_iff.mpr hx))
  refine ⟨fun y => f y • e y, ?_, ?_⟩
  · intro y
    by_cases hy : y ∈ e.source
    · have he : ContMDiffAt M.model 𝓘(ℝ, Model M) ∞ e y :=
        contMDiffAt_extChartAt' (by simpa [e] using hy)
      exact (f.contMDiff y).smul he
    · apply (contMDiffAt_const (c := (0 : Model M))).congr_of_eventuallyEq
      filter_upwards [h0.filter_mono (nhds_le_nhdsSet hy)] with z hz
      simp [hz]
  · filter_upwards [h1.filter_mono (nhds_le_nhdsSet (mem_singleton x))] with z hz
    simp [hz,e]

theorem chart_extension (hM : Closed M) {b : ℝ} (hb : 0 < b)
    {F : ℝ → M → M} (hs : SmoothSlices (Icc 0 b) F) (h0 : ∀ x, F 0 x = x) (x : M) :
    ∃ H : ℝ × M → Model M, (∀ᶠ z in 𝓝 ((0:ℝ),x), ContMDiffAt (𝓘(ℝ, ℝ).prod M.model)
      𝓘(ℝ, Model M) ∞ H z) ∧
      ∀ᶠ z in 𝓝[Icc 0 b ×ˢ (univ : Set M)] ((0:ℝ),x),
        F z.1 z.2 ∈ (Sobolev.chart x).source ∧ H z = Sobolev.chart x (F z.1 z.2) := by
  let : BoundarylessManifold M.model M :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty hM.2
  obtain ⟨f,hf,he⟩ := cut_chart hM x
  obtain ⟨H,hH,hE⟩ := Strip.local_extension hb (left_mem_Icc.mpr hb.le) x
    (fun z => f (F z.1 z.2)) (hf.comp_contMDiffOn
      (ContMDiffOn.mono hs (prod_mono_right (subset_univ _))))
  have ht : Tendsto (fun z : ℝ × M => F z.1 z.2)
      (𝓝[Icc 0 b ×ˢ univ] ((0:ℝ),x)) (𝓝 x) := by
    have hc := (ContMDiffOn.continuousOn hs ((0:ℝ),x)
      ⟨left_mem_Icc.mpr hb.le,trivial⟩).tendsto
    simpa only [h0] using hc
  refine ⟨H,hH,?_⟩
  filter_upwards [hE,ht.eventually he,ht ((isOpen_extChartAt_source (I := M.model) x).mem_nhds
    (mem_extChartAt_source x))] with z hz he' hs'
  exact ⟨hs',hz.trans he'⟩


def InverseGerms (F : ℝ → M → M) (I : Set ℝ) : Prop :=
  ∀ x : M, ∃ H : ℝ × M → M,
    (∀ᶠ p in 𝓝 ((0:ℝ),x), ContMDiffAt (𝓘(ℝ, ℝ).prod M.model) M.model ∞ H p) ∧
    (∀ᶠ p in 𝓝 ((0:ℝ),x), p.1 ∈ I → H (p.1,F p.1 p.2) = p.2) ∧
    (∀ᶠ p in 𝓝 ((0:ℝ),x), p.1 ∈ I → F p.1 (H p) = p.2)

theorem inverse_germs (hM : Closed M) {b : ℝ} (hb : 0 < b)
    {F : ℝ → M → M} (hs : SmoothSlices (Icc 0 b) F) (h0 : ∀ x, F 0 x = x) :
    InverseGerms F (Icc 0 b) := by
  let : BoundarylessManifold M.model M :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty hM.2
  intro x
  let e := Sobolev.chart x
  let p := ((0:ℝ),x)
  let q := ((0:ℝ),e x)
  have hx : x ∈ e.source := mem_extChartAt_source x
  have hy : e x ∈ interior e.target :=
    ModelWithCorners.isInteriorPoint_iff.mp BoundarylessManifold.isInteriorPoint
  have ht : ∀ᶠ y in 𝓝 (e x), y ∈ interior e.target := isOpen_interior.mem_nhds hy
  have hi (y : Model M) (h : y ∈ interior e.target) :
      ContMDiffAt 𝓘(ℝ, Model M) M.model ∞ e.symm y :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) x (interior_subset h)).contMDiffAt
      (mem_interior_iff_mem_nhds.mp h)
  obtain ⟨A,ha,hf⟩ := chart_extension hM hb hs h0 x
  have hF := eventually_nhdsWithin_iff.mp hf
  let L := fun z : ℝ × Model M => (z.1,e.symm z.2)
  have hl (z : ℝ × Model M) (hz : z.2 ∈ interior e.target) :
      ContMDiffAt 𝓘(ℝ, ℝ × Model M) (𝓘(ℝ, ℝ).prod M.model) ∞ L z :=
    contDiffAt_fst.contMDiffAt.prodMk ((hi _ hz).comp z contDiffAt_snd.contMDiffAt)
  have hL : Tendsto L (𝓝 q) (𝓝 p) := by
    have h := (hl q hy).continuousAt.tendsto
    rwa [show L q = p from Prod.ext rfl (e.left_inv hx)] at h
  have hA : ∀ᶠ z in 𝓝 q, ContDiffAt ℝ ∞ (A ∘ L) z := by
    filter_upwards [hL.eventually ha,(continuousAt_snd (p := q)).eventually ht] with z hz hy'
    exact (hz.comp z (hl z hy')).contDiffAt
  have hE : ∀ᶠ y in 𝓝 (e x), (A ∘ L) (0,y) = y := by
    have h : Tendsto (fun y => ((0:ℝ),y)) (𝓝 (e x)) (𝓝 q) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [(hL.comp h).eventually hF,ht] with y he hy'
    exact (he ⟨left_mem_Icc.mpr hb.le,trivial⟩).2.trans
      ((congrArg e (h0 _)).trans (e.right_inv (interior_subset hy')))
  obtain ⟨K,hK,hleft,hright⟩ := graph_inverse hA hE
  let R := fun z : ℝ × M => (z.1,e z.2)
  have hr (z : ℝ × M) (hz : z.2 ∈ e.source) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ × Model M) ∞ R z := by
    have hc : ContMDiffAt M.model 𝓘(ℝ, Model M) ∞ e z.2 :=
      contMDiffAt_extChartAt' (by simpa [e] using hz)
    exact contMDiffAt_fst.prodMk_space (hc.comp z contMDiffAt_snd)
  have hR : Tendsto R (𝓝 p) (𝓝 q) := (hr p hx).continuousAt
  have hn : ∀ᶠ z in 𝓝 p, z.2 ∈ e.source :=
    continuousAt_snd ((isOpen_extChartAt_source x).mem_nhds hx)
  have hk0 : K q = e x := by
    have h := hleft.self_of_nhds
    change K (0,(A ∘ L) (0,e x)) = e x at h
    rwa [hE.self_of_nhds] at h
  have hkr : Tendsto (K ∘ R) (𝓝 p) (𝓝 (e x)) := by
    have h := hK.self_of_nhds.continuousAt.tendsto.comp hR
    rwa [hk0] at h
  let H := e.symm ∘ K ∘ R
  have hH : Tendsto H (𝓝 p) (𝓝 x) := by
    have h := (hi _ hy).continuousAt.tendsto.comp hkr
    rwa [e.left_inv hx] at h
  refine ⟨H,?_,?_,?_⟩
  · filter_upwards [hn,hR.eventually hK,hkr.eventually ht] with z hz hk htz
    exact (hi _ htz).comp z (hk.contMDiffAt.comp z (hr z hz))
  · filter_upwards [hn,hR.eventually hleft,hF] with z hz he hf'
    intro h
    have eq : L (R z) = z := Prod.ext rfl (e.left_inv hz)
    change K (z.1,A (L (R z))) = e z.2 at he
    rw [eq,(hf' ⟨h,trivial⟩).2] at he
    exact (congrArg e.symm he).trans (e.left_inv hz)
  · have ht' : Tendsto (fun z : ℝ × M => (z.1,H z)) (𝓝 p) (𝓝 p) :=
      continuousAt_fst.tendsto.prodMk_nhds hH
    filter_upwards [hn,hR.eventually hright,ht'.eventually hF] with z hz he hf'
    intro h
    obtain ⟨hm,ha'⟩ := hf' ⟨h,trivial⟩
    exact e.injOn hm hz (ha'.symm.trans he)

/-- No connectedness assumption is needed. At distinct points continuity
separates images, and near the diagonal the local inverse separates them. -/
theorem uniform_injection (hM : Closed M) {F : ℝ → M → M} (h : InverseGerms F I)
    (hs : SmoothSlices I F) (hz : 0 ∈ I) (h0 : ∀ x, F 0 x = x) :
    ∃ b : ℝ, 0 < b ∧ ∀ t ∈ Icc 0 b, t ∈ I → Function.Injective (F t) := by
  let := hM.1
  let P := fun p : ℝ × M × M => p.1 ∈ I → F p.1 p.2.1 = F p.1 p.2.2 → p.2.1 = p.2.2
  suffices H : ∀ z, ∀ᶠ p in 𝓝 ((0:ℝ),z), P p by
    obtain ⟨b,hb,he⟩ := uniform_near_zero H
    exact ⟨b,hb,fun t ht hi x y => he t ht (x,y) hi⟩
  rintro ⟨x,y⟩
  let L := fun p : ℝ × M × M => (p.1,p.2.1)
  let R := fun p : ℝ × M × M => (p.1,p.2.2)
  have hl : Continuous L := continuous_fst.prodMk continuous_snd.fst
  have hr : Continuous R := continuous_fst.prodMk continuous_snd.snd
  by_cases e : x = y
  · subst y
    have ha : Tendsto L (𝓝 ((0:ℝ),x,x)) (𝓝 ((0:ℝ),x)) := hl.continuousAt
    have hb : Tendsto R (𝓝 ((0:ℝ),x,x)) (𝓝 ((0:ℝ),x)) := hr.continuousAt
    obtain ⟨H,_,he,_⟩ := h x
    filter_upwards [ha.eventually he,hb.eventually he] with p hp hq
    intro ht eq
    exact (hp ht).symm.trans ((congrArg H (Prod.ext (rfl : p.1 = p.1) eq)).trans (hq ht))
  let S := I ×ˢ (univ : Set (M × M))
  have hc (z : M) : Tendsto (fun p : ℝ × M => F p.1 p.2)
      (𝓝[I ×ˢ univ] ((0:ℝ),z)) (𝓝 z) := by
    simpa only [h0] using (ContMDiffOn.continuousOn hs ((0:ℝ),z) ⟨hz,trivial⟩).tendsto
  have ha : Tendsto L (𝓝[S] (0,x,y)) (𝓝[I ×ˢ univ] (0,x)) :=
    hl.continuousWithinAt.tendsto_nhdsWithin (fun _ hp => ⟨hp.1,trivial⟩)
  have hb : Tendsto R (𝓝[S] (0,x,y)) (𝓝[I ×ˢ univ] (0,y)) :=
    hr.continuousWithinAt.tendsto_nhdsWithin (fun _ hp => ⟨hp.1,trivial⟩)
  have hn := ((hc x).comp ha).prodMk_nhds ((hc y).comp hb)
  have hn' : ∀ᶠ p in 𝓝[S] (0,x,y), F p.1 p.2.1 ≠ F p.1 p.2.2 :=
    hn (isClosed_diagonal.isOpen_compl.mem_nhds e)
  filter_upwards [eventually_nhdsWithin_iff.mp hn'] with p hp
  exact fun ht eq => (hp ⟨ht,trivial⟩ eq).elim

def LocalRight (F : ℝ → M → M) (I : Set ℝ) (p : ℝ × M) : Prop :=
  ∃ H : ℝ × M → M, ContMDiffAt (𝓘(ℝ, ℝ).prod M.model) M.model ∞ H p ∧
    ∀ᶠ q in 𝓝 p, q.1 ∈ I → F q.1 (H q) = q.2

theorem uniform_right (hM : Closed M) {F : ℝ → M → M} (h : InverseGerms F I) :
    ∃ b : ℝ, 0 < b ∧ ∀ t ∈ Icc 0 b, ∀ x, LocalRight F I (t,x) := by
  let := hM.1
  apply uniform_near_zero (P := LocalRight F I)
  intro x
  obtain ⟨H,hH,_,he⟩ := h x
  filter_upwards [hH,eventually_eventually_nhds.mpr he] with p hp hq
  exact ⟨H,hp,hq⟩

theorem globalize {F : ℝ → M → M} (hs : SmoothSlices I F)
    (hi : ∀ t ∈ I, Function.Injective (F t)) (hr : ∀ t ∈ I, ∀ x, LocalRight F I (t,x)) :
    ∃ φ : ℝ → Auto M, Family I φ ∧ Family I (fun t => (φ t).symm) ∧
      ∀ t ∈ I, (φ t : M → M) = F t := by
  classical
  have hb (t) (ht : t ∈ I) : Function.Bijective (F t) := by
    refine ⟨hi t ht,fun y => ?_⟩
    obtain ⟨H,_,he⟩ := hr t ht y
    exact ⟨H (t,y),he.self_of_nhds ht⟩
  let K := fun t => if ht : t ∈ I then (Equiv.ofBijective (F t) (hb t ht)).symm else Equiv.refl M
  have inv (t) (ht : t ∈ I) (x) : F t (K t x) = x := by
    rw [show K t = _ from dite_eq_left ht]
    exact (Equiv.ofBijective (F t) (hb t ht)).apply_symm_apply _
  have hk : SmoothSlices I (fun t => K t) := by
    rintro ⟨t,x⟩ ⟨ht,_⟩
    obtain ⟨H,hH,he⟩ := hr t ht x
    have eq (q : ℝ × M) (hq : q.1 ∈ I) (e : F q.1 (H q) = q.2) : K q.1 q.2 = H q :=
      hi _ hq ((inv _ hq _).trans e.symm)
    apply hH.contMDiffWithinAt.congr_of_eventuallyEq _ (eq (t,x) ht (he.self_of_nhds ht))
    filter_upwards [eventually_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds] with q hq e
    exact eq q hq.1 (e hq.1)
  let φ : ℝ → Auto M := fun t => if ht : t ∈ I then
    { toEquiv := ⟨F t,K t,fun x => hi t ht (inv _ ht _),inv _ ht⟩
      contMDiff_toFun := hs.slice ht
      contMDiff_invFun := hk.slice ht }
    else Diffeomorph.refl M.model M ∞
  have app (t) (ht : t ∈ I) : (φ t : M → M) = F t := by
    simp only [φ,dite_eq_left ht]
    rfl
  refine ⟨φ,ContMDiffOn.congr hs (fun p hp => congrFun (app _ hp.1) _),?_,app⟩
  apply ContMDiffOn.congr hk
  intro p hp
  simp only [φ,dite_eq_left hp.1]
  rfl

def LocalHeatExistence : Prop :=
  ∀ {N : Manifold}, Closed N → ∀ (h : RiemannianMetric N) (G : ℝ → RiemannianMetric N)
    (T : ℝ), 0 < T → SmoothMetrics G (Icc 0 T) →
      ∃ d ∈ Ioc 0 T, ∃ F : ℝ → N → N, SmoothSlices (Icc 0 d) F ∧
        (∀ x, F 0 x = x) ∧ ∀ t ∈ Icc 0 d, ∀ x,
          velocity (fun u => F u x) (Icc 0 d) t = MapEnergy.tension (G t) h (F t) x

theorem heat_of_local (hl : LocalHeatExistence) : HeatExistence := by
  intro N hN h G T hT hG
  obtain ⟨d,hd,F,hs,h0,he⟩ := hl hN h G T hT hG
  have hf := inverse_germs hN hd.1 hs h0
  obtain ⟨a,ha,hi⟩ := uniform_injection hN hf hs (left_mem_Icc.mpr hd.1.le) h0
  obtain ⟨c,hc,hr⟩ := uniform_right hN hf
  let b := min d (min a c)
  have hb : 0 < b := lt_min hd.1 (lt_min ha hc)
  have bd : b ≤ d := min_le_left _ _
  have sub : Icc 0 b ⊆ Icc 0 d := Icc_subset_Icc_right bd
  obtain ⟨φ,hφ,hψ,happ⟩ := globalize (F := F) (I := Icc 0 b)
    (ContMDiffOn.mono hs (prod_mono_left sub))
    (fun t ht => hi t ⟨ht.1,ht.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩ (sub ht))
    (fun t ht x => by
      obtain ⟨H,hH,hq⟩ := hr t ⟨ht.1,ht.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩ x
      exact ⟨H,hH,hq.mono fun _ h hu => h (sub hu)⟩)
  refine ⟨b,⟨hb,bd.trans hd.2⟩,φ,hφ,hψ,fun x =>
    (congrFun (happ 0 (left_mem_Icc.mpr hb.le)) x).trans (h0 x),?_⟩
  intro t ht x
  have hm : ContMDiffOn 𝓘(ℝ, ℝ) N.model ∞ (fun u => F u x) (Icc 0 d) :=
    ContMDiffOn.comp hs (f := fun u => (u,x)) (contMDiffOn_id.prodMk contMDiffOn_const)
      (fun _ hu => ⟨hu,mem_univ _⟩)
  have eq : (fun u => φ u x) =ᶠ[𝓝[Icc 0 b] t] (fun u => F u x) :=
    eventuallyEq_of_mem self_mem_nhdsWithin (fun u hu => congrFun (happ u hu) x)
  unfold velocity
  rw [happ t ht,eq.mfderivWithin_eq (congrFun (happ t ht) x),
    mfderivWithin_subset sub (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr
      (uniqueDiffOn_Icc hb t ht)) (hm.mdifferentiableOn (by simp) t (sub ht))]
  exact he t (sub ht) x


namespace TimeExtension
open TensorCalculus (coframe coframe_smooth)
abbrev Space (M : Manifold) := 𝓘(ℝ, ℝ).prod M.model

/-- Extend individual coordinates on a compactly supported patch. The
index argument makes this applicable to every actual matrix entry,
including for a rank zero metric bundle where there are no entries. -/
theorem extend_scalar (hM : Closed M) {b : ℝ} (hb : 0 < b) (i : Ix M)
    {U K : Set M} (ho : IsOpen U) (hk : IsClosed K) (hu : K ⊆ U)
    {f : ℝ × M → ℝ} (hs : Strip.RegularOn (Icc 0 b) U f) :
    ∃ H : ℝ × M → ℝ, ContMDiff (Space M) 𝓘(ℝ,ℝ) ∞ H ∧ EqOn H f (Icc 0 b ×ˢ K) := by
  let : BoundarylessManifold M.model M :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty hM.2
  let := hM.1
  obtain ⟨χ,hz,he,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed M.model (n := ⊤)
    ho.isClosed_compl hk (disjoint_compl_left.mono_right hu)
  let L := fun z : ℝ × M => χ z.2 * f z
  have hl : Strip.RegularOn (Icc 0 b) univ L := by
    intro z hz'
    by_cases h : z.2 ∈ U
    · have hh := ((χ.contMDiff z.2).comp z contMDiffAt_snd
        (I := Space M)).contMDiffWithinAt (s := Icc 0 b ×ˢ U)
      exact (hh.mul (hs z ⟨hz'.1,h⟩)).mono_of_mem_nhdsWithin
        (mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
          (continuousAt_snd (ho.mem_nhds h)))) (fun _ h' => ⟨h'.1.1,h'.2⟩))
    · apply ContMDiffAt.contMDiffWithinAt
      apply (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [(continuousAt_snd (p := z)).eventually
        (hz.filter_mono (nhds_le_nhdsSet h))] with y hy
      simp [L,hy]
  let D := Icc 0 b ×ˢ K
  let S : ℝ × M → Set ℝ := fun z => {r | z ∈ D → r = f z}
  have hc (z) : Convex ℝ (S z) := by
    by_cases h : z ∈ D
    · simp [S,h]
    · simpa [S,h] using (convex_univ : Convex ℝ (univ : Set ℝ))
  suffices H : ∀ z : ℝ × M, ∃ V ∈ 𝓝 z, ∃ g : ℝ × M → ℝ,
      ContMDiffOn (Space M) 𝓘(ℝ,ℝ) ∞ g V ∧ ∀ y ∈ V, g y ∈ S y by
    obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local (Space M) (n := ⊤) hc H
    exact ⟨g,g.contMDiff,fun z h => hg z h⟩
  rintro ⟨t,x⟩
  by_cases h : (t,x) ∈ D
  · obtain ⟨H,hH,hE⟩ := Strip.local_extension hb h.1 x (fun z _ => L z)
      (contMDiffOn_pi_module_iff.mpr fun _ => hl.mono (prod_mono_right (subset_univ _)))
    have hnear := hH.and (eventually_nhdsWithin_iff.mp hE)
    refine ⟨_,hnear,fun z => H z i,?_,?_⟩
    · intro z hz'
      exact ((ContinuousLinearMap.proj i : Model M →L[ℝ] ℝ).contMDiff.contMDiffAt.comp z
        hz'.1).contMDiffWithinAt
    · intro z hz' hd
      have eq : H z i = L z := congrFun (hz'.2 ⟨hd.1,trivial⟩) i
      have hh : χ z.2 = 1 := (he.filter_mono (nhds_le_nhdsSet hd.2)).self_of_nhds
      simpa only [L,hh,one_mul] using eq
  · exact ⟨Dᶜ,(isClosed_Icc.prod hk).isOpen_compl.mem_nhds h,fun _ => 0,
      contMDiffOn_const,fun _ hy hd => (hy hd).elim⟩

def SmoothForms (B : ℝ → MetricBundle.Field M) : Prop :=
  ∀ U : Set M, IsOpen U → ∀ X Y, VectorFieldOn M U X → VectorFieldOn M U Y →
    ∀ z : ℝ × M, z.2 ∈ U → ContMDiffAt (Space M) 𝓘(ℝ,ℝ) ∞
      (fun p => (B p.1 p.2).val (X p.2) (Y p.2)) z

theorem extend_patch (hM : Closed M) {b : ℝ} (hb : 0 < b)
    (hg : SmoothMetrics g (Icc 0 b)) (c : M) (χ : M → ℝ)
    (hχ : ScalarOn M univ χ) (hc : tsupport χ ⊆ (Sobolev.chart c).source) :
    ∃ B : ℝ → MetricBundle.Field M, SmoothForms B ∧
      ∀ t ∈ Icc 0 b, ∀ x, B t x = χ x • sectionOf (g t) x := by
  let V := (Sobolev.chart c).source
  have ho : IsOpen V := isOpen_extChartAt_source c
  let A := fun z : ℝ × M => encode c z.2 (sectionOf (g z.1) z.2)
  have he (l : Fin (MetricBundle.rank M)) : ∃ H : ℝ × M → ℝ,
      ContMDiff (Space M) 𝓘(ℝ,ℝ) ∞ H ∧ EqOn H (fun z => A z l) (Icc 0 b ×ˢ tsupport χ) := by
    obtain ⟨i,j,rfl⟩ := entry_surj l
    apply extend_scalar hM hb i ho (isClosed_tsupport χ) hc
    exact (hg V ho _ _ (extend_smooth c (basis c i)) (extend_smooth c (basis c j))).congr
      (fun z _ => encode_entry c z.2 _ i j)
  choose H hH hE using he
  let W := fun z : ℝ × M => fun l => H l z
  let B := fun (t : ℝ) (x : M) => χ x • decode c x (W (t,x))
  refine ⟨B,?_,?_⟩
  · intro U hu X Y hx hy z hz
    by_cases hm : z.2 ∈ tsupport χ
    · have hco (X : TangentField M) (hX : VectorFieldOn M U X) (i : Ix M) :
          ContMDiffAt (Space M) 𝓘(ℝ,ℝ) ∞ (fun p : ℝ × M => coframe c i p.2 (X p.2)) z :=
        ((coframe_smooth i (U ∩ V) (hu.inter ho) inter_subset_right X (hX.mono inter_subset_left)).contMDiffAt
          ((hu.inter ho).mem_nhds ⟨hz,hc hm⟩)).comp z contMDiffAt_snd
      have hχ' : ContMDiffAt (Space M) 𝓘(ℝ,ℝ) ∞ (fun p : ℝ × M => χ p.2) z :=
        (hχ.contMDiffAt univ_mem).comp z contMDiffAt_snd
      change ContMDiffAt _ _ _ (fun p : ℝ × M => χ p.2 *
        (decode c p.2 (W p)).val (X p.2) (Y p.2)) z
      simp only [decode_apply]
      exact hχ'.mul (ContMDiffAt.sum fun i _ => ContMDiffAt.sum fun j _ =>
        (hco X hx i).mul ((hH _ z).mul (hco Y hy j)))
    · apply (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [continuousAt_snd ((isClosed_tsupport χ).isOpen_compl.mem_nhds hm)] with p hp
      simp [B,image_eq_zero_of_notMem_tsupport hp]
  · intro t ht x
    by_cases hx : x ∈ tsupport χ
    · have e : W (t,x) = A (t,x) := funext fun l => hE l ⟨ht,hx⟩
      unfold B
      rw [e]
      exact congrArg (fun y : Form x => χ x • y) (decode_encode c x (hc hx) _)
    · simp [B,image_eq_zero_of_notMem_tsupport hx]

theorem extend_forms (hM : Closed M) {b : ℝ} (hb : 0 < b) (hg : SmoothMetrics g (Icc 0 b)) :
    ∃ B : ℝ → MetricBundle.Field M, SmoothForms B ∧ ∀ t ∈ Icc 0 b, B t = sectionOf (g t) := by
  obtain ⟨P⟩ := Sobolev.Scale.partition_exists hM (bundle M)
  choose C hC he using fun j => extend_patch hM hb hg (P.center j) (P.cut j) (P.smooth j)
    (fun _ hx => (P.subordinate j hx).1)
  refine ⟨fun t x => ∑ j, C j t x,?_,?_⟩
  · intro U ho X Y hx hy z hz
    have eq (p : ℝ × M) : (∑ j, C j p.1 p.2).val (X p.2) (Y p.2) =
        ∑ j, (C j p.1 p.2).val (X p.2) (Y p.2) := by
      simp only [Submodule.coe_sum,LinearMap.sum_apply]
    simp only [eq]
    exact ContMDiffAt.sum fun j _ => hC j U ho X Y hx hy z hz
  · intro t ht
    funext x
    simp only [he _ t ht,← Finset.sum_smul,P.unity x trivial,one_smul]

variable {B : ℝ → MetricBundle.Field M}

theorem SmoothForms.positive_open (hs : SmoothForms B) (hM : Closed M) :
    IsOpen {t | MetricBundle.Positive (B t)} := by
  let := hM.1
  let S := {z : ℝ × M | ∀ v, v ≠ 0 → 0 < (B z.1 z.2).val v v}
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    let c := z.2
    have hc : c ∈ (Sobolev.chart c).source := mem_extChartAt_source c
    have he : ContinuousAt (fun p : ℝ × M => encode c p.2 (B p.1 p.2)) z := by
      apply continuousAt_pi.mpr
      intro l
      obtain ⟨i,j,rfl⟩ := entry_surj l
      simp only [encode_entry]
      exact (hs _ (isOpen_extChartAt_source c) _ _ (extend_smooth c (basis c i))
        (extend_smooth c (basis c j)) z hc).continuousAt
    have eq (x : M) (hx : x ∈ (Sobolev.chart c).source) (A : Form x) :
        encode c x A = coord c x A := by
      funext l
      obtain ⟨i,j,rfl⟩ := entry_surj l
      rw [encode_entry,coord_apply hx]
    have hp : encode c z.2 (B z.1 z.2) ∈ {v : Vec M | (matrix v).PosDef} := by
      rw [eq _ hc]
      exact (coord_positive hc _).mpr hz
    filter_upwards [he ((open_positive M).mem_nhds hp),
      continuousAt_snd ((isOpen_extChartAt_source c).mem_nhds hc)] with p hp' hx
    exact (coord_positive hx _).mp (by rw [← eq _ hx]; exact hp')
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  obtain ⟨U,V,hU,_,hu,hv,he⟩ := generalized_tube_lemma
    (isCompact_singleton (x := t)) (isCompact_univ (X := M)) ho (by
      rintro ⟨r,x⟩ ⟨hr,_⟩
      change r = t at hr
      subst r
      exact ht x)
  exact mem_of_superset (hU.mem_nhds (hu rfl)) fun u h x =>
    he (a := (u,x)) ⟨h,hv trivial⟩

theorem SmoothForms.to_metric (hs : SmoothForms B)
    (hp : ∀ t, MetricBundle.Positive (B t)) :
    ∃ G : ℝ → RiemannianMetric M, SmoothMetrics G univ ∧ ∀ t, sectionOf (G t) = B t := by
  have reg (t) : (bundle M).SectionOn univ (B t) := by
    apply (section_iff isOpen_univ _).mpr
    intro U hU _ X Y hX hY x hx
    exact ((hs U hU X Y hX hY (t,x) hx).comp x
      (contMDiffAt_const.prodMk contMDiffAt_id)).contMDiffWithinAt
  exact ⟨fun t => metric (B t) (reg t) (hp t),
    fun U ho X Y hx hy z hz => (hs U ho X Y hx hy z hz.2).contMDiffWithinAt,fun _ => rfl⟩

/-- Extend the metric itself so the parabolic equation can use an open
time domain while preserving both endpoint values. -/
theorem extend_metrics (hM : Closed M) {b : ℝ} (hb : 0 < b) (hg : SmoothMetrics g (Icc 0 b)) :
    ∃ G : ℝ → RiemannianMetric M, SmoothMetrics G univ ∧ EqOn G g (Icc 0 b) := by
  obtain ⟨A,hA,he⟩ := extend_forms hM hb hg
  let U := {t | MetricBundle.Positive (A t)}
  have hu : Icc 0 b ⊆ U := by
    intro t ht
    change MetricBundle.Positive (A t)
    rw [he t ht]
    exact (g t).positive
  obtain ⟨χ,hz,h1,hr⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ,ℝ) (n := ⊤)
    (hA.positive_open hM).isClosed_compl isClosed_Icc (disjoint_compl_left.mono_right hu)
  let B := fun (t : ℝ) (x : M) =>
    χ t • A t x + (1 - χ t) • sectionOf (g 0) x
  have hp (t) : MetricBundle.Positive (B t) := by
    intro x v hv
    by_cases ht : t ∈ U
    · change 0 < χ t * (A t x).val v v + (1 - χ t) * (g 0).g x v v
      have h := ht x v hv
      have h' := (g 0).positive x v hv
      rcases (hr t).1.eq_or_lt with e|e
      · rw [← e]; simpa
      exact add_pos_of_pos_of_nonneg (mul_pos e h)
        (mul_nonneg (sub_nonneg.mpr (hr t).2) h'.le)
    · have e : χ t = 0 := (hz.filter_mono (nhds_le_nhdsSet ht)).self_of_nhds
      simpa [B,e,sectionOf] using (g 0).positive x v hv
  have hs : SmoothForms B := by
    intro V ho X Y hx hy z h
    have hc : ContMDiffAt (Space M) 𝓘(ℝ,ℝ) ∞ (fun p : ℝ × M => χ p.1) z :=
      (χ.contMDiff z.1).comp z contMDiffAt_fst
    have h0 := ((g 0).smooth V ho X Y hx hy).contMDiffAt (ho.mem_nhds h)
    exact (hc.mul (hA V ho X Y hx hy z h)).add
      (((contMDiffAt_const (c := (1:ℝ))).sub hc).mul (h0.comp z contMDiffAt_snd))
  obtain ⟨G,hG,hg'⟩ := hs.to_metric hp
  refine ⟨G,hG,fun t ht => section_injective ?_⟩
  rw [hg' t]
  have h : χ t = 1 := (h1.filter_mono (nhds_le_nhdsSet ht)).self_of_nhds
  funext x
  simp [B,h,he t ht]

end TimeExtension
namespace MapHeat
open TensorCalculus (coframe coframe_span coframe_basis coframe_smooth diff_extend
  nabla_smooth leviLinear nabla_add_right nabla_congr nabla_leibniz)

def frameMap (c x : M) (hx : x ∈ (Sobolev.chart c).source) :
    Tangent M x ≃ₗ[ℝ] Model M where
  toFun := components c x
  invFun v := ∑ i, v i • coordField c i x
  map_add' := by intros; exact map_add _ _ _
  map_smul' := by intros; exact map_smul _ _ _
  left_inv := coframe_span hx
  right_inv := by
    intro v
    funext i
    change coframe c i x _ = _
    simp [map_sum,map_smul,coframe_basis hx]

open Classical in
def frame (c x : M) : Tangent M x ≃ₗ[ℝ] Model M :=
  if h : x ∈ (Sobolev.chart c).source then frameMap c x h
  else frameMap x x (mem_extChartAt_source x)

theorem frame_apply {c x : M} (hx : x ∈ (Sobolev.chart c).source)
    (v : Tangent M x) (i : Ix M) : frame c x v i = coframe c i x v := by
  rw [frame,dite_eq_left hx]
  rfl

theorem frame_inv {c x : M} (hx : x ∈ (Sobolev.chart c).source) (v : Model M) :
    (frame c x).symm v = ∑ i, v i • coordField c i x := by
  rw [frame,dite_eq_left hx]
  rfl

def tangent (M : Manifold) : SmoothBundle M ℝ where
  rank := M.dim
  fiber := Tangent M
  patch c := (Sobolev.chart c).source
  opened := isOpen_extChartAt_source
  covers := mem_extChartAt_source
  coord := frame
  transition := by
    intro c a v i
    have ho := (isOpen_extChartAt_source (I := M.model) c).inter
      (isOpen_extChartAt_source (I := M.model) a)
    intro x hx
    have eq : (fun y : M => frame c y ((frame a y).symm v) i) =ᶠ[𝓝 x]
        fun y => ∑ j, v j * coframe c i y (coordField a j y) := by
      filter_upwards [ho.mem_nhds hx] with y hy
      rw [frame_apply hy.1,frame_inv hy.2]
      simp [map_sum,map_smul]
    apply ContMDiffAt.contMDiffWithinAt
    apply ContMDiffAt.congr_of_eventuallyEq _ eq
    exact ContMDiffAt.sum fun j _ => contMDiffAt_const.mul
      ((coframe_smooth i _ ho inter_subset_left _
        ((extend_smooth a (basis a j)).mono inter_subset_right)).contMDiffAt (ho.mem_nhds hx))

theorem section_iff (h : RiemannianMetric M) {U : Set M} (ho : IsOpen U)
    (Y : TangentField M) : (tangent M).SectionOn U Y ↔ VectorFieldOn M U Y := by
  constructor
  · intro hs
    apply TensorCalculus.smooth_of_metric h ho
    intro V hv hsub Z hZ x hx
    let W := V ∩ (Sobolev.chart x).source
    have hw : IsOpen W := hv.inter (isOpen_extChartAt_source x)
    have hm : x ∈ W := ⟨hx,mem_extChartAt_source x⟩
    have he : (fun y => h.g y (Z y) (Y y)) =ᶠ[𝓝 x] fun y =>
        ∑ i, frame x y (Y y) i * h.g y (Z y) (coordField x i y) := by
      filter_upwards [hw.mem_nhds hm] with y hy
      conv_lhs => rw [← coframe_span hy.2 (Y y)]
      simp only [map_sum,map_smul,smul_eq_mul,frame_apply hy.2]
    apply ContMDiffAt.contMDiffWithinAt
    apply ContMDiffAt.congr_of_eventuallyEq _ he
    refine ContMDiffAt.sum fun i _ => ?_
    have h1 := (hs x i).contMDiffAt ((ho.inter ((tangent M).opened x)).mem_nhds
      ⟨hsub hx,mem_extChartAt_source x⟩)
    exact h1.mul ((h.smooth W hw _ _ (hZ.mono inter_subset_left)
      ((extend_smooth x (basis x i)).mono inter_subset_right)).contMDiffAt (hw.mem_nhds hm))
  · intro hy c i
    apply (coframe_smooth (x := c) i _ (ho.inter (isOpen_extChartAt_source c)) inter_subset_right
      Y (hy.mono inter_subset_left)).congr
    exact fun y h' => frame_apply h'.2 _ _

open Classical in
def cov (h : RiemannianMetric M) (Y : TangentField M) (x : M) :
    Tangent M x →ₗ[ℝ] Tangent M x :=
  if hy : DiffField x Y then leviLinear h hy else 0

theorem cov_apply (h : RiemannianMetric M) {x : M} {Y : TangentField M} (hy : DiffField x Y)
    (v : Tangent M x) : cov h Y x v = leviCivita h Y x v := by
  rw [cov,dite_eq_left hy]
  rfl

def connection (h : RiemannianMetric M) : (tangent M).Connection where
  D := cov h
  smooth := by
    intro U ho Y X hy hx
    have hs := (section_iff h ho Y).mp hy
    apply (section_iff h ho _).mpr
    intro x hm
    have he : (fun y => cov h Y y (X y)) =ᶠ[𝓝 x] nabla h X Y := by
      filter_upwards [ho.mem_nhds hm] with y hy'
      exact cov_apply h (diff_of_smooth ho hy' hs) _
    apply ContMDiffWithinAt.congr_of_eventuallyEq (nabla_smooth h ho hx hs x hm) _ _
    · filter_upwards [he.filter_mono nhdsWithin_le_nhds] with z hz
      exact congrArg (fun v : Tangent M z => (⟨z,v⟩ : TangentBundle M.model M)) hz
    · exact congrArg (fun v : Tangent M x => (⟨x,v⟩ : TangentBundle M.model M)) he.self_of_nhds
  locality := by
    intro U ho Y Z hy hz he x hx
    apply LinearMap.ext
    intro v
    rw [cov_apply h (diff_of_smooth ho hx ((section_iff h ho Y).mp hy)),
      cov_apply h (diff_of_smooth ho hx ((section_iff h ho Z).mp hz))]
    have eq : Y =ᶠ[𝓝 x] Z := eventuallyEq_of_mem (ho.mem_nhds hx) he
    simpa only [nabla,extend_self] using nabla_congr h (extend x v) eq
  add := by
    intro U ho Y Z hy hz x hx
    change TangentField M at Y Z
    have hY := diff_of_smooth ho hx ((section_iff h ho Y).mp hy)
    have hZ := diff_of_smooth ho hx ((section_iff h ho Z).mp hz)
    apply LinearMap.ext
    intro v
    change cov h (Y+Z) x v = cov h Y x v + cov h Z x v
    rw [cov_apply h (mdifferentiableAt_add_section hY hZ),cov_apply h hY,cov_apply h hZ]
    simpa only [nabla,extend_self] using nabla_add_right h (diff_extend v) hY hZ
  leibniz := by
    intro U ho f Y hf hy x hx v
    change TangentField M at Y
    have hY := diff_of_smooth ho hx ((section_iff h ho Y).mp hy)
    have hF := (hf.contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp)
    change cov h (f • Y) x v = d f x v • Y x + f x • cov h Y x v
    rw [cov_apply h (hF.smul_section hY),cov_apply h hY]
    simpa only [act,nabla,extend_self] using nabla_leibniz h hF (diff_extend v) hY

def data (hM : Closed M) (h : RiemannianMetric M) (P : Sobolev.Partition (tangent M) univ) :
    Systems.Background (tangent M) := ⟨hM,h,connection h,P⟩

theorem first_eq (hM : Closed M) (h : RiemannianMetric M)
    (P : Sobolev.Partition (tangent M) univ) {Y : TangentField M} {x : M} {U : Set M}
    (ho : IsOpen U) (hx : x ∈ U) (hy : VectorFieldOn M U Y) (u : Tangent M x) :
    Systems.first (connection h) Y x u = leviCivita h Y x u := by
  refine (Reference.first_cov (data hM h P) ho hx ((section_iff h ho Y).mpr hy) u).trans ?_
  exact cov_apply h (diff_of_smooth ho hx hy) u

abbrev Jets (M : Manifold) := Systems.Jet (tangent M)
abbrev Values (M : Manifold) := ∀ x : M, Set (Tangent M x)

def admissibleJets (U : Values M) (c : M) : Set (Jets M) :=
  {z | z.1 ∈ (Sobolev.chart c).target ∧
    (frame c ((Sobolev.chart c).symm z.1)).symm z.2.2.1 ∈ U ((Sobolev.chart c).symm z.1)}

theorem jet_iff (U : Values M) (h : RiemannianMetric M) {c x : M}
    (hx : x ∈ (Sobolev.chart c).source) (t : ℝ) (Y : TangentField M) :
    Systems.jet (connection h) c t Y x ∈ admissibleJets U c ↔ Y x ∈ U x := by
  refine (and_iff_right ((Sobolev.chart c).map_source hx)).trans ?_
  change (frame c ((Sobolev.chart c).symm (Sobolev.chart c x))).symm (frame c x (Y x)) ∈
    U ((Sobolev.chart c).symm (Sobolev.chart c x)) ↔ _
  rw [(Sobolev.chart c).left_inv hx,LinearEquiv.symm_apply_apply]

def symbol (G : ℝ → RiemannianMetric M) (c : M) (z : Jets M) : Systems.Mat M :=
  fun i j => OrdinaryJet.inv (G z.2.1) c i j ((Sobolev.chart c).symm z.1)

theorem symbol_positive (G : ℝ → RiemannianMetric M) (U : Values M) {c : M} {z : Jets M}
    (hz : z ∈ admissibleJets U c) : Systems.Positive (symbol G c z) := by
  have hp := (OrdinaryJet.chart_positive (G z.2.1) c _ ((Sobolev.chart c).map_target hz.1)).inv
  constructor
  · intro i j
    simpa only [star_trivial] using! hp.isHermitian.apply j i
  · intro ξ hξ
    simpa only [Systems.quad,symbol,OrdinaryJet.inv,star_trivial,dotProduct,Matrix.mulVec,
      Finset.mul_sum,mul_comm,mul_left_comm,mul_assoc] using hp.dotProduct_mulVec_pos hξ

theorem symbol_smooth (hg : SmoothMetrics g univ) (U : Values M) (c : M) :
    ContDiffOn ℝ ∞ (symbol g c) (admissibleJets U c) := by
  have hm : ContMDiffOn 𝓘(ℝ, Jets M) (𝓘(ℝ,ℝ).prod M.model) ∞
      (fun z : Jets M => (z.2.1,(Sobolev.chart c).symm z.1)) (admissibleJets U c) :=
    (contDiff_fst.comp contDiff_snd).contDiffOn.contMDiffOn.prodMk
      ((contMDiffOn_extChartAt_symm c).comp contDiffOn_fst.contMDiffOn (fun _ hz => hz.1))
  exact contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j =>
    ((Strip.inv_smooth hg c i j).comp hm
      (fun z hz => ⟨trivial,(Sobolev.chart c).map_target hz.1⟩)).contDiffOn

abbrev Addition (M : Manifold) := ∀ x : M, Tangent M x → M
abbrev Curve (M : Manifold) := Systems.Path (tangent M)

def localMap (E : Addition M) (c : M) (p : M × Model M) :=
  E p.1 ((frame c p.1).symm p.2)

def vertical (E : Addition M) (x : M) (v w : Tangent M x) : Tangent M (E x v) :=
  mfderiv 𝓘(ℝ, Model M) M.model (fun a => E x ((frame x x).symm a))
    (frame x x v) (frame x x w)

structure AdditionOn (E : Addition M) (U : Values M) : Prop where
  initial : ∀ x, E x 0 = x
  zero_mem : ∀ x, 0 ∈ U x
  opened : ∀ c, IsOpen (admissibleJets U c)
  smooth : ∀ (c x : M), x ∈ (Sobolev.chart c).source → ∀ v ∈ U x,
    ContMDiffAt (M.model.prod 𝓘(ℝ, Model M)) M.model ∞ (localMap E c) (x,frame c x v)
  injective : ∀ x, ∀ v ∈ U x, Function.Injective (vertical E x v)

theorem path_coordinates {v : Curve M} (hs : Systems.SmoothPath I v) (c : M) :
    ContMDiffOn (𝓘(ℝ,ℝ).prod M.model) 𝓘(ℝ,Model M) ∞
      (fun p : ℝ × M => frame c p.2 (v p.1 p.2)) (I ×ˢ (Sobolev.chart c).source) := by
  have hc : ContMDiffOn (𝓘(ℝ,ℝ).prod M.model) 𝓘(ℝ,Model M × ℝ) ∞
      (fun z : ℝ × M => (Sobolev.chart c z.2,z.1)) (I ×ˢ (Sobolev.chart c).source) := by
    have he : ContMDiffOn M.model 𝓘(ℝ,Model M) ∞ (Sobolev.chart c) (Sobolev.chart c).source :=
      fun _ hx => (contMDiffAt_extChartAt' (by simpa using hx)).contMDiffWithinAt
    exact (he.comp contMDiffOn_snd (fun _ hz => hz.2)).prodMk_space contMDiffOn_fst
  apply ((hs c).contMDiffOn.comp hc
    (fun z hz => ⟨⟨z.2,⟨⟨hz.2,hz.2⟩,trivial⟩,rfl⟩,hz.1⟩)).congr
  intro z hz
  exact congrArg (fun y => frame c y (v z.1 y)) ((Sobolev.chart c).left_inv hz.2).symm

theorem path_section {v : Curve M} (hs : Systems.SmoothPath I v) {t : ℝ} (ht : t ∈ I) :
    (tangent M).SectionOn univ (v t) := by
  intro c i
  have hc : ContMDiffOn M.model 𝓘(ℝ,Model M) ∞ (fun x => frame c x (v t x))
      (univ ∩ (Sobolev.chart c).source) :=
    (path_coordinates hs c).comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hy => ⟨ht,hy.2⟩)
  exact (ContinuousLinearMap.proj i : Model M →L[ℝ] ℝ).contMDiff.comp_contMDiffOn hc

variable {U : Values M} {E : Addition M} {v : Curve M}
def render (E : Addition M) (v : Curve M) (t : ℝ) (x : M) := E x (v t x)

theorem render_smooth (ha : AdditionOn E U) (hs : Systems.SmoothPath I v)
    (hu : ∀ t ∈ I, ∀ x, v t x ∈ U x) : SmoothSlices I (render E v) := by
  intro p hp
  let c := p.2
  have hc : p.2 ∈ (Sobolev.chart c).source := mem_extChartAt_source _
  have hn : I ×ˢ (Sobolev.chart c).source ∈ 𝓝[I ×ˢ (univ : Set M)] p :=
    mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (continuousAt_snd ((isOpen_extChartAt_source c).mem_nhds hc)))) (fun _ h => ⟨h.1.1,h.2⟩)
  have hh := (path_coordinates hs c p ⟨hp.1,hc⟩).mono_of_mem_nhdsWithin hn
  have hm := (ha.smooth c p.2 hc _ (hu p.1 hp.1 p.2)).comp_contMDiffWithinAt p
    (contMDiffWithinAt_snd.prodMk hh)
  have eq (z : ℝ × M) : render E v z.1 z.2 = localMap E c (z.2,frame c z.2 (v z.1 z.2)) :=
    congrArg (E z.2) ((frame c z.2).symm_apply_apply (v z.1 z.2)).symm
  exact hm.congr_of_eventuallyEq (Eventually.of_forall eq) (eq p)

theorem render_velocity (ha : AdditionOn E U) (hs : Systems.SmoothPath I v)
    (hu : ∀ t ∈ I, ∀ x, v t x ∈ U x) (hi : UniqueDiffOn ℝ I) {t : ℝ} (ht : t ∈ I) (x : M) :
    velocity (fun u => render E v u x) I t =
      vertical E x (v t x) (Systems.timeDerivative I v t x) := by
  let C := fun u => frame x x (v u x)
  let A := fun a => E x ((frame x x).symm a)
  have hc : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,Model M) ∞ C I :=
    (path_coordinates hs x).comp (contMDiffOn_id.prodMk contMDiffOn_const)
      (fun _ h => ⟨h,mem_extChartAt_source x⟩)
  have he : ContMDiffAt 𝓘(ℝ, Model M) M.model ∞ A (C t) :=
    (ha.smooth x x (mem_extChartAt_source _) _ (hu t ht x)).comp (C t)
      (contMDiffAt_const.prodMk contMDiffAt_id)
  have eq : (fun u => render E v u x) = A ∘ C := by
    funext u
    exact congrArg (E x) ((frame x x).symm_apply_apply (v u x)).symm
  unfold velocity
  erw [eq,mfderiv_comp_mfderivWithin t (he.mdifferentiableAt (by simp))
    (hc.mdifferentiableOn (by simp) t ht) (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (hi t ht)),
    mfderivWithin_eq_fderivWithin]
  change mfderiv _ _ A (C t) (derivWithin C I t) =
    mfderiv _ _ A (C t) (frame x x ((frame x x).symm (derivWithin C I t)))
  rw [LinearEquiv.apply_symm_apply]
  rfl


abbrev LowerTerm (M : Manifold) := M → Jets M → Model M
def equation (G : ℝ → RiemannianMetric M) (U : Values M) (B : LowerTerm M) :
    Systems.QuasilinearData (tangent M) :=
  ⟨admissibleJets U,symbol G,B⟩

def Realizes (D : Systems.Background (tangent M)) (h : RiemannianMetric M)
    (G : ℝ → RiemannianMetric M) (E : Addition M) (U : Values M) (B : LowerTerm M) : Prop :=
  (∀ c, ContDiffOn ℝ ∞ (B c) (admissibleJets U c)) ∧
  ∀ c x : M, x ∈ (Sobolev.chart c).source → ∀ (t : ℝ) (Y : TangentField M) (V : Set M),
    IsOpen V → x ∈ V → VectorFieldOn M V Y → Y x ∈ U x →
      vertical E x (Y x) (Systems.quasiAt D (equation G U B) c t Y x) =
        MapEnergy.tension (G t) h (fun y => E y (Y y)) x

variable {h : RiemannianMetric M} {hM : Closed M}
  {P : Sobolev.Partition (tangent M) univ} {B : LowerTerm M}

theorem is_system (ha : AdditionOn E U) (hg : SmoothMetrics g univ)
    (hr : Realizes (data hM h P) h g E U B) :
    Systems.QuasilinearSystem (data hM h P) (equation g U B) := by
  refine ⟨fun c => ⟨ha.opened c,fun z hz => ⟨?_,symbol_positive g U hz⟩,
    symbol_smooth hg U c,hr.1 c⟩,?_⟩
  · have hm := (Sobolev.chart c).map_target hz.1
    exact ⟨_,⟨⟨hm,hm⟩,trivial⟩,(Sobolev.chart c).right_inv hz.1⟩
  · intro c x hx t Y V ho hv hy
    have eq := jet_iff U h hx.1 t Y
    refine ⟨eq.trans (jet_iff U h (mem_extChartAt_source x) t Y).symm,fun hz => ?_⟩
    have hY := (section_iff h ho Y).mp hy
    have hm := eq.mp hz
    exact ha.injective x _ hm ((hr.2 c x hx.1 t Y V ho hv hY hm).trans
      (hr.2 x x (mem_extChartAt_source x) t Y V ho hv hY hm).symm)

theorem solve {b : ℝ} (hb : 0 < b) (ha : AdditionOn E U)
    (hr : Realizes (data hM h P) h g E U B)
    (hv : C06_05.SmoothSolution (data hM h P) (equation g U B) 0 (Icc 0 b) v) :
    SmoothSlices (Icc 0 b) (render E v) ∧ ∀ t ∈ Icc 0 b, ∀ x,
      velocity (fun u => render E v u x) (Icc 0 b) t =
        MapEnergy.tension (g t) h (render E v t) x := by
  have hu (t) (ht : t ∈ Icc 0 b) (x : M) : v t x ∈ U x :=
    (jet_iff U h (mem_extChartAt_source x) t (v t)).mp ((hv.2 t ht).1 x)
  refine ⟨render_smooth ha hv.1 hu,fun t ht x => ?_⟩
  have he : Systems.timeDerivative (Icc 0 b) v t x =
      Systems.quasiAt (data hM h P) (equation g U B) x t (v t) x := by
    rw [(hv.2 t ht).2,Systems.evolution]
    exact add_zero _
  refine (render_velocity ha hv.1 hu (uniqueDiffOn_Icc hb) ht x).trans ?_
  have hh := hr.2 x x (mem_extChartAt_source x) t (v t) univ isOpen_univ trivial
    ((section_iff h isOpen_univ (v t)).mp (path_section hv.1 ht)) (hu t ht x)
  exact (congrArg (vertical E x (v t x)) he).trans hh

/-- The remaining construction concerns the coefficients on first jets only. -/
def Coefficients : Prop :=
  ∀ {N : Manifold} (hN : Closed N) (k : RiemannianMetric N)
    (G : ℝ → RiemannianMetric N), SmoothMetrics G univ →
    ∀ Q : Sobolev.Partition (tangent N) univ, ∃ (A : Addition N) (V : Values N) (L : LowerTerm N),
      AdditionOn A V ∧ Realizes (data hN k Q) k G A V L

theorem local_heat (hc : Coefficients) : LocalHeatExistence := by
  intro N hN k G T hT hG
  obtain ⟨H,hH,hE⟩ := TimeExtension.extend_metrics hN hT hG
  obtain ⟨Q⟩ := Sobolev.Scale.partition_exists hN (tangent N)
  obtain ⟨A,V,L,ha,hr⟩ := hc hN k H hH Q
  have hz : (tangent N).SectionOn univ 0 := by
    intro c i
    apply (contMDiffOn_const (c := (0:ℝ))).congr
    intro y hy
    rw [Pi.zero_apply,map_zero]
    rfl
  have hi : Systems.admissible (data hN k Q) (equation H V L) 0 0 :=
    fun x => (jet_iff V k (mem_extChartAt_source x) 0 0).mpr (ha.zero_mem x)
  obtain ⟨b,hb,v,h0,hv⟩ := C06_05.smooth_short_time _ _ 0 (is_system ha hH hr)
    (Or.inl rfl) 0 0 hz hi
  obtain ⟨hs,he⟩ := solve hb ha hr hv
  let d := min b T
  have hd : 0 < d := lt_min hb hT
  have sub : Icc 0 d ⊆ Icc 0 b := Icc_subset_Icc_right (min_le_left _ _)
  refine ⟨d,⟨hd,min_le_right _ _⟩,render A v,ContMDiffOn.mono hs (prod_mono_left sub),?_,?_⟩
  · intro x
    unfold render
    rw [h0]
    exact ha.initial x
  · intro t ht x
    have hm : ContMDiffOn 𝓘(ℝ, ℝ) N.model ∞ (fun u => render A v u x) (Icc 0 b) :=
      ContMDiffOn.comp hs (f := fun u => (u,x)) (contMDiffOn_id.prodMk contMDiffOn_const)
        (fun _ hu => ⟨hu,mem_univ _⟩)
    rw [← hE (show t ∈ Icc 0 T from ⟨ht.1,ht.2.trans (min_le_right _ _)⟩),
      ← he t (sub ht) x,velocity,velocity,mfderivWithin_subset sub
        (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (uniqueDiffOn_Icc hd t ht))
        (hm.mdifferentiableOn (by simp) t (sub ht))]

theorem uniqueness_of_coefficients (hc : Coefficients) : Spec.uniqueness :=
  uniqueness_of_heat (heat_of_local (local_heat hc))

open Sobolev (chart)
abbrev PairModel (M : Manifold) := M.model.prod 𝓘(ℝ, Model M)
def changeFrame (c a : M) (p : M × Model M) :=
  frame a p.1 ((frame c p.1).symm p.2)

theorem changeFrame_smooth {a c : M} {p : M × Model M}
    (hc : p.1 ∈ (chart c).source) (ha : p.1 ∈ (chart a).source) :
    ContMDiffAt (PairModel M) 𝓘(ℝ,Model M) ∞ (changeFrame c a) p := by
  apply contMDiffAt_pi_module_iff.mpr
  intro i
  let W := (chart a).source ∩ (chart c).source
  have ho : IsOpen W := (isOpen_extChartAt_source a).inter (isOpen_extChartAt_source c)
  have he : (fun q => changeFrame c a q i) =ᶠ[𝓝 p] fun q =>
      ∑ j, q.2 j * coframe a i q.1 (coordField c j q.1) := by
    filter_upwards [continuousAt_fst (ho.mem_nhds ⟨ha,hc⟩)] with q hq
    rw [changeFrame,frame_apply hq.1,frame_inv hq.2]
    simp [map_sum,map_smul]
  apply ContMDiffAt.congr_of_eventuallyEq _ he
  refine ContMDiffAt.sum fun j _ => ?_
  have hg := (coframe_smooth i W ho inter_subset_left _
    ((extend_smooth c (basis c j)).mono inter_subset_right)).contMDiffAt (ho.mem_nhds ⟨ha,hc⟩)
  exact (((ContinuousLinearMap.proj j : Model M →L[ℝ] ℝ).contMDiff.contMDiffAt).comp p
    contMDiffAt_snd).mul (hg.comp p contMDiffAt_fst)

def fiberMap (E : Addition M) (c x : M) (u : Model M) := E x ((frame c x).symm u)

structure Normalized (E : Addition M) (r : M → ℝ) : Prop where
  initial : ∀ x, E x 0 = x
  regular : ∀ c x : M, x ∈ (chart c).source → ∀ᶠ p in 𝓝 (x,(0 : Model M)),
    ContMDiffAt (PairModel M) M.model ∞ (localMap E c) p
  derivative : ∀ x (u : Model M), mfderiv 𝓘(ℝ,Model M) M.model (fiberMap E x x) 0 u =
    r x • (frame x x).symm u

variable {r : M → ℝ}
theorem Normalized.fiber (hn : Normalized E r) (x : M) :
    ContMDiffAt 𝓘(ℝ,Model M) M.model ∞ (fiberMap E x x) 0 :=
  (hn.regular x x (mem_extChartAt_source _)).self_of_nhds.comp (0 : Model M)
    (contMDiffAt_const.prodMk contMDiffAt_id)

theorem Normalized.origin (hn : Normalized E r) (x : M) : fiberMap E x x 0 = x := by
  rw [fiberMap,map_zero,hn.initial]

def shift (E : Addition M) (a : M) (χ : M → ℝ) : Addition M := by
  classical
  exact fun x v => if x ∈ tsupport χ then
    (chart a).symm (chart a (E x v) + χ x • frame a x v) else E x v

theorem shift_initial (hn : Normalized E r) {a : M} {χ : M → ℝ}
    (hc : tsupport χ ⊆ (chart a).source) (x : M) : shift E a χ x 0 = x := by
  by_cases hx : x ∈ tsupport χ
  · simp only [shift,ite_eq_left hx,map_zero,smul_zero,add_zero,hn.initial,(chart a).left_inv (hc hx)]
  · simp [shift,hx,hn.initial]

theorem shift_regular (hM : Closed M) (hn : Normalized E r) {a : M} {χ : M → ℝ}
    (hc : tsupport χ ⊆ (chart a).source) (hs : ScalarOn M univ χ)
    (c x : M) (hx : x ∈ (chart c).source) :
    ∀ᶠ p in 𝓝 (x,(0 : Model M)),
      ContMDiffAt (PairModel M) M.model ∞ (localMap (shift E a χ) c) p := by
  let p := (x,(0 : Model M))
  have hE := hn.regular c x hx
  by_cases hm : x ∈ tsupport χ
  · have he : localMap E c p = x := by simp [p,localMap,hn.initial]
    let D := fun q => chart a (localMap E c q) + χ q.1 • changeFrame c a q
    have hq : ∀ᶠ q in 𝓝 p, localMap E c q ∈ (chart a).source :=
      hE.self_of_nhds.continuousAt ((isOpen_extChartAt_source a).mem_nhds (he.symm ▸ hc hm))
    have eq : localMap (shift E a χ) c =ᶠ[𝓝 p] (chart a).symm ∘ D := by
      filter_upwards [hq] with q hq'
      by_cases h : q.1 ∈ tsupport χ
      · simp only [localMap,shift,ite_eq_left h,Function.comp_apply,D,changeFrame]
      · simp only [localMap,shift,ite_eq_right h,Function.comp_apply,D,image_eq_zero_of_notMem_tsupport h,
          zero_smul,add_zero]
        exact ((chart a).left_inv hq').symm
    have hd : ∀ᶠ q in 𝓝 p, ContMDiffAt (PairModel M) 𝓘(ℝ,Model M) ∞ D q := by
      filter_upwards [hE,hq,continuousAt_fst ((isOpen_extChartAt_source a).mem_nhds (hc hm)),
        continuousAt_fst ((isOpen_extChartAt_source c).mem_nhds hx)] with q h1 h2 h3 h4
      have h5 : ContMDiffAt M.model 𝓘(ℝ,Model M) ∞ (chart a) (localMap E c q) :=
        contMDiffAt_extChartAt' (by simpa using h2)
      exact (h5.comp q h1).add (((hs.contMDiffAt univ_mem).comp q contMDiffAt_fst).smul
        (changeFrame_smooth h4 h3))
    have hdp : D p = chart a x := by simp [D,changeFrame,p,localMap,hn.initial]
    have ht : D p ∈ (chart a).target := hdp.symm ▸ (chart a).map_source (hc hm)
    have hopen := target_open hM a
    filter_upwards [hd,hd.self_of_nhds.continuousAt (hopen.mem_nhds ht),
      eventually_eventually_nhds.mpr eq] with q h1 h2 h3
    exact (((contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) a).contMDiffAt
      (hopen.mem_nhds h2)).comp q h1).congr_of_eventuallyEq h3
  · have eq : localMap (shift E a χ) c =ᶠ[𝓝 p] localMap E c := by
      filter_upwards [continuousAt_fst ((isClosed_tsupport χ).isOpen_compl.mem_nhds hm)] with q hq
      simp [localMap,shift,show q.1 ∉ tsupport χ from hq]
    filter_upwards [hE,eventually_eventually_nhds.mpr eq] with q h1 h2
    exact h1.congr_of_eventuallyEq h2

theorem derivative_in_chart {a x : M} (hx : x ∈ (chart a).source) {f : Model M → M}
    (hs : ContMDiffAt 𝓘(ℝ,Model M) M.model ∞ f 0) (he : f 0 = x) (u : Model M) :
    fderiv ℝ (chart a ∘ f) 0 u =
      frame a x (mfderiv 𝓘(ℝ,Model M) M.model f 0 u) := by
  have hd : MDifferentiableAt M.model 𝓘(ℝ,Model M) (chart a) x :=
    mdifferentiableAt_extChartAt (by simpa using hx)
  have h := mfderiv_comp_apply_of_eq _ hd (hs.mdifferentiableAt (by simp)) he u
  rw [mfderiv_eq_fderiv] at h
  rw [frame,dite_eq_left hx]
  exact h

theorem add_shift (hM : Closed M) (hn : Normalized E r) {a : M} {χ : M → ℝ}
    (hc : tsupport χ ⊆ (chart a).source) (hs : ScalarOn M univ χ) :
    Normalized (shift E a χ) (r+χ) := by
  have hreg := shift_regular hM hn hc hs
  refine ⟨shift_initial hn hc,hreg,?_⟩
  intro x u
  by_cases hx : x ∈ tsupport χ
  · have h := hc hx
    let f := fiberMap E x x
    let g := fiberMap (shift E a χ) x x
    let L : Model M →L[ℝ] Model M :=
      LinearMap.toContinuousLinearMap ((frame x x).symm.trans (frame a x)).toLinearMap
    have hg : ContMDiffAt 𝓘(ℝ,Model M) M.model ∞ g 0 :=
      (hreg x x (mem_extChartAt_source _)).self_of_nhds.comp (0 : Model M)
        (contMDiffAt_const.prodMk contMDiffAt_id)
    have hg0 : g 0 = x := by simp only [g,fiberMap,map_zero,shift_initial hn hc]
    have hd : ContMDiffAt M.model 𝓘(ℝ,Model M) ∞ (chart a) x :=
      contMDiffAt_extChartAt' (by simpa using h)
    have hf : DifferentiableAt ℝ (chart a ∘ f) 0 :=
      (hd.comp_of_eq (hn.fiber x) (hn.origin x)).contDiffAt.differentiableAt (by simp)
    let T := χ x • L
    have ht : ((chart a ∘ f) + (T : Model M → Model M)) 0 = chart a x := by
      simp only [Pi.add_apply,Function.comp_apply,f,hn.origin,map_zero,add_zero]
    have eq : chart a ∘ g =ᶠ[𝓝 0] (chart a ∘ f) + (T : Model M → Model M) := by
      have hm := ht.symm ▸ (show chart a x ∈ (chart a).target from (chart a).map_source h)
      filter_upwards [(hf.continuousAt.add T.continuous.continuousAt)
        ((target_open hM a).mem_nhds hm)] with z hz
      simp only [Function.comp_apply,g,fiberMap,shift,ite_eq_left hx]
      exact (chart a).right_inv hz
    change mfderiv 𝓘(ℝ,Model M) M.model g 0 u = _
    apply (frame a x).injective
    rw [← derivative_in_chart h hg hg0,eq.fderiv_eq,fderiv_add hf T.differentiableAt,
      add_apply,T.fderiv,derivative_in_chart h (hn.fiber x) (hn.origin x),
      hn.derivative,Pi.add_apply,add_smul,map_add,map_smul,map_smul]
    rfl
  · have eq : fiberMap (shift E a χ) x x = fiberMap E x x := by
      funext v
      simp only [fiberMap,shift,ite_eq_right hx]
    rw [eq,Pi.add_apply,image_eq_zero_of_notMem_tsupport hx,add_zero]
    exact hn.derivative x u

theorem normalized_exists (hM : Closed M) (P : Sobolev.Partition (tangent M) univ) :
    ∃ E : Addition M, Normalized E (fun _ => 1) := by
  have aux (s : Finset (Fin P.count)) : ∃ A : Addition M, Normalized A (∑ j ∈ s, P.cut j) := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      refine ⟨fun x _ => x,fun _ => rfl,fun _ _ _ => Eventually.of_forall fun _ =>
        contMDiffAt_fst,?_⟩
      intro x u
      change mfderiv 𝓘(ℝ,Model M) M.model (fun _ => x) 0 u = (0 : ℝ) • (frame x x).symm u
      rw [mfderiv_const,zero_smul]
      rfl
    | @insert i s hi ih =>
      obtain ⟨A,hA⟩ := ih
      rw [Finset.sum_insert hi,add_comm]
      exact ⟨_,add_shift (a := P.center i) hM hA (fun _ hx => (P.subordinate i hx).1)
        (P.smooth i)⟩
  have he : (∑ j, P.cut j) = fun _ => 1 := by
    funext x
    rw [Finset.sum_apply]
    exact P.unity _ trivial
  exact he ▸ aux Finset.univ

def regularAt (E : Addition M) (x : M) (v : Tangent M x) : Prop :=
  (∀ c, x ∈ (chart c).source →
    ContMDiffAt (PairModel M) M.model ∞ (localMap E c) (x,frame c x v)) ∧
  Function.Injective (vertical E x v)

def region (E : Addition M) : Values M := fun x =>
  {v | ∀ᶠ p in 𝓝 (x,frame x x v), regularAt E p.1 ((frame x p.1).symm p.2)}

theorem regular_change {a x : M} (ha : x ∈ (chart a).source) {v : Tangent M x}
    (h : ContMDiffAt (PairModel M) M.model ∞ (localMap E a) (x,frame a x v))
    (c : M) (hc : x ∈ (chart c).source) :
    ContMDiffAt (PairModel M) M.model ∞ (localMap E c) (x,frame c x v) := by
  let p := (x,frame c x v)
  let R := fun q : M × Model M => (q.1,changeFrame c a q)
  have hr : ContMDiffAt (PairModel M) (PairModel M) ∞ R p :=
    contMDiffAt_fst.prodMk (changeFrame_smooth hc ha)
  have he : R p = (x,frame a x v) := by simp [R,p,changeFrame]
  have eq : localMap E c = localMap E a ∘ R := by
    funext q
    simp [localMap,R,changeFrame]
  rw [eq]
  exact h.comp_of_eq hr he

theorem region_iff (E : Addition M) (a x : M) (hx : x ∈ (chart a).source)
    (v : Tangent M x) :
    v ∈ region E x ↔
      ∀ᶠ p in 𝓝 (x,frame a x v), regularAt E p.1 ((frame a p.1).symm p.2) := by
  have H (c d : M) (hc : x ∈ (chart c).source) (hd : x ∈ (chart d).source)
      (he : ∀ᶠ p in 𝓝 (x,frame c x v), regularAt E p.1 ((frame c p.1).symm p.2)) :
      ∀ᶠ p in 𝓝 (x,frame d x v), regularAt E p.1 ((frame d p.1).symm p.2) := by
    let R := fun q : M × Model M => (q.1,changeFrame d c q)
    have hr : ContMDiffAt (PairModel M) (PairModel M) ∞ R (x,frame d x v) :=
      contMDiffAt_fst.prodMk (changeFrame_smooth hd hc)
    have ht := hr.continuousAt.tendsto
    rw [show R (x,frame d x v) = (x,frame c x v) by simp [R,changeFrame]] at ht
    filter_upwards [ht.eventually he] with q hq
    simpa only [R,changeFrame,LinearEquiv.symm_apply_apply] using hq
  exact ⟨H x a (mem_extChartAt_source _) hx,H a x hx (mem_extChartAt_source _)⟩

theorem region_open (hM : Closed M) (E : Addition M) (a : M) :
    IsOpen (admissibleJets (region E) a) := by
  let e := chart a
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hn := (target_open hM a).mem_nhds hz.1
  let R : Jets M → M × Model M := fun w : Jets M => (e.symm w.1,w.2.2.1)
  have hr : ContinuousAt R z :=
    (((continuousOn_extChartAt_symm (I := M.model) a).continuousAt hn).comp continuousAt_fst).prodMk_nhds continuousAt_snd.snd.fst
  have he := (region_iff E a _ (e.map_target hz.1) _).mp hz.2
  erw [LinearEquiv.apply_symm_apply] at he
  filter_upwards [continuousAt_fst hn,hr.eventually (eventually_eventually_nhds.mpr he)]
    with w hw hw'
  refine ⟨hw,(region_iff E a _ (e.map_target hw) _).mpr ?_⟩
  erw [LinearEquiv.apply_symm_apply]
  exact hw'

def jac (E : Addition M) (a c : M) (p : M × Model M) : Model M →L[ℝ] Model M :=
  fderiv ℝ (chart c ∘ fiberMap E a p.1) p.2

theorem jac_smooth {a c : M} {p : M × Model M}
    (hs : ContMDiffAt (PairModel M) M.model ∞ (localMap E a) p)
    (hc : localMap E a p ∈ (chart c).source) :
    ContMDiffAt (PairModel M) 𝓘(ℝ,Model M →L[ℝ] Model M) ∞ (jac E a c) p := by
  let F := fun z : M × Model M => chart c ∘ fiberMap E a z.1
  have h : ContMDiffAt ((PairModel M).prod 𝓘(ℝ,Model M)) 𝓘(ℝ,Model M) ∞
      (Function.uncurry F) (p,p.2) := by
    have he : ContMDiffAt M.model 𝓘(ℝ,Model M) ∞ (chart c) (localMap E a p) :=
      contMDiffAt_extChartAt' (by simpa using hc)
    have hk : ContMDiffAt ((PairModel M).prod 𝓘(ℝ,Model M)) (PairModel M) ∞
        (fun z : (M × Model M) × Model M => (z.1.1,z.2)) (p,p.2) :=
      (contMDiffAt_fst.comp _ contMDiffAt_fst).prodMk contMDiffAt_snd
    exact (he.comp p hs).comp_of_eq hk rfl
  have hd := h.mfderiv F Prod.snd (x₀ := p) (m := ∞) contMDiffAt_snd (by simp)
  erw [inTangentCoordinates_model_space] at hd
  apply hd.congr_of_eventuallyEq
  exact Eventually.of_forall fun z => by
    change fderiv ℝ (F z) z.2 = mfderiv 𝓘(ℝ,Model M) 𝓘(ℝ,Model M) (F z) z.2
    rw [mfderiv_eq_fderiv]
    rfl

theorem jac_zero (hn : Normalized E (fun _ => 1)) (a : M) :
    jac E a a (a,0) = ContinuousLinearMap.id ℝ (Model M) := by
  ext u i
  have eq := derivative_in_chart (mem_extChartAt_source a) (hn.fiber a) (hn.origin a) u
  rw [hn.derivative,one_smul,LinearEquiv.apply_symm_apply] at eq
  exact congrFun eq i

theorem fiber_smooth {x c : M} {v : Tangent M x}
    (hs : ContMDiffAt (PairModel M) M.model ∞ (localMap E c) (x,frame c x v)) :
    ContMDiffAt 𝓘(ℝ,Model M) M.model ∞ (fiberMap E c x) (frame c x v) :=
  hs.comp _ (contMDiffAt_const.prodMk contMDiffAt_id)

theorem vertical_coordinate {x a c : M} {v : Tangent M x}
    (hs : ∀ d, x ∈ (chart d).source →
      ContMDiffAt (PairModel M) M.model ∞ (localMap E d) (x,frame d x v))
    (ha : x ∈ (chart a).source) (hc : E x v ∈ (chart c).source) (w : Tangent M x) :
    frame c (E x v) (vertical E x v w) =
      jac E a c (x,frame a x v) (frame a x w) := by
  let R : Model M →L[ℝ] Model M :=
    LinearMap.toContinuousLinearMap ((frame x x).symm.trans (frame a x)).toLinearMap
  have hr (u : Tangent M x) : R (frame x x u) = frame a x u :=
    congrArg (frame a x) ((frame x x).symm_apply_apply u)
  have he : fiberMap E x x = fiberMap E a x ∘ R := by
    funext u
    exact congrArg (E x) ((frame a x).symm_apply_apply ((frame x x).symm u)).symm
  have e (d : M) : fiberMap E d x (frame d x v) = E x v :=
    congrArg (E x) ((frame d x).symm_apply_apply _)
  have hd : MDifferentiableAt M.model 𝓘(ℝ,Model M) (chart c) (E x v) :=
    mdifferentiableAt_extChartAt (by simpa using hc)
  have h1 := mfderiv_comp_apply_of_eq _ hd
    ((fiber_smooth (hs x (mem_extChartAt_source _))).mdifferentiableAt (by simp)) (e x)
    (frame x x w)
  rw [mfderiv_eq_fderiv] at h1
  have h2 : frame c (E x v) (vertical E x v w) =
      fderiv ℝ (chart c ∘ fiberMap E x x) (frame x x v) (frame x x w) := by
    rw [frame,dite_eq_left hc]
    exact h1.symm
  have h3 : DifferentiableAt ℝ (chart c ∘ fiberMap E a x) (R (frame x x v)) := by
    rw [hr]
    exact (hd.comp_of_eq _ ((fiber_smooth (hs a ha)).mdifferentiableAt (by simp)) (e a)).differentiableAt
  rw [h2,he,← Function.comp_assoc,fderiv_comp _ h3 R.differentiableAt,R.fderiv,
    ContinuousLinearMap.comp_apply,hr,hr]
  rfl

theorem zero_region (hn : Normalized E (fun _ => 1)) (x : M) :
    0 ∈ region E x := by
  let p := (x,(0 : Model M))
  have hx : x ∈ (chart x).source := mem_extChartAt_source x
  have hs := hn.regular x x hx
  have hy : localMap E x p ∈ (chart x).source := by
    rw [show localMap E x p = x from hn.origin x]
    exact hx
  have hd := jac_smooth hs.self_of_nhds hy
  have hi : (jac E x x p).IsInvertible := by
    rw [jac_zero hn]
    exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  change ∀ᶠ q in 𝓝 (x,frame x x 0), regularAt E q.1 ((frame x q.1).symm q.2)
  rw [map_zero]
  filter_upwards [hs,continuousAt_fst ((isOpen_extChartAt_source x).mem_nhds hx),
    hs.self_of_nhds.continuousAt ((isOpen_extChartAt_source x).mem_nhds hy),
    hd.continuousAt.eventually hi.eventually_nhds] with q hq h1 h2 h3
  let v := (frame x q.1).symm q.2
  have he : frame x q.1 v = q.2 := LinearEquiv.apply_symm_apply _ _
  have hreg := regular_change (E := E) (v := v) (a := x) (x := q.1) h1 (by rwa [he,Prod.mk.eta])
  refine ⟨hreg,fun u w huw => ?_⟩
  have eq := congrArg (frame x (E q.1 v)) huw
  change E q.1 v ∈ (chart x).source at h2
  change frame x (E q.1 v) (vertical E q.1 v u) =
    frame x (E q.1 v) (vertical E q.1 v w) at eq
  rw [vertical_coordinate hreg h1 h2,vertical_coordinate hreg h1 h2,he,Prod.mk.eta] at eq
  exact (frame x q.1).injective (h3.injective eq)

theorem addition_exists (hM : Closed M) (P : Sobolev.Partition (tangent M) univ) :
    ∃ E : Addition M, AdditionOn E (region E) := by
  obtain ⟨E,hn⟩ := normalized_exists hM P
  have h (x : M) (v : Tangent M x) (hv : v ∈ region E x) : regularAt E x v := by
    have h' := ((region_iff E x x (mem_extChartAt_source x) v).mp hv).self_of_nhds
    simpa only [LinearEquiv.symm_apply_apply] using h'
  exact ⟨E,hn.initial,zero_region hn,region_open hM E,fun c x hx v hv => (h x v hv).1 c hx,
    fun x v hv => (h x v hv).2⟩

def point (a : M) (z : Jets M) := (chart a).symm z.1
def place (a : M) (z : Jets M) : M × Model M := (point a z,z.2.2.1)
def imageAt (E : Addition M) (a : M) (z : Jets M) := localMap E a (place a z)
def overlap (E : Addition M) (U : Values M) (a c : M) :=
  admissibleJets U a ∩ imageAt E a ⁻¹' (chart c).source

theorem place_smooth (hM : Closed M) {a : M} {z : Jets M}
    (hz : z ∈ admissibleJets U a) :
    ContMDiffAt 𝓘(ℝ,Jets M) (PairModel M) ∞ (place a) z :=
  (((contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) a).contMDiffAt
    ((target_open hM a).mem_nhds hz.1)).comp z contDiffAt_fst.contMDiffAt).prodMk
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contMDiff.contMDiffAt)

theorem local_smooth (ha : AdditionOn E U) {a : M} {z : Jets M} (hz : z ∈ admissibleJets U a) :
    ContMDiffAt (PairModel M) M.model ∞ (localMap E a) (place a z) := by
  have ht := ha.smooth a _ ((chart a).map_target hz.1) _ hz.2
  erw [LinearEquiv.apply_symm_apply] at ht
  exact ht

theorem image_smooth (hM : Closed M) (ha : AdditionOn E U) {a : M} {z : Jets M}
    (hz : z ∈ admissibleJets U a) : ContMDiffAt 𝓘(ℝ,Jets M) M.model ∞ (imageAt E a) z :=
  (local_smooth ha hz).comp z (place_smooth hM hz)

theorem overlap_open (hM : Closed M) (ha : AdditionOn E U) (a c : M) :
    IsOpen (overlap E U a c) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  exact inter_mem ((ha.opened a).mem_nhds hz.1)
    ((image_smooth hM ha hz.1).continuousAt ((isOpen_extChartAt_source c).mem_nhds hz.2))

theorem jac_invertible (ha : AdditionOn E U) {a c x : M} {v : Tangent M x}
    (hx : x ∈ (chart a).source) (hv : v ∈ U x) (hc : E x v ∈ (chart c).source) :
    (jac E a c (x,frame a x v)).IsInvertible := by
  let J := jac E a c (x,frame a x v)
  have hi : Function.Injective J.toLinearMap := by
    intro u w he
    obtain ⟨u,rfl⟩ := (frame a x).surjective u
    obtain ⟨w,rfl⟩ := (frame a x).surjective w
    have hreg := fun d hd => ha.smooth d x hd v hv
    have h1 := vertical_coordinate hreg hx hc u
    have h2 := vertical_coordinate hreg hx hc w
    exact congrArg (frame a x) (ha.injective x v hv ((frame c (E x v)).injective
      (h1.trans (he.trans h2.symm))))
  exact ⟨(LinearEquiv.ofBijective J.toLinearMap
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv,rfl⟩

theorem inverse_smooth (hM : Closed M) (ha : AdditionOn E U) {a c : M} {z : Jets M}
    (hz : z ∈ overlap E U a c) :
    ContDiffAt ℝ ∞ (fun w : Jets M => (jac E a c (place a w)).inverse) z := by
  have hs := ((jac_smooth (local_smooth ha hz.1) hz.2).comp z (place_smooth hM hz.1)).contDiffAt
  have hi := jac_invertible ha ((chart a).map_target hz.1.1) hz.1.2 (c := c) hz.2
  erw [LinearEquiv.apply_symm_apply] at hi
  exact hi.contDiffAt_map_inverse.comp z hs

def jetOf (h : RiemannianMetric M) (a : M) (t : ℝ) (Y : TangentField M) (x : M) : Jets M :=
  Systems.jet (connection h) a t Y x

theorem place_jet (h : RiemannianMetric M) {a x : M} (hx : x ∈ (chart a).source)
    (t : ℝ) (Y : TangentField M) :
    place a (jetOf h a t Y x) = (x,frame a x (Y x)) :=
  Prod.ext ((chart a).left_inv hx) rfl

theorem image_jet (E : Addition M) (h : RiemannianMetric M) {a x : M}
    (hx : x ∈ (chart a).source) (t : ℝ) (Y : TangentField M) :
    imageAt E a (jetOf h a t Y x) = E x (Y x) := by
  rw [imageAt,place_jet h hx]
  exact congrArg (E x) ((frame a x).symm_apply_apply _)

def leading (h : RiemannianMetric M) (G : ℝ → RiemannianMetric M) (a : M)
    (t : ℝ) (Y : TangentField M) (x : M) : Tangent M x :=
  Systems.principal h (connection h) a (symbol G a (jetOf h a t Y x)) Y x

def Residual (h : RiemannianMetric M) (G : ℝ → RiemannianMetric M)
    (E : Addition M) (U : Values M) (a c : M) (R : Jets M → Model M) : Prop :=
  (∀ z ∈ overlap E U a c, ContDiffAt ℝ ∞ R z) ∧
  ∀ (t : ℝ) (Y : TangentField M) (x : M), x ∈ (chart a).source →
    Y x ∈ U x → E x (Y x) ∈ (chart c).source →
    ∀ V : Set M, IsOpen V → x ∈ V → VectorFieldOn M V Y →
    frame c (E x (Y x)) (MapEnergy.tension (G t) h (fun y => E y (Y y)) x) =
      jac E a c (x,frame a x (Y x)) (frame a x (leading h G a t Y x)) + R (jetOf h a t Y x)

def corrected (E : Addition M) (a c : M) (R : Jets M → Model M) (z : Jets M) :=
  (jac E a c (place a z)).inverse (R z)

theorem corrected_eq (ha : AdditionOn E U) {a c : M} {R : Jets M → Model M}
    (hr : Residual h g E U a c R) (t : ℝ) (Y : TangentField M) (x : M)
    (hx : x ∈ (chart a).source) (hy : Y x ∈ U x) (hc : E x (Y x) ∈ (chart c).source)
    {V : Set M} (ho : IsOpen V) (hm : x ∈ V) (hs : VectorFieldOn M V Y) :
    vertical E x (Y x) (leading h g a t Y x +
      (frame a x).symm (corrected E a c R (jetOf h a t Y x))) =
    MapEnergy.tension (g t) h (fun y => E y (Y y)) x := by
  apply (frame c (E x (Y x))).injective
  rw [vertical_coordinate (fun d hd => ha.smooth d x hd _ hy) hx hc,
    hr.2 t Y x hx hy hc V ho hm hs,map_add,LinearEquiv.apply_symm_apply,map_add,corrected,
    place_jet h hx,(jac_invertible ha hx hy hc).self_apply_inverse]

def glue (P : Sobolev.Partition (tangent M) univ) (E : Addition M)
    (R : M → M → Jets M → Model M) : LowerTerm M := fun a z =>
  ∑ j, P.cut j (imageAt E a z) • corrected E a (P.center j) (R a (P.center j)) z

theorem glue_smooth (hM : Closed M) (ha : AdditionOn E U)
    (P : Sobolev.Partition (tangent M) univ) {R : M → M → Jets M → Model M}
    (hr : ∀ a c, Residual h g E U a c (R a c)) (a : M) :
    ContDiffOn ℝ ∞ (glue P E R a) (admissibleJets U a) := by
  apply ContDiffOn.sum
  intro j _ z hz
  have hs := image_smooth hM ha hz
  apply ContDiffAt.contDiffWithinAt
  by_cases hm : imageAt E a z ∈ tsupport (P.cut j)
  · have hc : z ∈ overlap E U a (P.center j) := ⟨hz,(P.subordinate j hm).1⟩
    exact (((P.smooth j).contMDiffAt univ_mem).comp z hs).contDiffAt.smul
      ((inverse_smooth hM ha hc).clm_apply ((hr a _).1 z hc))
  · apply (contDiffAt_const (c := (0 : Model M))).congr_of_eventuallyEq
    filter_upwards [hs.continuousAt ((isClosed_tsupport (P.cut j)).isOpen_compl.mem_nhds hm)]
      with w hw
    rw [image_eq_zero_of_notMem_tsupport (show imageAt E a w ∉ tsupport (P.cut j) from hw),
      zero_smul]

theorem glue_realizes (hM : Closed M) (ha : AdditionOn E U)
    (P : Sobolev.Partition (tangent M) univ) {R : M → M → Jets M → Model M}
    (hr : ∀ a c, Residual h g E U a c (R a c)) :
    Realizes (data hM h P) h g E U (glue P E R) := by
  refine ⟨glue_smooth hM ha P hr,?_⟩
  intro a x hx t Y V ho hm hs hy
  let y := E x (Y x)
  let z := jetOf h a t Y x
  let K := fun c => corrected E a c (R a c) z
  have hk (c) (hc : y ∈ (chart c).source) :
      vertical E x (Y x) (leading h g a t Y x + (frame a x).symm (K c)) =
        MapEnergy.tension (g t) h (fun u => E u (Y u)) x :=
    corrected_eq ha (hr a c) t Y x hx hy hc ho hm hs
  have eq (c) (hc : y ∈ (chart c).source) : K c = K y :=
    (frame a x).symm.injective (add_left_cancel (ha.injective _ _ hy
      ((hk c hc).trans (hk y (mem_extChartAt_source _)).symm)))
  have he : glue P E R a z = K y := by
    calc
      _ = ∑ j, P.cut j y • K y := by
        refine Finset.sum_congr rfl fun j _ => ?_
        change P.cut j (imageAt E a (jetOf h a t Y x)) • K (P.center j) = _
        rw [image_jet E h hx]
        by_cases hj : y ∈ tsupport (P.cut j)
        · rw [eq _ (P.subordinate j hj).1]
        · change P.cut j y • _ = _
          rw [image_eq_zero_of_notMem_tsupport hj,zero_smul,zero_smul]
      _ = _ := by rw [← Finset.sum_smul,P.unity y trivial,one_smul]
  change vertical E x (Y x) (leading h g a t Y x + (frame a x).symm (glue P E R a z)) = _
  rw [he]
  exact hk y (mem_extChartAt_source _)

def ResidualFormula : Prop :=
  ∀ {N : Manifold}, Closed N → ∀ (k : RiemannianMetric N) (G : ℝ → RiemannianMetric N),
    SmoothMetrics G univ → ∀ (A : Addition N) (V : Values N), AdditionOn A V →
    ∀ a c, ∃ R, Residual k G A V a c R

theorem coefficients_of_residual (hf : ResidualFormula) : Coefficients := by
  intro N hN k G hG Q
  obtain ⟨A,hA⟩ := addition_exists hN Q
  choose R hR using hf hN k G hG A (region A) hA
  exact ⟨A,region A,glue Q A R,hA,glue_realizes hN hA Q hR⟩

theorem uniqueness_of_residual (hf : ResidualFormula) : Spec.uniqueness :=
  uniqueness_of_coefficients (coefficients_of_residual hf)

section Coordinates
variable {a x : M} {W : Set M} {Y : TangentField M}

def componentsOf (a : M) (Y : TangentField M) (x : M) := frame a x (Y x)

theorem components_smooth (h : RiemannianMetric M) (hx : x ∈ (chart a).source)
    (ho : IsOpen W) (hm : x ∈ W) (hy : VectorFieldOn M W Y) :
    ContMDiffAt M.model 𝓘(ℝ, Model M) ∞ (componentsOf a Y) x := by
  apply contMDiffAt_pi_module_iff.mpr
  intro i
  exact (((section_iff h ho Y).mpr hy) a i).contMDiffAt
    ((ho.inter ((tangent M).opened a)).mem_nhds ⟨hm,hx⟩)

open D04TensionChart (gamma)

def correction (k : RiemannianMetric M) (a x : M) (i : Ix M) (v : Model M) :=
  ∑ j, v j • gamma k a x i j

theorem coframe_gamma (k : RiemannianMetric M) (hx : x ∈ (chart a).source)
    (i j l : Ix M) :
    TensorCalculus.covectorD k (coordField a i) (coframe a l) x (coordField a j x) =
      -gamma k a x i j l := by
  have ho := isOpen_extChartAt_source (I := M.model) a
  have e := TensorCalculus.covectorD_eval k ho hx (coframe_smooth l)
    (extend_smooth a (basis a i)) (extend_smooth a (basis a j))
  have he : (fun y => coframe a l y (coordField a j y)) =ᶠ[𝓝 x]
      (fun _ => if j = l then (1 : ℝ) else 0) :=
    eventuallyEq_of_mem (ho.mem_nhds hx) (fun _ hy => coframe_basis hy l j)
  unfold TensorCalculus.dualD at e
  unfold gamma
  unfold coordField at he ⊢
  rw [TensorCalculus.d_congr he,d,mfderiv_const] at e
  rw [← zero_sub]; exact e

def partialAt (a : M) (i : Ix M) (f : M → Model M) (x : M) : Model M :=
  mfderiv M.model 𝓘(ℝ, Model M) f x (coordField a i x)

theorem partial_components (k : RiemannianMetric M) (hx : x ∈ (chart a).source)
    (ho : IsOpen W) (hm : x ∈ W) (hy : VectorFieldOn M W Y) (i : Ix M) :
    partialAt a i (componentsOf a Y) x =
      frame a x (nabla k (coordField a i) Y x) - correction k a x i (componentsOf a Y x) := by
  funext l
  let π := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Ix M => ℝ) l
  have hd := (components_smooth k hx ho hm hy).mdifferentiableAt (by simp)
  have hp : MDifferentiableAt 𝓘(ℝ, Model M) 𝓘(ℝ, ℝ) π (componentsOf a Y x) :=
    π.differentiable.differentiableAt.mdifferentiableAt
  have he : (fun y => coframe a l y (Y y)) =ᶠ[𝓝 x] π ∘ componentsOf a Y :=
    eventuallyEq_of_mem ((isOpen_extChartAt_source a).mem_nhds hx)
      (fun _ hu => (frame_apply hu _ _).symm)
  have e := TensorCalculus.covectorD_eval k (ho.inter (isOpen_extChartAt_source a))
    (show x ∈ W ∩ (chart a).source from ⟨hm,hx⟩) (α := coframe a l) (fun V hv hs => coframe_smooth l V hv (hs.trans inter_subset_right))
    (X := coordField a i) ((extend_smooth a (basis a i)).mono inter_subset_right) (hy.mono inter_subset_left)
  unfold TensorCalculus.dualD at e
  rw [TensorCalculus.d_congr he,d,mfderiv_comp_apply x hp hd,mfderiv_eq_fderiv,π.fderiv] at e
  conv_lhs at e => rw [← coframe_span hx (Y x)]
  simp only [map_sum,map_smul,smul_eq_mul,coframe_gamma k hx,mul_neg,Finset.sum_neg_distrib] at e
  rw [Pi.sub_apply,frame_apply hx,correction,Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul,componentsOf,frame_apply hx]
  exact (sub_eq_iff_eq_add.mp e.symm).trans (by rw [neg_add_eq_sub])

def gradient (k : RiemannianMetric M) (a : M) (Y : TangentField M) (i : Ix M) :=
  componentsOf a (nabla k (coordField a i) Y)

theorem jet_gradient (hM : Closed M) (k : RiemannianMetric M)
    (ho : IsOpen W) (hm : x ∈ W) (hy : VectorFieldOn M W Y) (t : ℝ) (i : Ix M) :
    (jetOf k a t Y x).2.2.2 i = gradient k a Y i x := by
  obtain ⟨P⟩ := Sobolev.Scale.partition_exists hM (tangent M)
  exact congrArg (frame a x) (first_eq hM k P ho hm hy (coordField a i x))

def secondCorrection (k : RiemannianMetric M) (a x : M) (i j : Ix M)
    (N : Ix M → Model M) :=
  (∑ l, gamma k a x i j l • N l) - correction k a x i (N j)

theorem partial_gradient (hM : Closed M) (k : RiemannianMetric M)
    (hx : x ∈ (chart a).source) (ho : IsOpen W) (hm : x ∈ W) (hy : VectorFieldOn M W Y)
    (i j : Ix M) :
    partialAt a i (gradient k a Y j) x =
      frame a x (Systems.second k (connection k) a Y x i j) +
        secondCorrection k a x i j (fun l => gradient k a Y l x) := by
  obtain ⟨P⟩ := Sobolev.Scale.partition_exists hM (tangent M)
  let B := W ∩ (chart a).source
  have hb : IsOpen B := ho.inter (isOpen_extChartAt_source a)
  have hxb : x ∈ B := ⟨hm,hx⟩
  let Z : TangentField M := fun y => Systems.first (connection k) Y y (Systems.axis a y j)
  have he : EqOn Z (nabla k (coordField a j) Y) B :=
    fun y hy' => first_eq hM k P ho hy'.1 hy _
  have hz : VectorFieldOn M B (nabla k (coordField a j) Y) :=
    nabla_smooth k hb ((extend_smooth a (basis a j)).mono inter_subset_right)
      (hy.mono inter_subset_left)
  have hz' : VectorFieldOn M B Z := by
    exact ContMDiffOn.congr hz (fun y hy' => congrArg (fun u => (⟨y,u⟩ : TangentBundle M.model M)) (he hy'))
  have h1 : Systems.first (connection k) Z x (Systems.axis a x i) =
      nabla k (coordField a i) (nabla k (coordField a j) Y) x :=
    (first_eq hM k P hb hxb hz' _).trans
      (nabla_congr k (coordField a i) (he.eventuallyEq_of_mem (hb.mem_nhds hxb)))
  have h2 : frame a x (Systems.first (connection k) Y x
      (leviCivita k (coordField a j) x (Systems.axis a x i))) =
      ∑ l, gamma k a x i j l • gradient k a Y l x := by
    rw [first_eq hM k P ho hm hy,← cov_apply k (diff_of_smooth ho hm hy)]
    change frame a x (cov k Y x (nabla k (coordField a i) (coordField a j) x)) = _
    conv_lhs => rw [← coframe_span hx (nabla k (coordField a i) (coordField a j) x)]
    simp only [map_sum,map_smul,gamma]
    simp only [cov_apply k (diff_of_smooth ho hm hy)]
    rfl
  unfold Systems.second
  rw [gradient,partial_components k hx hb hxb hz,h1 ]
  erw [map_sub (frame a x),h2,secondCorrection]
  exact (sub_add_sub_cancel _ _ _).symm

variable {c : M} {z : Jets M}

/-- The local addition in ordinary source and target coordinates. -/
def chartMap (E : Addition M) (a c : M) (p : Model M × Model M) : Model M :=
  chart c (localMap E a ((chart a).symm p.1,p.2))

def chartCorrection (h : RiemannianMetric M) (a : M) (i : Ix M) (p : Model M × Model M) :=
  correction h a ((chart a).symm p.1) i p.2

def baseVal (z : Jets M) : Model M × Model M := (z.1,z.2.2.1)

theorem chartMap_smooth (hM : Closed M) (ha : AdditionOn E U) (hz : z ∈ overlap E U a c) :
    ContDiffAt ℝ ∞ (chartMap E a c) (baseVal z) := by
  have hs : ContMDiffAt 𝓘(ℝ,Model M × Model M) (PairModel M) ∞
      (fun p : Model M × Model M => ((chart a).symm p.1,p.2)) (baseVal z) :=
    (((contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) a).contMDiffAt
      ((target_open hM a).mem_nhds hz.1.1)).comp (baseVal z) contDiffAt_fst.contMDiffAt).prodMk
        contDiffAt_snd.contMDiffAt
  have ht : ContMDiffAt M.model 𝓘(ℝ,Model M) ∞ (chart c) (imageAt E a z) :=
    contMDiffAt_extChartAt' (by simpa using hz.2)
  have hu := (local_smooth ha hz.1).comp_of_eq hs rfl
  exact (ht.comp_of_eq hu rfl).contDiffAt

theorem gamma_fixed (hM : Closed M) (k : RiemannianMetric M) {q : Model M}
    (hq : q ∈ (chart a).target) (i j : Ix M) :
    ContDiffAt ℝ ∞ (fun y => gamma k a ((chart a).symm y) i j) q := by
  have hg : SmoothMetrics (fun _ => k) univ := by
    intro V ho X Y hX hY
    exact (k.smooth V ho X Y hX hY).comp contMDiffOn_snd (fun _ hp => hp.2)
  exact (D04GammaSmooth.gamma_smooth hM hg a i j 0 q hq).comp q
    ((contDiffAt_const (c := (0:ℝ))).prodMk contDiffAt_id)

theorem chartCorrection_smooth (hM : Closed M) (h : RiemannianMetric M)
    {p : Model M × Model M} (hp : p.1 ∈ (chart a).target) (i : Ix M) :
    ContDiffAt ℝ ∞ (chartCorrection h a i) p := by
  unfold chartCorrection correction
  exact ContDiffAt.sum fun j _ =>
    (show ContDiffAt ℝ ∞ (fun w : Model M × Model M => w.2 j) p by fun_prop).smul
      ((gamma_fixed hM h hp i j).comp p contDiffAt_fst)

def Pof (h : RiemannianMetric M) (E : Addition M) (a c : M) (j : Ix M) (z : Jets M) :=
  D04JetChain.P (chartMap E a c) (chartCorrection h a) j (baseVal z) z.2.2.2

def Bof (h : RiemannianMetric M) (a : M) (i j : Ix M) (z : Jets M) :=
  secondCorrection h a (point a z) i j z.2.2.2

def Rof (h : RiemannianMetric M) (E : Addition M) (a c : M) (i j : Ix M) (z : Jets M) :=
  D04JetChain.R (chartMap E a c) (chartCorrection h a) i j (baseVal z) z.2.2.2 (Bof h a i j z)

theorem Pof_smooth (hM : Closed M) (h : RiemannianMetric M) (ha : AdditionOn E U)
    (hz : z ∈ overlap E U a c) (j : Ix M) : ContDiffAt ℝ ∞ (Pof h E a c j) z := by
  have hs : ContDiffAt ℝ ∞ (fun w : Jets M => (baseVal w,w.2.2.2)) z := by
    unfold baseVal
    fun_prop
  exact (D04JetChain.P_smooth z.2.2.2 j (chartMap_smooth hM ha hz)
    (chartCorrection_smooth hM h hz.1.1)).comp z hs

theorem Bof_smooth (hM : Closed M) (h : RiemannianMetric M)
    (hz : z.1 ∈ (chart a).target) (i j : Ix M) : ContDiffAt ℝ ∞ (Bof h a i j) z := by
  have hs (l : Ix M) : ContDiffAt ℝ ∞ (fun w : Jets M => w.2.2.2 l) z := by fun_prop
  have ht : ContDiffAt ℝ ∞ (fun w : Jets M => (w.1,w.2.2.2 j)) z :=
    contDiffAt_fst.prodMk (hs j)
  have hg : ContDiffAt ℝ ∞ (fun w : Jets M => gamma h a (point a w) i j) z :=
    (gamma_fixed hM h hz i j).comp z contDiffAt_fst
  have ht' := (chartCorrection_smooth hM h (p := (z.1,z.2.2.2 j)) hz i).comp z ht
  unfold Bof secondCorrection
  refine ContDiffAt.sub (ContDiffAt.sum fun l _ => ?_) ht'
  exact ((contDiffAt_pi.mp hg) l).smul (hs l)

theorem Rof_smooth (hM : Closed M) (h : RiemannianMetric M) (ha : AdditionOn E U)
    (hz : z ∈ overlap E U a c) (i j : Ix M) : ContDiffAt ℝ ∞ (Rof h E a c i j) z := by
  have hs : ContDiffAt ℝ ∞ (baseVal (M := M)) z := by unfold baseVal; fun_prop
  have ht : ContDiffAt ℝ ∞ (fun w : Jets M => w.2.2.2) z := by fun_prop
  exact (D04JetChain.R_smooth z.2.2.2 (Bof h a i j z) i j (chartMap_smooth hM ha hz)
    (chartCorrection_smooth hM h hz.1.1)).comp z
    (hs.prodMk (ht.prodMk (Bof_smooth hM h hz.1.1 i j)))


/-- The part remaining after the linear image of the covariant Hessian is removed. -/
def residue (h : RiemannianMetric M) (G : ℝ → RiemannianMetric M)
    (E : Addition M) (a c : M) (z : Jets M) : Model M :=
  ∑ i, ∑ j, symbol G a z i j •
    (Rof h E a c i j z +
      (∑ r, ∑ s, (Pof h E a c i z r * Pof h E a c j z s) • gamma h c (imageAt E a z) r s) -
      ∑ l, gamma (G z.2.1) a (point a z) i j l • Pof h E a c l z)

theorem target_gamma_smooth (hM : Closed M) (h : RiemannianMetric M)
    (ha : AdditionOn E U) (hz : z ∈ overlap E U a c) (r s : Ix M) :
    ContDiffAt ℝ ∞ (fun w => gamma h c (imageAt E a w) r s) z := by
  have hc : ContMDiffAt M.model 𝓘(ℝ,Model M) ∞ (chart c) (imageAt E a z) :=
    contMDiffAt_extChartAt' (by simpa using hz.2)
  have ht := (hc.comp z (image_smooth hM ha hz.1)).contDiffAt
  have hs := (gamma_fixed hM h ((chart c).map_source hz.2) r s).comp z ht
  apply hs.congr_of_eventuallyEq
  filter_upwards [(overlap_open hM ha a c).mem_nhds hz] with w hw
  simp only [Function.comp_apply,(chart c).left_inv hw.2]

theorem residue_smooth (hM : Closed M) (h : RiemannianMetric M) (hg : SmoothMetrics g univ)
    (ha : AdditionOn E U) (hz : z ∈ overlap E U a c) :
    ContDiffAt ℝ ∞ (residue h g E a c) z := by
  have hs := (symbol_smooth hg U a).contDiffAt ((ha.opened a).mem_nhds hz.1)
  have ht : ContDiffAt ℝ ∞ (fun w : Jets M => (w.2.1,w.1)) z := by fun_prop
  have hk (i j : Ix M) : ContDiffAt ℝ ∞
      (fun w : Jets M => gamma (g w.2.1) a (point a w) i j) z := by
    have he := (D04GammaSmooth.gamma_smooth hM hg a i j z.2.1 z.1 hz.1.1).comp z ht
    exact he
  have hp := Pof_smooth hM h ha hz
  unfold residue
  refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    ((contDiffAt_pi.mp (contDiffAt_pi.mp hs i)) j).smul
      (((Rof_smooth hM h ha hz i j).add ?_).sub ?_)
  · exact ContDiffAt.sum fun r _ => ContDiffAt.sum fun s _ =>
      (((contDiffAt_pi.mp (hp i)) r).mul ((contDiffAt_pi.mp (hp j)) s)).smul
        (target_gamma_smooth hM h ha hz r s)
  · exact ContDiffAt.sum fun l _ => ((contDiffAt_pi.mp (hk i j)) l).smul (hp l)

def modelV (a : M) (Y : TangentField M) := componentsOf a Y ∘ (chart a).symm

def modelN (h : RiemannianMetric M) (a : M) (Y : TangentField M) (q : Model M) :=
  fun i => gradient h a Y i ((chart a).symm q)

def modelJet (h : RiemannianMetric M) (a : M) (t : ℝ) (Y : TangentField M)
    (q : Model M) : Jets M := (q,t,modelV a Y q,modelN h a Y q)

theorem modelJet_eq (hM : Closed M) (h : RiemannianMetric M) (t : ℝ)
    (hx : x ∈ (chart a).source) (ho : IsOpen W) (hm : x ∈ W) (hy : VectorFieldOn M W Y) :
    modelJet h a t Y (chart a x) = jetOf h a t Y x := by
  unfold modelJet modelV modelN
  simp only [Function.comp_apply,(chart a).left_inv hx]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
  exact funext fun i => (jet_gradient (a := a) hM h ho hm hy t i).symm

theorem modelV_smooth (hM : Closed M) (h : RiemannianMetric M)
    (hx : x ∈ (chart a).source) (ho : IsOpen W) (hm : x ∈ W) (hy : VectorFieldOn M W Y) :
    ContDiffAt ℝ ∞ (modelV a Y) (chart a x) := by
  have hi := (contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) a).contMDiffAt
    ((target_open hM a).mem_nhds ((chart a).map_source hx))
  exact ((components_smooth h hx ho hm hy).comp_of_eq hi ((chart a).left_inv hx)).contDiffAt

theorem modelN_smooth (hM : Closed M) (h : RiemannianMetric M)
    (hx : x ∈ (chart a).source) (ho : IsOpen W) (hm : x ∈ W) (hy : VectorFieldOn M W Y) :
    ContDiffAt ℝ ∞ (modelN h a Y) (chart a x) := by
  apply contDiffAt_pi.mpr
  intro i
  have hb := ho.inter (isOpen_extChartAt_source (I := M.model) a)
  have hs : VectorFieldOn M (W ∩ (chart a).source) (nabla h (coordField a i) Y) :=
    nabla_smooth h hb ((extend_smooth a (basis a i)).mono inter_subset_right)
      (hy.mono inter_subset_left)
  exact modelV_smooth hM h hx hb ⟨hm,hx⟩ hs

theorem modelJet_smooth (hM : Closed M) (h : RiemannianMetric M) (t : ℝ)
    (hx : x ∈ (chart a).source) (ho : IsOpen W) (hm : x ∈ W) (hy : VectorFieldOn M W Y) :
    ContDiffAt ℝ ∞ (modelJet h a t Y) (chart a x) :=
  contDiffAt_id.prodMk (contDiffAt_const.prodMk
    ((modelV_smooth hM h hx ho hm hy).prodMk (modelN_smooth hM h hx ho hm hy)))

theorem modelV_partial (hM : Closed M) (h : RiemannianMetric M)
    (hx : x ∈ (chart a).source) (ho : IsOpen W) (hm : x ∈ W) (hy : VectorFieldOn M W Y)
    (i : Ix M) :
    fderiv ℝ (modelV a Y) (chart a x) (D04JetChain.e i) =
      D04JetChain.w (chartCorrection h a) i (chart a x,modelV a Y (chart a x))
        (modelN h a Y (chart a x)) := by
  have hd := (modelV_smooth hM h hx ho hm hy).differentiableAt (by simp)
  refine (Localization.Bundle.chart_differential hx (componentsOf a Y) hd i).symm.trans ?_
  unfold D04JetChain.w modelN chartCorrection modelV
  simp only [Function.comp_apply,(chart a).left_inv hx]
  exact partial_components h hx ho hm hy i

theorem modelN_partial (hM : Closed M) (h : RiemannianMetric M) (t : ℝ)
    (hx : x ∈ (chart a).source) (ho : IsOpen W) (hm : x ∈ W) (hy : VectorFieldOn M W Y)
    (i j : Ix M) :
    fderiv ℝ (fun y => modelN h a Y y j) (chart a x) (D04JetChain.e i) =
      frame a x (Systems.second h (connection h) a Y x i j) +
        Bof h a i j (modelJet h a t Y (chart a x)) := by
  have hd := (contDiffAt_pi.mp (modelN_smooth hM h hx ho hm hy) j).differentiableAt (by simp)
  refine (Localization.Bundle.chart_differential hx (gradient h a Y j) hd i).symm.trans ?_
  unfold Bof point modelJet modelN
  simp only [(chart a).left_inv hx]
  exact partial_gradient hM h hx ho hm hy i j

def realized (E : Addition M) (Y : TangentField M) (x : M) := E x (Y x)

theorem image_modelJet (E : Addition M) (h : RiemannianMetric M) (a : M) (t : ℝ)
    (Y : TangentField M) (q : Model M) :
    imageAt E a (modelJet h a t Y q) = realized E Y ((chart a).symm q) :=
  congrArg (E ((chart a).symm q)) ((frame a _).symm_apply_apply _)

theorem modelJet_mem (hM : Closed M) (h : RiemannianMetric M) (t : ℝ)
    (hx : x ∈ (chart a).source) (ho : IsOpen W) (hm : x ∈ W) (hy : VectorFieldOn M W Y)
    (hv : Y x ∈ U x) (hc : realized E Y x ∈ (chart c).source) :
    modelJet h a t Y (chart a x) ∈ overlap E U a c := by
  rw [modelJet_eq hM h t hx ho hm hy]
  refine ⟨(jet_iff U h hx t Y).mpr hv,?_⟩
  rw [mem_preimage,image_jet E h hx]
  exact hc

theorem realized_smooth (hM : Closed M) (h : RiemannianMetric M) (ha : AdditionOn E U)
    (t : ℝ) (hx : x ∈ (chart a).source) (ho : IsOpen W) (hm : x ∈ W)
    (hy : VectorFieldOn M W Y) (hz : modelJet h a t Y (chart a x) ∈ admissibleJets U a) :
    ContMDiffAt M.model M.model ∞ (realized E Y) x := by
  have hs := ((image_smooth hM ha hz).comp (chart a x)
    (modelJet_smooth hM h t hx ho hm hy).contMDiffAt).comp x
      (Localization.Bundle.chart_smooth hx)
  apply hs.congr_of_eventuallyEq
  filter_upwards [(isOpen_extChartAt_source (I := M.model) a).mem_nhds hx] with y hy'
  simp only [Function.comp_apply,image_modelJet,(chart a).left_inv hy']

theorem realized_near (hM : Closed M) (h : RiemannianMetric M) (ha : AdditionOn E U)
    (t : ℝ) (hx : x ∈ (chart a).source) (ho : IsOpen W) (hm : x ∈ W)
    (hy : VectorFieldOn M W Y) (hz : modelJet h a t Y (chart a x) ∈ admissibleJets U a) :
    ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ ContMDiffOn M.model M.model ∞ (realized E Y) V := by
  have he : ∀ᶠ y in 𝓝 x, ContMDiffAt M.model M.model ∞ (realized E Y) y := by
    have hs := (modelJet_smooth hM h t hx ho hm hy).continuousAt.comp
      (Localization.Bundle.chart_smooth hx).continuousAt
    filter_upwards [ho.mem_nhds hm,(isOpen_extChartAt_source a).mem_nhds hx,
      hs ((ha.opened a).mem_nhds hz)] with y hy' hu hz'
    exact realized_smooth hM h ha t hu ho hy' hy hz'
  obtain ⟨V,hs,hv,hx'⟩ := mem_nhds_iff.mp he
  exact ⟨V,hv,hx',fun y hy' => (show ContMDiffAt M.model M.model ∞ (realized E Y) y from
    hs hy').contMDiffWithinAt⟩

theorem Pof_eq (hM : Closed M) (h : RiemannianMetric M) (ha : AdditionOn E U)
    (t : ℝ) (hx : x ∈ (chart a).source) (ho : IsOpen W) (hm : x ∈ W)
    (hy : VectorFieldOn M W Y) (hz : modelJet h a t Y (chart a x) ∈ overlap E U a c)
    (j : Ix M) :
    D04TensionChart.P (realized E Y) a c j x =
      Pof h E a c j (modelJet h a t Y (chart a x)) := by
  have hc : realized E Y x ∈ (chart c).source := by
    have ht := hz.2
    rw [mem_preimage,image_modelJet,(chart a).left_inv hx] at ht
    exact ht
  have hu := realized_smooth hM h ha t hx ho hm hy hz.1
  have hd := mfderiv_comp_apply x
    ((Localization.Bundle.chart_smooth hc).mdifferentiableAt (by simp))
    (hu.mdifferentiableAt (by simp)) (coordField a j x)
  let q := chart a x
  let L := chartMap E a c
  let V := modelV a Y
  have he : (chart c ∘ realized E Y) ∘ (chart a).symm = fun y => L (y,V y) := by
    funext y
    exact congrArg (chart c) (image_modelJet E h a t Y y).symm
  have hv := modelV_smooth hM h hx ho hm hy
  have hn := modelN_smooth hM h hx ho hm hy
  have hl : ContDiffAt ℝ ∞ L (q,V q) := chartMap_smooth hM ha hz
  have hf : DifferentiableAt ℝ ((chart c ∘ realized E Y) ∘ (chart a).symm) q := by
    rw [he]
    exact (hl.comp q (contDiffAt_id.prodMk hv)).differentiableAt (by simp)
  refine hd.symm.trans ((Localization.Bundle.chart_differential hx
    (chart c ∘ realized E Y) hf j).trans ?_)
  rw [he]
  exact D04JetChain.first_chain j hl (chartCorrection_smooth hM h ((chart a).map_source hx))
    hv hn (modelV_partial hM h hx ho hm hy)

theorem partialP_eq (hM : Closed M) (h : RiemannianMetric M) (ha : AdditionOn E U)
    (t : ℝ) (hx : x ∈ (chart a).source) (ho : IsOpen W) (hm : x ∈ W)
    (hy : VectorFieldOn M W Y) (hz : modelJet h a t Y (chart a x) ∈ overlap E U a c)
    (i j : Ix M) :
    D04TensionChart.partialP (realized E Y) a c x i j =
      jac E a c (x,frame a x (Y x)) (frame a x (Systems.second h (connection h) a Y x i j)) +
        Rof h E a c i j (modelJet h a t Y (chart a x)) := by
  let q := chart a x
  let Z := modelJet h a t Y
  let V := modelV a Y
  let A := modelN h a Y
  let L := chartMap E a c
  let F := D04TensionChart.P (realized E Y) a c j
  have hq := (chart a).map_source hx
  have hs := modelJet_smooth hM h t hx ho hm hy
  have hi := (contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) a).contMDiffAt
    ((target_open hM a).mem_nhds hq)
  have he : F ∘ (chart a).symm =ᶠ[𝓝 q] Pof h E a c j ∘ Z := by
    have hw : (chart a).symm q ∈ W := by rwa [show (chart a).symm q = x from (chart a).left_inv hx]
    filter_upwards [(target_open hM a).mem_nhds hq,hi.continuousAt (ho.mem_nhds hw),
        hs.continuousAt ((overlap_open hM ha a c).mem_nhds hz)] with y hy' hyW hyz
    have hm' : Z (chart a ((chart a).symm y)) ∈ overlap E U a c := by
      rw [(chart a).right_inv hy']
      exact hyz
    have e := Pof_eq hM h ha t ((chart a).map_target hy') ho hyW hy hm' j
    rw [(chart a).right_inv hy'] at e
    exact e
  have hf : DifferentiableAt ℝ (F ∘ (chart a).symm) q :=
    (((Pof_smooth hM h ha hz j).comp q hs).differentiableAt (by simp)).congr_of_eventuallyEq he
  have hl : ContDiffAt ℝ ∞ L (q,V q) := chartMap_smooth hM ha hz
  have hv := modelV_smooth hM h hx ho hm hy
  have hn := modelN_smooth hM h hx ho hm hy
  have hJ : D04JetChain.J L (q,V q) = jac E a c (x,frame a x (Y x)) := by
    change D04JetChain.J (chartMap E a c) (chart a x,modelV a Y (chart a x)) = _
    unfold D04JetChain.J chartMap modelV
    simp only [Function.comp_apply,(chart a).left_inv hx]
    rfl
  refine (Localization.Bundle.chart_differential hx F hf i).trans ?_
  rw [he.fderiv_eq,← hJ]
  exact D04JetChain.second_chain i j _ _ hl (chartCorrection_smooth hM h hq) hv hn
    (modelV_partial hM h hx ho hm hy) (modelN_partial hM h t hx ho hm hy i j)

theorem leading_eq (h : RiemannianMetric M) (G : ℝ → RiemannianMetric M)
    (a x : M) (t : ℝ) (Y : TangentField M) (J : Model M →L[ℝ] Model M) :
    J (frame a x (leading h G a t Y x)) =
      ∑ i, ∑ j, symbol G a (jetOf h a t Y x) i j •
        J (frame a x (Systems.second h (connection h) a Y x i j)) := by
  have he (A : Ix M → Ix M → ℝ) (B : Ix M → Ix M → Tangent M x) :
      J (frame a x (∑ i, ∑ j, A i j • B i j)) =
        ∑ i, ∑ j, A i j • J (frame a x (B i j)) := by
    simp only [map_sum,map_smul]
  exact he (symbol G a (jetOf h a t Y x)) (Systems.second h (connection h) a Y x)

theorem residue_eq (hM : Closed M) (h : RiemannianMetric M) (G : ℝ → RiemannianMetric M)
    (ha : AdditionOn E U) (t : ℝ) (hx : x ∈ (chart a).source)
    (hv : Y x ∈ U x) (hc : realized E Y x ∈ (chart c).source)
    (ho : IsOpen W) (hm : x ∈ W) (hy : VectorFieldOn M W Y) :
    frame c (realized E Y x) (MapEnergy.tension (G t) h (realized E Y) x) =
      jac E a c (x,frame a x (Y x)) (frame a x (leading h G a t Y x)) +
        residue h G E a c (jetOf h a t Y x) := by
  have hz := modelJet_mem hM h t hx ho hm hy hv hc
  obtain ⟨V,hV,hxV,hu⟩ := realized_near hM h ha t hx ho hm hy hz.1
  have he := modelJet_eq hM h t hx ho hm hy
  have hp (j : Ix M) : D04TensionChart.P (realized E Y) a c j x =
      Pof h E a c j (jetOf h a t Y x) := by
    rw [← he]
    exact Pof_eq hM h ha t hx ho hm hy hz j
  have hd (i j : Ix M) : D04TensionChart.partialP (realized E Y) a c x i j =
      jac E a c (x,frame a x (Y x)) (frame a x (Systems.second h (connection h) a Y x i j)) +
        Rof h E a c i j (jetOf h a t Y x) := by
    rw [← he]
    exact partialP_eq hM h ha t hx ho hm hy hz i j
  have hf (v : Tangent M (realized E Y x)) :
      frame c (realized E Y x) v = components c (realized E Y x) v := by
    rw [frame,dite_eq_left hc]
    rfl
  have hpt : point a (jetOf h a t Y x) = x := (chart a).left_inv hx
  have hg : (jetOf h a t Y x).2.1 = t := rfl
  have hs (i j : Ix M) : symbol G a (jetOf h a t Y x) i j = OrdinaryJet.inv (G t) a i j x := by
    change OrdinaryJet.inv (G (jetOf h a t Y x).2.1) a i j (point a (jetOf h a t Y x)) = _
    rw [hg,hpt]
  have hi : imageAt E a (jetOf h a t Y x) = realized E Y x := image_jet E h hx t Y
  rw [hf,D04TensionChart.tension_chart hM (G t) h _ V hV hu a c x hxV hx hc,
    leading_eq,residue,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [hd,hp,hg,hi,hpt,hs,← smul_add,add_assoc,add_sub_assoc]
  rfl

end Coordinates

theorem residual_formula : ResidualFormula := by
  intro N hN k G hG A V ha a c
  refine ⟨residue k G A a c,fun _ hz => residue_smooth hN k hG ha hz,?_⟩
  intro t Y x hx hv hc W ho hm hy
  exact residue_eq hN k G ha t hx hv hc ho hm hy

end MapHeat

/-- Geometric uniqueness on every common forward interval of smooth existence. -/
theorem uniqueness : Spec.uniqueness :=
  MapHeat.uniqueness_of_residual MapHeat.residual_formula

end IndexGeometry.GEO12.D04_01
