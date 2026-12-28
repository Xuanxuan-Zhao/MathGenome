import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BGroupODE
import MathGenome.Internal.ODEDynamics.D13Unified.Ch06.CkDependence
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! Right evolution on compact pieces (TOP-06, transport).
The quotient and gluing arguments follow Kriegl and Michor,
*Regular Infinite Dimensional Lie Groups*, Lemma 5.2 (2)–(3).
Here the parameter ODE in a single chart gives the local families.
We glue on open overlaps so all derivatives extend past the seams. -/
open scoped Manifold ContDiff Topology
open Set Filter Metric
namespace JointTopology.Bundles.BGroupODE
noncomputable section
universe u v w
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type v} [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [LieGroup 𝓘(ℝ,E) ∞ G]
  {P : Type w} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {ξ : ℝ → E} {J : Set ℝ} {γ η : ℝ → G}

local notation "I" => 𝓘(ℝ,E)
set_option maxHeartbeats 800000

private lemma right (g : G) :
    HasMFDerivAt I I (fun h : G => h * g) 1 (rightD (E := E) g) :=
  ((contMDiff_mul_right : ContMDiff I I ∞ (fun x : G => x * g)).mdifferentiable (by simp) _).hasMFDerivAt

lemma Solves.mul (h : Solves ξ J γ) (g : G) : Solves ξ J (fun t => γ t * g) := by
  intro t ht
  have d : MDifferentiable I I (fun x : G => x * g) :=
    (contMDiff_mul_right : ContMDiff I I ∞ (fun x : G => x * g)).mdifferentiable (by simp)
  have k := (d _).hasMFDerivAt.comp (1 : G) (right (E := E) (γ t))
  have he : (mfderiv I I (fun x : G => x * γ t * g) 1 : E →L[ℝ] E) =
      (mfderiv I I (fun x : G => x * g) (1 * γ t) : E →L[ℝ] E).comp (rightD (E := E) (γ t)) := k.mfderiv
  rw [show (fun x : G => x * γ t * g) = fun x => x * (γ t * g) by funext; exact mul_assoc _ _ _, one_mul] at he
  apply ((d _).hasMFDerivAt.comp_hasMFDerivWithinAt t (h t ht)).congr_mfderiv
  exact congrArg (fun L : E →L[ℝ] E => L.comp ((1 : ℝ →L[ℝ] ℝ).smulRight (ξ t))) he.symm

-- The pair of velocities comes from the orbit h ↦ (hγ,hη).
-- The quotient is constant on this orbit, hence its derivative vanishes.
private lemma ratio (h : Solves ξ J γ) (k : Solves ξ J η) (t : ℝ) (ht : t ∈ J) :
    HasMFDerivWithinAt 𝓘(ℝ) I (fun r => (γ r)⁻¹ * η r) J t 0 := by
  let f := fun z : G × G => z.1⁻¹ * z.2
  have d : MDifferentiable ((I).prod I) I f :=
    ((show ContMDiff ((I).prod I) I ∞ f from contMDiff_fst.inv.mul contMDiff_snd).mdifferentiable (by simp))
  have a := (right (E := E) (γ t)).prodMk (right (E := E) (η t))
  have b := ((d _).hasMFDerivAt.comp (1 : G) a).mfderiv
  have eq : (f ∘ (fun x : G => (x * γ t, x * η t))) =
      fun _ => (γ t)⁻¹ * η t := by funext; simp [f,mul_assoc]
  rw [eq,mfderiv_const] at b
  have b₁ : (mfderiv ((I).prod I) I f (1 * γ t,1 * η t) : (E × E) →L[ℝ] E).comp
      ((rightD (E := E) (γ t)).prod (rightD (E := E) (η t))) = 0 := b.symm
  rw [one_mul,one_mul] at b₁
  apply ((d _).hasMFDerivAt.comp_hasMFDerivWithinAt t
    ((h t ht).prodMk (k t ht))).congr_mfderiv
  exact (congrArg (fun L : E →L[ℝ] E =>
    L.comp ((1 : ℝ →L[ℝ] ℝ).smulRight (ξ t))) b₁).trans (by rfl)

private lemma constant_of_zero {f : ℝ → G} (hj : OrdConnected J)
    (h : ∀ t ∈ J, HasMFDerivWithinAt 𝓘(ℝ) I f J t 0) (s : ℝ) (hs : s ∈ J) :
    ∀ t ∈ J, f t = f s := by
  let : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp hj.isPreconnected
  suffices IsLocallyConstant (fun r : J => f r) from
    fun t ht => this.apply_eq_of_preconnectedSpace ⟨t,ht⟩ ⟨s,hs⟩
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro r
  let e := chartAt E (f r)
  have hx : f r ∈ e.source := mem_chart_source _ _
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhdsWithin_iff.mp
    ((h r r.property).1.preimage_mem_nhdsWithin (e.open_source.mem_nhds hx))
  let K := ball r.val δ ∩ J
  have hd : ∀ a ∈ K, HasDerivWithinAt (e ∘ f) 0 K a := by
    intro a ha
    have hv := ((mdifferentiable_chart («I» := I) (f r)).mdifferentiableAt
      (show f a ∈ e.source from hsub ha)).hasMFDerivAt.comp_hasMFDerivWithinAt a
        ((h a ha.2).mono (show K ⊆ J from inter_subset_right))
    rw [ContinuousLinearMap.comp_zero] at hv
    exact (show HasFDerivWithinAt (e ∘ f) (0 : ℝ →L[ℝ] E) K a from
      hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp hv).hasDerivWithinAt
  filter_upwards [ball_mem_nhds r hδ] with q hq
  have hi : q.val ∈ K := ⟨hq,q.property⟩
  apply e.injOn (hsub hi) hx
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => 0) hd (C := 0) (by simp)
    ((convex_ball r.val δ).inter hj.convex) ⟨mem_ball_self hδ,r.property⟩ hi
  simpa [sub_eq_zero] using hh

theorem unique : uniqueType.{u,v} := by
  intro E _ _ G _ _ _ _ _ ξ J hj γ η h k s hs he t ht
  have hh := constant_of_zero hj (ratio h k) s hs t ht
  simpa [he, inv_mul_eq_one, eq_comm] using hh

open D13Unified D13Unified.Ch06.C1Dependence
open Specs.D13Unified.Ch04.MaximalSolutionMap Specs.D13Unified.Ch01.AutonomousParameters

private lemma localODE [FiniteDimensional ℝ E] [FiniteDimensional ℝ P]
    (D : Set ((ℝ × E) × P)) (ho : IsOpen D) (v : (ℝ × E) × P → E)
    (hv : ContDiffOn ℝ ∞ v D) (s : ℝ) (x : E) (p : P) (hx : ((s,x),p) ∈ D) :
    ∃ U : Set ℝ, IsOpen U ∧ OrdConnected U ∧ s ∈ U ∧
    ∃ V : Set P, IsOpen V ∧ p ∈ V ∧ ∃ H : ℝ × P → E,
    ∀ q ∈ V, ∀ t ∈ U, ((t,H (t,q)),q) ∈ D ∧ ContDiffAt ℝ ∞ H (t,q) ∧
      HasDerivAt (fun r => H (r,q)) (v ((t,H (t,q)),q)) t := by
  let F : ParameterODE E P := ⟨D,ho,D.domRestrict v, continuousOn_iff_continuous_domRestrict.mp hv.continuousOn⟩
  have he : EqOn (field F) v D := by
    rintro ⟨⟨t,y⟩,q⟩ h
    exact dite_eq_left (show ((t,y),q) ∈ F.domain from h)
  have hf : ContDiffOn ℝ ∞ (field F) F.domain := hv.congr he
  have hl := F.locallyLipschitzInState_of_contDiffOn (hf.of_le (show 1 ≤ ∞ by simp))
  obtain ⟨hop,hsm⟩ := Ch06.CkDependence.joint_smooth F hf
  let i := fun z : ℝ × P => (z.1,((s,x),z.2))
  have hi : ContDiff ℝ ∞ i := by unfold i; fun_prop
  have h0 : (s,p) ∈ i ⁻¹' parameterSolutionDomainValue F :=
    ⟨hx,(F.solutionValue_ivp hl s x p hx).2.1⟩
  obtain ⟨a,ha,ha'⟩ := Metric.mem_nhds_iff.mp ((hop.preimage hi.continuous).mem_nhds h0)
  refine ⟨ball s a,isOpen_ball,(convex_ball s a).ordConnected,mem_ball_self ha,
    ball p a,isOpen_ball,mem_ball_self ha,solution F ∘ i,fun q hq t ht => ?_⟩
  have hm : i (t,q) ∈ parameterSolutionDomainValue F :=
    ha' (by rw [mem_ball,Prod.dist_eq]; exact max_lt ht hq)
  have h := (F.solutionValue_ivp hl s x q hm.1).1
  have hd := h.2.1 t hm.2
  refine ⟨hd,(hsm.contDiffAt (hop.mem_nhds hm)).comp _ hi.contDiffAt,?_⟩
  rw [← he (show ((t,(solution F ∘ i) (t,q)),q) ∈ D from hd)]
  exact h.2.2 t hm.2

local notation "e₀" => chartAt E (1 : G)

private lemma chartSmooth {x : G} (hx : x ∈ (e₀).source) :
    ContMDiffAt I I ∞ (e₀) x :=
  contMDiffOn_chart.contMDiffAt ((e₀).open_source.mem_nhds hx)

private lemma invSmooth {x : E} (hx : x ∈ (e₀).target) :
    ContMDiffAt I I ∞ (e₀).symm x :=
  contMDiffOn_chart_symm.contMDiffAt ((e₀).open_target.mem_nhds hx)

private def coord (y u : E) : E :=
  (e₀) ((e₀).symm u * (e₀).symm y)

private lemma coordSmooth {y : E} (hy : y ∈ (e₀).target) :
    ContDiffAt ℝ ∞ (Function.uncurry (coord (G := G))) (y,(e₀) 1) := by
  have h1 := mem_chart_source E (1 : G)
  have h0 := (e₀).map_source h1
  have ha : ContMDiffAt 𝓘(ℝ,E × E) I ∞ (fun z => (e₀).symm z.2) (y,(e₀) 1) :=
    (invSmooth h0).comp (f := Prod.snd) (y,(e₀) 1) (contDiffAt_snd.contMDiffAt)
  have hb : ContMDiffAt 𝓘(ℝ,E × E) I ∞ (fun z => (e₀).symm z.1) (y,(e₀) 1) :=
    (invSmooth hy).comp (f := Prod.fst) (y,(e₀) 1) (contDiffAt_fst.contMDiffAt)
  have hc : (e₀).symm ((e₀) 1) * (e₀).symm y ∈ (e₀).source := by
    rw [(e₀).left_inv h1,one_mul]
    exact (e₀).map_target hy
  exact ((chartSmooth hc).comp (f := fun z : E × E => (e₀).symm z.2 * (e₀).symm z.1) (y,(e₀) 1) (ha.mul hb)).contDiffAt

private def back (y : E) : E →L[ℝ] E := mfderiv I I (e₀).symm y

-- Differentiate the chart expression for right translation at the
-- coordinates of 1. The inverse chart has identity derivative there.
private lemma coordDeriv {y : E} (hy : y ∈ (e₀).target) :
    (back (G := G) y).comp
      (fderiv ℝ (coord (G := G) y) ((e₀) 1)) = rightD (E := E) ((e₀).symm y) := by
  let e := e₀
  let a := e 1
  let g := e.symm y
  let c := coord (G := G) y
  have h1 := mem_chart_source E (1 : G)
  have h0 : a ∈ e.target := e.map_source h1
  have ha : e.symm a = 1 := e.left_inv h1
  have cy : c a = y := by
    change e (e.symm a * g) = y
    rw [ha,one_mul]
    exact e.right_inv hy
  have hc : ContDiffAt ℝ ∞ c a :=
    (coordSmooth hy).comp (f := fun u : E => (y,u)) a (by fun_prop)
  have hd : HasMFDerivAt I I c a (fderiv ℝ c a) :=
    (hc.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt
  have hs : HasMFDerivAt I I e.symm a (ContinuousLinearMap.id ℝ E) := by
    have h := mfderivWithin_range_extChartAt_symm («I» := I) (x := (1 : G))
    rw [show range ⇑(I) = univ from range_id, mfderivWithin_univ] at h
    exact ((invSmooth h0).mdifferentiableAt (by simp)).hasMFDerivAt.congr_mfderiv h
  have hr : MDifferentiable I I (fun x : G => x * g) :=
    (contMDiff_mul_right : ContMDiff I I ∞ (fun x : G => x * g)).mdifferentiable (by simp)
  have he : (e.symm ∘ c) =ᶠ[𝓝 a] ((fun x : G => x * g) ∘ e.symm) := by
    have ht := (hr _).continuousAt.comp hs.continuousAt
    filter_upwards [ht.preimage_mem_nhds (e.open_source.mem_nhds
      (show e.symm a * g ∈ e.source by rw [ha,one_mul]; exact e.map_target hy))]
      with u hu using e.left_inv hu
  have hA := (((invSmooth (show c a ∈ e.target by rwa [cy])).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp a hd).mfderiv
  have hB := (((hr _).hasMFDerivAt.comp a hs).congr_of_eventuallyEq_abuse he).mfderiv
  have hh : (back (G := G) (c a)).comp (fderiv ℝ c a) =
      (mfderiv I I (fun x : G => x * g) (e.symm a) : E →L[ℝ] E).comp
        (ContinuousLinearMap.id ℝ E) := hA.symm.trans hB
  rw [cy,ha] at hh
  exact hh

variable {X : ℝ × P → E} {p : P}

-- No initial value is fixed on a patch. Right translation can normalize
-- a family at any time in its interval, smoothly in the parameters.
private def Patch (X : ℝ × P → E) (p : P) (U : Set ℝ) (G : Type v)
    [Group G] [TopologicalSpace G] [ChartedSpace E G] : Prop :=
  IsOpen U ∧ OrdConnected U ∧ ∃ V : Set P, IsOpen V ∧ p ∈ V ∧
    ∃ H : ℝ × P → G, ∀ q ∈ V,
      Solves (fun t => X (t,q)) U (fun t => H (t,q)) ∧
      ∀ t ∈ U, ContMDiffAt 𝓘(ℝ,ℝ × P) I ∞ H (t,q)

private lemma localPatch [FiniteDimensional ℝ E] [FiniteDimensional ℝ P]
    {D : Set (ℝ × P)} (ho : IsOpen D) (hx : ContDiffOn ℝ ∞ X D)
    (s : ℝ) (hs : (s,p) ∈ D) : ∃ U, s ∈ U ∧ Patch X p U G := by
  let a := (e₀) 1
  let W := {z : (ℝ × E) × P | z.1.2 ∈ (e₀).target ∧ (z.1.1,z.2) ∈ D}
  have hw : IsOpen W := ((e₀).open_target.preimage (continuous_snd.comp continuous_fst)).inter
    (ho.preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  let v := fun z : (ℝ × E) × P => fderiv ℝ (coord (G := G) z.1.2) a (X (z.1.1,z.2))
  have hv : ContDiffOn ℝ ∞ v W := by
    intro z hz
    have h : ContDiffAt ℝ ∞ (fun y => fderiv ℝ (coord (G := G) y) a) z.1.2 :=
      ContDiffAt.fderiv (f := coord (G := G)) (g := fun _ => a) (coordSmooth hz.1)
        contDiffAt_const (by simp)
    exact ((h.comp (f := fun z : (ℝ × E) × P => z.1.2) z (by fun_prop)).clm_apply
      ((hx.contDiffAt (ho.mem_nhds hz.2)).comp
        (f := fun z : (ℝ × E) × P => (z.1.1,z.2)) z (by fun_prop))).contDiffWithinAt
  obtain ⟨U,hu,hc,hU,V,hv',hp,H,hH⟩ := localODE W hw v hv s a p
    ⟨(e₀).map_source (mem_chart_source _ _),hs⟩
  refine ⟨U,hU,hu,hc,V,hv',hp,(e₀).symm ∘ H,fun q hq => ⟨?_,?_⟩⟩
  · intro t ht
    obtain ⟨hy,_,hd⟩ := hH q hq t ht
    have hb := ((invSmooth hy.1).mdifferentiableAt (by simp)).hasMFDerivAt
    apply (hb.comp (f := fun r => H (r,q)) t hd.hasFDerivAt.hasMFDerivAt).hasMFDerivWithinAt.congr_mfderiv
    refine Eq.trans ?_ (congrArg (fun L : E →L[ℝ] E =>
      L.comp ((1 : ℝ →L[ℝ] ℝ).smulRight (X (t,q)))) (coordDeriv hy.1))
    ext
    let L := fderiv ℝ (coord (G := G) (H (t,q))) a
    let B := back (G := G) (H (t,q))
    change B ((1 : ℝ) • L (X (t,q))) = B (L ((1 : ℝ) • X (t,q)))
    rw [one_smul,one_smul]
  · intro t ht
    obtain ⟨hy,hd,_⟩ := hH q hq t ht
    exact (invSmooth hy.1).comp (f := H) _ hd.contMDiffAt

omit [LieGroup I ∞ G] in
lemma Solves.mono (h : Solves ξ J γ) {K : Set ℝ} (hi : K ⊆ J) : Solves ξ K γ :=
  fun t ht => (h t (hi ht)).mono hi

omit [LieGroup I ∞ G] in
private lemma transfer {U V : Set ℝ} {A B : ℝ × P → G} {W : Set P}
    (hu : IsOpen U) (hw : IsOpen W)
    (ha : ∀ q ∈ W, Solves (fun r => X (r,q)) U (fun r => A (r,q)) ∧
      ∀ t ∈ U, ContMDiffAt 𝓘(ℝ,ℝ × P) I ∞ A (t,q))
    (he : ∀ q ∈ W, ∀ t ∈ U, B (t,q) = A (t,q))
    {q : P} (hq : q ∈ W) {t : ℝ} (ht : t ∈ U) :
    HasMFDerivWithinAt 𝓘(ℝ) I (fun r => B (r,q)) V t
      ((rightD (E := E) (B (t,q))).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X (t,q))) : ℝ →L[ℝ] E) ∧
    ContMDiffAt 𝓘(ℝ,ℝ × P) I ∞ B (t,q) := by
  have eq : (fun r => B (r,q)) =ᶠ[𝓝 t] fun r => A (r,q) :=
    eventuallyEq_of_mem (hu.mem_nhds ht) (he q hq)
  constructor
  · have hh := (((ha q hq).1 t ht).hasMFDerivAt (hu.mem_nhds ht)).congr_of_eventuallyEq_abuse eq
    apply hh.hasMFDerivWithinAt.congr_mfderiv
    rw [he q hq t ht]
  · apply ((ha q hq).2 t ht).congr_of_eventuallyEq
    exact eventuallyEq_of_mem ((hu.prod hw).mem_nhds ⟨ht,hq⟩) fun z hz =>
      he z.2 hz.2 z.1 hz.1

private lemma merge {U T : Set ℝ} (h : Patch X p U G) (k : Patch X p T G)
    {s : ℝ} (hs : s ∈ U) (ht : s ∈ T) : Patch X p (U ∪ T) G := by
  classical
  obtain ⟨hu,hc,V,hv,hp,A,hA⟩ := h
  obtain ⟨ho,hd,W,hw,hp',B,hB⟩ := k
  let C := fun z : ℝ × P => B z * ((B (s,z.2))⁻¹ * A (s,z.2))
  have hC : ∀ q ∈ V ∩ W, Solves (fun r => X (r,q)) T (fun r => C (r,q)) ∧
      ∀ t ∈ T, ContMDiffAt 𝓘(ℝ,ℝ × P) I ∞ C (t,q) := by
    intro q hq
    refine ⟨((hB q hq.2).1.mul ((B (s,q))⁻¹ * A (s,q))),fun t h => ?_⟩
    have hi : ContMDiffAt 𝓘(ℝ,ℝ × P) 𝓘(ℝ,ℝ × P) ∞
        (fun z : ℝ × P => (s,z.2)) (t,q) :=
      (show ContDiffAt ℝ ∞ (fun z : ℝ × P => (s,z.2)) (t,q) by fun_prop).contMDiffAt
    exact ((hB q hq.2).2 t h).mul
      ((((hB q hq.2).2 s ht).comp (f := fun z : ℝ × P => (s,z.2)) (t,q) hi).inv.mul
        (((hA q hq.1).2 s hs).comp (f := fun z : ℝ × P => (s,z.2)) (t,q) hi))
  let H := fun z : ℝ × P => if z.1 ∈ U then A z else C z
  refine ⟨hu.union ho,(IsPreconnected.union s hs ht hc.isPreconnected hd.isPreconnected).ordConnected,
    V ∩ W,hv.inter hw,⟨hp,hp'⟩,H,fun q hq => ?_⟩
  have he : ∀ q ∈ V ∩ W, ∀ t ∈ T, H (t,q) = C (t,q) := by
    intro q hq t ht'
    by_cases h : t ∈ U
    · simp only [H,ite_eq_left h]
      exact unique _ _ (hc.inter hd) _ _
        ((hA q hq.1).1.mono inter_subset_left) ((hC q hq).1.mono inter_subset_right)
        s ⟨hs,ht⟩ (by simp [C]) ⟨h,ht'⟩
    · exact ite_eq_right h
  have a {t : ℝ} (i : t ∈ U) := transfer (V := U ∪ T) (B := H) (X := X) (A := A) hu (hv.inter hw)
    (fun q h => hA q h.1) (fun _ _ _ h => ite_eq_left h) hq i
  have b {t : ℝ} (i : t ∈ T) := transfer (V := U ∪ T) ho (hv.inter hw) hC he hq i
  exact ⟨fun _ h => h.elim (fun i => (a i).1) (fun i => (b i).1),
    fun _ h => h.elim (fun i => (a i).2) (fun i => (b i).2)⟩

-- Reachability from the least point is locally constant. Reaching
-- the greatest point gives one patch containing the whole interval.
private lemma globalPatch (hc : IsCompact J) (hj : OrdConnected J) (hn : J.Nonempty)
    (h : ∀ t ∈ J, ∃ U, t ∈ U ∧ Patch X p U G) :
    ∃ U, J ⊆ U ∧ Patch X p U G := by
  obtain ⟨a,ha⟩ := hc.exists_isLeast hn
  obtain ⟨b,hb⟩ := hc.exists_isGreatest hn
  let R := fun r : J => ∃ U, a ∈ U ∧ r.val ∈ U ∧ Patch X p U G
  have hl : IsLocallyConstant R := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro r
    obtain ⟨T,hr,ht⟩ := h r r.property
    filter_upwards [(ht.1.preimage continuous_subtype_val).mem_nhds
      (show r ∈ Subtype.val ⁻¹' T from hr)] with q hq
    apply propext
    constructor
    · rintro ⟨U,hu,hi,hU⟩
      exact ⟨U ∪ T,Or.inl hu,Or.inr hr,merge hU ht hi hq⟩
    · rintro ⟨U,hu,hi,hU⟩
      exact ⟨U ∪ T,Or.inl hu,Or.inr hq,merge hU ht hi hr⟩
  let : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp hj.isPreconnected
  obtain ⟨T,ht,hT⟩ := h a ha.1
  obtain ⟨U,hu,hv,hU⟩ := (hl.apply_eq_of_preconnectedSpace ⟨a,ha.1⟩ ⟨b,hb.1⟩).mp
    ⟨T,ht,ht,hT⟩
  exact ⟨U,fun _ i => hU.2.1.out hu hv ⟨ha.2 i,hb.2 i⟩,hU⟩

theorem evolution : evolutionType.{u,v,w} := by
  intro E _ _ _ G _ _ _ _ _ P _ _ _ X p J hc hj D ho hs hx
  rcases J.eq_empty_or_nonempty with rfl|hn
  · exact ⟨univ,isOpen_univ,mem_univ _,Prod.snd,by simp⟩
  obtain ⟨U,hi,_,_,V,hv,hp,H,hH⟩ := globalPatch (G := G) hc hj hn
    (fun t h => localPatch ho hx t (hs t h))
  let F := fun z : (ℝ × ℝ × P) × G => H (z.1.1,z.1.2.2) * ((H z.1.2)⁻¹ * z.2)
  refine ⟨V,hv,hp,F,fun q hq s h g => ⟨by simp [F],?_,fun t ht => ?_⟩⟩
  · exact (((hH q hq).1.mono hi).mul ((H (s,q))⁻¹ * g))
  · let z := ((t,s,q),g)
    let L := 𝓘(ℝ,ℝ × ℝ × P)
    have a : ContMDiffAt L 𝓘(ℝ,ℝ × P) ∞
        (fun r : ℝ × ℝ × P => (r.1,r.2.2)) z.1 :=
      (show ContDiffAt ℝ ∞ (fun r : ℝ × ℝ × P => (r.1,r.2.2)) z.1 by fun_prop).contMDiffAt
    have b : ContMDiffAt L 𝓘(ℝ,ℝ × P) ∞ Prod.snd z.1 := contDiffAt_snd.contMDiffAt
    have d : ContMDiffAt (L.prod 𝓘(ℝ,E)) L ∞ Prod.fst z := contMDiffAt_fst
    have a' := ((hH q hq).2 t (hi ht)).comp
      (f := fun r : ℝ × ℝ × P => (r.1,r.2.2)) z.1 a
    have b' := ((hH q hq).2 s (hi h)).comp (f := Prod.snd) z.1 b
    exact (a'.comp (f := Prod.fst) z d).mul
      ((b'.comp (f := Prod.fst) z d).inv.mul contMDiffAt_snd)

end
end JointTopology.Bundles.BGroupODE
