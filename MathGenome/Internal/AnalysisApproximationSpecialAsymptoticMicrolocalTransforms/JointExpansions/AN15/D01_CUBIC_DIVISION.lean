import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Polynomial.Basic
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.D01_CUBIC_DIVISION
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Tactic.FieldSimp

noncomputable section
open Metric Complex Filter Set
open scoped Topology NNReal Real
open Specs.JointExpansions.AN15.Division
namespace JointExpansions.AN15
namespace CubicDivision

private abbrev Circ (r : ℝ) := ↥(sphere (0 : ℂ) r)
private abbrev Space (r : ℝ) := C(Circ r, ℂ)

variable {r R η : ℝ}

private def extC (f : Space r) (w : ℂ) : ℂ := by
  classical
  exact if h : w ∈ sphere (0 : ℂ) r then f ⟨w,h⟩ else 0

private lemma ext_val (f : Space r) (w : ℂ) (hw : w ∈ sphere (0 : ℂ) r) :
    extC f w = f ⟨w,hw⟩ := by simp only [extC, dite_eq_left hw]

private lemma ext_int (hr : 0 < r) (f : Space r) : CircleIntegrable (extC f) 0 r := by
  apply ContinuousOn.circleIntegrable hr.le
  rw [continuousOn_iff_continuous_domRestrict]
  convert f.continuous using 1
  funext w
  exact ext_val _ _ w.property

private def integrate (hr : 0 < r) : Space r →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => mean r (extC f)
      map_add' := by
        intro f g
        have e : extC (f+g) = fun w => extC f w + extC g w := by
          funext w
          simp only [extC]
          split <;> simp
        simp only [e, mean, circleIntegral.integral_add (ext_int hr f) (ext_int hr g), mul_add]
      map_smul' := by
        intro c f
        have e : extC (c • f) = fun w => c * extC f w := by
          funext w
          simp only [extC]
          split <;> simp
        simp only [e, mean, circleIntegral.integral_const_mul, RingHom.id_apply, smul_eq_mul]
        ring } r (by
          intro f
          apply circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le
          intro w hw
          rw [ext_val f w hw]
          exact f.norm_coe_le_norm _)

private lemma integrate_eq (hr : 0 < r) (f : Space r) (g : ℂ → ℂ)
    (e : ∀ w : Circ r, f w = g w) : integrate hr f = mean r g := by
  change mean r (extC f) = _
  unfold mean
  congr 1
  apply circleIntegral.integral_congr hr.le
  intro w hw
  exact (ext_val f w hw).trans (e ⟨w,hw⟩)

/- Evaluating the Banach-valued Cauchy integral at each circle point gives
   the scalar Cauchy formula. This proves analyticity in the sup norm. -/
private lemma lift_family (r d : ℝ) (g : ℂ → ℂ → ℂ)
    (hc : ContinuousOn (fun p : ℂ × ℂ => g p.1 p.2) (sphere 0 r ×ˢ ball 0 d))
    (ha : ∀ w : Circ r, AnalyticOnNhd ℂ (g w) (ball 0 d)) :
    ∃ G : ℂ → Space r, AnalyticOnNhd ℂ G (ball 0 d) ∧
      ∀ z ∈ ball (0 : ℂ) d, ∀ w : Circ r, G z w = g w z := by
  classical
  let F (z : ↥(ball (0 : ℂ) d)) : Space r :=
    ⟨fun w => g w z, hc.comp_continuous (continuous_subtype_val.prodMk continuous_const)
      (fun w => ⟨w.property,z.property⟩)⟩
  have cf : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact hc.comp_continuous ((continuous_subtype_val.comp continuous_snd).prodMk
      (continuous_subtype_val.comp continuous_fst)) (fun p => ⟨p.2.property,p.1.property⟩)
  let G (z : ℂ) : Space r := if h : z ∈ ball (0 : ℂ) d then F ⟨z,h⟩ else 0
  have eg : ∀ z ∈ ball (0 : ℂ) d, ∀ w : Circ r, G z w = g w z := by
    intro z hz w
    simp only [G,dite_eq_left hz]; rfl
  refine ⟨G, ?_, eg⟩
  have cg : ContinuousOn G (ball 0 d) := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert cf using 1
    funext z
    simp only [Set.domRestrict,G,dite_eq_left z.property]
  intro z hz
  obtain ⟨s,hs,sub⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds hz)
  have ci : CircleIntegrable G z s :=
    (cg.mono (sphere_subset_closedBall.trans sub)).circleIntegrable hs.le
  apply (hasFPowerSeriesOn_cauchy_integral (R := ⟨s,hs.le⟩) ci hs).analyticAt.congr
  filter_upwards [ball_mem_nhds z hs] with y hy
  ext w
  let L : Space r →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ w
  have cj : CircleIntegrable (fun u => (u-y)⁻¹ • G u) z s := by
    simpa using ci.sub_zpow_smul (-1) (w := y) (by
      rw [abs_of_pos hs]
      exact ne_of_lt (mem_ball.mp hy))
  have hd : DifferentiableOn ℂ (g w) (ball z s) :=
    fun u hu => (ha w u (sub (ball_subset_closedBall hu))).differentiableAt.differentiableWithinAt
  have dc : DiffContOnCl ℂ (g w) (ball z s) :=
    ⟨hd, fun u hu => (ha w u (sub (closure_ball_subset_closedBall hu))).continuousAt.continuousWithinAt⟩
  change L ((2 * (Real.pi : ℂ) * I)⁻¹ • ∮ u in C(z,s), (u-y)⁻¹ • G u) = G y w
  rw [map_smul, eg y (sub (ball_subset_closedBall hy)), ← dc.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hy]
  congr 1
  calc
    _ = ∮ u in C(z,s), L ((u-y)⁻¹ • G u) := by
      unfold circleIntegral
      rw [← L.intervalIntegral_comp_comm cj.out]
      simp only [map_smul]
    _ = _ := by
      apply circleIntegral.integral_congr hs.le
      intro u hu
      simp only [map_smul]
      exact congrArg ((u-y)⁻¹ • ·) (eg u (sub (sphere_subset_closedBall hu)) w)

variable {a H : ℂ × ℂ → ℂ} {A B : ℂ → ℂ}

private lemma inBall {z : ℂ} {d : ℝ} : z ∈ ball (0 : ℂ) d ↔ ‖z‖ < d := by simp
private lemma onCirc (w : Circ r) : ‖(w : ℂ)‖ = r := by simp

private def formulas (a : ℂ × ℂ → ℂ) (r : ℝ) (A B : ℂ → ℂ) (H : ℂ × ℂ → ℂ)
    (t z : ℂ) : Prop :=
    A z = mean r (fun w => w * (a (w,z)/(w^2-z))) ∧
    B z = mean r (fun w => a (w,z)/(w^2-z)) ∧
    H (t,z) = mean r (fun w => (a (w,z)/(w^2-z))/(w-t))

/- Separate the two parameters as factors in the Banach algebra of continuous
   functions on the contour. Integration is a bounded linear functional. -/
private lemma local_div (ha : AnalyticOnNhd ℂ a (domain R η)) (hr : 0 < r) (hrR : r < R) :
    ∃ A B H, divides r (min η (r^2)) a A B H ∧
      ∀ t z : ℂ, ‖t‖ < r → ‖z‖ < min η (r^2) → formulas a r A B H t z := by
  let d := min η (r^2)
  have mem (w : Circ r) : (w : ℂ) ∈ ball (0 : ℂ) R := inBall.mpr ((onCirc w).trans_lt hrR)
  have nz (w : Circ r) (z : ℂ) (hz : z ∈ ball (0 : ℂ) d) : (w : ℂ)^2 - z ≠ 0 := by
    apply sub_ne_zero.mpr
    intro e
    have h := (lt_min_iff.mp (inBall.mp hz)).2
    rw [← e, norm_pow, onCirc] at h
    exact lt_irrefl _ h
  have nt (w : Circ r) (t : ℂ) (ht : t ∈ ball (0 : ℂ) r) : (w : ℂ) - t ≠ 0 :=
    sub_ne_zero.mpr (fun e => (ne_of_lt (inBall.mp ht)) (e ▸ onCirc w))
  have mz (z : ℂ) (hz : z ∈ ball (0 : ℂ) d) : z ∈ ball (0 : ℂ) η :=
    inBall.mpr (lt_min_iff.mp (inBall.mp hz)).1
  obtain ⟨G,hG,eG⟩ := lift_family r d (fun w z => a (w,z)/(w^2-z))
    ((ha.continuousOn.mono (fun p hp => ⟨mem ⟨_,hp.1⟩,mz _ hp.2⟩)).div
      ((continuous_fst.pow 2).sub continuous_snd).continuousOn (fun p hp => nz ⟨_,hp.1⟩ _ hp.2))
    (fun w z hz => ((ha _ ⟨mem w,mz _ hz⟩).comp (analyticAt_const.prod analyticAt_id)).div
      (analyticAt_const.sub analyticAt_id) (nz w z hz))
  obtain ⟨K,hK,eK⟩ := lift_family r r (fun w t => (w-t)⁻¹)
    ((continuous_fst.sub continuous_snd).continuousOn.inv₀ (fun p hp => nt ⟨_,hp.1⟩ _ hp.2))
    (fun w t ht => (analyticAt_const.sub analyticAt_id).inv (nt w t ht))
  let W : Space r := ⟨Subtype.val,continuous_subtype_val⟩
  let L := integrate hr
  refine ⟨fun z => L (W * G z), fun z => L (G z), fun p => L (G p.2 * K p.1),
    ⟨?_,?_,?_,?_⟩,?_⟩
  · intro z hz
    exact (L.analyticAt _).comp (analyticAt_const.mul (hG z hz))
  · intro z hz
    exact (L.analyticAt _).comp (hG z hz)
  · intro p hp
    exact (L.analyticAt _).comp (((hG _ hp.2).comp analyticAt_snd).mul
      ((hK _ hp.1).comp analyticAt_fst))
  · intro t z ht hz
    have hzd := inBall.mpr hz
    have htr := inBall.mpr ht
    have hd : DifferentiableOn ℂ (fun w => a (w,z)) (closedBall 0 r) := by
      intro w hw
      exact ((ha _ ⟨closedBall_subset_ball hrR hw,mz z hzd⟩).comp
        (analyticAt_id.prod analyticAt_const)).differentiableAt.differentiableWithinAt
    have dc := (hd.mono closure_ball_subset_closedBall).diffContOnCl
    have eq := dc.two_pi_i_inv_smul_circleIntegral_sub_inv_smul htr
    have el := integrate_eq hr (W * G z + t • G z + (t^2-z) • (G z * K t))
      (fun w => (w-t)⁻¹ * a (w,z)) (by
        intro w
        simp only [ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.smul_apply,
          smul_eq_mul, eG z hzd, eK t htr]
        change (w : ℂ) * _ + _ + _ = _
        have h1 := nz w z hzd
        have h2 := nt w t htr
        field_simp
        ring)
    change _ = mean r _ at el
    rw [map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at el
    rw [mul_comm (L (G z)) t]
    exact (el.trans eq).symm
  · intro t z ht hz
    refine ⟨integrate_eq hr _ _ ?_,integrate_eq hr _ _ (eG z (inBall.mpr hz)),integrate_eq hr _ _ ?_⟩
    · intro w
      simp only [ContinuousMap.mul_apply,eG z (inBall.mpr hz)]
      rfl
    · intro w
      simp only [ContinuousMap.mul_apply,eG z (inBall.mpr hz),eK t (inBall.mpr ht),div_eq_mul_inv]

private lemma double_root (h : divides R η a A B H) (hR : 0 < R) (hη : 0 < η) :
    A 0 = a (0,0) ∧ B 0 = deriv (fun t => a (t,0)) 0 := by
  have e := h.2.2.2
  constructor
  · simpa using (e 0 0 (by simpa) (by simpa)).symm
  have hd : DifferentiableAt ℂ (fun t => H (t,0)) 0 :=
    ((h.2.2.1 (0,0) ⟨mem_ball_self hR,mem_ball_self hη⟩).comp (f := fun t => (t,0)) (x := 0)
      (analyticAt_id.prod analyticAt_const)).differentiableAt
  have hi := hasDerivAt_id' (0 : ℂ)
  have hh := ((hi.const_mul (B 0)).const_add (A 0)).add
    ((hi.pow 2).fun_mul hd.hasDerivAt)
  have h' : HasDerivAt (fun t => a (t,0)) (B 0) 0 := by
    apply HasDerivAt.congr_of_eventuallyEq (f := fun t => A 0 + B 0 * t + t^2 * H (t,0))
    · simpa [Pi.add_def,Pi.pow_def] using hh
    filter_upwards [ball_mem_nhds (0 : ℂ) hR] with t ht
    simpa using e t 0 (inBall.mp ht) (by simpa)
  exact h'.deriv.symm

private lemma simple_roots (h : divides R η a A B H) (hR : 0 < R) (hs : η ≤ R^2)
    (z u : ℂ) (hz : ‖z‖ < η) (hn : z ≠ 0) (hu : u^2 = z) :
    A z = (a (u,z) + a (-u,z))/2 ∧ B z = (a (u,z) - a (-u,z))/(2*u) := by
  have un : u ≠ 0 := fun e => hn (by rw [← hu,e]; simp)
  have ub : ‖u‖ < R := by
    have l := hz.trans_le hs
    rw [← hu,norm_pow] at l
    nlinarith [norm_nonneg u]
  rw [h.2.2.2 u z ub hz,h.2.2.2 (-u) z (by simpa using ub) hz, neg_sq, hu]
  constructor <;> field_simp <;> ring

variable {R' η' : ℝ} {A' B' : ℂ → ℂ} {H' : ℂ × ℂ → ℂ}

/- Compare solutions even on disks of different sizes. At a zero of the
   divisor, continuity in the parameter determines the quotient. -/
private lemma agree (h : divides R η a A B H) (hR : 0 < R) (hs : η ≤ R^2)
    (h' : divides R' η' a A' B' H') (hR' : 0 < R') (hs' : η' ≤ R'^2)
    (t z : ℂ) (ht : ‖t‖ < R) (ht' : ‖t‖ < R') (hz : ‖z‖ < η) (hz' : ‖z‖ < η') :
    A z = A' z ∧ B z = B' z ∧ H (t,z) = H' (t,z) := by
  have ab (y : ℂ) (hy : ‖y‖ < η) (hy' : ‖y‖ < η') : A y = A' y ∧ B y = B' y := by
    by_cases yn : y = 0
    · subst y
      obtain ⟨e,f⟩ := double_root h hR (by simpa using hy)
      obtain ⟨e',f'⟩ := double_root h' hR' (by simpa using hy')
      exact ⟨e.trans e'.symm,f.trans f'.symm⟩
    obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq y zero_lt_two
    obtain ⟨e,f⟩ := simple_roots h hR hs y u hy yn hu
    obtain ⟨e',f'⟩ := simple_roots h' hR' hs' y u hy' yn hu
    exact ⟨e.trans e'.symm,f.trans f'.symm⟩
  refine ⟨(ab z hz hz').1,(ab z hz hz').2,?_⟩
  have eq (y : ℂ) (hy : ‖y‖ < η) (hy' : ‖y‖ < η') (hn : t^2 ≠ y) :
      H (t,y) = H' (t,y) := by
    have he := (h.2.2.2 t y ht hy).symm.trans (h'.2.2.2 t y ht' hy')
    rw [(ab y hy hy').1,(ab y hy hy').2] at he
    exact mul_left_cancel₀ (sub_ne_zero.mpr hn) (add_left_cancel he)
  by_cases he : t^2 = z
  · have c : ContinuousAt (fun y => H (t,y)) z :=
      (h.2.2.1 _ ⟨inBall.mpr ht,inBall.mpr hz⟩).continuousAt.comp
        (continuousAt_const.prodMk_nhds continuousAt_id)
    have c' : ContinuousAt (fun y => H' (t,y)) z :=
      (h'.2.2.1 _ ⟨inBall.mpr ht',inBall.mpr hz'⟩).continuousAt.comp
        (continuousAt_const.prodMk_nhds continuousAt_id)
    apply tendsto_nhds_unique_of_eventuallyEq
      (c.tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ)))
      (c'.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (isOpen_ball.mem_nhds (inBall.mpr hz)),mem_nhdsWithin_of_mem_nhds
      (isOpen_ball.mem_nhds (inBall.mpr hz'))] with y yn hy hy'
    exact eq y (inBall.mp hy) (inBall.mp hy') (he ▸ Ne.symm (show y ≠ z from yn))
  exact eq z hz hz' he

private lemma bounded {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {U : Set E} (hf : AnalyticOnNhd ℂ f U) : bounds f U := by
  intro K hk sub n
  have hc : ContinuousOn (iteratedFDeriv ℂ n f) K := fun x hx =>
    ((hf x (sub hx)).contDiffAt.continuousAt_iteratedFDeriv le_rfl).continuousWithinAt
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (hf.continuousOn.mono sub)
  obtain ⟨D,hD⟩ := hk.exists_bound_of_continuousOn hc
  exact ⟨max C D,fun x hx => ⟨(hC x hx).trans (le_max_left _ _),(hD x hx).trans (le_max_right _ _)⟩⟩

/- Choose one circle per input t enclosing the roots for the whole parameter
   disk. Agreement on overlaps makes the resulting function locally analytic. -/
private lemma global_div (hR : 0 < R) (hη : 0 < η) (hs : η < R^2)
    (ha : AnalyticOnNhd ℂ a (domain R η)) : ∃ A B H, step R η a A B H := by
  have cover (t : ℂ) (ht : ‖t‖ < R) :
      ∃ r : ℝ, ‖t‖ < r ∧ r < R ∧ η < r^2 := by
    obtain ⟨s,hs₁,hs₂⟩ := exists_between (max_lt ht ((Real.sqrt_lt' hR).mpr hs))
    obtain ⟨l,m⟩ := max_lt_iff.mp hs₁
    exact ⟨s,l,hs₂,(Real.sqrt_lt' ((norm_nonneg t).trans_lt l)).mp m⟩
  have loc (t : ℂ) (ht : ‖t‖ < R) :
      ∃ (s : ℝ) (A B : ℂ → ℂ) (H : ℂ × ℂ → ℂ), ‖t‖ < s ∧ η ≤ s^2 ∧ divides s η a A B H := by
    obtain ⟨s,l,m,n⟩ := cover t ht
    obtain ⟨A,B,H,h,_⟩ := local_div ha ((norm_nonneg t).trans_lt l) m
    rw [min_eq_left n.le] at h
    exact ⟨s,A,B,H,l,n.le,h⟩
  choose! s U V Q hh using loc
  have zero : ‖(0 : ℂ)‖ < R := by simpa
  have pos (t : ℂ) (ht : ‖t‖ < R) := (norm_nonneg t).trans_lt (hh t ht).1
  let F (p : ℂ × ℂ) := Q p.1 p
  have comp (t u z : ℂ) (ht : ‖t‖ < R) (hu : ‖u‖ < R) (hz : ‖z‖ < η) (htu : ‖u‖ < s t) :=
    agree (hh u hu).2.2 (pos u hu) (hh u hu).2.1
      (hh t ht).2.2 (pos t ht) (hh t ht).2.1 u z (hh u hu).1 htu hz hz
  have h0 := (hh 0 zero).2.2
  have hd : divides R η a (U 0) (V 0) F := by
    refine ⟨h0.1,h0.2.1,?_,?_⟩
    · rintro ⟨t,z⟩ ⟨ht,hz⟩
      have l := inBall.mp ht
      have op : IsOpen (domain (s t) η) := isOpen_ball.prod isOpen_ball
      have m : (t,z) ∈ domain (s t) η := ⟨inBall.mpr (hh t l).1,hz⟩
      apply (((hh t l).2.2).2.2.1 _ m).congr
      filter_upwards [op.mem_nhds m, (isOpen_ball.prod isOpen_ball).mem_nhds
        (show (t,z) ∈ domain R η from ⟨ht,hz⟩)] with p hp hp'
      exact (comp t p.1 p.2 l (inBall.mp hp'.1) (inBall.mp hp.2) (inBall.mp hp.1)).2.2.symm
    · intro t z ht hz
      obtain ⟨e,f,_⟩ := comp t 0 z ht zero hz (by simpa using pos t ht)
      rw [e,f]
      exact (hh t ht).2.2.2.2.2 t z (hh t ht).1 hz
  obtain ⟨e,f⟩ := double_root hd hR hη
  refine ⟨U 0,V 0,F,hd,?_,simple_roots hd hR hs.le,e,f,?_,bounded ha,
    bounded hd.1,bounded hd.2.1,bounded hd.2.2.1⟩
  · intro A B H h
    have same (t z : ℂ) (ht : ‖t‖ < R) (hz : ‖z‖ < η) :=
      agree hd hR hs.le h hR hs.le t z ht ht hz hz
    exact ⟨fun z hz => (same 0 z zero (inBall.mp hz)).1,
      fun z hz => (same 0 z zero (inBall.mp hz)).2.1,
      fun p hp => (same _ _ (inBall.mp hp.1) (inBall.mp hp.2)).2.2⟩
  · intro r t z ht hrR hz hzr
    have hr := (norm_nonneg t).trans_lt ht
    obtain ⟨A,B,H,h,form⟩ := local_div ha hr hrR
    have m := lt_min hz hzr
    obtain ⟨ea,eb,eh⟩ := agree hd hR hs.le h hr (min_le_right _ _) t z
      (ht.trans hrR) ht hz m
    rw [ea,eb,eh]
    exact form t z ht m

private def partialT (H : ℂ × ℂ → ℂ) (p : ℂ × ℂ) := deriv (fun t => H (t,p.2)) p.1

private lemma analytic_partial (h : AnalyticOnNhd ℂ H (domain R η)) :
    AnalyticOnNhd ℂ (partialT H) (domain R η) := by
  let L := ContinuousLinearMap.apply ℂ ℂ ((1,0) : ℂ × ℂ)
  intro p hp
  apply ((L.analyticAt _).comp (h p hp).fderiv).congr
  have op : IsOpen (domain R η) := isOpen_ball.prod isOpen_ball
  filter_upwards [op.mem_nhds hp] with q hq
  have hd : HasDerivAt (fun t => (t,q.2)) ((1,0) : ℂ × ℂ) q.1 :=
    (hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2)
  exact ((h q hq).differentiableAt.hasFDerivAt.comp_hasDerivAt q.1 hd).deriv.symm

end CubicDivision
open CubicDivision

/-- Analytic division at two merging points, simultaneously for all finite iterates. -/
theorem cubicDivision : cubicDivisionType := by
  intro R η hR hη hs a ha
  let D := {g : ℂ × ℂ → ℂ // AnalyticOnNhd ℂ g (domain R η)}
  have ex (g : D) := global_div hR hη hs g.property
  choose A B H h using ex
  let next (g : D) : D := ⟨partialT (H g),analytic_partial (h g).1.2.2.1⟩
  let f (j : ℕ) := next^[j] (⟨a,ha⟩ : D)
  refine ⟨fun j => (f j).val, A ∘ f, B ∘ f, H ∘ f,rfl,fun j =>
    ⟨(f j).property,h (f j),?_⟩⟩
  intro p
  change (f (j+1)).val p = partialT (H (f j)) p
  unfold f
  rw [Function.iterate_succ_apply']

end JointExpansions.AN15
