import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.TopologicalFlow
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.Canonical
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C02_08
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Sqrt
open Set Filter Topology D13Unified
namespace FourVolumes.EQ02.TopologicalFlow
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
private theorem depend (F : ODE E) (hu : TwoSidedLocalUniqueness F.domain F.eval)
    {t s : ℝ} {x : E} (hx : x ∈ odeSurvivingStates F t s)
    (v : ℕ → E) (hv : Tendsto v atTop (𝓝 x)) :
    (∀ᶠ i in atTop, v i ∈ odeSurvivingStates F t s) ∧
    Tendsto (fun i => odeTimeMap F t s (v i)) atTop (𝓝 (odeTimeMap F t s x)) := by
  classical
  let w := fun i => if (s, v i) ∈ F.domain then v i else x
  have hw : ∀ i, (s, w i) ∈ F.domain := by
    intro i
    unfold w
    split
    · assumption
    · exact hx.1
  have eq : v =ᶠ[atTop] w := by
    filter_upwards [(tendsto_const_nhds.prodMk_nhds hv).eventually
      (F.isOpen_domain.mem_nhds hx.1)] with i hi
    exact (ite_eq_left hi).symm
  have c := Canonical.canonical F s x hu hx.1
  have d := referenceDependence (U := Prod.fst ⁻¹' F.domain)
    (f := fun r y (_ : ℝ) => F.eval r y) (p := (0 : ℝ))
    (F.isOpen_domain.preimage continuous_fst)
    (F.continuousOn_eval.comp continuous_fst.continuousOn (fun _ h => h))
    (c.1.isOpen F.isOpen_domain F.continuousOn_eval)
    (s := s) (ξ := x) (x := F.solutionCurve s x) ⟨c.1.1, c.2.1⟩
    (fun J y h => hu.eqOn_overlap h.1 c.1.1 ⟨h.2.1,c.2.1.1⟩ (h.2.2.trans c.2.1.2.symm))
    (fun _ => s) w (fun _ => 0) tendsto_const_nhds (hv.congr' eq) tendsto_const_nhds
    (fun i => (F.maximalInterval s (w i)).carrier) (fun i => F.solutionCurve s (w i))
    (fun i => let a := Canonical.canonical F s (w i) hu (hw i); ⟨a.1,a.2.1⟩)
    {t} isCompact_singleton (singleton_subset_iff.mpr hx.2)
  have ev : ∀ᶠ i in atTop, v i ∈ odeSurvivingStates F t s := by
    filter_upwards [eq, d.1] with i e h
    rw [e]
    exact ⟨hw i,h (mem_singleton t)⟩
  refine ⟨ev, ?_⟩
  rw [Canonical.ode_eval F s x t hx]
  apply (d.2.tendsto_at (mem_singleton t)).congr'
  filter_upwards [eq,ev] with i e h
  exact (congrArg (fun y => F.solutionCurve s y t) e.symm).trans
    (Canonical.ode_eval F s _ t h).symm

private theorem restart (F : ODE E) (hu : TwoSidedLocalUniqueness F.domain F.eval)
    {t s r : ℝ} {x : E} (hx : x ∈ odeSurvivingStates F t s)
    (hr : x ∈ odeSurvivingStates F r s) :
    odeTimeMap F r s x ∈ odeSurvivingStates F t r ∧
    odeTimeMap F t r (odeTimeMap F r s x) = odeTimeMap F t s x := by
  rw [Canonical.ode_eval F s x r hr]
  have c := Canonical.canonical F s x hu hx.1
  have h := c.1.1.2.1 r hr.2
  have d := Canonical.canonical F r _ hu h
  have e := d.2.2.2.2.2.2.1 _ _ c.1 ⟨hr.2,rfl⟩
  have m : t ∈ (F.maximalInterval r (F.solutionCurve s x r)).carrier := e.1.symm ▸ hx.2
  exact ⟨⟨h,m⟩,(Canonical.ode_eval F r _ t ⟨h,m⟩).trans
    ((e.2 m).trans (Canonical.ode_eval F s x t hx).symm)⟩

private theorem back (F : ODE E) (hu : TwoSidedLocalUniqueness F.domain F.eval)
    {t s : ℝ} {x : E} (hx : x ∈ odeSurvivingStates F t s) :
    odeTimeMap F t s x ∈ odeSurvivingStates F s t ∧
    odeTimeMap F s t (odeTimeMap F t s x) = x := by
  have b := (Canonical.canonical F s x hu hx.1).2.1
  have a := restart F hu (t := s) ⟨hx.1,b.1⟩ hx
  exact ⟨a.1,a.2.trans ((Canonical.ode_eval F s x s ⟨hx.1,b.1⟩).trans b.2)⟩

theorem flow : FlowTypes.flow.{u} := by
  intro E _ _ _ F hu t s
  have co (a b : ℝ) : ContinuousOn (odeTimeMap F a b) (odeSurvivingStates F a b) := by
    intro x hx
    exact ContinuousAt.continuousWithinAt (tendsto_iff_seq_tendsto.mpr
      (fun v hv => (depend F hu hx v hv).2))
  refine ⟨isOpen_iff_mem_nhds.mpr ?_, ?_, fun _ h _ k => restart F hu h k⟩
  · intro x hx
    exact ((tendsto_principal (f := id) (s := odeSurvivingStates F t s)).mp (show Tendsto id (𝓝 x) (𝓟 (odeSurvivingStates F t s)) from
      tendsto_iff_seq_tendsto.mpr fun v hv => tendsto_principal.mpr (depend F hu hx v hv).1))
  · exact ⟨{
      toFun := fun x => ⟨_, (back F hu x.property).1⟩
      invFun := fun y => ⟨_, (back F hu y.property).1⟩
      left_inv := fun x => Subtype.ext (back F hu x.property).2
      right_inv := fun y => Subtype.ext (back F hu y.property).2
      continuous_toFun := (co t s).domRestrict.subtype_mk _
      continuous_invFun := (co s t).domRestrict.subtype_mk _
    }, fun _ => rfl, fun _ => rfl⟩

private theorem translate (F : AutonomousODE E) {I : Set ℝ} {y : ℝ → E}
    (h : MaximalClassicalSolution F.toODE.domain F.toODE.eval I y) (a : ℝ) :
    ClassicalSolution F.toODE.domain F.toODE.eval {t | a+t ∈ I} (fun t => y (a+t)) := by
  have op := h.isOpen F.toODE.isOpen_domain F.toODE.continuousOn_eval
  have ce : Continuous (fun t : ℝ => a+t) := continuous_const.add continuous_id
  have cy : ContinuousOn (fun t => y (a+t)) {t | a+t ∈ I} :=
    h.1.2.2.1.comp ce.continuousOn (fun _ ht => ht)
  have g : GraphIn F.toODE.domain {t | a+t ∈ I} (fun t => y (a+t)) :=
    fun t ht => h.1.2.1 (a+t) ht
  refine ⟨⟨h.1.1.1.preimage_mono (show Monotone (fun t : ℝ => a+t) from
    fun _ _ e => add_le_add_right e _), ?_⟩,g,cy,
    F.toODE.continuousOn_eval.comp (continuousOn_id.prodMk cy) (fun t ht => g t ht),?_⟩
  · obtain ⟨u,hu,v,hv,ne⟩ := h.1.1.2
    exact ⟨u-a,by simpa using hu,v-a,by simpa using hv,sub_left_injective.ne ne⟩
  · intro t ht
    have hd := (h.1.2.2.2.2 (a+t) ht).hasDerivAt (op.mem_nhds ht)
    have e : F.toODE.eval (a+t) (y (a+t)) = F.toODE.eval t (y (a+t)) := by
      rw [F.toODE.eval_of_mem (h.1.2.1 _ ht), F.toODE.eval_of_mem (g t ht)]
      rfl
    rw [← e]
    simpa only [one_smul, Function.comp_def] using
      (hd.scomp t ((hasDerivAt_id' t).const_add a)).hasDerivWithinAt
        (s := {t | a+t ∈ I})

theorem shift : FlowTypes.shift.{u} := by
  intro E _ _ _ F hu x hx s hs
  let y := F.toODE.solutionCurve 0 x
  have c := Canonical.canonical F.toODE 0 x hu hx
  rw [show autonomousTimeMap F s x = y s from Canonical.ode_eval _ _ _ _ ⟨hx,hs⟩]
  have hy : y s ∈ F.domain := c.1.1.2.1 s hs
  have d := Canonical.canonical F.toODE 0 (y s) hu hy
  have fw := d.2.2.2.2.2.1 _ _ ⟨translate F c.1 s, by simpa [autonomousInterval] using hs, by simp [y]⟩
  have r := Canonical.canonical F.toODE s (y s) hu hy
  have same := r.2.2.2.2.2.2.1 _ _ c.1 ⟨hs,rfl⟩
  have bw := r.2.2.2.2.2.1 _ _ ⟨translate F d.1 (-s),
    by simpa using d.2.1.1, by simpa using d.2.1.2⟩
  refine ⟨hy,Subset.antisymm ?_ fw.1,?_⟩
  · intro t ht
    change s+t ∈ (F.toODE.maximalInterval 0 x).carrier
    rw [← same.1]
    apply bw.1
    change -s+(s+t) ∈ autonomousInterval F (y s)
    simpa using ht
  · intro t ht
    exact (Canonical.ode_eval F.toODE 0 (y s) t ⟨hy,fw.1 ht⟩).trans
      ((fw.2 (show t ∈ {t | s+t ∈ autonomousInterval F x} from ht)).trans
        (Canonical.ode_eval F.toODE 0 x (s+t) ⟨hx,ht⟩).symm)

private theorem cubicEval (t x : ℝ) : cubicODE.toODE.eval t x = x^3 :=
  cubicODE.toODE.eval_of_mem (show (t,x) ∈ cubicODE.toODE.domain from mem_univ _)

private theorem uniqueCubic :
    TwoSidedLocalUniqueness cubicODE.toODE.domain cubicODE.toODE.eval := by
  apply LocalStateLipschitzOnTime.twoSidedLocalUniqueness (f := cubicODE.toODE.eval)
    cubicODE.toODE.isOpen_domain cubicODE.toODE.continuousOn_eval
  intro z _
  obtain ⟨K,B,hB,hK⟩ := (show ContDiffAt ℝ 1 (fun x : ℝ => x^3) z.1.2 from
    (contDiff_id.pow 3).contDiffAt).exists_lipschitzOnWith
  refine ⟨mem_univ _,univ,univ_mem,B,hB,univ,univ_mem,Subset.rfl,
    fun _ _ => mem_univ _,K,K.coe_nonneg,?_⟩
  intro t _ x hx y hy p _
  dsimp only
  rw [cubicEval,cubicEval]
  exact hK.norm_sub_le hx hy

private theorem explicitIVP (x : ℝ) :
    ClassicalIVP cubicODE.toODE.domain cubicODE.toODE.eval {t | 2*t*x^2 < 1}
      (fun t => x / Real.sqrt (1-2*t*x^2)) 0 x := by
  let I := {t : ℝ | 2*t*x^2 < 1}
  let y := fun t : ℝ => x / Real.sqrt (1-2*t*x^2)
  have der (t : ℝ) (ht : t ∈ I) : HasDerivAt y (cubicODE.toODE.eval t (y t)) t := by
    have pos : 0 < 1-2*t*x^2 := sub_pos.mpr ht
    have nz := (Real.sqrt_pos.mpr pos).ne'
    have d := (((hasDerivAt_id' t).const_mul 2).mul_const (x^2)).const_sub 1
    rw [cubicEval]
    convert (hasDerivAt_const t x).div (d.sqrt pos.ne') nz using 1
    dsimp [y]
    field_simp
    ring
  have co : ContinuousOn y I := fun t ht => (der t ht).continuousAt.continuousWithinAt
  refine ⟨⟨⟨?_,?_⟩,fun _ _ => mem_univ _,co,
    cubicODE.toODE.continuousOn_eval.comp (continuousOn_id.prodMk co)
      (fun _ _ => mem_univ _),fun t h => (der t h).hasDerivWithinAt⟩,
    by simp,by simp⟩
  · exact (ordConnected_Iio.preimage_mono (show Monotone (fun t : ℝ => 2*t*x^2) from
      fun a b h => mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)))
  · exact ⟨-1,by change 2*(-1)*x^2 < 1; nlinarith [sq_nonneg x],0,by simp,by norm_num⟩

private theorem cubicBlow (x b : ℝ) (hb : 2*b*x^2 = 1)
    (y : ℝ → ℝ) (e : ∀ t, 2*t*x^2 < 1 → y t = x / Real.sqrt (1-2*t*x^2)) :
    Tendsto (fun t => |y t|) (𝓝[<] b) atTop := by
  have nx : x ≠ 0 := by intro h; simp [h] at hb
  have ev : ∀ᶠ t in 𝓝[<] b, 2*t*x^2 < 1 := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < b)
    exact lt_of_lt_of_eq (mul_lt_mul_of_pos_right (by linarith) (sq_pos_of_ne_zero nx)) hb
  have h : Tendsto (fun t => Real.sqrt (1-2*t*x^2)) (𝓝[<] b) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,ev.mono fun t ht => Real.sqrt_pos.mpr (sub_pos.mpr ht)⟩
    have c : Continuous (fun t : ℝ => Real.sqrt (1-2*t*x^2)) := by fun_prop
    simpa [hb] using (c.continuousWithinAt (x := b) (s := Iio b)).tendsto
  apply (h.inv_tendsto_nhdsGT_zero.const_mul_atTop (abs_pos.mpr nx)).congr'
  filter_upwards [ev] with t ht
  simp [e t ht,abs_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv]

private theorem cubicData (x : ℝ) :
    autonomousInterval cubicODE x = {t | 2*t*x^2 < 1} ∧
    (∀ t, 2*t*x^2 < 1 → autonomousTimeMap cubicODE t x = x / Real.sqrt (1-2*t*x^2)) ∧
    (∀ b, 2*b*x^2 = 1 →
      Tendsto (fun t => |autonomousTimeMap cubicODE t x|) (𝓝[<] b) atTop) := by
  have c := Canonical.canonical cubicODE.toODE 0 x uniqueCubic (mem_univ _)
  have a := c.2.2.2.2.2.1 _ _ (explicitIVP x)
  have e (t : ℝ) (ht : 2*t*x^2 < 1) :
      autonomousTimeMap cubicODE t x = x / Real.sqrt (1-2*t*x^2) :=
    (Canonical.ode_eval cubicODE.toODE 0 x t ⟨mem_univ _,a.1 ht⟩).trans (a.2 ht)
  refine ⟨Subset.antisymm ?_ a.1,e,fun b hb => cubicBlow x b hb _ e⟩
  intro t ht
  change 2*t*x^2 < 1
  by_contra! he
  have nx : x ≠ 0 := by intro h; norm_num [h] at he
  have pos : 0 < 2*x^2 := by positivity
  let b := 1 / (2*x^2)
  have hb : 2*b*x^2 = 1 := by unfold b; field_simp
  have m : b ∈ (cubicODE.toODE.maximalInterval 0 x).carrier :=
    c.1.1.1.1.out c.2.1.1 ht
      ⟨by unfold b; positivity, (div_le_iff₀ pos).mpr (by linarith)⟩
  have blow := cubicBlow x b hb (cubicODE.toODE.solutionCurve 0 x) (fun _ h => a.2 h)
  have op := c.1.isOpen cubicODE.toODE.isOpen_domain cubicODE.toODE.continuousOn_eval
  exact not_tendsto_nhds_of_tendsto_atTop blow _
    (tendsto_nhdsWithin_of_tendsto_nhds
      (c.1.1.2.2.1.continuousAt (op.mem_nhds m)).abs.tendsto)

private theorem reverseCubic (t x : ℝ) (h : x ∈ autonomousSurvivors cubicODE t) :
    autonomousTimeMap cubicODE t x ∈ autonomousSurvivors cubicODE (-t) ∧
    autonomousTimeMap cubicODE (-t) (autonomousTimeMap cubicODE t x) = x := by
  have a := shift cubicODE uniqueCubic x (mem_univ _) t h.2
  have z : t + -t ∈ autonomousInterval cubicODE x := by
    rw [(cubicData x).1]
    simp
  refine ⟨⟨a.1,?_⟩,(a.2.2 _ z).trans ?_⟩
  · change -t ∈ autonomousInterval cubicODE (autonomousTimeMap cubicODE t x)
    rw [a.2.1]
    exact z
  · rw [add_neg_cancel]
    exact ((cubicData x).2.1 0 (by simp)).trans (by simp)

private theorem cubicImage (t : ℝ) :
    autonomousTimeMap cubicODE t '' autonomousSurvivors cubicODE t =
      autonomousSurvivors cubicODE (-t) := by
  refine Subset.antisymm (image_subset_iff.mpr fun x h => (reverseCubic t x h).1) ?_
  intro x h
  have a := reverseCubic (-t) x h
  rw [neg_neg] at a
  exact ⟨_,a.1,a.2⟩

theorem cubic : FlowTypes.cubic := by
  refine ⟨uniqueCubic,cubicData,?_⟩
  intro t ht A
  have surv (s x : ℝ) : x ∈ autonomousSurvivors cubicODE s ↔ 2*s*x^2 < 1 := by
    rw [((Canonical.autonomous_canonical cubicODE x uniqueCubic (mem_univ _)).2.2 s).1,
      (cubicData x).1]
    rfl
  have pos : 0 < 2*t := by positivity
  have f : autonomousSurvivors cubicODE t = A := by
    ext x
    rw [surv]
    change 2*t*x^2 < 1 ↔ - (1 / Real.sqrt (2*t)) < x ∧ x < 1 / Real.sqrt (2*t)
    rw [← abs_lt,lt_div_iff₀ (Real.sqrt_pos.mpr pos),← Real.sqrt_sq_eq_abs,
      ← Real.sqrt_mul (sq_nonneg x),mul_comm (x^2), Real.sqrt_lt' zero_lt_one,one_pow]
  have g : autonomousSurvivors cubicODE (-t) = univ := by
    ext x
    rw [surv,iff_true_intro (mem_univ x),iff_true]
    exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg x)) zero_lt_one
  refine ⟨f,g,?_,?_⟩
  · rw [← f,cubicImage,g]
  · rw [← g,cubicImage,neg_neg,f]

end FourVolumes.EQ02.TopologicalFlow
