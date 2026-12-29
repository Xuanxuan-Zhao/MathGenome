import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.CurveLabels
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open Filter Set Topology
namespace FourVolumes.EQ01
local notation "I" => unitInterval

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private def act : C(I, E →L[ℝ] F) →L[ℝ] C(I, E) →L[ℝ] C(I, F) where
  toFun A := {
    toFun u := ⟨fun s => A s (u s), by fun_prop⟩
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp
    cont := (ContinuousMap.curry (⟨fun z => A z.2 (z.1 z.2), by fun_prop⟩ :
      C(C(I,E) × I,F))).continuous }
  map_add' := by intros; ext; rfl
  map_smul' := by intros; ext; rfl
  cont := by
    refine continuous_of_linear_of_bound (E := C(I, E →L[ℝ] F)) (G := C(I,E) →L[ℝ] C(I,F)) (𝕜 := ℝ) (C := 1) ?_  ?_  ?_
    · intros; ext; rfl
    · intros; ext; rfl
    intro A
    rw [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) ?_
    intro u
    apply (ContinuousMap.norm_le _ (by positivity)).2
    intro s
    exact (A s).le_of_opNorm_le_of_le (A.norm_coe_le_norm s) (u.norm_coe_le_norm s)

private theorem superpose {f : E → F} {n : ℕ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun u : C(I,E) => (⟨f, hf.continuous⟩ : C(E,F)).comp u) := by
  induction n generalizing F with
  | zero =>
    simp only [Nat.cast_zero, contDiff_zero]
    exact (ContinuousMap.curry (⟨fun z => f (z.1 z.2),
      hf.continuous.comp (by fun_prop)⟩ : C(C(I,E) × I,F))).continuous
  | succ n ih =>
    simp only [Nat.cast_succ] at hf ⊢
    obtain ⟨g, hg, hd⟩ := contDiff_succ_iff_hasFDerivAt.mp (by simpa using hf :
      ContDiff ℝ ((n : WithTop ℕ∞) + 1) f)
    refine contDiff_succ_iff_hasFDerivAt.mpr ⟨_, act.contDiff.comp (ih hg), ?_⟩
    intro u
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    have h := (ih hg).continuous.continuousAt (x := u)
    obtain ⟨δ,hδ,hb⟩ := Metric.continuousAt_iff.mp h ε hε
    filter_upwards [Metric.ball_mem_nhds u hδ] with v hv
    apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).2
    intro s
    have hs : v s ∈ Metric.ball (u s) δ := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact lt_of_le_of_lt ((v-u).norm_coe_le_norm s) (by simpa [Metric.mem_ball, dist_eq_norm] using hv)
    refine le_trans ((convex_ball (u s) δ).norm_image_sub_le_of_norm_fderiv_le'
      (f := f) (φ := g (u s)) (C := ε) (fun x _ => (hd x).differentiableAt)
      ?_ (Metric.mem_ball_self hδ) hs) (mul_le_mul_of_nonneg_left ((v-u).norm_coe_le_norm s) hε.le)
    intro x hx
    rw [(hd x).fderiv]
    let w := u + ContinuousMap.const I (x - u s)
    have hw : dist w u < δ := by
      rw [dist_eq_norm, show w - u = ContinuousMap.const I (x - u s) by dsimp [w]; abel]
      refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (norm_nonneg (x - u s))).2 (fun _ => le_rfl)) ?_
      simpa [Metric.mem_ball, dist_eq_norm] using hx
    specialize hb hw
    rw [dist_eq_norm] at hb
    have hh := le_trans (ContinuousMap.norm_coe_le_norm _ s) hb.le
    change ‖g (w s) - g (u s)‖ ≤ ε at hh
    simpa [w] using hh
end


local notation "P" => ℝ × ℝ
local notation "B" => C(I, ℝ × ℝ)
private abbrev clip := projIcc (0 : ℝ) 1 zero_le_one

private theorem cclip (u : B) : Continuous (fun x => u (clip x)) :=
  u.continuous.comp continuous_projIcc

private def prim : B →L[ℝ] B :=
  LinearMap.mkContinuous ({
    toFun := fun u : B => (⟨fun s => ∫ x in (0 : ℝ)..(s : ℝ), u (clip x),
      (intervalIntegral.continuous_primitive (cclip u).intervalIntegrable 0).comp
        continuous_subtype_val⟩ : B)
    map_add' := by
      intro u v
      apply ContinuousMap.ext
      intro s
      exact intervalIntegral.integral_add ((cclip u).intervalIntegrable _ _)
        ((cclip v).intervalIntegrable _ _)
    map_smul' := by
      intro r u
      apply ContinuousMap.ext
      intro s
      exact intervalIntegral.integral_smul r (fun x => u (clip x))
    } : B →ₗ[ℝ] B) 1 (by
      intro u
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg u)).2 fun s => ?_
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun x => u (clip x)) (a := 0) (b := s.val)
        (fun x _ => u.norm_coe_le_norm _)).trans ?_
      rw [sub_zero, abs_of_nonneg s.property.1]
      exact mul_le_of_le_one_right (norm_nonneg u) s.property.2)

private abbrev K : P →L[ℝ] B := ContinuousLinearMap.const ℝ I
private abbrev ev (s : I) : B →L[ℝ] P := ContinuousMap.evalCLM ℝ s


/- Centering J makes the derivative of G the identity at the constant path.
The two inverse identities give existence and local uniqueness separately. -/
private theorem solve (J : B → B) (hJ : ContDiff ℝ 2 J) (p : P) :
    ∃ U : P → B, ContDiffAt ℝ 2 U p ∧ U p = K p ∧
      (∀ᶠ q in 𝓝 p, U q = K q + (p.1 - q.1) • J (U q)) ∧
      ∀ᶠ z in 𝓝 ((0 : ℝ), K p), ∀ q : P, z.1 = p.1 - q.1 → let u := z.2; u = K q + (p.1 - q.1) • J u → U q = u := by
  let a : ℝ × B := (0, K p)
  let D : ℝ × B → B := fun z => J z.2 - J (K p)
  have hd : ContDiff ℝ 2 D := (hJ.comp contDiff_snd).sub contDiff_const
  let G : ℝ × B → ℝ × B := fun z => (z.1, z.2 - z.1 • D z)
  have hg : ContDiffAt ℝ 2 G a :=
    (contDiff_fst.prodMk (contDiff_snd.sub (contDiff_fst.smul hd))).contDiffAt
  have ha : G a = a := by simp [a,G]
  have hG : HasFDerivAt G (ContinuousLinearEquiv.refl ℝ (ℝ × B) : (ℝ × B) →L[ℝ] ℝ × B) a := by
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := a)).prodMk
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := a)).sub
        ((hasFDerivAt_fst (𝕜 := ℝ) (p := a)).fun_smul
          ((hd.differentiable (by decide)) a).hasFDerivAt))
    convert h using 1
    ext z <;> simp [a,D]
  let V := hg.localInverse hG (by decide)
  have hV : ContDiffAt ℝ 2 V a := ha ▸ hg.to_localInverse hG (by decide)
  have hv : V a = a := by simpa only [ha] using hg.localInverse_apply_image hG (by decide)
  let A : P → ℝ × B := fun q => (p.1 - q.1, K q + (p.1 - q.1) • J (K p))
  have hA : ContDiff ℝ 2 A := by unfold A; fun_prop
  have hap : A p = a := by simp [A,a]
  refine ⟨fun q => (V (A q)).2, (ContDiffAt.comp p (hap.symm ▸ hV) hA.contDiffAt).snd,
    by dsimp only; rw [hap,hv], ?_, ?_⟩
  · have hr : ∀ᶠ z in 𝓝 a, G (V z) = z := by
      rw [← ha] -- rewrite base
      exact (hg.hasStrictFDerivAt' hG (by decide)).eventually_right_inverse
    filter_upwards [(show Tendsto A (𝓝 p) (𝓝 a) by
      simpa [hap] using hA.continuous.continuousAt (x := p) |>.tendsto).eventually hr] with q hq
    have e := congrArg Prod.snd hq
    change (V (A q)).2 - (V (A q)).1 • (J (V (A q)).2 - J (K p)) =
      K q + (p.1 - q.1) • J (K p) at e
    rw [show (V (A q)).1 = p.1 - q.1 from congrArg Prod.fst hq, smul_sub] at e
    exact sub_eq_iff_eq_add.mp e |>.trans (by abel)
  · have hl : ∀ᶠ z in 𝓝 a, V (G z) = z :=
      (hg.hasStrictFDerivAt' hG (by decide)).eventually_left_inverse
    filter_upwards [hl] with z hz
    intro q hq u eq
    have he : G (p.1 - q.1,u) = A q := by
      refine Prod.ext rfl ?_
      change u - (p.1 - q.1) • (J u - J (K p)) = _
      rw [smul_sub]
      change _ = K q + (p.1 - q.1) • J (K p)
      conv_lhs => lhs; rw [eq]
      abel
    have h : V (G (p.1 - q.1,u)) = z := by rw [← hq]; exact hz
    rw [he] at h
    exact congrArg Prod.snd h


private def tailPath (u : B) : C(ℝ,B) :=
  ContinuousMap.curry (⟨fun z => u (clip (z.1 + (1 - z.1) * z.2.val)),
    u.continuous.comp (continuous_projIcc.comp (by fun_prop))⟩ : C(ℝ × I, P))

private lemma clip_val (s : I) : clip s.val = s := projIcc_of_mem _ s.property

private lemma tail_zero (u : B) : tailPath u 0 = u := by
  apply ContinuousMap.ext
  intro s
  change u (clip (0 + (1 - 0) * s.val)) = _
  simp only [sub_zero, one_mul, zero_add, clip_val]

private lemma tail_one (u : B) (r : ℝ) : tailPath u r 1 = u 1 := by
  change u (clip (r + (1 - r) * 1)) = _
  rw [mul_one, add_sub_cancel]
  exact congrArg u (clip_val 1)

private def J (g : C(P,P)) (u : B) := prim (g.comp u)

private lemma jeval (g : C(P,P)) (u : B) (s : I) :
    J g u s = ∫ x in (0 : ℝ)..s.val, g (u (clip x)) := rfl

private lemma tail_integral (g : C(P,P)) (u : B) (r : I) (s : I) :
    J g u r + (1 - r.val) • J g (tailPath u r) s =
      J g u (clip (r.val + (1 - r.val) * s.val)) := by
  have mem (x : ℝ) (hx : x ∈ I) : r.val + (1 - r.val) * x ∈ I := by
    have h := sub_nonneg.mpr r.property.2
    constructor
    · exact add_nonneg r.property.1 (mul_nonneg h hx.1)
    · linarith [mul_le_of_le_one_right h hx.2]
  simp only [jeval]
  rw [show (clip (r.val + (1 - r.val) * s.val)).val = r.val + (1 - r.val) * s.val
    from congrArg Subtype.val (projIcc_of_mem _ (mem _ s.property))]
  have e : (∫ x in (0 : ℝ)..s.val, g (tailPath u r (clip x))) =
      ∫ x in (0 : ℝ)..s.val, g (u (clip (r.val + (1 - r.val) * x))) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le s.property.1] at hx
    dsimp only
    rw [show clip x = ⟨x, hx.1, hx.2.trans s.property.2⟩ from projIcc_of_mem _ _]
    rfl
  rw [e, intervalIntegral.smul_integral_comp_add_mul (fun x => g (u (clip x))),
    mul_zero, add_zero]
  exact intervalIntegral.integral_add_adjacent_intervals
    ((g.continuous.comp (cclip u)).intervalIntegrable _ _)
    ((g.continuous.comp (cclip u)).intervalIntegrable _ _)

/- Rescale the remaining segment to the unit interval. Its duration is the
horizontal distance from its new starting point to the initial line. -/
private lemma tail_sol (g : C(P,P)) (hg : ∀ z, (g z).1 = 1)
    (a : ℝ) (q : P) (u : B) (hu : u = K q + (a - q.1) • J g u) (r : I) :
    tailPath u r = K (u r) + (a - (u r).1) • J g (tailPath u r) := by
  have eq (s : I) : u s = q + (a - q.1) • J g u s :=
    congrArg (fun v : B => v s) hu
  have hx : (J g u r).1 = r.val := by
    rw [jeval]
    change (ContinuousLinearMap.fst ℝ ℝ ℝ) (∫ x in (0 : ℝ)..r.val, g (u (clip x))) = r.val
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm (f := fun x => g (u (clip x))) (ContinuousLinearMap.fst ℝ ℝ ℝ)
      ((g.continuous.comp (cclip u)).intervalIntegrable _ _)]
    simp [hg]
  have et : a - (u r).1 = (a - q.1) * (1 - r.val) := by
    rw [eq r, Prod.fst_add, Prod.smul_fst, hx, smul_eq_mul]
    ring
  apply ContinuousMap.ext
  intro s
  change u (clip (r.val + (1 - r.val) * s.val)) =
    u r + (a - (u r).1) • J g (tailPath u r) s
  rw [et, eq, ← tail_integral, eq r, smul_add, mul_smul, add_assoc]


private theorem tangent (g : C(P,P))
    (a : ℝ) (q : P) (u : B) (hu : u = K q + (a - q.1) • J g u)
    (r : P → ℝ) (hr : DifferentiableAt ℝ r q)
    (hc : ∀ᶠ t in 𝓝[I] (0 : ℝ), r (u (clip t)) = r q) :
    (a - q.1) * fderiv ℝ r q (g q) = 0 := by
  have eq (s : ℝ) (hs : s ∈ I) :
      u (clip s) = q + (a - q.1) • ∫ x in (0 : ℝ)..s, g (u (clip x)) := by
    rw [show clip s = ⟨s,hs⟩ from projIcc_of_mem _ hs]
    exact congrArg (fun v : B => v ⟨s,hs⟩) hu
  have h0 : (0 : ℝ) ∈ I := ⟨le_rfl,zero_le_one⟩
  have e0 : u (clip 0) = q := by rw [eq 0 h0]; simp
  have c : Continuous (fun x => g (u (clip x))) := g.continuous.comp (cclip u)
  have hd := intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 0)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt
  have d : HasDerivWithinAt (fun t => u (clip t)) ((a - q.1) • g q) I (0 : ℝ) := by
    have H := ((hd.fun_const_smul (a - q.1)).const_add q).hasDerivWithinAt (s := I)
    rw [e0] at H
    exact H.congr eq (eq _ h0)
  have dr : HasFDerivAt r (fderiv ℝ r q) (u (clip 0)) := by rw [e0]; exact hr.hasFDerivAt
  have dc := dr.comp_hasDerivWithinAt 0 d
  have dz : HasDerivWithinAt (r ∘ fun t => u (clip t)) 0 I (0 : ℝ) :=
    (hasDerivAt_const (0 : ℝ) (r q)).hasDerivWithinAt.congr_of_eventuallyEq hc
      (congrArg r e0)
  have hI := uniqueDiffOn_Icc zero_lt_one 0 h0
  simpa using (dc.derivWithin hI).symm.trans (dz.derivWithin hI)

private lemma remove_factor (a : ℝ) (F : P → ℝ) (q : P) (hF : ContinuousAt F q)
    (h : ∀ᶠ x in 𝓝 q, (a - x.1) * F x = 0) : F q = 0 := by
  by_cases he : a = q.1
  · have ht : Tendsto (fun t : ℝ => (q.1 + t, q.2)) (𝓝[≠] 0) (𝓝 q) := by
      have c : Continuous (fun t : ℝ => (q.1 + t, q.2)) := by fun_prop
      simpa using (c.continuousAt (x := 0)).continuousWithinAt (s := ({0} : Set ℝ)ᶜ) |>.tendsto
    refine tendsto_nhds_unique (hF.tendsto.comp ht) (tendsto_const_nhds.congr' ?_)
    filter_upwards [ht.eventually h, self_mem_nhdsWithin] with t ht' hn
    change t ≠ 0 at hn
    exact ((mul_eq_zero.mp ht').resolve_left (by simp [he,hn])).symm
  exact (mul_eq_zero.mp h.self_of_nhds).resolve_left (sub_ne_zero.mpr he)


private lemma extendSlope (f : P → ℝ) (p : P) (hf : ContDiffAt ℝ 2 f p) :
    ∃ g : C(P,P), ContDiff ℝ 2 g ∧ (∀ z, (g z).1 = 1) ∧
      ∀ᶠ z in 𝓝 p, g z = (1, f z) := by
  obtain ⟨d,hd,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hf.eventually (by decide))
  let b : ContDiffBump p := ⟨d/2,d,half_pos hd,half_lt_self hd⟩
  have h : ContDiff ℝ 2 (fun z => b z * f z) := by
    refine contDiff_iff_contDiffAt.mpr fun z => ?_
    by_cases hz : dist z p ≤ d
    · exact b.contDiffAt.mul (hs (Metric.mem_closedBall.mpr hz))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(show ContinuousAt (fun w => dist w p) z by fun_prop).eventually
      (lt_mem_nhds (lt_of_not_ge hz))] with w hw
    rw [b.zero_of_le_dist (show d ≤ dist w p from le_of_lt hw), zero_mul]
  have H : ContDiff ℝ 2 (fun z => ((1 : ℝ), b z * f z)) := contDiff_const.prodMk h
  refine ⟨⟨_,H.continuous⟩, H, fun _ => rfl, ?_⟩
  filter_upwards [b.eventuallyEq_one] with z hz
  change ((1 : ℝ), b z * f z) = _
  rw [show b z = 1 from hz, one_mul]

private lemma vertical (r : P → ℝ) (p : P) (hr : ContDiffAt ℝ 2 r p)
    (hn : ∀ᶠ q in 𝓝 p, q.1 = p.1 → r q = q.2) :
    ∀ᶠ q in 𝓝 p, 0 < fderiv ℝ r q (0,1) := by
  let l : ℝ → P := fun t => p + t • ((0,1) : P)
  have hl : HasDerivAt l (0,1) 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const ((0,1) : P)).const_add p)
  have h0 : l 0 = p := by simp [l]
  have d : HasFDerivAt r (fderiv ℝ r p) (l 0) := by
    rw [h0]; exact (hr.differentiableAt (by decide)).hasFDerivAt
  have e : HasDerivAt (r ∘ l) 1 0 := by
    refine ((hasDerivAt_id' (0 : ℝ)).const_add p.2).congr_of_eventuallyEq ?_
    have ht := hl.continuousAt.tendsto
    rw [h0] at ht
    filter_upwards [ht.eventually hn] with t ht'
    simpa [Function.comp, l] using ht' (by simp [l])
  have h1 := (d.comp_hasDerivAt 0 hl).unique e
  exact ((hr.continuousAt_fderiv (by decide)).clm_apply
    (continuousAt_const (y := ((0,1) : P)))).eventually (lt_mem_nhds (by dsimp only; rw [h1]; exact zero_lt_one))


/-- The endpoint at time one of the path run back to the initial line
gives a local height coordinate. -/
theorem curveLabels :
    ∀ (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ), ContDiffAt ℝ 2 f p →
    ∃ r : ℝ × ℝ → ℝ, ∀ᶠ q in nhds p,
      ContDiffAt ℝ 2 r q ∧
      (q.1 = p.1 → r q = q.2) ∧
      0 < fderiv ℝ r q (0, 1) ∧
      fderiv ℝ r q (1, f q) = 0 := by
  intro f p hf
  obtain ⟨g,hg,hx,he⟩ := extendSlope f p hf
  have hj : ContDiff ℝ 2 (J g) :=
    prim.contDiff.comp (superpose (n := 2) hg)
  obtain ⟨U,hU,hp,hs,hu⟩ := solve (J g) hj p
  let r : P → ℝ := fun q => (U q 1).2
  have hr : ContDiffAt ℝ 2 r p := ((ev 1).contDiff.contDiffAt.comp p hU).snd
  have hn : ∀ᶠ q in 𝓝 p, q.1 = p.1 → r q = q.2 := by
    filter_upwards [hs] with q eq hq
    rw [hq, sub_self, zero_smul, add_zero] at eq
    unfold r
    rw [eq]
    rfl
  have ht : Tendsto (fun q : P => (p.1 - q.1, U q)) (𝓝 p) (𝓝 ((0 : ℝ), K p)) := by
    simpa only [hp,Pi.sub_apply,sub_self] using
      ((continuousAt_const (y := p.1) |>.sub continuousAt_fst).prodMk hU.continuousAt).tendsto
  have hd := hr.eventually (by decide)
  have htan : ∀ᶠ q in 𝓝 p, (p.1 - q.1) * fderiv ℝ r q (g q) = 0 := by
    filter_upwards [hs,ht.eventually hu.eventually_nhds,hd] with q eq uniq hq
    apply tangent g p.1 q (U q) eq r (hq.differentiableAt (by decide))
    have e0 : U q (clip 0) = q := by
      have e : U q (clip 0) = q + (p.1 - q.1) • J g (U q) (clip 0) :=
        congrArg (fun v : B => v (clip 0)) eq
      rw [jeval, show clip 0 = (0 : I) from clip_val 0] at e
      simpa using e
    have c : Continuous (fun t : ℝ => (p.1 - (U q (clip t)).1, tailPath (U q) t)) :=
      (continuous_const.sub (cclip (U q)).fst).prodMk (tailPath (U q)).continuous
    have ct := c.continuousAt (x := 0) |>.tendsto
    rw [e0,tail_zero] at ct
    filter_upwards [((ct.eventually uniq).filter_mono nhdsWithin_le_nhds), self_mem_nhdsWithin]
      with t h ht'
    have et : U (U q (clip t)) = tailPath (U q) t := by
      apply h _ rfl
      simpa only [show clip t = ⟨t,ht'⟩ from projIcc_of_mem _ ht'] using
        tail_sol g hx p.1 q (U q) eq ⟨t,ht'⟩
    unfold r
    rw [et,tail_one]
  refine ⟨r, ?_⟩
  filter_upwards [hn,hd,vertical r p hr hn,htan.eventually_nhds,he] with q hq dq v t e
  refine ⟨dq,hq,v,?_⟩
  rw [← e]
  exact remove_factor p.1 (fun z => fderiv ℝ r z (g z)) q
    ((dq.continuousAt_fderiv (by decide)).clm_apply g.continuous.continuousAt) t



/-- On every solution graph staying in the label neighborhood, the label
is the height at the initial abscissa. -/
theorem curveLabel_on_solution {f r : P → ℝ} {y : ℝ → ℝ} {s : Set ℝ}
    {a x : ℝ} (hs : IsOpen s) (hc : IsPreconnected s) (ha : a ∈ s) (hx : x ∈ s)
    (hy : ∀ t ∈ s, HasDerivAt y (f (t,y t)) t)
    (hr : ∀ t ∈ s, ContDiffAt ℝ 2 r (t,y t) ∧
      (t = a → r (t,y t) = y t) ∧ 0 < fderiv ℝ r (t,y t) (0,1) ∧
        fderiv ℝ r (t,y t) (1,f (t,y t)) = 0) :
    r (x,y x) = y a := by
  let k := fun t => r (t,y t)
  have hd (t : ℝ) (ht : t ∈ s) : HasDerivAt k 0 t := by
    rw [← (hr t ht).2.2.2]
    exact ((hr t ht).1.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hy t ht))
  exact (hs.is_const_of_deriv_eq_zero hc (f := k)
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun _ ht => (hd _ ht).deriv) hx ha).trans ((hr a ha).2.1 rfl)

end FourVolumes.EQ01

