import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.ProjIcc
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.RealPicardHol
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.ComplexBounds
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.PicardMap
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.HolomorphicIntegral

noncomputable section
open Set Metric Filter Topology FourVolumes.AN05 FourVolumes.EQ02.ComplexBounds
namespace FourVolumes.EQ02.RealPicard
variable {n d : ℕ} {U : Set (Point n d)} {f : ℝ → Cn n → Cn d → Cn n}

private lemma primitive {l u s : ℝ} {V : Set (Cn d)} {F : ℝ → Cn d → Cn n}
    (hs : s ∈ Icc l u) (hc : ContinuousOn (Function.uncurry F) (Icc l u ×ˢ V)) :
    ContinuousOn (fun p => ∫ t in s..p.1, F t p.2) (Icc l u ×ˢ V) := by
  let K := Icc l u ×ˢ V
  let r := projIcc l u (hs.1.trans hs.2)
  have hr : Continuous r := continuous_projIcc
  let G : K → ℝ → Cn n := fun p t => F (r t) p.val.2
  have hg : Continuous (Function.uncurry G) :=
    hc.comp_continuous (f := fun p : K × ℝ => ((r p.2).val, p.1.val.2))
      (by fun_prop) (fun p => ⟨(r p.2).property, p.1.property.2⟩)
  rw [continuousOn_iff_continuous_domRestrict]
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := MeasureTheory.volume) (a₀ := s) hg
    (s := fun p : K => p.val.1) (by fun_prop)).congr ?_
  intro p
  apply intervalIntegral.integral_congr
  intro t ht
  have h := ordConnected_Icc.uIcc_subset hs p.property.1 ht
  simp only [G, r, projIcc_of_mem _ h]

private lemma dx : Differentiable ℂ (state (n := n) (d := d)) :=
  differentiable_pi.mpr fun _ => differentiable_apply _

private lemma dp : Differentiable ℂ (param (n := n) (d := d)) :=
  differentiable_pi.mpr fun _ => differentiable_apply _

private lemma compose {V : Set (Cn (n+d))} {X : Cn (n+d) → Cn n} {t : ℝ}
    (hs : Slices U f) (hv : IsOpen V) (hx : DifferentiableOn ℂ X V)
    (hm : ∀ z ∈ V, ((t,X z),param z) ∈ U) :
    HolomorphicMapOn (fun z => f t (X z) (param z)) V := by
  apply (holomorphicMapIff hv).mpr
  have ha : DifferentiableOn ℂ (fun z => Fin.append (X z) (param z)) V := by
    apply differentiableOn_pi.mpr
    intro i
    cases i using Fin.addCases with
    | left i => simp only [Fin.append_left]; exact differentiableOn_pi.mp hx i
    | right j => simp only [Fin.append_right]; exact differentiableOn_pi.mp dp.differentiableOn j
  have H := ((holomorphicMapIff (hs t).1).mp (hs t)).comp ha (by
    intro z hz
    simpa [Fin.append_left, Fin.append_right] using hm z hz)
  simpa [Function.comp_def, Fin.append_left, Fin.append_right] using H

private lemma regular {l u s : ℝ} {V : Set (Cn (n+d))}
    (hc : ContinuousOn (fun z => f z.1.1 z.1.2 z.2) U) (hs : Slices U f)
    (hv : IsOpen V) (ht : s ∈ Icc l u)
    (Y : ℕ → ℝ → Cn (n+d) → Cn n)
    (hm : ∀ j t, t ∈ Icc l u → ∀ z ∈ V, ((t,Y j t z),param z) ∈ U)
    (hz : ∀ t ∈ Icc l u, ∀ z ∈ V, Y 0 t z = state z)
    (he : ∀ j t, t ∈ Icc l u → ∀ z ∈ V,
      Y (j+1) t z = state z + ∫ r in s..t, f r (Y j r z) (param z)) (j : ℕ) :
    ContinuousOn (Function.uncurry (Y j)) (Icc l u ×ˢ V) ∧
    ∀ t ∈ Icc l u, DifferentiableOn ℂ (Y j t) V := by
  induction j with
  | zero =>
    exact ⟨(dx.continuous.comp continuous_snd).continuousOn.congr
      (fun p hp => hz _ hp.1 _ hp.2), fun t h => dx.differentiableOn.congr (hz t h)⟩
  | succ j ih =>
    let F := fun t z => f t (Y j t z) (param z)
    have hF : ContinuousOn (Function.uncurry F) (Icc l u ×ˢ V) :=
      hc.comp ((continuousOn_fst.prodMk ih.1).prodMk
        (dp.continuous.comp continuous_snd).continuousOn) (fun p hp => hm j _ hp.1 _ hp.2)
    refine ⟨((dx.continuous.comp continuous_snd).continuousOn.add
      (primitive ht hF)).congr (fun p hp => he j _ hp.1 _ hp.2), ?_⟩
    intro t h
    have sub := ordConnected_Icc.uIcc_subset ht h
    have hI := holomorphicIntegral (F := F) (a := s) (b := t) hv
      (hF.mono (Set.prod_mono_left sub))
      (fun r hr => compose hs hv (ih.2 r (sub hr)) (hm j r (sub hr)))
    exact (dx.differentiableOn.add ((holomorphicMapIff hv).mp hI)).congr (he j t h)

private lemma paths {s₀ a b M L h : ℝ} {c : Cn n} {J : Set ℝ} [CompactSpace J]
    (s : J) (z : Cn (n+d)) (hx : state z ∈ closedBall c b)
    (hb : BoxBound (FieldSlice f (param z)) s₀ a c b M)
    (hl : BoxLipschitz (FieldSlice f (param z)) s₀ a c b L)
    (hu : ClosedBox s₀ a c b ⊆ DomainSlice U (param z))
    (hj : SolutionInterval J) (sub : J ⊆ Icc (s₀-a) (s₀+a))
    (time : ∀ t ∈ J, |t - s.val| ≤ h)
    (room : ‖state z - c‖ + M * h ≤ b) (hq : L*h < 1) :
    ∃ (x : ℝ → Cn n) (y : ℕ → ℝ → Cn n),
      ClassicalIVP (DomainSlice U (param z)) (FieldSlice f (param z)) J x s (state z) ∧
      (∀ j t, t ∈ J → ((t,y j t),param z) ∈ U) ∧
      (∀ t ∈ J, y 0 t = state z) ∧
      (∀ j t, t ∈ J → y (j+1) t = state z +
        ∫ r in s.val..t, f r (y j r) (param z)) ∧
      ∀ j t, t ∈ J → dist (x t) (y j t) ≤ (L*h)^j * (b+b) := by
  let ξ : ↥(closedBall c b) := ⟨state z, hx⟩
  let g := FieldSlice f (param z)
  obtain ⟨H, lip, _, fixed⟩ := picardMap_estimates (s := s) (ξ := ξ) hb hl hj sub time room
  obtain ⟨p, hp, _, ivp, _⟩ := fixed hq
  let Y := picardFromInitial g s ξ H
  have next (j : ℕ) : Y (j+1) = picardMap g s ξ H (Y j) :=
    Function.iterate_succ_apply' _ _ _
  refine ⟨ballPathFun p, fun j => ballPathFun (Y j), ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨⟨hj, fun t ht => hu (ivp.1.2.1 t ht), ivp.1.2.2⟩, ivp.2⟩
  · intro j t ht
    dsimp only
    rw [ballPathFun_apply (Y j) ⟨t,ht⟩]
    exact hu (show (t, ((Y j ⟨t,ht⟩).val)) ∈ ClosedBox s₀ a c b from
      ⟨sub ht, (Y j ⟨t,ht⟩).property⟩)
  · intro t ht
    dsimp only
    rw [ballPathFun_apply (Y 0) ⟨t,ht⟩]
    rfl
  · intro j t ht
    dsimp only
    rw [next j, ballPathFun_apply _ ⟨t,ht⟩]
    rfl
  · have h0 := mul_nonneg hl.1 ((abs_nonneg _).trans (time _ s.property))
    have est (j : ℕ) : dist p (Y j) ≤ (L*h)^j * (b+b) := by
      induction j with
      | zero =>
        rw [pow_zero, one_mul]
        apply (ContinuousMap.dist_le (add_nonneg hb.2.1.le hb.2.1.le)).mpr
        intro t
        change dist (p t).val (Y 0 t).val ≤ _
        exact (dist_triangle_right _ _ c).trans
          (add_le_add (mem_closedBall.mp (p t).property) (mem_closedBall.mp (Y 0 t).property))
      | succ j ih =>
        rw [next, pow_succ', mul_assoc]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left ih h0)
        simpa only [ballPathDist, hp] using lip p (Y j)
    intro j t ht
    dsimp only
    rw [ballPathFun_apply p ⟨t,ht⟩, ballPathFun_apply (Y j) ⟨t,ht⟩]
    exact (ContinuousMap.dist_apply_le_dist (f := p) (g := Y j) ⟨t,ht⟩).trans (est j)

private lemma onBox {s₀ s a b M L h : ℝ} {c : Cn n} {V : Set (Cn (n+d))}
    (hc : ContinuousOn (fun z => f z.1.1 z.1.2 z.2) U) (hs : Slices U f)
    (hv : IsOpen V) (hh : 0 < h) (hL : 0 ≤ L) (hq : L*h < 1)
    (sub : Icc (s-h) (s+h) ⊆ Icc (s₀-a) (s₀+a))
    (data : ∀ z ∈ V, state z ∈ closedBall c b ∧
      BoxBound (FieldSlice f (param z)) s₀ a c b M ∧
      BoxLipschitz (FieldSlice f (param z)) s₀ a c b L ∧
      ClosedBox s₀ a c b ⊆ DomainSlice U (param z) ∧ ‖state z - c‖ + M*h ≤ b) :
    let J := Icc (s-h) (s+h)
    ∃ X : ℝ → Cn (n+d) → Cn n,
      (∀ z ∈ V, ClassicalIVP (DomainSlice U (param z)) (FieldSlice f (param z))
        J (fun t => X t z) s (state z)) ∧
      ContinuousOn (Function.uncurry X) (J ×ˢ V) ∧
      ∀ t ∈ J, HolomorphicMapOn (X t) V := by
  classical
  intro J
  have ht : s ∈ J := ⟨by linarith, by linarith⟩
  have hj : SolutionInterval J := ⟨ordConnected_Icc, ⟨s, ht, s+h, ⟨by linarith, le_rfl⟩, by linarith⟩⟩
  have time : ∀ t ∈ J, |t-s| ≤ h := by
    rintro t ⟨h₁,h₂⟩
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have all := fun z (hz : z ∈ V) =>
    paths (J := J) ⟨s, ht⟩ z (data z hz).1 (data z hz).2.1 (data z hz).2.2.1
      (data z hz).2.2.2.1 hj sub time (data z hz).2.2.2.2 hq
  choose! x y ivp mem init recu est using all
  let X := fun t z => x z t
  let Y := fun j t z => y z j t
  have reg := regular hc hs hv ht Y (fun j t h z hz => mem z hz j t h)
    (fun t h z hz => init z hz t h) (fun j t h z hz => recu z hz j t h)
  have lim : Tendsto (fun j : ℕ => (L*h)^j * (b+b)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hL hh.le) hq).mul_const (b+b)
  refine ⟨X, ivp, ?_, fun t ht' => ⟨hv, fun i => ?_⟩⟩
  · have conv : TendstoUniformlyOn (fun j => Function.uncurry (Y j))
        (Function.uncurry X) atTop (J ×ˢ V) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [lim.eventually (gt_mem_nhds hε)] with j hj'
      intro p hp
      exact (est p.2 hp.2 j p.1 hp.1).trans_lt hj'
    exact conv.continuousOn (Eventually.frequently (Eventually.of_forall fun j => (reg j).1))
  · refine (holomorphicLimit (p := atTop) (F := fun j z => Y j t z i)
      (f := fun z => X t z i) hv
      (fun j => ((holomorphicMapIff hv).mpr ((reg j).2 t ht')).2 i) ?_).1
    intro K _
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [lim.eventually (gt_mem_nhds hε)] with j hj'
    intro z _
    have H := (est z.val z.property j t ht').trans_lt hj'
    rw [dist_eq_norm] at H ⊢
    exact (norm_le_pi_norm (X t z.val - Y j t z.val) i).trans_lt H

theorem step : stepSpec := by
  intro n d U f ho hc hs w hw
  obtain ⟨_, A, hA, B, hB, D, hD, _, sub, L, hL, lip⟩ :=
    (bounds U f ho hc hs).2.2.2.2 w hw
  rw [nhdsWithin_univ] at hA
  obtain ⟨a, ha, ia⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hA
  rw [Real.closedBall_eq_Icc] at ia
  obtain ⟨b, hb, ib⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hB
  obtain ⟨e, he, ie⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hD
  let K := ClosedBox w.1.1 a w.1.2 b ×ˢ closedBall w.2 e
  have hK : IsCompact K :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).prod (isCompact_closedBall _ _)
  have ku : K ⊆ U := fun _ h => sub ⟨⟨ia h.1.1, ib h.1.2⟩, ie h.2⟩
  obtain ⟨M, hm⟩ := hK.exists_bound_of_continuousOn (hc.mono ku)
  have hM : 0 ≤ M := (norm_nonneg _).trans (hm w
    ⟨⟨⟨by linarith, by linarith⟩, mem_closedBall_self hb.le⟩, mem_closedBall_self he.le⟩)
  have small : ∀ᶠ h : ℝ in 𝓝[>] 0, h < a/2 ∧ M*h < b/2 ∧ L*h < 1 := by
    have h1 : Tendsto (fun h : ℝ => M*h) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using (show Tendsto (fun h : ℝ => M*h) (𝓝[>] 0) (𝓝 (M*0)) from
        continuousWithinAt_const.mul continuousWithinAt_id)
    have h2 : Tendsto (fun h : ℝ => L*h) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using (show Tendsto (fun h : ℝ => L*h) (𝓝[>] 0) (𝓝 (L*0)) from
        continuousWithinAt_const.mul continuousWithinAt_id)
    exact (gt_mem_nhds (half_pos ha) |>.filter_mono nhdsWithin_le_nhds).and
      ((h1.eventually (gt_mem_nhds (half_pos hb))).and (h2.eventually (gt_mem_nhds zero_lt_one)))
  obtain ⟨h, ⟨ha', hb', hq⟩, hh⟩ := (small.and self_mem_nhdsWithin).exists
  refine ⟨a/2, b/2, e, h, half_pos ha, half_pos hb, he, hh, ?_⟩
  intro s hs'
  rw [mem_ball, Real.dist_eq, abs_lt] at hs'
  apply onBox (c := w.1.2) (M := M) (s₀ := w.1.1) (a := a) (b := b) hc hs
    ((isOpen_ball.preimage dx.continuous).inter (isOpen_ball.preimage dp.continuous)) hh hL hq
  · rintro t ⟨ht,ht'⟩
    exact ⟨by linarith, by linarith⟩
  · rintro z ⟨hx,hp⟩
    have hp' := ball_subset_closedBall hp
    have inside : ClosedBox w.1.1 a w.1.2 b ⊆ DomainSlice U (param z) :=
      fun _ h => ku ⟨h,hp'⟩
    rw [mem_preimage, mem_ball, dist_eq_norm] at hx
    refine ⟨?_, ⟨ha,hb,hM,?_,fun p h => hm (p,param z) ⟨h,hp'⟩⟩,
      ⟨hL,fun t ht x hx y hy => lip t (ia ht) x (ib hx) y (ib hy) _ (ie hp')⟩,
      inside, by linarith⟩
    · rw [mem_closedBall, dist_eq_norm]
      linarith
    · exact hc.comp (f := fun p => (p,param z)) (by fun_prop) inside

end FourVolumes.EQ02.RealPicard
