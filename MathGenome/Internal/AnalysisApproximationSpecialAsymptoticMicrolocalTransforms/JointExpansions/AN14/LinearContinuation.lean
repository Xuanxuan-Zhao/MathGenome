import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.LinearContinuation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Tactic.Linarith

open Set Metric Filter Topology
namespace JointExpansions.AN14.Linear

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem unique : uniqueType := by
  intro E _ _ _ U A Y Z a ho hc hA ha hY hZ he
  let D := fun x => Y x - Z x
  have hd : ∀ x ∈ U, HasDerivAt D (A x (D x)) x := by
    intro x hx
    unfold D
    rw [map_sub]
    exact (hY x hx).sub (hZ x hx)
  have hcont : ContinuousOn D U := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have loc : ∀ x ∈ U, ∀ᶠ y in 𝓝[U] x, D x = 0 ↔ D y = 0 := by
    intro x hx
    by_cases h : D x = 0
    · have hn := ho.mem_nhds hx
      let M := ‖A x‖ + 1
      have hb : ∀ᶠ y in 𝓝 x, y ∈ U ∧ ‖A y‖ < M ∧ M * ‖y - x‖ < 1 :=
        (eventually_mem_set.mpr hn).and (((hA.continuousAt hn).norm.eventually
          (gt_mem_nhds (show ‖A x‖ < M by unfold M; linarith))).and
          (((continuousAt_const (y := M)).mul
            (continuousAt_id.sub continuousAt_const).norm).eventually
              (gt_mem_nhds (by simp))))
      obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp hb
      have cx := mem_closedBall_self (x := x) hr.le
      obtain ⟨w,hw,hm⟩ := (isCompact_closedBall x r).exists_isMaxOn ⟨x,cx⟩
        (hcont.norm.mono (fun _ hy => (hs hy).1))
      have hl := (convex_closedBall x r).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f' := fun z => A z (D z))
        (fun z hz => (hd z (hs hz).1).hasDerivWithinAt)
        (C := M * ‖D w‖) (fun z hz => (A z).le_opNorm (D z) |>.trans
          (mul_le_mul (hs hz).2.1.le (hm hz) (norm_nonneg _) (le_trans (norm_nonneg _) (hs hz).2.1.le))) cx hw
      rw [h, sub_zero, mul_right_comm] at hl
      have hvb : M * ‖w - x‖ < 1 := (hs hw).2.2
      filter_upwards [mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x hr)] with y hy
      exact iff_of_true h (norm_le_zero_iff.mp ((hm hy).trans (by
        by_contra! hp
        exact (not_lt_of_ge hl) (mul_lt_of_lt_one_left hp hvb))))
    · filter_upwards [(hcont x hx).eventually (isOpen_ne.mem_nhds h)] with y hy
      exact iff_of_false h hy
  intro x hx
  exact sub_eq_zero.mp ((hc.induction₂ (fun x y => D x = 0 ↔ D y = 0) loc
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) ha hx).mp (sub_eq_zero.mpr he))

variable {V : Set P} {U : Set ℂ} {A : P × ℂ → E →L[ℂ] E}
  {γ : unitInterval → ℂ} {b : P → E}

private theorem agree (hA : DifferentiableOn ℂ A (V ×ˢ U))
    {D F : Set ℂ} (oD : IsOpen D) (oF : IsOpen F)
    (cD : Convex ℝ D) (cF : Convex ℝ F) (sub : D ⊆ U)
    {Y Z : P × ℂ → E} (hY : Solves A V D Y) (hZ : Solves A V F Z)
    {p : P} (hp : p ∈ V) {a : ℂ} (ha : a ∈ D ∩ F) (he : Y (p,a) = Z (p,a)) :
    EqOn (fun z => Y (p,z)) (fun z => Z (p,z)) (D ∩ F) := by
  apply unique (A := fun z => A (p,z)) (oD.inter oF) (cD.inter cF).isPreconnected
    _ ha (fun z hz => hY.2 p hp z hz.1) (fun z hz => hZ.2 p hp z hz.2) he
  exact hA.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ hz => ⟨hp, sub hz.1⟩)

private theorem along_unique (hA : DifferentiableOn ℂ A (V ×ˢ U)) (hg : Continuous γ)
    {Y Z : unitInterval → P × ℂ → E} (hY : Along A V U γ Y) (hZ : Along A V U γ Z)
    {p : P} (hp : p ∈ V) (he : Y 0 (p,γ 0) = Z 0 (p,γ 0)) (t : unitInterval) :
    (fun z => Y t (p,z)) =ᶠ[𝓝 (γ t)] (fun z => Z t (p,z)) := by
  let R := fun s => Y s (p,γ s) = Z s (p,γ s)
  have loc : ∀ x ∈ (univ : Set unitInterval), ∀ᶠ y in 𝓝[univ] x, R x ↔ R y := by
    intro x _
    obtain ⟨⟨r,hr,sub,hy⟩,ey⟩ := hY x
    obtain ⟨⟨s,hs,_,hz⟩,ez⟩ := hZ x
    rw [nhdsWithin_univ]
    filter_upwards [ey, ez, (hg.continuousAt (x := x)).preimage_mem_nhds
      (inter_mem (ball_mem_nhds _ hr) (ball_mem_nhds _ hs))] with y h k m
    unfold R
    rw [(h p hp).eq_of_nhds, (k p hp).eq_of_nhds]
    have ax : γ x ∈ ball (γ x) r ∩ ball (γ x) s :=
      ⟨mem_ball_self hr, mem_ball_self hs⟩
    exact ⟨fun e => agree hA isOpen_ball isOpen_ball (convex_ball _ _) (convex_ball _ _)
      sub hy hz hp ax e m, fun e => agree hA isOpen_ball isOpen_ball (convex_ball _ _)
      (convex_ball _ _) sub hy hz hp m e ax⟩
  have ht : R t := (isPreconnected_univ.induction₂ (fun x y => R x ↔ R y) loc
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) (mem_univ 0) (mem_univ t)).mp he
  obtain ⟨r,hr,sub,hy⟩ := (hY t).1
  obtain ⟨s,hs,_,hz⟩ := (hZ t).1
  exact Filter.eventually_of_mem (inter_mem (ball_mem_nhds _ hr) (ball_mem_nhds _ hs))
    (fun _ h => agree hA isOpen_ball isOpen_ball (convex_ball _ _) (convex_ball _ _)
      sub hy hz hp ⟨mem_ball_self hr, mem_ball_self hs⟩ ht h)

private def Reached (A : P × ℂ → E →L[ℂ] E) (V : Set P) (U : Set ℂ)
    (γ : unitInterval → ℂ) (b : P → E) (u : unitInterval) : Prop :=
  ∃ Y : unitInterval → P × ℂ → E, (∀ p ∈ V, Y 0 (p,γ 0) = b p) ∧
    ∀ t ≤ u, (∃ r : ℝ, 0 < r ∧ ball (γ t) r ⊆ U ∧ Solves A V (ball (γ t) r) (Y t)) ∧
      ∀ᶠ s in 𝓝 t, s ≤ u → ∀ p ∈ V,
        (fun z => Y s (p,z)) =ᶠ[𝓝 (γ s)] (fun z => Y t (p,z))

private theorem extend [FiniteDimensional ℂ P] (disk : diskType)
    (hV : IsOpen V) (hA : DifferentiableOn ℂ A (V ×ˢ U)) (hg : Continuous γ)
    {u v : unitInterval} (huv : u ≤ v) (hu : Reached A V U γ b u)
    {c : ℂ} {r : ℝ} (sub : ball c r ⊆ U) (cov : Icc u v ⊆ γ ⁻¹' ball c r) :
    Reached A V U γ b v := by
  obtain ⟨Y,init,hY⟩ := hu
  obtain ⟨d,hd,sd,hy⟩ := (hY u le_rfl).1
  have au := mem_ball_self (x := γ u) hd
  have bu : γ u ∈ ball c r := cov (left_mem_Icc.mpr huv)
  have diff : DifferentiableOn ℂ (fun p => Y u (p,γ u)) V :=
    hy.1.comp (differentiableOn_id.prodMk (differentiableOn_const _)) (fun _ h => ⟨h,au⟩)
  obtain ⟨Z,hz,ini⟩ := disk hV bu (hA.mono (prod_mono_right sub)) diff
  refine ⟨fun t => if t ≤ u then Y t else Z, ?_, ?_⟩
  · simpa using init
  intro t ht
  dsimp only
  rcases lt_trichotomy t u with h|rfl|h
  · rw [ite_eq_left h.le]
    refine ⟨(hY t h.le).1, ?_⟩
    filter_upwards [(hY t h.le).2, gt_mem_nhds h] with s hs lt _
    rw [ite_eq_left (le_of_lt lt)]
    exact hs (le_of_lt lt)
  · rw [ite_eq_left le_rfl]
    refine ⟨⟨d,hd,sd,hy⟩, ?_⟩
    filter_upwards [(hY t le_rfl).2, (hg.continuousAt (x := t)).preimage_mem_nhds
      (inter_mem (ball_mem_nhds _ hd) (isOpen_ball.mem_nhds bu))] with s hs m _ p hp
    split_ifs with l
    · exact hs l p hp
    · exact Filter.eventually_of_mem ((isOpen_ball.inter isOpen_ball).mem_nhds
        (show γ s ∈ ball (γ t) d ∩ ball c r from m))
        (fun _ k => (agree hA isOpen_ball isOpen_ball (convex_ball _ _) (convex_ball _ _)
          sd hy hz hp ⟨au,bu⟩ (ini p hp).symm k).symm)
  · rw [ite_eq_right h.not_ge]
    obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp isOpen_ball (γ t)
      (show γ t ∈ ball c r from cov ⟨h.le,ht⟩)
    refine ⟨⟨ε,hε,hsub.trans sub,hz.1.mono (prod_mono_right hsub),
      fun p hp z h' => hz.2 p hp z (hsub h')⟩, ?_⟩
    filter_upwards [lt_mem_nhds h] with s hs _ p _
    rw [ite_eq_right (not_le.mpr hs)]

theorem path_of_disk (disk : diskType) : pathType := by
  intro P E _ _ _ _ _ _ V U A b γ hV hU hA hb hg him
  choose r hr sub using fun t => Metric.isOpen_iff.mp hU (γ t) (him t)
  obtain ⟨t,h0,hm,⟨n,hn⟩,hc⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun i => γ ⁻¹' ball (γ i) (r i)) (fun _ => isOpen_ball.preimage hg)
    (fun i _ => mem_iUnion.mpr ⟨i,mem_ball_self (hr i)⟩)
  have reach : ∀ j, Reached A V U γ b (t j) := by
    intro j
    induction j with
    | zero =>
      rw [h0]
      obtain ⟨Y,hy,ini⟩ := disk hV (mem_ball_self (x := γ 0) (hr 0))
        (hA.mono (prod_mono_right (sub 0))) hb
      refine ⟨fun _ => Y,ini,fun s hs => ?_⟩
      have : s = 0 := le_antisymm hs bot_le
      subst s
      exact ⟨⟨_,hr 0,sub 0,hy⟩,Eventually.of_forall fun _ _ _ _ => EventuallyEq.rfl⟩
    | succ j ih =>
      obtain ⟨i,hi⟩ := hc j
      exact extend disk hV hA hg (hm (Nat.le_succ j)) ih (sub i) hi
  have done := reach n
  rw [hn n le_rfl] at done
  obtain ⟨Y,init,hy⟩ := done
  have a : Along A V U γ Y := fun s => ⟨(hy s le_top).1,
    (hy s le_top).2.mono fun _ h => h le_top⟩
  exact ⟨Y,a,init,fun _ hz p hp e => along_unique hA hg a hz hp ((init p hp).trans e.symm)⟩


open MeasureTheory
variable [FiniteDimensional ℂ P]

omit [CompleteSpace E] [FiniteDimensional ℂ P] in
private theorem estimate {f : P → E} {x : P} {r M : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball x r)) (hb : ∀ y ∈ ball x r, ‖f y‖ ≤ M) :
    ‖fderiv ℂ f x‖ ≤ (M + M) / r :=
  Complex.norm_fderiv_le_div_of_mapsTo_ball hf (fun y hy => mem_closedBall.mpr
    ((dist_le_norm_add_norm _ _).trans (add_le_add (hb y hy) (hb x (mem_ball_self hr))))) hr

omit [CompleteSpace E] in
private theorem integral_diff {F : P → ℝ → E} (ho : IsOpen V)
    (hc : ContinuousOn (Function.uncurry F) (V ×ˢ Icc 0 1))
    (hd : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableOn ℂ (fun x => F x t) V) :
    DifferentiableOn ℂ (fun x => ∫ t in (0:ℝ)..1, F x t) V := by
  intro x hx
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  have h2 : 0 < r/2 := half_pos hr
  let K := closedBall x r ×ˢ Icc (0:ℝ) 1
  have comp : IsCompact K := (isCompact_closedBall x r).prod isCompact_Icc
  have ck : ContinuousOn (Function.uncurry F) K := hc.mono (prod_mono_left hs)
  obtain ⟨M,hM⟩ := comp.exists_bound_of_continuousOn ck
  let G := fun y t => fderiv ℂ (fun w => F w t) y
  have ct : ContinuousOn (G x) (Icc 0 1) := by
    intro t ht
    apply Metric.continuousWithinAt_iff.mpr
    intro ε he
    obtain ⟨δ,hδ,l⟩ := Metric.uniformContinuousOn_iff.mp
      (comp.uniformContinuousOn_of_continuous ck) (ε*r/4) (by positivity)
    refine ⟨δ,hδ,fun s hst st => ?_⟩
    rw [dist_eq_norm]
    unfold G
    rw [← fderiv_sub ((hd s hst).differentiableAt (ho.mem_nhds hx))
      ((hd t ht).differentiableAt (ho.mem_nhds hx))]
    apply lt_of_le_of_lt (estimate (M := ε*r/4) hr
      (((hd s hst).sub (hd t ht)).mono (ball_subset_closedBall.trans hs)) ?_)
    · rw [div_lt_iff₀ hr]; nlinarith
    intro y hy
    have m := ball_subset_closedBall hy
    simpa [dist_eq_norm] using (l (y,s) ⟨m,hst⟩ (y,t) ⟨m,ht⟩
      (by simpa [Prod.dist_eq, max_lt_iff,hδ] using st)).le
  have cf (y) (hy : y ∈ V) : ContinuousOn (F y) (Icc 0 1) :=
    hc.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ h => ⟨hy,h⟩)
  have sub (y) (hy : y ∈ ball x (r/2)) : ball y (r/2) ⊆ closedBall x r := by
    intro z hz
    exact mem_closedBall.mpr ((dist_triangle z y x).trans (by
      linarith [mem_ball.mp hy,mem_ball.mp hz]))
  apply DifferentiableAt.differentiableWithinAt
  refine (intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := F) (F' := G) (bound := fun _ => (M+M)/(r/2))
    (ball_mem_nhds x h2) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).differentiableAt
  · filter_upwards [ho.mem_nhds hx] with y hy
    rw [uIoc_of_le zero_le_one]
    exact ((cf y hy).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · exact ContinuousOn.intervalIntegrable (by simpa using cf x hx)
  · rw [uIoc_of_le zero_le_one]
    exact (ct.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · refine Eventually.of_forall fun t ht y hy => ?_
    rw [uIoc_of_le zero_le_one] at ht
    exact estimate h2 ((hd t (Ioc_subset_Icc_self ht)).mono ((sub y hy).trans hs))
      (fun z hz => hM (z,t) ⟨sub y hy hz,Ioc_subset_Icc_self ht⟩)
  · refine Eventually.of_forall fun t ht y hy => ?_
    rw [uIoc_of_le zero_le_one] at ht
    exact ((hd t (Ioc_subset_Icc_self ht)).differentiableAt
      (ho.mem_nhds (hs (sub y hy (mem_ball_self h2))))).hasFDerivAt

noncomputable section
variable {a c : ℂ} {r : ℝ}

private def seg (a z : ℂ) (t : ℝ) := (t : ℂ) * (z-a) + a

private lemma seg_mem {D : Set ℂ} (h : Convex ℝ D) (ha : a ∈ D)
    {z : ℂ} (hz : z ∈ D) {t : ℝ} (ht : t ∈ Icc 0 1) : seg a z t ∈ D := by
  simpa [AffineMap.lineMap_apply_module', Complex.real_smul, seg] using h.lineMap_mem ha hz ht

private def prim (a : ℂ) (f : P × ℂ → E) (x : P × ℂ) :=
  ∫ t in (0:ℝ)..1, (x.2-a) • f (x.1,seg a x.2 t)

omit [CompleteSpace E] in
private lemma prim_diff {f : P × ℂ → E} (ho : IsOpen V) (ha : a ∈ ball c r)
    (hf : DifferentiableOn ℂ f (V ×ˢ ball c r)) :
    DifferentiableOn ℂ (prim a f) (V ×ˢ ball c r) := by
  unfold prim
  apply integral_diff (ho.prod isOpen_ball)
  · change ContinuousOn (fun x : (P × ℂ) × ℝ =>
      (x.1.2-a) • f (x.1.1,seg a x.1.2 x.2)) _
    apply ContinuousOn.smul (by fun_prop)
    exact hf.continuousOn.comp (f := fun x : (P × ℂ) × ℝ => (x.1.1,seg a x.1.2 x.2))
      (by unfold seg; fun_prop) (fun _ h => ⟨h.1.1,seg_mem (convex_ball _ _) ha h.1.2 h.2⟩)
  · intro t ht
    apply DifferentiableOn.smul (by fun_prop)
    exact hf.comp (f := fun x : P × ℂ => (x.1,seg a x.2 t)) (by unfold seg; fun_prop)
      (fun _ h => ⟨h.1,seg_mem (convex_ball _ _) ha h.2 ht⟩)

omit [FiniteDimensional ℂ P] in
private lemma prim_deriv {f : P × ℂ → E} (ha : a ∈ ball c r)
    (hf : DifferentiableOn ℂ f (V ×ˢ ball c r)) {p : P} (hp : p ∈ V)
    {z : ℂ} (hz : z ∈ ball c r) :
    HasDerivAt (fun w => prim a f (p,w)) (f (p,z)) z := by
  have h : DifferentiableOn ℂ (fun w => f (p,w)) (ball c r) :=
    hf.comp ((differentiableOn_const _).prodMk differentiableOn_id) (fun _ m => ⟨hp,m⟩)
  obtain ⟨g,hg,dg⟩ := h.isExactOn_ball.with_val_at a 0
  apply (dg z hz).congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  have m : MapsTo (seg a w) (uIcc 0 1) (ball c r) := by
    rw [uIcc_of_le zero_le_one]
    exact fun _ ht => seg_mem (convex_ball _ _) ha hw ht
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := g ∘ seg a w) (f' := fun t => (w-a) • f (p,seg a w t))
    (a := 0) (b := 1)
    (fun t ht => (dg _ (m ht)).scomp t (show HasDerivAt (seg a w) (w-a) t by
      simpa only [one_mul] using! (((hasDerivAt_id' (t:ℂ)).mul_const (w-a)).add_const a).comp_ofReal))
    ((continuousOn_const.smul (h.continuousOn.comp (by unfold seg; fun_prop) m)).intervalIntegrable)
  change prim a f (p,w) = g w
  simpa [prim,Function.comp_def,seg,hg] using eq

def iterateIntegral (A : P × ℂ → E →L[ℂ] E) (b : P → E) (a : ℂ) :
    ℕ → P × ℂ → E
  | 0 => fun x => b x.1
  | n+1 => prim a (fun x => A x (iterateIntegral A b a n x))

omit [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P] [CompleteSpace E] in
theorem iterateIntegral_bound {D : Set ℂ} (hD : Convex ℝ D) (ha : a ∈ D)
    {M : ℝ} {p : P} (hM : ∀ z ∈ D, ‖A (p,z)‖ ≤ M)
    (b : P → E) (n : ℕ) {z : ℂ} (hz : z ∈ D) :
    ‖iterateIntegral A b a n (p,z)‖ ≤ (M * ‖z-a‖)^n / n.factorial * ‖b p‖ := by
  induction n generalizing z with
  | zero => simp [iterateIntegral]
  | succ n ih =>
    rw [iterateIntegral,prim]
    let B := (M * ‖z-a‖)^(n+1) / n.factorial * ‖b p‖
    apply le_trans (intervalIntegral.norm_integral_le_of_norm_le (g := fun t => B * t^n)
      zero_le_one ?_ (by apply Continuous.intervalIntegrable; fun_prop))
    · rw [intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ]
      simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one]
      unfold B
      rw [div_mul_eq_div_div]
      exact le_of_eq (by ring)
    refine Eventually.of_forall fun t ht => ?_
    have m := seg_mem hD ha hz (Ioc_subset_Icc_self ht)
    dsimp only
    rw [norm_smul]
    apply le_trans (mul_le_mul_of_nonneg_left
      (((A (p,seg a z t)).le_opNorm _).trans (mul_le_mul (hM _ m) (ih m)
        (norm_nonneg _) ((norm_nonneg _).trans (hM _ m)))) (norm_nonneg (z-a)))
    simp only [seg, add_sub_cancel_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht.1, B, mul_pow, pow_succ]
    exact le_of_eq (by ring)

omit [CompleteSpace E] in
private lemma local_bound (ho : IsOpen V) (ha : a ∈ ball c r)
    (hA : DifferentiableOn ℂ A (V ×ˢ ball c r)) (hb : DifferentiableOn ℂ b V)
    (x : P × ℂ) (hx : x ∈ V ×ˢ ball c r) :
    ∃ R : ℝ, 0 < R ∧ ball x R ⊆ V ×ˢ ball c r ∧ ∃ u : ℕ → ℝ, Summable u ∧
      ∀ n, ∀ y ∈ ball x R, ‖iterateIntegral A b a n y‖ ≤ u n := by
  obtain ⟨s,hs,sub⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx.1)
  obtain ⟨d,hd,dr⟩ := exists_between (max_lt (mem_ball.mp ha) (mem_ball.mp hx.2))
  have ma := mem_closedBall.mpr (le_of_lt ((max_lt_iff.mp hd).1))
  have mx := mem_ball.mpr ((max_lt_iff.mp hd).2)
  have sc := closedBall_subset_ball dr (x := c)
  obtain ⟨M,hM⟩ := ((isCompact_closedBall x.1 s).prod (isCompact_closedBall c d)).exists_bound_of_continuousOn
    (hA.continuousOn.mono (Set.prod_mono sub sc))
  obtain ⟨B,hB⟩ := (isCompact_closedBall x.1 s).exists_bound_of_continuousOn
    (hb.continuousOn.mono sub)
  obtain ⟨R,hR,hsub⟩ := Metric.isOpen_iff.mp (isOpen_ball.prod isOpen_ball) x
    (show x ∈ ball x.1 s ×ˢ ball c d from ⟨mem_ball_self hs,mx⟩)
  refine ⟨R,hR,hsub.trans (Set.prod_mono (ball_subset_closedBall.trans sub)
    (ball_subset_closedBall.trans sc)),_,(Real.summable_pow_div_factorial (M*(d+d))).mul_right B,?_⟩
  intro n y hy
  have yp := ball_subset_closedBall (hsub hy).1
  have yz := ball_subset_closedBall (hsub hy).2
  have hm : 0 ≤ M := (norm_nonneg _).trans (hM (y.1,a) ⟨yp,ma⟩)
  have hl : ‖y.2-a‖ ≤ d+d := by
    rw [← dist_eq_norm]
    exact (dist_triangle_right _ _ c).trans (add_le_add (mem_closedBall.mp yz) (mem_closedBall.mp ma))
  apply (iterateIntegral_bound (convex_closedBall _ _) ma
    (fun z hz => hM (y.1,z) ⟨yp,hz⟩) b n yz).trans
  exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left hl hm) _) (by positivity)) (hB _ yp) (norm_nonneg _)
    (by have := (norm_nonneg _).trans hl; positivity)

private lemma half_ball {X : Type} [MetricSpace X] {x y : X}
    (hy : y ∈ ball x (r/2)) : ball y (r/2) ⊆ ball x r := by
  intro z hz
  exact mem_ball.mpr ((dist_triangle z y x).trans_lt (by
    linarith [mem_ball.mp hy,mem_ball.mp hz]))

omit [FiniteDimensional ℂ P] in
private lemma series_diff {F : ℕ → P → E} {x : P} {u : ℕ → ℝ}
    (hr : 0 < r) (hu : Summable u) (hf : ∀ n, DifferentiableOn ℂ (F n) (ball x r))
    (hbound : ∀ n, ∀ y ∈ ball x r, ‖F n y‖ ≤ u n) :
    DifferentiableAt ℂ (fun y => ∑' n, F n y) x := by
  have h := half_pos hr
  have hs : Summable (fun n => F n x) :=
    hu.of_norm_bounded (fun n => hbound n x (mem_ball_self hr))
  exact (hasFDerivAt_tsum_of_isPreconnected (f' := fun n => fderiv ℂ (F n))
    ((hu.add hu).div_const (r/2)) isOpen_ball (convex_ball x (r/2)).isPreconnected
    (fun n y hy => ((hf n).differentiableAt (isOpen_ball.mem_nhds
      (half_ball hy (mem_ball_self h)))).hasFDerivAt)
    (fun n _ hy => estimate h ((hf n).mono (half_ball hy))
      (fun z hz => hbound n z (half_ball hy hz))) (mem_ball_self h) hs
    (mem_ball_self h)).differentiableAt

private lemma series_deriv {F G : ℕ → ℂ → E} {z : ℂ} {u : ℕ → ℝ}
    (hr : 0 < r) (hu : Summable u)
    (hf : ∀ n, ∀ y ∈ ball z r, HasDerivAt (F n) (G n y) y)
    (hbound : ∀ n, ∀ y ∈ ball z r, ‖F n y‖ ≤ u n) :
    HasDerivAt (fun y => ∑' n, F n y) (∑' n, G n z) z := by
  have h := half_pos hr
  have hs : Summable (fun n => F n z) :=
    hu.of_norm_bounded (fun n => hbound n z (mem_ball_self hr))
  refine hasDerivAt_tsum_of_isPreconnected ((hu.add hu).div_const (r/2))
    isOpen_ball (convex_ball z (r/2)).isPreconnected
    (fun n y hy => hf n y (half_ball hy (mem_ball_self h))) ?_
    (mem_ball_self h) hs (mem_ball_self h)
  intro n y hy
  rw [← (hf n y (half_ball hy (mem_ball_self h))).deriv, norm_deriv_eq_norm_fderiv]
  exact estimate h (fun w hw => (hf n w (half_ball hy hw)).differentiableAt.differentiableWithinAt)
    (fun w hw => hbound n w (half_ball hy hw))

theorem disk : diskType := by
  intro P E _ _ _ _ _ _ V c a r A b ho ha hA hb
  let F := iterateIntegral A b a
  have diff : ∀ n, DifferentiableOn ℂ (F n) (V ×ˢ ball c r) := by
    intro n
    induction n with
    | zero => exact hb.comp differentiableOn_fst (fun _ h => h.1)
    | succ n ih => exact prim_diff ho ha (hA.clm_apply ih)
  have sm (x : P × ℂ) (hx : x ∈ V ×ˢ ball c r) : Summable (fun n => F n x) := by
    obtain ⟨R,hR,_,u,hu,bd⟩ := local_bound ho ha hA hb x hx
    exact hu.of_norm_bounded (fun n => bd n x (mem_ball_self hR))
  refine ⟨fun x => ∑' n, F n x, ⟨?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨R,hR,sub,u,hu,bd⟩ := local_bound ho ha hA hb x hx
    exact (series_diff hR hu (fun n => (diff n).mono sub) bd).differentiableWithinAt
  · intro p hp z hz
    obtain ⟨R,hR,sub,u,hu,bd⟩ := local_bound ho ha hA hb (p,z) ⟨hp,hz⟩
    have m (w) (hw : w ∈ ball z R) : (p,w) ∈ ball (p,z) R := by
      simpa [mem_ball,Prod.dist_eq,max_lt_iff,hR] using mem_ball.mp hw
    have d := series_deriv (F := fun n w => F (n+1) (p,w))
      (G := fun n w => A (p,w) (F n (p,w))) (z := z)
      hR ((summable_nat_add_iff 1).mpr hu)
      (fun n w hw => prim_deriv ha (hA.clm_apply (diff n)) hp (sub (m w hw)).2)
      (fun n w hw => bd (n+1) (p,w) (m w hw))
    rw [(A (p,z)).map_tsum (sm _ ⟨hp,hz⟩)]
    apply (d.const_add (b p)).congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact (sm (p,w) ⟨hp,hw⟩).tsum_eq_zero_add
  · intro p hp
    change (∑' n, F n (p,a)) = b p
    rw [(sm (p,a) ⟨hp,ha⟩).tsum_eq_zero_add]
    simp [F,iterateIntegral,prim]

theorem path : pathType := path_of_disk disk

end
end JointExpansions.AN14.Linear
