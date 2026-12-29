import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.AttractingUnstable
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.Overlap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set Filter Real
open scoped Topology
noncomputable section
namespace FourVolumes.EQ02.Clock

private theorem unique {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    (L : ℝ → ℝ) (hc : Continuous L) (hp : ∀ t, 0 ≤ L t)
    (hb : ∀ t x y, ‖f t x - f t y‖ ≤ L t * ‖x-y‖)
    {U : Set (ℝ × ℝ)} {I : Set ℝ} {x y : ℝ → ℝ} {s : ℝ}
    (hx : ClassicalSolution U f I x) (hy : ClassicalSolution univ f univ y)
    (hs : s ∈ I) (he : x s = y s) : EqOn x y I := by
  have lip : LocalStateLipschitzOnTime univ univ f := by
    intro z _
    refine ⟨trivial, {t | L t < L z.1.1 + 1}, ?_, univ, univ_mem, univ, univ_mem,
      subset_univ _, fun _ _ => trivial, L z.1.1 + 1, by linarith [hp z.1.1], ?_⟩
    · exact hc.continuousWithinAt.preimage_mem_nhdsWithin
        (gt_mem_nhds (by linarith : L z.1.1 < L z.1.1 + 1))
    intro t ht a _ b _ p _
    exact (hb t a b).trans (mul_le_mul_of_nonneg_right (le_of_lt ht) (norm_nonneg _))
  have hx' : ClassicalSolution univ f I x :=
    ⟨hx.1, fun _ _ => trivial, hx.2.2⟩
  exact fun _ ht => lip.eqOn_overlap isOpen_univ hf.continuousOn hx' hy
    ⟨hs, trivial⟩ he ⟨ht, trivial⟩

private theorem sol {f : ℝ → ℝ → ℝ} {x : ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (hd : ∀ t, HasDerivAt x (f t (x t)) t) :
    ClassicalSolution univ f univ x := by
  have h := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  exact ⟨⟨ordConnected_univ, ⟨0, trivial, 1, trivial, zero_ne_one⟩⟩, fun _ _ => trivial, h.continuousOn,
    (hf.comp (continuous_id.prodMk h)).continuousOn, fun t _ => (hd t).hasDerivWithinAt⟩

private theorem cut {f : ℝ → ℝ → ℝ} {x : ℝ → ℝ} {I : Set ℝ} (hi : SolutionInterval I)
    (hx : ClassicalSolution univ f univ x) : ClassicalSolution univ f I x :=
  ⟨hi, fun _ _ => trivial, hx.2.2.1.mono (subset_univ _),
    hx.2.2.2.1.mono (subset_univ _), fun t _ => (hx.2.2.2.2 t trivial).mono (subset_univ _)⟩

private theorem ray (s : ℝ) : SolutionInterval (Ici s) :=
  ⟨ordConnected_Ici, s, self_mem_Ici, s+1, by simp, by simp⟩

private theorem maximal (c : ℝ) {z : ℝ → ℝ}
    (h : ClassicalSolution half (linear c) (Ici 0) z) :
    MaximalClassicalSolution half (linear c) (Ici 0) z :=
  ⟨h, fun _ _ hy _ _ ht => (hy.2.1 _ ht).1⟩

private theorem formula (c s x : ℝ) (hs : 0 ≤ s) :
    let z := fun t => exp (exponent c s t) * x
    ClassicalIVP half (linear c) (Ici 0) z s x ∧
    ∀ I y, MaximalClassicalSolution half (linear c) I y → s ∈ I → y s = x →
      I = Ici 0 ∧ EqOn y z I := by
  intro z
  have hf : Continuous (Function.uncurry (linear c)) := by
    unfold Function.uncurry linear coef
    fun_prop
  have hz : ClassicalSolution univ (linear c) univ z := by
    apply sol hf
    intro t
    have d := hasDerivAt_id' t
    have e := ((((d.sub_const s).const_mul c).add
      (d.mul (Real.hasDerivAt_sin t))).sub_const (s * sin s)).exp.mul_const x
    convert e using 1 <;> try rfl
    simp only [linear, coef, z, exponent, Pi.add_apply, Pi.mul_apply]
    ring
  have hi : ClassicalSolution half (linear c) (Ici 0) z :=
    ⟨ray _, fun _ ht => ⟨ht, trivial⟩, (cut (ray 0) hz).2.2⟩
  have h0 : z s = x := by simp [z, exponent]
  refine ⟨⟨hi, hs, h0⟩, ?_⟩
  intro I y hy hsy e
  have eq := unique hf (fun t => ‖coef c t‖) (by unfold coef; fun_prop)
    (fun _ => norm_nonneg _) (by intros; unfold linear; rw [← mul_sub, norm_mul])
    hy.1 hz hsy (e.trans h0.symm)
  have sub : I ⊆ Ici 0 := fun _ ht => (hy.1.2.1 _ ht).1
  exact ⟨subset_antisymm sub (hy.2 _ _ hi ⟨sub, eq.symm⟩), eq⟩

private theorem moving (c : ℝ) (n : ℕ) :
    exponent c (start n) (start n + π) = 2 * start n + (1+c)*π := by
  have h : sin (start n) = -1 := by
    rw [show start n = π/2 + π + n*(2*π) by unfold start; ring,
      sin_add_nat_mul_two_pi, sin_add_pi, sin_pi_div_two]
  rw [exponent, sin_add_pi, h]
  ring

theorem scalar : scalarType := by
  refine ⟨?_, ?_, ?_⟩
  · intro c s x hs
    refine ⟨⟨⟨Subset.rfl, fun _ _ => self_mem_nhdsWithin⟩, ?_, ?_⟩, formula c s x hs⟩
    · unfold Function.uncurry linear coef
      fun_prop
    · simpa [exponent] using (formula c 0 0 le_rfl).1.1
  · intro s hs r I y hy hsy _
    obtain ⟨e, eq⟩ := (formula (-2) s (y s) hs).2 I y hy hsy rfl
    refine ⟨e.symm ▸ Ici_subset_Ici.mpr hs, ?_⟩
    intro t ht
    rw [eq (show t ∈ I from e.symm ▸ (show t ∈ Ici (0:ℝ) from hs.trans ht))]
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply exp_le_exp.mpr
    unfold exponent
    nlinarith [mul_le_mul_of_nonneg_left (sin_le_one t) (hs.trans ht),
      mul_le_mul_of_nonneg_left (neg_one_le_sin s) hs]
  intro c _
  have lim : Tendsto start atTop atTop :=
    tendsto_atTop_add_const_left _ _ (Tendsto.const_mul_atTop (by positivity)
      tendsto_natCast_atTop_atTop)
  have amp : Tendsto (fun n => exp (exponent c (start n) (start n + π))) atTop atTop := by
    simp_rw [moving]
    exact tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ _
      (lim.const_mul_atTop (by norm_num : (0:ℝ) < 2)))
  refine ⟨moving c, amp, ?_⟩
  intro h
  obtain ⟨δ, hd, hδ⟩ := h 1 one_pos
  obtain ⟨n, hn, hn'⟩ := ((lim.eventually (eventually_ge_atTop 0)).and
    (amp.eventually (eventually_ge_atTop (1 / (δ/2))))).exists
  have iv := (formula c (start n) (δ/2) hn).1
  have he := (hδ _ hn _ _ (maximal c iv.1) iv.2.1 (by
    rw [exponent, sub_self, mul_zero, zero_add, sub_self, exp_zero, one_mul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith)).2 (start n + π) (by linarith [pi_pos])
  rw [Real.norm_eq_abs] at he
  exact (not_lt_of_ge ((div_le_iff₀ (by positivity : 0 < δ/2)).mp hn'))
    (lt_of_le_of_lt (le_abs_self _) he)

private theorem ca : Continuous (Function.uncurry angular) := by
  unfold Function.uncurry angular
  fun_prop

private theorem cr : Continuous (Function.uncurry radial) := by
  unfold Function.uncurry radial
  fun_prop

private def arc (d t : ℝ) := π + 2 * arctan (t + d)

private theorem arc_sol (d : ℝ) : ClassicalSolution univ angular univ (arc d) := by
  apply sol ca
  intro t
  convert ((((hasDerivAt_id' t).add_const d).arctan).const_mul 2).const_add π using 1 <;> try rfl
  unfold angular arc
  rw [cos_add, cos_pi, sin_pi, cos_two_mul, cos_sq_arctan]
  ring

private theorem arc_lim (d : ℝ) : Tendsto (arc d) atTop (𝓝 (2*π)) := by
  have h := (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp
    (tendsto_atTop_add_const_right atTop d tendsto_id)
  convert (tendsto_const_nhds (x := π)).add ((tendsto_const_nhds (x := (2:ℝ))).mul h) using 2
  · rfl
  ring

private theorem interiorArc (s b : ℝ) (hb : b ∈ Ioo 0 (2*π)) :
    ∃ a, ClassicalSolution univ angular univ a ∧
    a s = b ∧ StrictMono a ∧ Tendsto a atTop (𝓝 (2*π)) := by
  let d := tan ((b-π)/2) - s
  refine ⟨arc d, arc_sol d, ?_, ?_, arc_lim d⟩
  · obtain ⟨h1,h2⟩ := hb
    rw [arc, show s+d = tan ((b-π)/2) by unfold d; ring, arctan_tan (by linarith) (by linarith)]
    ring
  intro x y h
  unfold arc
  linarith [arctan_strictMono (add_lt_add_left h d)]

private theorem still : ClassicalSolution univ angular univ (fun _ => 0) := by
  apply sol ca
  intro t
  simpa [angular] using hasDerivAt_const t (0:ℝ)

private theorem period (k : ℤ) (a : ℝ) :
    polar 1 (a + k * (2*π)) = polar 1 a := by
  simp only [polar, Complex.ofReal_one, one_mul]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, cos_add_int_mul_two_pi]
  · rw [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, sin_add_int_mul_two_pi]

private theorem angle (s b : ℝ) :
    ∃ a l, ClassicalSolution univ angular univ a ∧ a s = b ∧
      Tendsto a atTop (𝓝 l) ∧ polar 1 l = 1 := by
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico (by positivity : 0 < 2*π) b 0
  rw [zsmul_eq_mul, zero_add] at hk
  have base : ∃ a l, ClassicalSolution univ angular univ a ∧ a s = b - k*(2*π) ∧
      Tendsto a atTop (𝓝 l) ∧ polar 1 l = 1 := by
    rcases hk.1.eq_or_lt with e|e
    · exact ⟨_, 0, still, e, tendsto_const_nhds, by simp [polar]⟩
    obtain ⟨a,h,h0,_,hl⟩ := interiorArc s _ ⟨e,hk.2⟩
    refine ⟨a, _, h, h0, hl, ?_⟩
    simp [polar]
  obtain ⟨a,l,h,h0,hl,he⟩ := base
  refine ⟨fun t => a t + k*(2*π), l + k*(2*π), sol ca ?_, by simp [h0],
    hl.add tendsto_const_nhds, (period k l).trans he⟩
  intro t
  simpa only [angular, cos_add_int_mul_two_pi] using
    ((h.2.2.2.2 t trivial).hasDerivAt univ_mem).add_const (k*(2*π))

private theorem radius (s x : ℝ) (R : Set ℝ) (hR : R = {1} ∨ R = band) (hx : x ∈ R) :
    ∃ r, ClassicalSolution univ radial univ r ∧ r s = x ∧
      Tendsto r atTop (𝓝 1) ∧ ∀ t ≥ s, r t ∈ R := by
  let r := fun t => 1 + (x-1)*exp (s-t)
  refine ⟨r, sol cr ?_, by simp [r], ?_, ?_⟩
  · intro t
    convert (((hasDerivAt_id' t).const_sub s).exp.const_mul (x-1)).const_add 1 using 1
    unfold radial r
    ring
  · have e : Tendsto (fun t => exp (s-t)) atTop (𝓝 0) := by
      simp_rw [sub_eq_add_neg]
      exact tendsto_exp_atBot.comp (tendsto_atBot_add_const_left _ _ tendsto_neg_atTop_atBot)
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add (e.const_mul (x-1))
  intro t ht
  rcases hR with rfl|rfl
  · simp only [mem_singleton_iff] at hx
    simp [r, hx]
  obtain ⟨h1,h2⟩ := hx
  have h := exp_pos (s-t)
  have hu := exp_le_one_iff.mpr (sub_nonpos.mpr ht)
  unfold r
  constructor <;> nlinarith

private theorem enlarge {I : Set ℝ} (h : SolutionInterval I) {s : ℝ} (hs : s ∈ I) :
    SolutionInterval (I ∪ Ici s) := by
  refine ⟨⟨?_⟩, h.2.mono subset_union_left⟩
  intro x hx y hy z hz
  rcases le_total s z with hsz|hzs
  · exact Or.inr hsz
  rcases hx with hx|hx
  · exact Or.inl (h.1.out hx hs ⟨hz.1,hzs⟩)
  exact Or.inr (le_trans hx hz.1)

private theorem cp : Continuous (Function.uncurry polar) := by
  unfold Function.uncurry polar
  fun_prop

private theorem oneSol : ClassicalSolution univ radial univ (fun _ => 1) := by
  apply sol cr
  intro t
  simpa [radial] using hasDerivAt_const t (1:ℝ)

theorem polarExamples : polarType := by
  refine ⟨Complex.norm_mul_exp_arg_mul_I, ?_, ?_, interiorArc⟩
  · intro r a hr
    rw [polar, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hr]
  intro R hR
  have h1 : (1:ℝ) ∈ R := by
    rcases hR with rfl|rfl <;> norm_num [band]
  refine ⟨⟨oneSol, still, fun _ _ => h1⟩, ?_, ?_, ?_⟩
  · intro s x b hx
    obtain ⟨a,_,ha,ea,_⟩ := angle s b
    obtain ⟨r,hr,er,_,hm⟩ := radius s x R hR hx
    exact ⟨r,a,⟨cut (ray s) hr, cut (ray s) ha, hm⟩, er, ea⟩
  · intro I r a ho s hs
    obtain ⟨v,l,hv,ev,lv,el⟩ := angle s (a s)
    obtain ⟨u,hu,eu,lu,hm⟩ := radius s (r s) R hR (ho.2.2 s hs)
    have er := unique cr (fun _ => 1) continuous_const (fun _ => zero_le_one)
      (by intro t x y; simp [radial, norm_sub_rev]) ho.1 hu hs eu.symm
    have ea := unique ca (fun _ => 1) continuous_const (fun _ => zero_le_one)
      (by
        intro t x y
        simp only [angular, sub_sub_sub_cancel_left, one_mul, Real.norm_eq_abs]
        rw [abs_sub_comm]
        exact abs_cos_sub_cos_le x y) ho.2.1 hv hs ev.symm
    have hi := enlarge ho.1.1 hs
    refine ⟨u,v,⟨cut hi hu, cut hi hv, ?_⟩,er.symm,ea.symm,?_⟩
    · intro t ht
      rcases ht with ht|ht
      · rw [← er ht]
        exact ho.2.2 t ht
      exact hm t ht
    · have hl : Tendsto (fun t => polar (u t) (v t)) atTop (𝓝 (polar 1 l)) :=
        (cp.tendsto _).comp (lu.prodMk_nhds lv)
      rwa [el] at hl
  intro s δ hd
  have hc : Continuous (polar 1) := by unfold polar; fun_prop
  obtain ⟨ε,he,hε⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) δ hd
  let b := min (min ε δ) π / 2
  have bp : 0 < b := by unfold b; positivity
  have b1 : b < min (min ε δ) π := half_lt_self (by positivity)
  obtain ⟨h,hπ⟩ := lt_min_iff.mp b1
  obtain ⟨be,bd⟩ := lt_min_iff.mp h
  obtain ⟨a,ha,ea,_,la⟩ := interiorArc s b ⟨bp,by linarith⟩
  refine ⟨fun _ => 1, a, ⟨cut (ray s) oneSol, cut (ray s) ha, fun _ _ => h1⟩,
    ea.symm ▸ bp, ea.symm ▸ bd, ?_, ?_⟩
  · rw [ea]
    simpa [polar] using hε (x := b) (by simpa [Real.dist_eq,abs_of_pos bp] using be)
  obtain ⟨u,hu,hu'⟩ := ((eventually_gt_atTop s).and
    (la.eventually (eventually_gt_nhds (by linarith : π < 2*π)))).exists
  obtain ⟨t,ht,et⟩ := intermediate_value_Icc hu.le (ha.2.2.1.mono (subset_univ _))
    (show π ∈ Icc (a s) (a u) from ⟨by rw [ea]; exact hπ.le, le_of_lt hu'⟩)
  refine ⟨t, lt_of_le_of_ne ht.1 ?_, et, ?_⟩
  · intro e
    subst t
    linarith
  rw [et, dist_eq_norm]
  norm_num [polar, Complex.exp_pi_mul_I, show (-1:ℂ) - 1 = -2 by ring]

/-- In particular a maximal polar solution is defined throughout the future
and its own projection converges, independently of its representative. -/
theorem maximal_attraction {R I : Set ℝ} {r a : ℝ → ℝ} {s : ℝ}
    (hR : R = {1} ∨ R = band) (ho : orbit R I r a) (hs : s ∈ I)
    (hm : ∀ J u v, orbit R J u v → I ⊆ J → EqOn u r I → EqOn v a I → J ⊆ I) :
    Ici s ⊆ I ∧ Tendsto (fun t => polar (r t) (a t)) atTop (𝓝 1) := by
  obtain ⟨u,v,h,er,ea,hl⟩ := (polarExamples.2.2.1 R hR).2.2.1 I r a ho s hs
  have sub : Ici s ⊆ I := subset_union_right.trans (hm _ u v h subset_union_left er ea)
  refine ⟨sub, hl.congr' ?_⟩
  filter_upwards [eventually_ge_atTop s] with t ht
  exact congrArg₂ polar (er (sub ht)) (ea (sub ht))

end FourVolumes.EQ02.Clock
