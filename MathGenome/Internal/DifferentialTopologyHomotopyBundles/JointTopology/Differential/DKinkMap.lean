import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DKinkMap
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

noncomputable section
namespace JointTopology.Kink
open DoubleData Filter
open scoped ContDiff Topology

theorem cutoff : cutoffType := by
  refine ⟨fun s => Real.smoothTransition ((4-s)/3), ?_, ?_, ?_, ?_⟩
  · exact Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun s : ℝ => (4-s)/3))
  · intro s _ t _ h
    apply Real.smoothTransition.monotone
    linarith
  · intro s hs
    apply Real.smoothTransition.one_of_one_le
    linarith [hs.2]
  · intro s hs
    apply Real.smoothTransition.zero_of_nonpos
    linarith

variable {m : ℕ} [NeZero m] {θ : ℝ → ℝ} {R : ℝ} {w : X m}

omit [NeZero m] in
lemma denom_pos (x : X m) : 0 < denom x :=
  Finset.prod_pos fun i _ => by positivity

omit [NeZero m] in
lemma smoothRadius : ContDiff ℝ ∞ (radiusSq (m := m)) := by
  unfold radiusSq
  fun_prop

omit [NeZero m] in
lemma smoothA (h : Cutoff θ) (R : ℝ) : ContDiff ℝ ∞ (a θ R (m := m)) := by
  apply ContDiff.div (h.smooth.comp (smoothRadius.div_const _)) _ (fun x => (denom_pos x).ne')
  unfold denom
  fun_prop

lemma smoothF (h : Cutoff θ) (R : ℝ) (w : X m) : ContDiff ℝ ∞ (F θ R w) := by
  have ha := smoothA (m := m) h R
  unfold F
  apply ContDiff.prodMk <;> apply contDiff_pi.mpr <;> intro i <;>
    by_cases hi : i = 0 <;> simp only [hi, ite_true, ite_false] <;> fun_prop

@[simp] lemma axis_zero (t : ℝ) : axis m t 0 = t := by simp [axis]
lemma radius_axis (t : ℝ) : radiusSq (axis m t) = t^2 := by
  unfold radiusSq
  rw [Finset.sum_eq_single 0] <;> simp [axis]
  intro i hi
  simp [hi]

lemma denom_axis (t : ℝ) : denom (axis m t) = 1+t^2 := by
  unfold denom
  rw [Finset.prod_eq_single 0] <;> simp [axis]
  intro i hi
  simp [hi]

lemma axis_half (h : Cutoff θ) (hr : 2 < R) (t : ℝ) :
    a θ R (axis m t) = 1/2 ↔ t^2 = 1 := by
  have rp : 0 < R^2 := by nlinarith
  have hp := div_nonneg (sq_nonneg t) rp.le
  rw [a, radius_axis, denom_axis, div_eq_iff (by positivity : 1+t^2 ≠ 0)]
  have hu := h.anti (Set.mem_Ici.mpr (le_refl (0:ℝ))) (Set.mem_Ici.mpr hp) hp
  rw [h.inner 0 (by simp)] at hu
  have hh : t^2 ≤ 1 → θ (t^2/R^2) = 1 := fun ht =>
    h.inner _ ⟨hp, (div_le_iff₀ rp).mpr (by nlinarith)⟩
  constructor
  · intro he
    linarith [hh (by linarith)]
  · intro he
    rw [hh he.le, he]
    norm_num

lemma classify (h : Cutoff θ) (hr : 2 < R) {x : X m}
    (ha : a θ R x = 1/2) (hz : ∀ i, i ≠ 0 → x i = 0) :
    x = axis m 1 ∨ x = axis m (-1) := by
  have hx : x = axis m (x 0) := by
    ext i
    by_cases hi : i = 0 <;> simp [axis, hi, hz]
  have ht := (axis_half (m := m) h hr (x 0)).mp (hx ▸ ha : a θ R (axis m (x 0)) = 1/2)
  rcases sq_eq_one_iff.mp ht with e|e <;> rw [e] at hx <;> simp [hx]

lemma double (h : Cutoff θ) (hr : 2 < R) (hw : ∀ i, w i ≠ 0) (x y : X m) :
    DoublePair (F θ R w) x y ↔
    (x = axis m 1 ∧ y = axis m (-1)) ∨ (x = axis m (-1) ∧ y = axis m 1) := by
  constructor
  · rintro ⟨hne, e⟩
    have hz (i) (hi : i ≠ 0) : x i = y i := by
      simpa [F, hi] using congrFun (congrArg Prod.fst e) i
    have ht : x 0 ≠ y 0 := by
      intro he
      apply hne
      ext i
      by_cases hi : i = 0
      · simpa [hi]
      exact hz i hi
    have ha : a θ R x = a θ R y := by
      simpa [F] using congrFun (congrArg Prod.snd e) 0
    have ef := congrFun (congrArg Prod.fst e) 0
    simp only [F, ↓reduceIte, ha] at ef
    have hy : a θ R y = 1/2 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr ht)
      linarith
    have zy (i) (hi : i ≠ 0) : y i = 0 := by
      have eq := congrFun (congrArg Prod.snd e) i
      simp only [F, ite_eq_right hi, hz i hi, ha, hy] at eq
      have ee := mul_left_cancel₀ (hw i) eq
      apply mul_left_cancel₀ (sub_ne_zero.mpr ht)
      linarith
    rcases classify h hr (ha.trans hy) (fun i hi => (hz i hi).trans (zy i hi)) with ex|ex <;>
      rcases classify h hr hy zy with ey|ey <;> simp_all only [ne_eq, not_true_eq_false,
        false_and, true_and, or_true, true_or]
  · have hp : DoublePair (F θ R w) (axis m 1) (axis m (-1)) := by
      constructor
      · intro he
        have := congrFun he 0
        norm_num at this
      · have hp := (axis_half (m := m) h hr 1).mpr (by norm_num)
        have hn := (axis_half (m := m) h hr (-1)).mpr (by norm_num)
        ext i <;> by_cases hi : i = 0 <;> simp only [F, hp, hn] <;> norm_num [axis, hi]
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact hp
    exact ⟨hp.1.symm,hp.2.symm⟩

def path (x v : X m) (s : ℝ) : X m := fun i => x i + s*v i
omit [NeZero m] in
@[simp] lemma path_zero (x v : X m) : path x v 0 = x := by ext; simp [path]
omit [NeZero m] in
lemma path_deriv (x v : X m) (i : Fin m) :
    HasDerivAt (fun s => path x v s i) (v i) 0 := by
  simpa [path] using (((hasDerivAt_id' (0 : ℝ)).mul_const (v i)).const_add (x i))

omit [NeZero m] in
lemma along {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X m → Y} (hf : ContDiff ℝ ∞ f) (x v : X m) :
    HasDerivAt (f ∘ path x v) (fderiv ℝ f x v) 0 :=
  ((hf.differentiable (by simp)) x).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (hasDerivAt_pi.mpr (path_deriv x v)) (path_zero x v).symm

lemma differential (h : Cutoff θ) (R : ℝ) (w x v : X m) :
    let b := fderiv ℝ (a θ R) x v
    fderiv ℝ (F θ R w) x v =
      ((fun i => if i = 0 then v 0 - (2*v 0*a θ R x + 2*x 0*b) else v i),
       fun i => if i = 0 then b else
        w i * ((v 0*x i + x 0*v i)*a θ R x + x 0*x i*b)) := by
  have da := along (smoothA h R) x v
  apply (along (smoothF h R w) x v).unique
  apply HasDerivAt.prodMk
  · apply hasDerivAt_pi.mpr
    intro i
    by_cases hi : i = 0
    · simpa [Function.comp_def, F, hi] using!
        (path_deriv x v 0).sub (((path_deriv x v 0).const_mul 2).mul da)
    · simpa [F, hi] using path_deriv x v i
  · apply hasDerivAt_pi.mpr
    intro i
    by_cases hi : i = 0
    · simpa [Function.comp_def, F, hi] using da
    · simpa [Function.comp_def, F, hi] using
        ((((path_deriv x v 0).mul (path_deriv x v i)).mul da).const_mul (w i))

lemma denom_deriv (t : ℝ) (v : X m) :
    HasDerivAt (denom ∘ path (axis m t) v) (2*t*v 0) 0 := by
  have hd (i : Fin m) (_ : i ∈ Finset.univ) :
      HasDerivAt (fun s => 1 + path (axis m t) v s i ^ 2) (2*axis m t i*v i) 0 := by
    simpa using (((path_deriv (axis m t) v i).pow 2).const_add 1)
  have he := HasDerivAt.fun_finsetProd hd
  simp only [path_zero, smul_eq_mul] at he
  rw [Finset.sum_eq_single 0] at he
  · have hp : (∏ j ∈ Finset.univ.erase (0 : Fin m), (1 + axis m t j ^ 2)) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      simp [axis, (Finset.mem_erase.mp hj).1]
    rw [hp, one_mul, axis_zero] at he
    exact he
  · intro i _ hi
    simp [axis, hi]
  · simp

lemma a_deriv (h : Cutoff θ) (hr : 2 < R) (t : ℝ) (ht : t^2 = 1) (v : X m) :
    fderiv ℝ (a θ R) (axis m t) v = -t/2*v 0 := by
  apply (along (smoothA h R) (axis m t) v).unique
  have hp : 0 < R^2 := by nlinarith
  have hc := smoothRadius.continuous.continuousAt.comp
    (show ContinuousAt (path (axis m t) v) 0 from
      (hasDerivAt_pi.mpr (path_deriv (axis m t) v)).continuousAt)
  have hn : ∀ᶠ s in 𝓝 (0:ℝ), radiusSq (path (axis m t) v s) < R^2 :=
    hc.eventually (gt_mem_nhds (by simp only [Function.comp_apply, path_zero, radius_axis, ht]; nlinarith))
  have hd := (hasDerivAt_const (0:ℝ) (1:ℝ)).div (denom_deriv t v)
    (denom_pos _).ne'
  simp only [Function.comp_apply, path_zero, denom_axis, ht] at hd
  convert hd.congr_of_eventuallyEq (f₁ := a θ R ∘ path (axis m t) v) (by
    filter_upwards [hn] with s hs
    simp only [Function.comp_apply, Pi.div_apply, a]
    rw [h.inner (radiusSq (path (axis m t) v s) / R^2) ⟨div_nonneg (by unfold radiusSq; exact Finset.sum_nonneg fun _ _ => sq_nonneg _) hp.le,
      (div_le_iff₀ hp).mpr (by simpa using hs.le)⟩]) using 1
  ring

lemma graph (h : Cutoff θ) (hr : 2 < R) (w : X m) (t : ℝ) (ht : t^2 = 1) (v : X m) :
    fderiv ℝ (F θ R w) (axis m t) v =
    (v, fun i => if i = 0 then -t/2*v 0 else w i*t/2*v i) := by
  rw [differential h]
  simp only [a_deriv h hr t ht, (axis_half h hr t).mpr ht, axis_zero]
  ext i <;> by_cases hi : i = 0 <;> simp [hi, axis] <;>
    ring_nf
  simp [ht]

lemma immersion (h : Cutoff θ) (hr : 2 < R) (hw : ∀ i, w i ≠ 0) (x : X m) :
    Function.Injective (fderiv ℝ (F θ R w) x) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have he := hv
  rw [differential h] at he
  have hb : fderiv ℝ (a θ R) x v = 0 := by
    simpa using congrFun (congrArg Prod.snd he) 0
  have hz (i) (hi : i ≠ 0) : v i = 0 := by
    simpa [hi] using congrFun (congrArg Prod.fst he) i
  by_cases ht : v 0 = 0
  · ext i
    by_cases hi : i = 0 <;> simp [hi, ht, hz]
  have ha : a θ R x = 1/2 := by
    have ef := congrFun (congrArg Prod.fst he) 0
    simp [hb] at ef
    apply mul_left_cancel₀ ht
    linarith
  have hx (i) (hi : i ≠ 0) : x i = 0 := by
    have es := congrFun (congrArg Prod.snd he) i
    simpa [hi, hb, hz i hi, ha, hw i, ht] using es
  rcases classify h hr ha hx with rfl|rfl
  · rw [graph h hr w 1 (by norm_num)] at hv
    exact congrArg Prod.fst hv
  · rw [graph h hr w (-1) (by norm_num)] at hv
    exact congrArg Prod.fst hv

open Matrix
def slope (w : X m) (t : ℝ) : X m := fun i => if i = 0 then -t/2 else w i*t/2

lemma frame_graph (h : Cutoff θ) (hr : 2 < R) (w : X m) (t : ℝ) (ht : t^2 = 1) :
    frame (F θ R w) (axis m t) =
      Matrix.of (Sum.elim (1 : Matrix (Fin m) (Fin m) ℝ) (diagonal (slope w t))) := by
  ext i j
  cases i with
  | inl i => simp [Sum.elim, frame, graph h hr w t ht, Pi.single_apply, Matrix.one_apply]
  | inr i =>
    by_cases hi : i = 0 <;> by_cases hij : i = j <;>
      simp [Sum.elim, frame, graph h hr w t ht, Pi.single_apply, diagonal_apply, slope, hi, hij]
    simp_all

lemma crossing_det (h : Cutoff θ) (hr : 2 < R) (w : X m) :
    (joinFrames (frame (F θ R w) (axis m 1)) (frame (F θ R w) (axis m (-1)))).det =
      ∏ i, if i = 0 then 1 else -w i := by
  rw [frame_graph h hr w 1 (by norm_num), frame_graph h hr w (-1) (by norm_num)]
  let I : Matrix (Fin m) (Fin m) ℝ := 1
  have he : joinFrames (Matrix.of (Sum.elim I (diagonal (slope w 1))))
      (Matrix.of (Sum.elim I (diagonal (slope w (-1))))) =
      fromBlocks I I (diagonal (slope w 1)) (diagonal (slope w (-1))) := by
    ext i j
    cases i <;> cases j <;> rfl
  rw [he]
  unfold I
  rw [det_fromBlocks_one₁₁, Matrix.mul_one, diagonal_sub, det_diagonal]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i = 0 <;> simp [slope, hi] <;> ring

lemma model_of_ne (h : Cutoff θ) (hr : 2 < R) (hw : ∀ i, w i ≠ 0) :
    model θ R w := by
  refine ⟨smoothF h R w, ?_, immersion h hr hw, double h hr hw, graph h hr w, ?_⟩
  · intro x hx
    have ha : a θ R x = 0 := by
      rw [a, h.outer _ ((le_div_iff₀ (by nlinarith : 0 < R^2)).mpr hx), zero_div]
    ext i <;> by_cases hi : i = 0 <;> simp [F, ha, hi]
  · rw [crossing_det h hr]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by split <;> simp [hw]

theorem kink : kinkType := by
  intro m _ _ θ h R hr
  refine ⟨model_of_ne h hr (fun i => by simp), ?_⟩
  intro j hj
  refine ⟨model_of_ne h hr (fun i => by unfold reflect; split <;> norm_num), ?_⟩
  unfold crossing orderedSign
  rw [crossing_det h hr, crossing_det h hr, ← Real.sign_neg]
  congr 1
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun i => if i = 0 then 1 else -(1 : X m) i)
      (Finset.mem_univ j)]
  have he : (∏ i ∈ Finset.univ.erase j, if i = 0 then 1 else -reflect j i) =
      ∏ i ∈ Finset.univ.erase j, if i = 0 then 1 else -(1 : X m) i := by
    apply Finset.prod_congr rfl
    intro i hi
    simp [reflect, (Finset.mem_erase.mp hi).1]
  rw [he]
  simp [hj, reflect]
end JointTopology.Kink
