import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C05_SCHOENBERG
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.Greville
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.IntervalModulus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

noncomputable section
namespace JointExpansions.AN13
open Set GrevilleSpec GrevilleProof SchoenbergSpec
namespace LocalError
variable {d : KnotData}

private theorem contExt (f : CSpace d) : Continuous (SchoenbergSpec.extend f) :=
  f.continuous.comp continuous_projIcc

private theorem ratio {a b x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hne : x ≠ y) {F G : ℝ → ℝ} (D E : ℝ → ℝ)
    (hf : Continuous F) (hg : Continuous G)
    (df : ∀ t ∈ Ioo a b, HasDerivAt F (D t) t)
    (dg : ∀ t ∈ Ioo a b, HasDerivAt G (E t) t) :
    ∃ c ∈ Icc a b, c ≠ x ∧ |c-x| ≤ |y-x| ∧
      (G y - G x) * D c = (F y - F x) * E c := by
  have ordered {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (h : u < v) :=
    exists_ratio_hasDerivAt_eq_ratio_slope F D h hf.continuousOn
      (fun t ht => df t ⟨hu.1.trans_lt ht.1, ht.2.trans_le hv.2⟩)
      G E hg.continuousOn (fun t ht => dg t ⟨hu.1.trans_lt ht.1, ht.2.trans_le hv.2⟩)
  rcases hne.lt_or_gt with h|h
  · obtain ⟨c,⟨l,r⟩,e⟩ := ordered hx hy h
    refine ⟨c,⟨hx.1.trans l.le,r.le.trans hy.2⟩,l.ne',?_,e⟩
    rw [abs_of_pos (sub_pos.mpr l), abs_of_pos (sub_pos.mpr h)]
    linarith
  · obtain ⟨c,⟨l,r⟩,e⟩ := ordered hy hx h
    refine ⟨c,⟨hy.1.trans l.le,r.le.trans hx.2⟩,r.ne,?_,by linarith⟩
    rw [abs_of_neg (sub_neg.mpr r), abs_of_neg (sub_neg.mpr h)]
    linarith

local notation "extF" => SchoenbergSpec.extend

private theorem slopeSample {f v : CSpace d} (h : derivativeOn f v)
    {x y : ℝ} (hx : x ∈ Icc d.a d.b) (hy : y ∈ Icc d.a d.b) (hne : x ≠ y) :
    ∃ c ∈ Icc d.a d.b, |c-x| ≤ |y-x| ∧
      extF f y - extF f x = (y-x) * extF v c := by
  obtain ⟨c,hc,_,hc',e⟩ := ratio hx hy hne (extF v) (fun _ => 1)
    (contExt f) continuous_id h (fun t _ => hasDerivAt_id t)
  exact ⟨c,hc,hc',by simpa using e.symm⟩

private theorem quadratic {f v w : CSpace d} (h : derivativeOn f v) (k : derivativeOn v w)
    {x y δ : ℝ} (hx : x ∈ Icc d.a d.b) (hy : y ∈ Icc d.a d.b) (hd : |y-x| ≤ δ) :
    |extF f y - (extF v x * y + (extF f x - extF v x * x))| ≤ δ^2 * ‖w‖ / 2 := by
  by_cases e : x = y
  · subst y
    rw [show extF v x * x + (extF f x - extF v x * x) = extF f x by ring, sub_self, abs_zero]
    positivity
  obtain ⟨c,hc,ne,_,eq⟩ := ratio hx hy e (fun t => extF v t - extF v x)
    (fun t => 2 * (t-x)) ((contExt f).sub (continuous_const.mul continuous_id))
    (show Continuous (fun t : ℝ => (t-x)^2) by fun_prop)
    (fun t ht => (h t ht).sub ((hasDerivAt_id' t).const_mul (extF v x) |>.congr_deriv (by simp)))
    (fun t _ => by simpa using! ((hasDerivAt_id' t).sub_const x).pow 2)
  obtain ⟨z,_,_,hz⟩ := slopeSample k hx hc ne.symm
  rw [hz] at eq
  have rem : extF f y - (extF v x * y + (extF f x - extF v x * x)) =
      (y-x)^2 * extF w z / 2 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
    dsimp at eq
    linarith
  rw [rem,abs_div,abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact mul_le_mul (by simpa using pow_le_pow_left₀ (abs_nonneg _) hd 2)
    (by rw [← Real.norm_eq_abs]; exact w.norm_coe_le_norm _) (abs_nonneg _) (sq_nonneg _)

private theorem radius (x : Icc d.a d.b) : ∃ δ, IsGreatest (lengths d x) δ := by
  let s := (Finset.range d.n).filter fun i => 0 < bspline d.knots d.p i x
  have hs : s.Nonempty := by
    by_contra h
    have z := Finset.sum_eq_zero (s := Finset.range d.n)
      (f := fun i => bspline d.knots d.p i x) (fun i hi =>
        le_antisymm (le_of_not_gt fun hi' => h ⟨i,Finset.mem_filter.mpr ⟨hi,hi'⟩⟩)
          (nonneg d hi x))
    rw [unity] at z
    exact one_ne_zero z
  let L := fun i => knot d.knots (i+d.p+1) - knot d.knots i
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image s L hs
  obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hi
  refine ⟨L i,⟨i,Finset.mem_range.mp hi,hp,rfl⟩,?_⟩
  rintro _ ⟨j,hj,hpos,rfl⟩
  exact hm j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,hpos⟩)

private theorem nearby (hp : 1 ≤ d.p) {x : Icc d.a d.b} {δ : ℝ}
    (hr : IsGreatest (lengths d x) δ) {i : ℕ} (hi : i ∈ Finset.range d.n)
    (pos : 0 < bspline d.knots d.p i x) : |g d i - ↑x| ≤ δ := by
  have c := clamped_knots d _ le_rfl
  have v := idx d hi
  have off := (bspline_basic c v).2.1 x
  have l : knot d.knots i ≤ ↑x := le_of_not_gt fun h => pos.ne' (off (.inl h))
  have r : ↑x ≤ knot d.knots (i+d.p+1) := le_of_not_gt fun h => pos.ne' (off (.inr (.inl h)))
  have h := Finset.mem_range.mp hi
  obtain ⟨u,w⟩ := avg d hp h
  unfold validIndex at v
  have a := (c.mono (show i ≤ i+1 by omega) (by omega)).trans u
  have b := w.trans (c.mono (by omega) v)
  refine le_trans ?_ (hr.2 ⟨i,h,pos,rfl⟩)
  rw [abs_le]
  constructor <;> linarith

private theorem average (hp : 1 ≤ d.p) {x : Icc d.a d.b} {δ : ℝ}
    (hr : IsGreatest (lengths d x) δ) (f : CSpace d) (m R : ℝ)
    (bound : ∀ y ∈ Icc d.a d.b, |y-↑x| ≤ δ →
      |extF f y - (m*y + (f x - m*↑x))| ≤ R) :
    |q d f x - f x| ≤ R := by
  let A : CSpace d := ⟨fun y => m * ↑y + (f x - m*↑x), by fun_prop⟩
  have ha : q d A x = f x := by
    rw [affine d hp m (f x - m*↑x) A (fun _ => rfl)]
    change m * ↑x + (f x - m*↑x) = f x
    ring
  rw [← ha, ← Real.norm_eq_abs]
  unfold q
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range d.n, R * bspline d.knots d.p i x := by
      apply Finset.sum_le_sum
      intro i hi
      have hn := nonneg d hi x
      rw [← sub_mul,norm_mul,Real.norm_of_nonneg hn,Real.norm_eq_abs]
      rcases hn.eq_or_lt with e|p
      · simp [← e]
      apply mul_le_mul_of_nonneg_right _ hn
      have h := inside d hp i (Finset.mem_range.mp hi)
      have H := bound _ h (nearby hp hr hi p)
      unfold SchoenbergSpec.extend at H
      rw [projIcc_of_mem _ h] at H ⊢
      exact H
    _ = R := by rw [← Finset.mul_sum,unity,mul_one]

end LocalError
open LocalError

theorem schoenberg_local_error : SchoenbergSpec.result := by
  intro d hp
  obtain ⟨_,Q,formula,pos,norm,rep⟩ := greville_properties d hp
  refine ⟨Q,formula,pos,norm,rep,?_⟩
  intro x
  obtain ⟨δ,hr⟩ := radius x
  refine ⟨δ,hr,?_⟩
  intro f
  have ex : SchoenbergSpec.extend f x = f x := by
    rw [SchoenbergSpec.extend,projIcc_of_mem _ x.property]
  simp only [formula]
  constructor
  · apply average hp hr f 0
    intro y hy hd
    have h := norm_sub_le_intervalModulus _ (contExt f).continuousOn hy x.property hd
    simpa only [Real.norm_eq_abs,ex,zero_mul,zero_add,sub_zero] using h
  intro v hv
  constructor
  · apply average hp hr f (SchoenbergSpec.extend v x)
    intro y hy hd
    rw [← ex]
    by_cases e : ↑x = y
    · subst y
      have hd' : 0 ≤ δ := (abs_nonneg _).trans hd
      rw [show SchoenbergSpec.extend v x * ↑x +
          (SchoenbergSpec.extend f x - SchoenbergSpec.extend v x * ↑x) =
          SchoenbergSpec.extend f x by ring,sub_self,abs_zero]
      exact mul_nonneg hd' (intervalModulus_nonneg _ (contExt v).continuousOn d.ab.le hd')
    obtain ⟨c,hc,dist,eq⟩ := slopeSample hv x.property hy e
    have h := norm_sub_le_intervalModulus _ (contExt v).continuousOn hc x.property (dist.trans hd)
    rw [Real.norm_eq_abs] at h
    rw [show SchoenbergSpec.extend f y - (SchoenbergSpec.extend v x * y +
        (SchoenbergSpec.extend f x - SchoenbergSpec.extend v x * ↑x)) =
        (y-↑x) * (SchoenbergSpec.extend v c - SchoenbergSpec.extend v x) by linarith,abs_mul]
    exact mul_le_mul hd h (abs_nonneg _) ((abs_nonneg _).trans hd)
  intro w hw
  apply average hp hr f (SchoenbergSpec.extend v x)
  intro y hy hd
  rw [← ex]
  exact quadratic hv hw x.property hy hd

end JointExpansions.AN13
