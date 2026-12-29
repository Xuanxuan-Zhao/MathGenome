import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTDistortion
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTIntervalComparison
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

noncomputable section
open Set Real
namespace A056.Transport.Distortion

theorem interior_separation {κ a b x y : ℝ} (hd : 0 < κ → b - a ≤ π / √κ)
    (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (hk : 0 < κ) :
    |x - y| < π / √κ := by
  apply lt_of_lt_of_le _ (hd hk)
  rw [abs_lt]
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

private def c (κ x : ℝ) :=
  if 0 < κ then cos (√κ * x) else if κ = 0 then 1 else cosh (√(-κ) * x)

private theorem ds (κ x : ℝ) : HasDerivAt (s κ) (c κ x) x := by
  unfold s Specs.A056.Transport.Distortion.s c
  by_cases hk : 0 < κ
  · simp only [ite_eq_left hk]
    simpa [mul_div_cancel_right₀ _ (sqrt_pos.2 hk).ne'] using
      (((hasDerivAt_id' x).const_mul (√κ)).sin.div_const (√κ))
  simp only [ite_eq_right hk]
  by_cases hz : κ = 0
  · simpa [hz] using hasDerivAt_id' x
  simp only [ite_eq_right hz]
  have hp : 0 < -κ := neg_pos.mpr ((le_of_not_gt hk).lt_of_ne hz)
  simpa [mul_div_cancel_right₀ _ (sqrt_pos.2 hp).ne'] using
    (((hasDerivAt_id' x).const_mul (√(-κ))).sinh.div_const (√(-κ)))

private theorem dc (κ x : ℝ) : HasDerivAt (c κ) (-κ * s κ x) x := by
  unfold s Specs.A056.Transport.Distortion.s c
  by_cases hk : 0 < κ
  · simp only [ite_eq_left hk]
    have hn := (sqrt_pos.2 hk).ne'
    convert ((hasDerivAt_id' x).const_mul (√κ)).cos using 1
    field_simp
    nlinarith [congrArg (fun a => a * sin (√κ * x)) (sq_sqrt hk.le)]
  simp only [ite_eq_right hk]
  by_cases hz : κ = 0
  · simpa [hz] using hasDerivAt_const x (1 : ℝ)
  simp only [ite_eq_right hz]
  have hp : 0 < -κ := neg_pos.mpr ((le_of_not_gt hk).lt_of_ne hz)
  have hn := (sqrt_pos.2 hp).ne'
  convert ((hasDerivAt_id' x).const_mul (√(-κ))).cosh using 1
  field_simp
  nlinarith [congrArg (fun a => a * sinh (√(-κ) * x)) (sq_sqrt hp.le)]

private theorem add_c (κ x y : ℝ) :
    s κ (x+y) = s κ x * c κ y + c κ x * s κ y := by
  unfold s Specs.A056.Transport.Distortion.s c
  split_ifs <;> simp only [mul_one, one_mul, mul_add, sin_add, sinh_add] <;> ring

theorem s_add (κ x y : ℝ) : s κ (x+y) =
    s κ x * deriv (s κ) y + deriv (s κ) x * s κ y := by
  rw [(ds κ x).deriv, (ds κ y).deriv, add_c]

theorem s_pos {κ r : ℝ} (hr : 0 < r) (hd : 0 < κ → r < π / √κ) : 0 < s κ r := by
  unfold s Specs.A056.Transport.Distortion.s
  split_ifs with hk hz
  · have hp := sqrt_pos.2 hk
    exact div_pos (sin_pos_of_pos_of_lt_pi (mul_pos hp hr)
      (by rw [mul_comm]; exact (lt_div_iff₀ hp).mp (hd hk))) hp
  · exact hr
  · have hp : 0 < √(-κ) := sqrt_pos.2 (neg_pos.mpr ((le_of_not_gt hk).lt_of_ne hz))
    exact div_pos (sinh_pos_iff.mpr (mul_pos hp hr)) hp

private theorem initial (κ : ℝ) : s κ 0 = 0 ∧ c κ 0 = 1 := by
  unfold s Specs.A056.Transport.Distortion.s c
  split_ifs <;> simp

private theorem sn {κ r z : ℝ} (hd : 0 < κ → r < π / √κ)
    (hz : z ∈ Icc 0 r) : 0 ≤ s κ z := by
  rcases hz.1.eq_or_lt with e|p
  · rw [← e, (initial κ).1]
  exact (s_pos p fun hk => hz.2.trans_lt (hd hk)).le

theorem green_nonneg {κ r z u : ℝ} (hr : 0 < r) (hd : 0 < κ → r < π / √κ)
    (hz : z ∈ Icc 0 r) (hu : u ∈ Icc 0 r) :
    0 ≤ s κ (min z u) * s κ (r - max z u) / s κ r := by
  exact div_nonneg (mul_nonneg
    (sn hd ⟨le_min hz.1 hu.1, (min_le_left _ _).trans hz.2⟩)
    (sn hd ⟨sub_nonneg.mpr (max_le hz.2 hu.2),
      sub_le_self _ (hz.1.trans (le_max_left _ _))⟩)) (s_pos hr hd).le

theorem green_jump {κ r u : ℝ} (hr : 0 < r) (hd : 0 < κ → r < π / √κ)
    (_hu : u ∈ Ioo 0 r) :
    let G := fun z => s κ (min z u) * s κ (r - max z u) / s κ r
    ∃ l d : ℝ, HasDerivWithinAt G l (Iic u) u ∧ HasDerivWithinAt G d (Ici u) u ∧
      d - l = -1 := by
  intro G
  have L := ((ds κ u).mul_const (s κ (r-u))).div_const (s κ r)
  have R := (((ds κ (r-u)).comp u ((hasDerivAt_id' u).const_sub r)).const_mul
    (s κ u)).div_const (s κ r)
  refine ⟨_, _, L.hasDerivWithinAt.congr ?_ ?_, R.hasDerivWithinAt.congr ?_ ?_, ?_⟩
  · intro z hz
    simp [G, min_eq_left (show z ≤ u from hz), max_eq_right (show z ≤ u from hz)]
  · simp [G]
  · intro z hz
    simp [G, min_eq_right (show u ≤ z from hz), max_eq_left (show u ≤ z from hz)]
  · simp [G]
  · have h := add_c κ u (r-u)
    rw [add_sub_cancel] at h
    rw [← sub_div, div_eq_iff (s_pos hr hd).ne']
    linarith

-- The derivative of the boundary term in the two integrations by parts.
private theorem boundary {κ a b x y : ℝ} {h f g : ℝ → ℝ}
    (hc : ContDiffOn ℝ 2 h (Ioo a b))
    (hi : ∀ z ∈ Ioo a b, deriv (deriv h) z + κ * h z ≤ 0)
    (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (hxy : x ≤ y)
    (df : ∀ z, HasDerivAt f (g z) z) (dg : ∀ z, HasDerivAt g (-κ * f z) z)
    (hn : ∀ z ∈ Icc x y, 0 ≤ f z) :
    deriv h y * f y - h y * g y ≤ deriv h x * f x - h x * g x := by
  let W := fun z => deriv h z * f z - h z * g z
  have sub : Icc x y ⊆ Ioo a b := fun _ hz =>
    ⟨hx.1.trans_le hz.1, hz.2.trans_lt hy.2⟩
  have hc' : ContDiffOn ℝ 1 (deriv h) (Ioo a b) :=
    hc.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have D : ∀ z ∈ Icc x y, HasDerivAt W ((deriv (deriv h) z + κ * h z) * f z) z := by
    intro z hz
    have H := (hc.differentiableOn (by norm_num) z (sub hz)).differentiableAt
      (isOpen_Ioo.mem_nhds (sub hz))
    have H' := (hc'.differentiableOn one_ne_zero z (sub hz)).differentiableAt
      (isOpen_Ioo.mem_nhds (sub hz))
    convert (H'.hasDerivAt.mul (df z)).sub (H.hasDerivAt.mul (dg z)) using 1
    ring
  have A : AntitoneOn W (Icc x y) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc x y)
    · exact fun z hz => (D z hz).continuousAt.continuousWithinAt
    · exact fun z hz => (D z (interior_subset hz)).differentiableAt.differentiableWithinAt
    · intro z hz
      have hz' := interior_subset hz
      rw [(D z hz').deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (hi z (sub hz')) (hn z hz')
  exact A (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy

private theorem ordered {κ a b : ℝ} {h : ℝ → ℝ} (hd : 0 < κ → b-a ≤ π / √κ)
    (hc : ContDiffOn ℝ 2 h (Ioo a b))
    (hi : ∀ z ∈ Ioo a b, deriv (deriv h) z + κ * h z ≤ 0)
    {x y t : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (ht : t ∈ Icc 0 1)
    (hxy : x < y) :
    sigma κ (1-t) |x-y| * h x + sigma κ t |x-y| * h y ≤ h ((1-t)*x+t*y) := by
  have hr := sub_pos.mpr hxy
  have hd' := interior_separation hd hx hy
  rw [abs_sub_comm, abs_of_pos hr] at hd' ⊢
  let z := (1-t)*x+t*y
  have e₁ : z-x = t*(y-x) := by unfold z; ring
  have e₂ : y-z = (1-t)*(y-x) := by unfold z; ring
  have xz : x ≤ z := sub_nonneg.mp (e₁.symm ▸ mul_nonneg ht.1 hr.le : 0 ≤ z-x)
  have zy : z ≤ y := sub_nonneg.mp (e₂.symm ▸ mul_nonneg (sub_nonneg.mpr ht.2) hr.le : 0 ≤ y-z)
  have hz : z ∈ Ioo a b := ⟨hx.1.trans_le xz, zy.trans_lt hy.2⟩
  have L := boundary (f := fun u => s κ (u-x)) (g := fun u => c κ (u-x))
    hc hi hx hz xz
    (fun u => by simpa [Function.comp_def] using
      (ds κ (u-x)).comp u ((hasDerivAt_id' u).sub_const x))
    (fun u => by simpa [Function.comp_def] using
      (dc κ (u-x)).comp u ((hasDerivAt_id' u).sub_const x))
    (fun u hu => sn hd' ⟨sub_nonneg.mpr hu.1, by linarith [hu.2]⟩)
  have R := boundary (f := fun u => s κ (y-u)) (g := fun u => -c κ (y-u))
    hc hi hz hy zy
    (fun u => by simpa [Function.comp_def] using
      (ds κ (y-u)).comp u ((hasDerivAt_id' u).const_sub y))
    (fun u => by simpa [Function.comp_def] using!
      ((dc κ (y-u)).comp u ((hasDerivAt_id' u).const_sub y)).neg)
    (fun u hu => sn hd' ⟨sub_nonneg.mpr hu.2, by linarith [hu.1]⟩)
  simp only [sub_self, (initial κ).1, (initial κ).2, mul_zero, mul_one, mul_neg,
    zero_sub, sub_neg_eq_add] at L R
  have L' := mul_le_mul_of_nonneg_right L (sn hd' (z := y-z) ⟨sub_nonneg.mpr zy, by linarith⟩)
  have R' := mul_le_mul_of_nonneg_right R (sn hd' (z := z-x) ⟨sub_nonneg.mpr xz, by linarith⟩)
  have E := add_c κ (z-x) (y-z)
  rw [show z-x+(y-z) = y-x by ring] at E
  have ratio (q : ℝ) : sigma κ q (y-x) = s κ (q*(y-x)) / s κ (y-x) :=
    ite_eq_right hr.ne'
  rw [ratio, ratio, ← e₁, ← e₂, div_mul_eq_mul_div, div_mul_eq_mul_div,
    ← add_div, div_le_iff₀ (s_pos hr hd'), E]
  change _ ≤ h z * _
  linarith only [L', R']

theorem interval_comparison {κ a b : ℝ} {h : ℝ → ℝ} (hd : 0 < κ → b-a ≤ π / √κ)
    (hc : ContDiffOn ℝ 2 h (Ioo a b))
    (hi : ∀ z ∈ Ioo a b, deriv (deriv h) z + κ * h z ≤ 0)
    {x y t : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (ht : t ∈ Icc 0 1) :
    sigma κ (1-t) |x-y| * h x + sigma κ t |x-y| * h y ≤ h ((1-t)*x+t*y) := by
  rcases lt_trichotomy x y with hxy|e|hyx
  · exact ordered hd hc hi hx hy ht hxy
  · subst y
    rw [sub_self, abs_zero, sigma_zero, sigma_zero, ← add_mul, ← add_mul,
        sub_add_cancel, one_mul, one_mul]
  · have ht' : 1-t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
    have H := ordered hd hc hi hy hx ht' hyx
    rw [sub_sub_cancel, abs_sub_comm, add_comm, add_comm (t*y)] at H
    exact H

end A056.Transport.Distortion
