import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GReverseShear
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPolarTranslatedSections
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GEllipsoids
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Pointwise RealInnerProductSpace
namespace A056.Geometry
open private Bisected.top_pos from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GBisectedPolar
namespace Reverse
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private def rad (c q : ℝ) := Real.sqrt (q^2-c^2)

-- The midpoint error has zero first derivative at the diagonal.
private lemma rigid (f : ℝ → V) {c l : ℝ} (hc : 0 ≤ c) (hl : c ≤ l)
    (h : ∀ p > l, ∀ q > l, ‖f p - f q‖ ≤ |2 * rad c ((p+q)/2) - rad c p - rad c q|)
    {a b : ℝ} (ha : l < a) (hb : l < b) : f a = f b := by
  have hd (x : ℝ) (hx : x ∈ Ioi l) : HasDerivAt f 0 x := by
    have lt : c < x := hl.trans_lt hx
    have r : DifferentiableAt ℝ (rad c) x := by
      unfold rad
      exact (((hasDerivAt_id' x).pow 2).sub_const (c^2) |>.sqrt
        (by dsimp; nlinarith)).differentiableAt
    let g := fun y => 2 * rad c ((y+x)/2) - rad c y - rad c x
    have mid := ((hasDerivAt_id' x).add_const x).div_const 2
    have dr : HasDerivAt (rad c) (deriv (rad c) x) ((x+x)/2) := by
      rw [show (x+x)/2 = x by ring]; exact r.hasDerivAt
    have dg : HasDerivAt g 0 x := by
      have hh := (((dr.comp x mid).const_mul 2).sub r.hasDerivAt).sub_const (rad c x)
      convert hh using 1
      · rfl
      ring
    have small := dg.isLittleO
    have gx : g x = 0 := by dsimp [g]; rw [show (x+x)/2 = x by ring]; ring
    simp only [gx,smul_zero,sub_zero] at small
    rw [hasDerivAt_iff_isLittleO]
    simp only [smul_zero,sub_zero]
    refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.IsBigO.of_bound 1 ?_) small
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [one_mul, Real.norm_eq_abs]
    exact h y hy x hx
  apply (convex_Ioi l).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt) _ ha hb
  intro x hx
  rw [fderivWithin_of_isOpen isOpen_Ioi hx,(hd x hx).hasFDerivAt.fderiv]
  ext
  simp

-- Reflection preserves the pulled-back norm, eliminating the mixed term.
private lemma block (T : V ≃ₗ[ℝ] V) (u : V) (D : Set V)
    (mem : ∀ x, x ∈ D ↔ ‖T x‖ ≤ 1)
    (ref : (ℝ ∙ u)ᗮ.reflection '' D = D) (x : (ℝ ∙ u)ᗮ) :
    ‖T (u + x.val)‖ ^ 2 = ‖T u‖ ^ 2 + ‖T x.val‖ ^ 2 := by
  let R := (ℝ ∙ u)ᗮ.reflection
  have le (y : V) : ‖T (R y)‖ ≤ ‖T y‖ := by
    by_cases hy : y = 0
    · simp [hy]
    have hp : 0 < ‖T y‖ := norm_pos_iff.mpr (by simpa)
    have m : ‖T y‖⁻¹ • y ∈ D := (mem _).mpr (by
      rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne'])
    have k := (mem (R (‖T y‖⁻¹ • y))).mp (ref ▸ (show R (‖T y‖⁻¹ • y) ∈ R '' D from ⟨_,m,rfl⟩))
    rw [map_smul,map_smul,norm_smul,Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hp,mul_one] at k
    exact k
  have e := le_antisymm (le (u+x.val)) (by simpa [R] using le (R (u+x.val)))
  have er : R (u+x.val) = -(u-x.val) := by
    rw [map_add, Submodule.reflection_orthogonalComplement_singleton_eq_neg,
      Submodule.reflection_mem_subspace_eq_self x.property]
    abel
  rw [er,map_neg,norm_neg,map_sub,map_add] at e
  have k := congrArg (fun t : ℝ => t^2) e
  rw [norm_sub_sq_real,norm_add_sq_real] at k
  rw [map_add,norm_add_sq_real]
  linarith

private lemma displacement {W : Type} [AddCommGroup W] [Module ℝ W]
    (F : W →ₗ[ℝ] V) (d : W) (r s t : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (inc : ∀ x y : W, ‖F x‖ ≤ r → ‖F y‖ ≤ s →
      ‖F (d+x-y)‖ ≤ 2*t) : ‖F d‖ ≤ |2*t-r-s| := by
  by_cases h : F d = 0
  · simp [h]
  have hp := norm_pos_iff.mpr h
  let e := ‖F d‖⁻¹ • d
  have en : ‖F e‖ = 1 := by
    simp only [e,map_smul,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖F d‖⁻¹),
      inv_mul_cancel₀ hp.ne']
  have k := inc (r • e) (-(s • e)) (by simp [norm_smul,en,abs_of_nonneg hr])
    (by simp [norm_smul,en,abs_of_nonneg hs])
  have eq : d + r • e - -(s • e) = (‖F d‖ + r + s) • e := by
    rw [add_smul,add_smul,sub_neg_eq_add]
    simp only [e,smul_inv_smul₀ hp.ne']
  rw [eq,map_smul,norm_smul,en,mul_one,Real.norm_of_nonneg (by positivity)] at k
  exact le_trans (by linarith : ‖F d‖ ≤ 2*t-r-s) (le_abs_self _)

private lemma slice_ball {u : V} {D : Set V} (T : V ≃ₗ[ℝ] V)
    (mem : ∀ x, x ∈ D ↔ ‖T x‖ ≤ 1)
    (ref : (ℝ ∙ u)ᗮ.reflection '' D = D)
    {q : ℝ} (hq : ‖T u‖ < q) (x : (ℝ ∙ u)ᗮ) :
    q⁻¹ • (u+x.val) ∈ D ↔ ‖T x.val‖ ≤ rad ‖T u‖ q := by
  have qp := (norm_nonneg _).trans_lt hq
  rw [mem,map_smul,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ qp,mul_one,
    rad, Real.le_sqrt (norm_nonneg _) (by nlinarith [norm_nonneg (T u)])]
  have e := block T u D mem ref x
  constructor <;> intro h <;> nlinarith [norm_nonneg (T (u+x.val))]

-- Reciprocal heights turn the harmonic mean into an arithmetic mean.
private lemma scaled {u : V} {C D : Set V}
    (neg : ∀ x ∈ C, -x ∈ C)
    (inc : ∀ a b : ℝ, 0 < a → 0 < b → ∀ x y : (ℝ ∙ u)ᗮ,
      x.val + a • u ∈ C → y.val + (-b) • u ∈ C →
      (b/(a+b)) • x.val + (a/(a+b)) • y.val + (2*a*b/(a+b)) • u ∈ D)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (x y : (ℝ ∙ u)ᗮ)
    (hx : p⁻¹ • (u+x.val) ∈ C) (hy : q⁻¹ • (u+y.val) ∈ C) :
    ((p+q)/2)⁻¹ • (u+((2:ℝ)⁻¹ • (x-y) : (ℝ ∙ u)ᗮ).val) ∈ D := by
  have k := inc p⁻¹ q⁻¹ (by positivity) (by positivity) (p⁻¹ • x) (-(q⁻¹ • y))
    (by rw [Submodule.coe_smul_of_tower,add_comm,← smul_add]; exact hx)
    (by rw [Submodule.coe_neg,Submodule.coe_smul_of_tower,neg_smul,← neg_add,add_comm,← smul_add]
        exact neg _ hy)
  simp only [Submodule.coe_neg,Submodule.coe_smul_of_tower,smul_neg,smul_smul] at k
  rw [show q⁻¹/(p⁻¹+q⁻¹)*p⁻¹ = (p+q)⁻¹ by field_simp; ring,
      show p⁻¹/(p⁻¹+q⁻¹)*q⁻¹ = (p+q)⁻¹ by field_simp; ring,
      show 2*p⁻¹*q⁻¹/(p⁻¹+q⁻¹) = 2*(p+q)⁻¹ by field_simp; ring] at k
  rw [Submodule.coe_smul_of_tower,Submodule.coe_sub,inv_div]
  convert k using 1
  simp only [div_eq_mul_inv]
  module

private lemma shifts {u : V} {C D : Set V} (T : V ≃ₗ[ℝ] V)
    (mem : ∀ x, x ∈ D ↔ ‖T x‖ ≤ 1)
    (ref : (ℝ ∙ u)ᗮ.reflection '' D = D)
    {H : ℝ} (hp : 0 < H) (bound : ‖T u‖ ≤ H⁻¹)
    (tr : ∀ a ∈ Ioo 0 H, ∃ w : (ℝ ∙ u)ᗮ, {x : (ℝ ∙ u)ᗮ | a • u + x.val ∈ C} =
      (fun x => w+x) '' {x : (ℝ ∙ u)ᗮ | a • u + x.val ∈ D})
    (neg : ∀ x ∈ C, -x ∈ C)
    (inc : ∀ a b : ℝ, 0 < a → 0 < b → ∀ x y : (ℝ ∙ u)ᗮ,
      x.val + a • u ∈ C → y.val + (-b) • u ∈ C →
      (b/(a+b)) • x.val + (a/(a+b)) • y.val + (2*a*b/(a+b)) • u ∈ D) :
    ∃ w : (ℝ ∙ u)ᗮ, ∀ a ∈ Ioo 0 H, ∀ x : (ℝ ∙ u)ᗮ,
      a • u + x.val ∈ D ↔ a • u + (a • w + x).val ∈ C := by
  choose! w hw using tr
  let F := T.toLinearMap.comp (ℝ ∙ u)ᗮ.subtype
  let f := fun q : ℝ => q • w q⁻¹
  have lift (q : ℝ) (hq : H⁻¹ < q) (x : (ℝ ∙ u)ᗮ) (hx : ‖F x‖ ≤ rad ‖T u‖ q) :
      q⁻¹ • (u+(f q + x).val) ∈ C := by
    have qp := (inv_pos.mpr hp).trans hq
    have ha : q⁻¹ ∈ Ioo 0 H :=
      ⟨inv_pos.mpr qp, by simpa using (one_div_lt_one_div_of_lt (inv_pos.mpr hp) hq)⟩
    have m := (slice_ball T mem ref (bound.trans_lt hq) x).mpr hx
    rw [smul_add] at m ⊢
    rw [← Submodule.coe_smul_of_tower]
    change _ ∈ {z : (ℝ ∙ u)ᗮ | q⁻¹ • u + z.val ∈ C}
    rw [hw _ ha]
    exact ⟨q⁻¹ • x,by simpa only [mem_ofPred_eq,Submodule.coe_smul_of_tower] using m,
      by simp [f,smul_add,inv_smul_smul₀ qp.ne']⟩
  have diff (p : ℝ) (h₁ : H⁻¹ < p) (q : ℝ) (h₂ : H⁻¹ < q) :
      ‖F (f p) - F (f q)‖ ≤ |2 * rad ‖T u‖ ((p+q)/2) - rad ‖T u‖ p - rad ‖T u‖ q| := by
    rw [← map_sub]
    apply displacement F _ _ _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    intro x y hx hy
    have k := scaled neg inc ((inv_pos.mpr hp).trans h₁) ((inv_pos.mpr hp).trans h₂)
      _ _ (lift p h₁ x hx) (lift q h₂ y hy)
    have s := (slice_ball T mem ref (show ‖T u‖ < (p+q)/2 by linarith) _).mp k
    rw [show f p + x - (f q + y) = f p - f q + x - y by abel] at s
    change ‖F ((2:ℝ)⁻¹ • _)‖ ≤ _ at s
    rw [map_smul,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹)] at s
    linarith
  refine ⟨f (H⁻¹+1), ?_⟩
  intro a ha x
  have ap := ha.1
  have al : H⁻¹ < a⁻¹ := by simpa [one_div] using one_div_lt_one_div_of_lt ap ha.2
  have k := rigid (fun q => F (f q)) (norm_nonneg _) bound diff (by linarith : H⁻¹ < H⁻¹+1) al
  have eq : f (H⁻¹+1) = f a⁻¹ := Subtype.ext (T.injective k)
  rw [eq,show a • f a⁻¹ = w a by simp [f,smul_inv_smul₀ ap.ne']]
  change _ ↔ w a + x ∈ {z : (ℝ ∙ u)ᗮ | a • u + z.val ∈ C}
  rw [hw _ ha, (add_right_injective (w a)).mem_set_image]
  rfl

-- Approximate each point of nonnegative height along a segment to a fixed intermediate slice.
private lemma extend {u : V} {H : ℝ} {A B : Set V}
    (cv : Convex ℝ A) (cl : IsClosed B)
    (na : ∀ x ∈ A, -x ∈ A) (nb : ∀ x ∈ B, -x ∈ B)
    (top : ∀ x ∈ A, ⟪u,x⟫ ≤ H)
    {y : V} (hy : y ∈ A) (iy : ⟪u,y⟫ ∈ Ioo 0 H)
    (inc : ∀ z : V, ⟪u,z⟫ ∈ Ioo 0 H → z ∈ A → z ∈ B) : A ⊆ B := by
  have aux (x : V) (hx : x ∈ A) (xp : 0 ≤ ⟪u,x⟫) : x ∈ B := by
    apply (closure_minimal (s := openSegment ℝ x y) _ cl)
      (segment_subset_closure_openSegment (left_mem_segment ℝ x y))
    rintro _ ⟨a,b,ha,hb,e,rfl⟩
    apply inc _ _ (cv hx hy ha.le hb.le e)
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    exact ⟨add_pos_of_nonneg_of_pos (mul_nonneg ha.le xp) (mul_pos hb iy.1),
      (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (top x hx) ha.le)
        (mul_lt_mul_of_pos_left iy.2 hb)).trans_eq (by rw [← add_mul,e,one_mul])⟩
  intro x hx
  rcases le_total 0 ⟪u,x⟫ with h | h
  · exact aux _ hx h
  · simpa using nb _ (aux _ (na _ hx) (by simpa))

private def shear (u : V) (w : (ℝ ∙ u)ᗮ) : V ≃ₗ[ℝ] V where
  toFun x := x + ⟪u,x⟫ • w.val
  invFun x := x - ⟪u,x⟫ • w.val
  map_add' x y := by rw [inner_add_right,add_smul]; abel
  map_smul' a x := by simp [real_inner_smul_right,smul_add,smul_smul]
  left_inv x := by
    simp [inner_add_right,real_inner_smul_right,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property]
  right_inv x := by
    simp [inner_sub_right,real_inner_smul_right,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property]

variable [FiniteDimensional ℝ V]

private lemma recover {u : V} (hu : ‖u‖ = 1) {C D : Set V}
    (cc : IsClosed C) (cv : Convex ℝ C) (dc : IsClosed D) (dv : Convex ℝ D)
    (nc : ∀ x ∈ C, -x ∈ C) (nd : ∀ x ∈ D, -x ∈ D)
    {H : ℝ} (hp : 0 < H) (tc : ∀ x ∈ C, ⟪u,x⟫ ≤ H) (td : ∀ x ∈ D, ⟪u,x⟫ ≤ H)
    (mid : (H/2) • u ∈ D)
    (w : (ℝ ∙ u)ᗮ) (h : ∀ a ∈ Ioo 0 H, ∀ x : (ℝ ∙ u)ᗮ,
      a • u + x.val ∈ D ↔ a • u + (a • w + x).val ∈ C) :
    C = shear u w '' D := by
  let S := shear u w
  let A := S ⁻¹' C
  have keep (x : V) : ⟪u,S x⟫ = ⟪u,x⟫ := by
    change ⟪u,x + ⟪u,x⟫ • w.val⟫ = _
    simp [inner_add_right,real_inner_smul_right,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property]
  have eq (z : V) (hz : ⟪u,z⟫ ∈ Ioo 0 H) : z ∈ D ↔ z ∈ A := by
    let x : (ℝ ∙ u)ᗮ := ⟨z - ⟪u,z⟫ • u,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (by
        simp [inner_sub_right,real_inner_smul_right,hu])⟩
    have k := h _ hz x
    rw [show ⟪u,z⟫ • u + x.val = z by dsimp [x]; abel,
        show ⟪u,z⟫ • u + (⟪u,z⟫ • w + x).val = S z by
          rw [Submodule.coe_add,Submodule.coe_smul_of_tower]
          change _ + (_ + (z - _)) = z + ⟪u,z⟫ • w.val
          abel] at k
    exact k
  have ia : ⟪u,(H/2) • u⟫ ∈ Ioo 0 H := by
    simp only [real_inner_smul_right,real_inner_self_eq_norm_sq,hu,one_pow,mul_one]
    constructor <;> linarith
  have na (x : V) (hx : x ∈ A) : -x ∈ A := by
    change S (-x) ∈ C
    rw [map_neg]
    exact nc _ hx
  have ta (x : V) (hx : x ∈ A) : ⟪u,x⟫ ≤ H := (keep x).symm.trans_le (tc _ hx)
  have ad : A = D := Subset.antisymm
    (extend (cv.linear_preimage S.toLinearMap) dc na nd ta ((eq _ ia).mp mid) ia
      (fun z hz => (eq z hz).mpr))
    (extend dv (cc.preimage S.toContinuousLinearEquiv.continuous) nd na td mid ia
      (fun z hz => (eq z hz).mp))
  rw [← ad]
  exact (image_preimage_eq C S.surjective).symm
end Reverse

open Reverse in
theorem reverseShear : ReverseShearSpec := by
  intro n hn K C hi hs symm u hu D prod ell
  letI : NeZero n := ⟨by omega⟩
  have h0 := (santaloPoint_minimum K hi).1
  rw [hs] at h0
  have neg (x : E n) : -x ∈ C ↔ x ∈ C := by
    change x ∈ -C ↔ x ∈ C
    rw [symm]
  have bis : volume (C ∩ {x | 0 ≤ ⟪u,x⟫}) = volume (C ∩ {x | ⟪u,x⟫ ≤ 0}) := by
    rw [← Measure.measure_neg volume (C ∩ {x | 0 ≤ ⟪u,x⟫})]
    congr 1
    ext x
    change (-x ∈ C ∧ 0 ≤ ⟪u,-x⟫) ↔ (x ∈ C ∧ ⟪u,x⟫ ≤ 0)
    simp only [neg,inner_neg_right,neg_nonneg]
  obtain ⟨m,_,uniq,z,_,_,uz,L,e,_,_,ref,_,_,rig⟩ := polarStep hn K hi hs u hu
  have em := uniq 0 bis
  subst m
  have ez := uz 0 ⟨h0,inner_zero_right _⟩
    (((santaloPoint_minimum K hi).2 0 h0).mpr hs.symm |>.inter _)
  subst z
  simp only [sub_zero,image_id'] at e
  change (L : Set (E n)) = D at e
  have top : bodySupport K u = bodySupport L u := (rig (by rw [e]; exact prod)).2.2.2.1
  rw [e] at ref
  let H := bodySupport K u
  have hp : 0 < H := Bisected.top_pos K h0 u hu
  obtain ⟨U,hU⟩ := ell
  let T := U.symm
  have mem (x : E n) : x ∈ D ↔ ‖T x‖ ≤ 1 := by
    rw [hU]
    change x ∈ U '' Metric.closedBall 0 1 ↔ _
    rw [← U.apply_symm_apply x, U.injective.mem_set_image, U.apply_symm_apply,
      Metric.mem_closedBall,dist_zero_right]
  have nd (x : E n) (hx : x ∈ D) : -x ∈ D := (mem _).mpr (by
    rw [map_neg,norm_neg]; exact (mem _).mp hx)
  have dv : Convex ℝ D := e ▸ L.convex
  have dc : IsClosed D := e ▸ L.isClosed
  have bound : ‖T u‖ ≤ H⁻¹ := by
    obtain ⟨x,hx,ex⟩ := (support_max L u).1
    rw [e] at hx
    change ⟪x,u⟫ = _ at ex
    have ex' : ⟪u,x⟫ = H := (real_inner_comm _ _).trans (ex.trans top.symm)
    let y : (ℝ ∙ u)ᗮ := ⟨x-H • u, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      (by simp [inner_sub_right,real_inner_smul_right,hu,ex'])⟩
    let R := (ℝ ∙ u)ᗮ.reflection
    have ry : R x = y.val - H • u := by
      calc
        R x = R (y.val + H • u) := by simp [y]
        _ = _ := by
          rw [map_add,Submodule.reflection_mem_subspace_eq_self y.property,map_smul,
            Submodule.reflection_orthogonalComplement_singleton_eq_neg,smul_neg,sub_eq_add_neg]
    have rx : R x ∈ D := by rw [← ref]; exact ⟨_,hx,rfl⟩
    have m := dv hx (nd _ rx) (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    rw [ry,show (1/2:ℝ) • x + (1/2:ℝ) • -(y.val - H • u) = H • u by dsimp [y]; module,
      mem,map_smul,norm_smul,Real.norm_of_nonneg hp.le] at m
    rw [← one_div,le_div_iff₀ hp,mul_comm]
    exact m
  have mid : (H/2) • u ∈ D := by
    rw [mem,map_smul,norm_smul,Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_right (by linarith : H/2 ≤ H) (norm_nonneg _)).trans
      ((mul_le_mul_of_nonneg_left bound hp.le).trans_eq (mul_inv_cancel₀ hp.ne'))
  obtain ⟨_,_,pv,pc,pz,pa⟩ := diamondPolar_body K.isCompact K.convex h0
  have inc := GSteinerSymmetry.harmonic u hu _ pc pv pz
  rw [pa] at inc
  have nc := fun x => (neg x).mpr
  obtain ⟨w,hw⟩ := shifts T mem ref hp bound (polarTranslatedSections hn K hi hs symm u hu prod) nc inc
  have tc (x : E n) (hx : x ∈ C) : ⟪u,x⟫ ≤ H := by
    rw [real_inner_comm]; exact inner_le_bodySupport (K := K) hx u
  have td (x : E n) (hx : x ∈ D) : ⟪u,x⟫ ≤ H := by
    rw [← e] at hx
    rw [real_inner_comm]; exact (inner_le_bodySupport (K := L) hx u).trans_eq top.symm
  refine ⟨U.trans (shear u w), ?_⟩
  rw [show C = (K : Set (E n)) from rfl,recover hu K.isClosed K.convex dc dv nc nd hp tc td mid w hw,hU,image_image]
  rfl

end A056.Geometry
