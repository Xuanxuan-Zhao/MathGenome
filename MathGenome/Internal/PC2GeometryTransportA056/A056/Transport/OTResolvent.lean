import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTResolvent
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTFenchel
import Mathlib.Tactic.Module
import Mathlib.Topology.Semicontinuity.Basic

open scoped RealInnerProductSpace Topology
open Filter
namespace A056.OTPotential
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {u : V → EReal} {x y z w : V} {a b : ℝ}

private def cost (a b : ℝ) (u : V → EReal) (z w : V) : ℝ :=
  a / 2 * ‖w‖ ^ 2 + b * realPart u w - ⟪z,w⟫

private def obj (a b : ℝ) (u : V → EReal) (z w : V) : EReal :=
  quadraticPotential a b u w - (⟪z,w⟫ : EReal)

private lemma val_eq (hw : w ∈ finiteDomain u) : (realPart u w : EReal) = u w :=
  EReal.coe_toReal hw.2 hw.1

private lemma obj_eq (hw : w ∈ finiteDomain u) :
    obj a b u z w = (cost a b u z w : EReal) := by
  unfold obj quadraticPotential cost
  rw [EReal.coe_sub, EReal.coe_add, EReal.coe_mul b, val_eq hw]

private lemma obj_top (hb : 0 < b) (hw : u w = ⊤) :
    obj a b u z w = ⊤ := by
  simp only [obj, quadraticPotential, hw, EReal.coe_mul_top_of_pos hb, EReal.coe_add_top,
    EReal.top_sub_coe]

private lemma obj_lsc (h : ProperConvex u) (hc : LowerSemicontinuous u)
    (hb : 0 < b) : LowerSemicontinuous (obj a b u z) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro r
  cases r with
  | top => simp
  | bot =>
    have e : obj a b u z ⁻¹' Set.Iic ⊥ = ∅ := by
      ext w
      by_cases hw : u w = ⊤
      · simp [obj_top hb hw]
      · have hf : w ∈ finiteDomain u := ⟨h.1 _, hw⟩
        simp [obj_eq hf]
    rw [e]
    exact isClosed_empty
  | coe r =>
    let F := fun w : V => (r + ⟪z,w⟫ - a / 2 * ‖w‖ ^ 2) / b
    have H : Continuous F := by unfold F; fun_prop
    convert hc.isClosed_epigraph.preimage
      (continuous_id.prodMk (continuous_coe_real_ereal.comp H)) using 1
    ext w
    change obj a b u z w ≤ (r : EReal) ↔ u w ≤ (F w : EReal)
    by_cases hw : u w = ⊤
    · simp [obj_top hb hw, hw]
    have hf : w ∈ finiteDomain u := ⟨h.1 _, hw⟩
    rw [obj_eq hf, ← val_eq hf, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff,
      le_div_iff₀ hb]
    unfold cost
    constructor <;> intro H' <;> linarith

private lemma gap (hb : 0 < b) (hy : y ∈ subdifferential u x)
    (hw : w ∈ finiteDomain u) :
    a / 2 * ‖w-x‖ ^ 2 - ⟪z - (a • x + b • y), w-x⟫ ≤
      cost a b u z w - cost a b u z x := by
  have H := (affine_bounds hy).1 w
  rw [← val_eq hw, EReal.coe_le_coe_iff] at H
  unfold cost
  rw [norm_sub_sq_real, real_inner_comm x w, inner_sub_left, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, inner_sub_right, inner_sub_right x,
    real_inner_self_eq_norm_sq]
  linarith only [mul_le_mul_of_nonneg_left H hb.le]

private lemma exists_min [ProperSpace V] (h : ProperConvex u) (hc : LowerSemicontinuous u)
    (ha : 0 < a) (hb : 0 < b) (hy : y ∈ subdifferential u x) (z : V) :
    ∃ p ∈ finiteDomain u, ∀ w ∈ finiteDomain u, cost a b u z p ≤ cost a b u z w := by
  let R := ‖z - (a • x + b • y)‖ / (a/2)
  have hR : 0 ≤ R := by unfold R; positivity
  have hx := Metric.mem_closedBall_self (x := x) hR
  obtain ⟨p, _, hp⟩ := LowerSemicontinuousOn.exists_isMinOn ⟨x,hx⟩
    (isCompact_closedBall x R) ((obj_lsc (z := z) (a := a) h hc hb).lowerSemicontinuousOn _)
  have hx' : obj a b u z p ≤ obj a b u z x := hp hx
  have hf : p ∈ finiteDomain u := by
    refine ⟨h.1 _, fun ht => ?_⟩
    rw [obj_top hb ht, obj_eq hy.1] at hx'
    exact (EReal.coe_ne_top _) (top_unique hx')
  rw [obj_eq hf, obj_eq hy.1, EReal.coe_le_coe_iff] at hx'
  refine ⟨p,hf,fun w hw => ?_⟩
  by_cases H : w ∈ Metric.closedBall x R
  · have e : obj a b u z p ≤ obj a b u z w := hp H
    rwa [obj_eq hf, obj_eq hw, EReal.coe_le_coe_iff] at e
  rw [Metric.mem_closedBall, dist_eq_norm, not_le] at H
  have ht := mul_lt_mul_of_pos_right ((div_lt_iff₀ (half_pos ha)).mp H) (hR.trans_lt H)
  apply hx'.trans
  linarith only [gap (a := a) (z := z) hb hy hw, ht,
    real_inner_le_norm (z - (a • x + b • y)) (w-x)]

private lemma contact_of_min (h : ProperConvex u) (hb : 0 < b)
    (hx : x ∈ finiteDomain u) (hz : a • x + b • y = z)
    (hm : ∀ w ∈ finiteDomain u, cost a b u z x ≤ cost a b u z w) :
    y ∈ subdifferential u x := by
  subst z
  refine ⟨hx, fun w => ?_⟩
  by_cases ht : u w = ⊤
  · rw [ht]; exact le_top
  have hw : w ∈ finiteDomain u := ⟨h.1 _,ht⟩
  rw [← val_eq hx, ← val_eq hw, ← EReal.coe_add, EReal.coe_le_coe_iff]
  apply le_of_mul_le_mul_left _ hb
  let F := fun s : ℝ => b * (realPart u x + ⟪y,w-x⟫) - a / 2 * s * ‖w-x‖^2
  have H : Continuous F := by unfold F; fun_prop
  have H0 : F 0 = b * (realPart u x + ⟪y,w-x⟫) := by simp [F]
  rw [← H0]
  apply le_of_tendsto ((H.tendsto 0).mono_left nhdsWithin_le_nhds :
    Tendsto F (𝓝[>] 0) (𝓝 (F 0)))
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with s hs
  have hs0 := hs.1
  have ex : (x,realPart u x) ∈ epigraph u := (val_eq hx).ge
  have ew : (w,realPart u w) ∈ epigraph u := (val_eq hw).ge
  have e := h.2.2 ex ew (sub_nonneg.mpr hs.2) hs0.le (sub_add_cancel 1 s)
  change u ((1-s) • x + s • w) ≤ (((1-s)*realPart u x + s*realPart u w : ℝ) : EReal) at e
  rw [show (1-s) • x + s • w = x + s • (w-x) by module] at e
  have hf : x + s • (w-x) ∈ finiteDomain u :=
    ⟨h.1 _, ne_top_of_le_ne_top (EReal.coe_ne_top _) e⟩
  rw [← val_eq hf, EReal.coe_le_coe_iff] at e
  have m := hm _ hf
  unfold cost at m
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, inner_add_right, real_inner_smul_right,
    inner_add_left _ _ (w-x), real_inner_smul_left, real_inner_smul_left] at m
  apply le_of_mul_le_mul_left _ hs0
  unfold F
  linarith only [m, mul_le_mul_of_nonneg_left e hb.le]

private lemma contact_exists [ProperSpace V] (h : ProperConvex u) (hc : LowerSemicontinuous u)
    (ha : 0 < a) (hb : 0 < b) (hy : y ∈ subdifferential u x) (z : V) :
    ∃ p q, q ∈ subdifferential u p ∧ a • p + b • q = z := by
  obtain ⟨p,hp,m⟩ := exists_min h hc ha hb hy z
  have e : a • p + b • (b⁻¹ • (z - a • p)) = z := by
    rw [smul_inv_smul₀ hb.ne', add_sub_cancel]
  exact ⟨_,_,contact_of_min h hb hp e m,e⟩

private lemma strict_min (h : ProperConvex u) (ha : 0 < a) (hb : 0 < b)
    (hy : y ∈ subdifferential u x) (hz : a • x + b • y = z)
    (hne : w ≠ x) : obj a b u z x < obj a b u z w := by
  rw [obj_eq hy.1]
  by_cases ht : u w = ⊤
  · rw [obj_top hb ht]; exact EReal.coe_lt_top _
  have hw : w ∈ finiteDomain u := ⟨h.1 _,ht⟩
  rw [obj_eq hw, EReal.coe_lt_coe_iff]
  have G := gap (a := a) (z := z) hb hy hw
  rw [hz, sub_self, inner_zero_left, sub_zero] at G
  exact sub_pos.mp (lt_of_lt_of_le (mul_pos (half_pos ha)
    (pow_pos (norm_sub_pos_iff.mpr hne) 2)) G)

private lemma bound {p q : V} (ha : 0 < a) (hb : 0 < b)
    (hy : y ∈ subdifferential u x) (hq : q ∈ subdifferential u p) :
    ‖x-p‖ ≤ 1 / a * ‖(a • x + b • y) - (a • p + b • q)‖ := by
  have H := (affine_bounds hy).1 p
  have J := (affine_bounds hq).1 x
  rw [← val_eq hq.1, EReal.coe_le_coe_iff, ← neg_sub x p, inner_neg_right] at H
  rw [← val_eq hy.1, EReal.coe_le_coe_iff] at J
  have M : 0 ≤ ⟪y-q,x-p⟫ := by rw [inner_sub_left]; linarith
  rw [show (a • x + b • y) - (a • p + b • q) = a • (x-p) + b • (y-q) by module]
  by_cases e : x = p
  · subst p; simp; positivity
  have L := real_inner_le_norm (a • (x-p) + b • (y-q)) (x-p)
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at L
  rw [one_div, inv_mul_eq_div, le_div_iff₀ ha]
  apply le_of_mul_le_mul_right _ (norm_sub_pos_iff.mpr e)
  linarith only [L, mul_nonneg hb.le M]

private lemma conj_eq (h : ProperConvex u) (ha : 0 < a) (hb : 0 < b)
    (hy : y ∈ subdifferential u x) (hz : a • x + b • y = z) :
    conjugate (quadraticPotential a b u) z = ((-cost a b u z x : ℝ) : EReal) := by
  have e (p : V) : (⟪z,p⟫ : EReal) - quadraticPotential a b u p = -obj a b u z p :=
    by rw [obj, EReal.neg_sub (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _)), add_comm, sub_eq_add_neg]
  unfold conjugate
  simp_rw [e]
  rw [EReal.coe_neg, ← obj_eq hy.1]
  apply le_antisymm _ (le_iSup (fun w => -obj a b u z w) x)
  apply iSup_le
  intro w
  apply EReal.neg_le_neg_iff.mpr
  by_cases he : w = x
  · rw [he]
  exact (strict_min h ha hb hy hz he).le

private lemma regularity [CompleteSpace V] (h : ProperConvex u) (ha : 0 < a) (hb : 0 < b)
    {S T : V → V} (H : ∀ z, T z ∈ subdifferential u (S z))
    (I : ∀ z, a • S z + b • T z = z) :
    (∀ z, HasGradientAt (conjugate (quadraticPotential a b u)) (S z) z) ∧
    LipschitzWith (Real.toNNReal (1 / a)) S := by
  have lip : LipschitzWith (Real.toNNReal (1 / a)) S := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
    simpa only [I] using bound ha hb (H p) (H q)
  let f := conjugate (quadraticPotential a b u)
  have val (p : V) : f p = ((-cost a b u p (S p) : ℝ) : EReal) :=
    conj_eq h ha hb (H p) (I p)
  have dom : finiteDomain f = Set.univ := by
    apply Set.eq_univ_of_forall
    intro p
    change f p ≠ ⊥ ∧ f p ≠ ⊤
    rw [val]
    exact ⟨EReal.coe_ne_bot _,EReal.coe_ne_top _⟩
  have low (p q : V) : ⟪S p,q-p⟫ ≤ realPart f q - realPart f p := by
    have g := gap (a := a) (z := q) hb (H q) (H p).1
    rw [I, sub_self, inner_zero_left, sub_zero] at g
    have m := le_trans (mul_nonneg (half_pos ha).le (sq_nonneg _)) g
    unfold realPart
    rw [val, val, EReal.toReal_coe, EReal.toReal_coe, real_inner_comm, inner_sub_left]
    unfold cost at m ⊢
    linarith only [m]
  refine ⟨fun p => ⟨?_,?_⟩,lip⟩
  · change p ∈ interior (finiteDomain f)
    rw [dom, interior_univ]
    exact Set.mem_univ _
  change _root_.HasGradientAt (realPart f) (S p) p
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε he
  filter_upwards [(lip.continuous.tendsto p).eventually (Metric.ball_mem_nhds (S p) he)] with q hq
  rw [dist_eq_norm] at hq
  change ‖realPart f q - realPart f p - ⟪S p,q-p⟫‖ ≤ ε * ‖q-p‖
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (low p q))]
  apply le_trans _ ((real_inner_le_norm (S q - S p) (q-p)).trans
    (mul_le_mul_of_nonneg_right hq.le (norm_nonneg _)))
  have L := low q p
  rw [← neg_sub q p, inner_neg_right] at L
  rw [inner_sub_left]
  linarith only [L]

theorem interpolation :
  ∀ {d : ℕ}, 1 ≤ d → ∀ {u : E d → EReal}, ProperConvex u →
    LowerSemicontinuous u → (∃ x y, y ∈ subdifferential u x) →
    ∀ {t : ℝ}, 0 < t → t < 1 →
    ∃ S T : E d → E d,
      (∀ z, (1-t) • S z + t • T z = z) ∧
      (∀ z, T z = t⁻¹ • (z - (1-t) • S z) ∧ T z ∈ subdifferential u (S z)) ∧
      (∀ x y, y ∈ subdifferential u x →
        S ((1-t) • x + t • y) = x ∧ T ((1-t) • x + t • y) = y) ∧
      (∀ z w, w ≠ S z →
        quadraticPotential (1-t) t u (S z) - (⟪z, S z⟫ : EReal) <
        quadraticPotential (1-t) t u w - (⟪z, w⟫ : EReal)) ∧
      (∀ z w, w ≠ T z →
        quadraticPotential t (1-t) (conjugate u) (T z) - (⟪z, T z⟫ : EReal) <
        quadraticPotential t (1-t) (conjugate u) w - (⟪z, w⟫ : EReal)) ∧
      (∀ z, HasGradientAt (conjugate (quadraticPotential (1-t) t u)) (S z) z) ∧
      (∀ z, HasGradientAt (conjugate (quadraticPotential t (1-t) (conjugate u))) (T z) z) ∧
      LipschitzWith (Real.toNNReal (1 / (1-t))) S ∧
      LipschitzWith (Real.toNNReal (1 / t)) T
    := by
  intro d _ u h hc hpair t ht ht'
  obtain ⟨x₀,y₀,h₀⟩ := hpair
  have ha := sub_pos.mpr ht'
  choose S T H I using contact_exists h hc ha ht h₀
  have dual (x y : E d) (e : y ∈ subdifferential u x) :
      x ∈ subdifferential (conjugate u) y :=
    dual_contact h ((fenchel_eq_iff h x y).mpr e)
  have D (z) := dual _ _ (H z)
  have J (z) : t • T z + (1-t) • S z = z := (add_comm _ _).trans (I z)
  have hd := conjugate_proper h h₀
  obtain ⟨gs,ls⟩ := regularity h ha ht H I
  obtain ⟨gt,lt⟩ := regularity hd ht ha D J
  refine ⟨S,T,I,fun z => ⟨?_,H z⟩,?_,fun z w => strict_min h ha ht (H z) (I z),
    fun z w => strict_min hd ht ha (D z) (J z),gs,gt,ls,lt⟩
  · rw [← eq_sub_iff_add_eq.mpr (J z), inv_smul_smul₀ ht.ne']
  intro x y hy
  let z := (1-t) • x + t • y
  have hs := bound ha ht (H z) hy
  have hu := bound ht ha (D z) (dual _ _ hy)
  rw [I, show (1-t) • x + t • y = z from rfl, sub_self, norm_zero, mul_zero] at hs
  rw [J, add_comm (t • y), show (1-t) • x + t • y = z from rfl,
    sub_self, norm_zero, mul_zero] at hu
  exact ⟨sub_eq_zero.mp (norm_le_zero_iff.mp hs),sub_eq_zero.mp (norm_le_zero_iff.mp hu)⟩

end
end A056.OTPotential
