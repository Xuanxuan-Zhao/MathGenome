import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GBMInterior
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GBMProfileStep

noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace Pointwise
namespace A056.Geometry
namespace BMInterior

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]


def pt (b : V) : ConvexBody V :=
  ⟨{b}, convex_singleton _, isCompact_singleton, singleton_nonempty _⟩

lemma pt_support (b u : V) : bodySupport (pt b) u = ⟪b,u⟫ := by
  simp [bodySupport, pt]

lemma eq_support (A B : ConvexBody V)
    (h : ∀ u : V, ‖u‖ = 1 → bodySupport A u = bodySupport B u) : A = B :=
  le_antisymm ((body_le_iff_unit_support A B).2 fun u hu => (h u hu).le)
    ((body_le_iff_unit_support B A).2 fun u hu => (h u hu).ge)

lemma width (K : ConvexBody V) (hi : (interior (K : Set V)).Nonempty)
    (u : V) (hu : ‖u‖ = 1) : -bodySupport K (-u) < bodySupport K u := by
  obtain ⟨x,hx⟩ := hi
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have h : x + (r/2) • u ∈ (K : Set V) := hb (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu,
      Real.norm_of_nonneg (by positivity), mul_one]
    linarith)
  have a := inner_le_bodySupport (K := K) h u
  have b := inner_le_bodySupport (K := K) (interior_subset hx) (-u)
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu] at a
  rw [inner_neg_right] at b
  linarith

lemma line (hd : Module.finrank ℝ V = 1) (K L : ConvexBody V)
    (hi : (interior (K : Set V)).Nonempty) (hj : (interior (L : Set V)).Nonempty) :
    ∃ a : ℝ, 0 < a ∧ ∃ b : V, L = a • K + pt b := by
  letI : Nontrivial V := Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank ℝ V)
  obtain ⟨u,hu⟩ := exists_norm_eq V zero_le_one
  have hk : 0 < bodySupport K u + bodySupport K (-u) := by linarith [width K hi u hu]
  have hl : 0 < bodySupport L u + bodySupport L (-u) := by linarith [width L hj u hu]
  let a := (bodySupport L u + bodySupport L (-u)) / (bodySupport K u + bodySupport K (-u))
  have ha : 0 < a := div_pos hl hk
  have he : a * (bodySupport K u + bodySupport K (-u)) =
      bodySupport L u + bodySupport L (-u) := div_mul_cancel₀ _ hk.ne'
  refine ⟨a, ha, (bodySupport L u - a * bodySupport K u) • u, eq_support _ _ ?_⟩
  intro v hv
  rw [support_add, support_smul _ _ ha.le, pt_support, real_inner_smul_left]
  have hu' : u ≠ 0 := by intro h; simp [h] at hu
  obtain ⟨c,rfl⟩ := (finrank_eq_one_iff_of_nonzero' u hu').mp hd v
  rw [norm_smul, hu, mul_one, Real.norm_eq_abs] at hv
  rcases eq_or_eq_neg_of_abs_eq hv with rfl | rfl
  · rw [one_smul, real_inner_self_eq_norm_sq, hu]; ring
  · rw [neg_smul, one_smul, inner_neg_right, real_inner_self_eq_norm_sq, hu]
    linarith

def R (K : ConvexBody V) := volume.real (K : Set V) ^ (1 / (Module.finrank ℝ V : ℝ))

lemma positive (K : ConvexBody V) (hi : (interior (K : Set V)).Nonempty) :
    0 < volume.real (K : Set V) :=
  ENNReal.toReal_pos ((volume_pos_iff_interior_nonempty _ K.isCompact K.convex).2 hi).ne'
    K.isCompact.measure_lt_top.ne

lemma scale (hd : 1 ≤ Module.finrank ℝ V) (K : ConvexBody V) {a : ℝ} (ha : 0 ≤ a) :
    R (a • K) = a * R K := by
  have hn : (Module.finrank ℝ V : ℝ) ≠ 0 := by exact_mod_cast (show Module.finrank ℝ V ≠ 0 by omega)
  unfold R
  rw [ConvexBody.coe_smul, Measure.real, Measure.addHaar_smul_of_nonneg _ ha,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    Real.mul_rpow (by positivity) ENNReal.toReal_nonneg, ← Real.rpow_natCast_mul ha,
    mul_one_div_cancel hn, Real.rpow_one]
  rfl

lemma shift (K : ConvexBody V) (b : V) : R (K + pt b) = R K := by
  unfold R Measure.real
  rw [ConvexBody.coe_add, show (pt b : Set V) = {b} from rfl, add_singleton,
    image_add_right, measure_preimage_add_right]


lemma hom_eq (hd : 1 ≤ Module.finrank ℝ V) (K : ConvexBody V)
    {a s : ℝ} (ha : 0 < a) (b : V) (hs : s ∈ Icc (0 : ℝ) 1) :
    (1-s) * R K + s * R (a • K + pt b) = R ((1-s) • K + s • (a • K + pt b)) := by
  have ht := sub_nonneg.mpr hs.2
  have hp := hs.1
  have hc := add_nonneg ht (mul_nonneg hp ha.le)
  have e : (1-s) • K + s • (a • K + pt b) = (1-s+s*a) • K + pt (s • b) := by
    apply eq_support
    intro u _
    rw [support_add, support_smul _ _ ht, support_smul _ _ hp, support_add,
      support_smul _ _ ha.le, pt_support, support_add, support_smul _ _ hc,
      pt_support, real_inner_smul_left]
    ring
  rw [e, shift, shift, scale hd _ ha.le, scale hd _ hc]
  ring

lemma inj (hd : 1 ≤ Module.finrank ℝ V) (K L : ConvexBody V) (he : R K = R L) :
    volume.real (K : Set V) = volume.real (L : Set V) := by
  have hn : 0 < (Module.finrank ℝ V : ℝ) := by exact_mod_cast (show 0 < Module.finrank ℝ V by omega)
  exact (Real.rpow_left_inj measureReal_nonneg measureReal_nonneg
    (show (1 / (Module.finrank ℝ V : ℝ)) ≠ 0 by positivity)).mp he

lemma normalized (hd : 1 < Module.finrank ℝ V)
    (ih : GBMProfileStepSpec.lowerDimensionalBM (Module.finrank ℝ V - 1))
    (K L : ConvexBody V) (hk : R K = 1) (hl : R L = 1) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
    1 ≤ R ((1-s) • K + s • L) ∧
    (R ((1-s) • K + s • L) = 1 → ∃ b : V, L = K + pt b) := by
  have hn : 0 < (Module.finrank ℝ V : ℝ) := by exact_mod_cast (show 0 < Module.finrank ℝ V by omega)
  have inside (A : ConvexBody V) (h : R A = 1) : (interior (A : Set V)).Nonempty := by
    apply (volume_pos_iff_interior_nonempty _ A.isCompact A.convex).mp
    by_contra! hz
    rw [R, Measure.real, nonpos_iff_eq_zero.mp hz, ENNReal.toReal_zero,
      Real.zero_rpow (by positivity)] at h
    exact zero_ne_one h
  have hi := inside K hk
  have hj := inside L hl
  obtain ⟨h,g⟩ := profile_step hd ih K L hi hj (inj hd.le K L (hk.trans hl.symm)) s hs
  constructor
  · refine hk.ge.trans ?_
    exact Real.rpow_le_rpow measureReal_nonneg h (by positivity)
  intro he
  obtain ⟨p,q,t⟩ := g (inj hd.le _ K (he.trans hk.symm))
  refine ⟨volumeCentroid L q - volumeCentroid K p, eq_support _ _ ?_⟩
  intro u hu
  rw [support_add, pt_support]
  have e := (t u hu).2.1.image_eq
  rw [image_add_const_Ioo] at e
  have z := congrArg sSup e
  rw [csSup_Ioo (add_lt_add_left (width K hi u hu) _), csSup_Ioo (width L hj u hu)] at z
  exact z.symm


lemma step (hd : 1 < Module.finrank ℝ V)
    (ih : GBMProfileStepSpec.lowerDimensionalBM (Module.finrank ℝ V - 1))
    (K L : ConvexBody V) (hi : (interior (K : Set V)).Nonempty)
    (hj : (interior (L : Set V)).Nonempty) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
    (1-s) * R K + s * R L ≤ R ((1-s) • K + s • L) ∧
    ((1-s) * R K + s * R L = R ((1-s) • K + s • L) →
      ∃ a : ℝ, 0 < a ∧ ∃ b : V, L = a • K + pt b) := by
  let a := R K
  let b := R L
  have ha : 0 < a := Real.rpow_pos_of_pos (positive K hi) _
  have hb : 0 < b := Real.rpow_pos_of_pos (positive L hj) _
  let d := (1-s)*a + s*b
  have h₀ := hs.1
  have h₁ := sub_pos.mpr hs.2
  have hd' : 0 < d := add_pos (mul_pos h₁ ha) (mul_pos h₀ hb)
  let t := s*b/d
  have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨div_pos (mul_pos h₀ hb) hd',
    (div_lt_one hd').2 (lt_add_of_pos_left _ (mul_pos h₁ ha))⟩
  have hk : R (a⁻¹ • K) = 1 := (scale hd.le _ (inv_pos.mpr ha).le).trans (inv_mul_cancel₀ ha.ne')
  have hl : R (b⁻¹ • L) = 1 := (scale hd.le _ (inv_pos.mpr hb).le).trans (inv_mul_cancel₀ hb.ne')
  obtain ⟨h,g⟩ := normalized hd ih _ _ hk hl t ht
  have e : d • ((1-t) • (a⁻¹ • K) + t • (b⁻¹ • L)) = (1-s) • K + s • L := by
    have e₁ : d * (1-t) * a⁻¹ = 1-s := by
      unfold t
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hd'.ne']
      unfold d
      rw [add_sub_cancel_right, mul_inv_cancel_right₀ ha.ne']
    have e₂ : d * t * b⁻¹ = s := by
      unfold t
      rw [mul_div_cancel₀ _ hd'.ne', mul_inv_cancel_right₀ hb.ne']
    rw [smul_add, smul_smul d, smul_smul d, smul_smul, smul_smul, e₁, e₂]
  rw [← e, scale hd.le _ hd'.le]
  refine ⟨le_mul_of_one_le_right hd'.le h, fun he => ?_⟩
  obtain ⟨v,hv⟩ := g (mul_left_cancel₀ hd'.ne' (he.symm.trans (mul_one d).symm))
  refine ⟨b * a⁻¹, by positivity, b • v, ?_⟩
  have ep : b • pt v = pt (b • v) := by
    apply eq_support
    intro u _
    rw [support_smul _ _ hb.le, pt_support, pt_support, real_inner_smul_left]
  calc
    L = b • (b⁻¹ • L) := (smul_inv_smul₀ hb.ne' L).symm
    _ = _ := by rw [hv, smul_add, ep, smul_smul]


lemma interior_result (n : ℕ) (hn : 1 ≤ n) :
    ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
      [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W],
    Module.finrank ℝ W = n → ∀ K L : ConvexBody W, (interior (K : Set W)).Nonempty →
    (interior (L : Set W)).Nonempty → ∀ s ∈ Ioo (0 : ℝ) 1,
    (1-s) * R K + s * R L ≤ R ((1-s) • K + s • L) ∧
    ((1-s) * R K + s * R L = R ((1-s) • K + s • L) →
      ∃ a : ℝ, 0 < a ∧ ∃ b : W, L = a • K + pt b) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ _ _ _ hd K L hi hj s hs
    subst n
    rcases hn.eq_or_lt with h | h
    · obtain ⟨a,ha,b,rfl⟩ := line h.symm K L hi hj
      exact ⟨(hom_eq hn K ha b (Ioo_subset_Icc_self hs)).le, fun _ => ⟨a,ha,b,rfl⟩⟩
    · refine step h ?_ K L hi hj s hs
      intro U _ _ _ _ _ hu A B i j r hr
      have z := (ih (Module.finrank ℝ W - 1) (by omega) (by omega) hu A B i j r hr).1
      unfold R at z
      rw [hu] at z
      exact z

lemma coe_copy (K : ConvexBody V) (a : ℝ) (b : V) :
    (↑(a • K + pt b) : Set V) = (fun x : V => a • x + b) '' (K : Set V) := by
  rw [ConvexBody.coe_add, show (pt b : Set V) = {b} from rfl, add_singleton,
    ConvexBody.coe_smul, ← image_smul, image_image]

lemma zero_scale (K : ConvexBody V) : (0 : ℝ) • K = 0 :=
  SetLike.ext' (Set.zero_smul_set K.nonempty)

end BMInterior

open BMInterior in
theorem bm_interior : GBMInteriorSpec.bm_interior := by
  intro V _ _ _ _ _ hd K L hi hj s hs
  change (1-s) * R K + s * R L ≤ R ((1-s) • K + s • L) ∧
    (s ∈ Ioo (0 : ℝ) 1 → ((1-s) * R K + s * R L = R ((1-s) • K + s • L) ↔ _))
  constructor
  · rcases hs.1.eq_or_lt with h | h
    · subst s
      simp [zero_scale]
    rcases hs.2.eq_or_lt with g | g
    · subst s
      simp [zero_scale]
    exact (interior_result _ hd rfl K L hi hj s ⟨h,g⟩).1
  intro ht
  constructor
  · intro e
    obtain ⟨a,ha,b,rfl⟩ := (interior_result _ hd rfl K L hi hj s ht).2 e
    exact ⟨a,ha,b,coe_copy K a b⟩
  · rintro ⟨a,ha,b,h⟩
    have e : L = a • K + pt b := SetLike.ext' (h.trans (coe_copy K a b).symm)
    rw [e]
    exact hom_eq hd K ha b hs

end A056.Geometry

