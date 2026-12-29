import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GBMProfileStep
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GSectionProfile
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GInverseMass
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Pointwise Topology
noncomputable section
namespace A056.Geometry
namespace ProfileStep

private theorem scalar {a b c F p s : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (hF : 0 < F) (hp : 0 < p) (hs : s ∈ Ioo (0 : ℝ) 1)
    (h : (1-s)*a^p + s*b^p ≤ c^p) :
    F ≤ ((1-s)*(F/a) + s*(F/b))*c ∧
    (F = ((1-s)*(F/a) + s*(F/b))*c → a = b) := by
  have hs' := sub_pos.mpr hs.2
  have hs0 := hs.1
  have hw : 1-s+s = 1 := sub_add_cancel _ _
  have h1 := Real.rpow_pos_of_pos ha p
  have h2 := Real.rpow_pos_of_pos hb p
  have hm : 0 < (1-s)*a^p+s*b^p := by positivity
  have hc' : 0 < c := hc.lt_of_ne fun e => by
    rw [← e, Real.zero_rpow hp.ne'] at h
    exact hm.not_ge h
  have hl := (strictConcaveOn_log_Ioi.concaveOn.2 (mem_Ioi.mpr h1) (mem_Ioi.mpr h2)
    hs'.le hs0.le hw).trans (Real.log_le_log hm h)
  simp only [smul_eq_mul, Real.log_rpow ha, Real.log_rpow hb, Real.log_rpow hc'] at hl
  have hlog : (1-s)*Real.log a + s*Real.log b ≤ Real.log c := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [hl]
  have hd : 0 < (1-s)*(F/a)+s*(F/b) := by positivity
  have hfa := div_pos hF ha
  have hfb := div_pos hF hb
  have hx := strictConcaveOn_log_Ioi.concaveOn.2 (mem_Ioi.mpr hfa) (mem_Ioi.mpr hfb)
    hs'.le hs0.le hw
  simp only [smul_eq_mul, Real.log_div hF.ne' ha.ne', Real.log_div hF.ne' hb.ne'] at hx
  constructor
  · rw [← Real.log_le_log_iff hF (mul_pos hd hc'), Real.log_mul hd.ne' hc'.ne']
    linarith only [hx, hlog]
  intro he
  by_contra hn
  have hne : F/a ≠ F/b := fun e => hn (by
    have hh := (div_eq_div_iff ha.ne' hb.ne').mp e
    exact mul_left_cancel₀ hF.ne' hh.symm)
  have hy := strictConcaveOn_log_Ioi.2 (mem_Ioi.mpr hfa) (mem_Ioi.mpr hfb) hne hs' hs0 hw
  simp only [smul_eq_mul, Real.log_div hF.ne' ha.ne', Real.log_div hF.ne' hb.ne'] at hy
  have he' := congrArg Real.log he
  rw [Real.log_mul hd.ne' hc'.ne'] at he'
  linarith only [hy, hlog, he']

private abbrev U := Ioo (0 : ℝ) 1

private theorem avg_const (c : ℝ) : (∫ _ in U, c) = c := by
  simp [U, Real.volume_real_Ioo]

private theorem transport {x y f g h : ℝ → ℝ} {F p s : ℝ}
    (hF : 0 < F) (hp : 0 < p) (hs : s ∈ Ioo (0 : ℝ) 1)
    (hx : ∀ t ∈ U, HasDerivAt x (F / f (x t)) t)
    (hy : ∀ t ∈ U, HasDerivAt y (F / g (y t)) t)
    (ix : IntegrableOn x U) (iy : IntegrableOn y U)
    (cf : ContinuousOn (f ∘ x) U) (cg : ContinuousOn (g ∘ y) U)
    (pf : ∀ t ∈ U, 0 < f (x t)) (pg : ∀ t ∈ U, 0 < g (y t))
    (ih : Integrable h) (ph : ∀ r, 0 ≤ h r)
    (bm : ∀ t ∈ U, (1-s)*f (x t)^p + s*g (y t)^p ≤ h ((1-s)*x t+s*y t)^p) :
    F ≤ (∫ r, h r) ∧ ((∫ r, h r) = F →
      ∀ t ∈ U, y t = x t + ((∫ r in U, y r) - ∫ r in U, x r)) := by
  let z := fun t => (1-s)*x t+s*y t
  let D := fun t => (1-s)*(F/f (x t))+s*(F/g (y t))
  have dz (t) (ht : t ∈ U) : HasDerivAt z (D t) t :=
    ((hx t ht).const_mul _).add ((hy t ht).const_mul _)
  have mz : MonotoneOn z U := by
    apply (strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun t ht => (dz t ht).continuousAt.continuousWithinAt) ?_).monotoneOn
    intro t ht
    have ht' := interior_subset ht
    rw [(dz t ht').deriv]
    exact add_pos (mul_pos (sub_pos.mpr hs.2) (div_pos hF (pf t ht')))
      (mul_pos hs.1 (div_pos hF (pg t ht')))
  have dw : ∀ t ∈ U, HasDerivWithinAt z (D t) U t :=
    fun t ht => (dz t ht).hasDerivWithinAt
  let w := fun t => D t * h (z t)
  have iw : IntegrableOn w U :=
    (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioo dw mz h).mp
      ih.integrableOn
  have upper : (∫ t in U, w t) ≤ ∫ r, h r :=
    (integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo dw mz h).symm.trans_le
      (setIntegral_le_integral ih (Eventually.of_forall ph))
  have point (t) (ht : t ∈ U) : F ≤ w t ∧ (F = w t → f (x t) = g (y t)) :=
    scalar (pf t ht) (pg t ht) (ph _) hF hp hs (bm t ht)
  have le : (fun _ => F) ≤ᵐ[volume.restrict U] w :=
    (ae_restrict_mem measurableSet_Ioo).mono fun t ht => (point t ht).1
  have ic : IntegrableOn (fun _ => F) U := integrableOn_const (by rw [U, Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have low := integral_mono_ae ic iw le
  rw [avg_const] at low
  refine ⟨low.trans upper, fun he => ?_⟩
  have hw := (integral_eq_iff_of_ae_le ic iw le).mp
    ((avg_const F).trans (le_antisymm low (upper.trans_eq he)))
  have eq : EqOn (f ∘ x) (g ∘ y) U := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_Ioo cf cg
    filter_upwards [hw, ae_restrict_mem measurableSet_Ioo] with t ht hm
    exact (point t hm).2 ht
  let v := fun t => y t - x t
  have dv (t) (ht : t ∈ U) : HasDerivAt v 0 t := by
    have e : f (x t) = g (y t) := eq ht
    simpa only [e, sub_self] using! (hy t ht).sub (hx t ht)
  have diff : DifferentiableOn ℝ v U := fun t ht => (dv t ht).differentiableAt.differentiableWithinAt
  have m := monotoneOn_of_deriv_nonneg (convex_Ioo _ _) diff.continuousOn
    (diff.mono interior_subset) fun t ht => (dv t (interior_subset ht)).deriv.ge
  have n := antitoneOn_of_deriv_nonpos (convex_Ioo _ _) diff.continuousOn
    (diff.mono interior_subset) fun t ht => (dv t (interior_subset ht)).deriv.le
  intro t ht
  have ev : (∫ r in U, y r - x r) = y t - x t := by
    refine Eq.trans (setIntegral_congr_fun measurableSet_Ioo ?_) (avg_const (v t))
    intro r hr
    rcases le_total r t with a|a
    · exact le_antisymm (m hr ht a) (n hr ht a)
    · exact le_antisymm (n ht hr a) (m ht hr a)
  rw [integral_sub iy ix] at ev
  rw [ev, add_sub_cancel]

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

private def slice (K : ConvexBody V) (u : V) (t : ℝ) : Set (ℝ ∙ u)ᗮ :=
  {x | t • u + (x : V) ∈ K}

private def area (K : ConvexBody V) (u : V) (t : ℝ) := volume.real (slice K u t)

private def heights (K : ConvexBody V) (u : V) := Ioo (-bodySupport K (-u)) (bodySupport K u)

omit [MeasurableSpace V] [BorelSpace V] in
private theorem compact_slice (K : ConvexBody V) (u : V) (t : ℝ) :
    IsCompact (slice K u t) := by
  have h := (ℝ ∙ u)ᗮ.closed_of_finiteDimensional.isClosedEmbedding_subtypeVal
  exact ((Homeomorph.addLeft (t • u)).isClosedEmbedding.comp h).isCompact_preimage K.isCompact

private theorem body_slice (K : ConvexBody V) (u : V) (t : ℝ) (hp : 0 < area K u t) :
    ∃ A : ConvexBody (ℝ ∙ u)ᗮ, (A : Set (ℝ ∙ u)ᗮ) = slice K u t ∧ (interior (A : Set (ℝ ∙ u)ᗮ)).Nonempty := by
  let W := (ℝ ∙ u)ᗮ
  let T : W →ᵃ[ℝ] V := AffineMap.const ℝ W (t • u) + W.subtype.toAffineMap
  have hc : Convex ℝ (slice K u t) := K.convex.affine_preimage T
  have hi := (volume_pos_iff_interior_nonempty _ (compact_slice K u t) hc).mp
    (pos_of_ne_zero fun e => hp.ne' (by simp [area, Measure.real, e]))
  exact ⟨⟨_, hc, compact_slice K u t, hi.mono interior_subset⟩, rfl, hi⟩

private theorem compare (hn : 1 < Module.finrank ℝ V)
    (ih : GBMProfileStepSpec.lowerDimensionalBM (Module.finrank ℝ V - 1))
    (K L : ConvexBody V) (u : V) (hu : ‖u‖ = 1) (s : ℝ) (hs : s ∈ U)
    (x y : ℝ) (hx : 0 < area K u x) (hy : 0 < area L u y) :
    let p := 1 / ((Module.finrank ℝ V - 1 : ℕ) : ℝ)
    (1-s)*area K u x ^ p + s*area L u y ^ p ≤
      area ((1-s) • K + s • L) u ((1-s)*x+s*y) ^ p := by
  intro p
  obtain ⟨A, ha, ia⟩ := body_slice K u x hx
  obtain ⟨B, hb, ib⟩ := body_slice L u y hy
  let : Fact (Module.finrank ℝ V = (Module.finrank ℝ V - 1) + 1) := ⟨by omega⟩
  have hu' : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  have h := ih (Submodule.finrank_orthogonal_span_singleton hu') A B ia ib s hs
  unfold area
  rw [← ha, ← hb]
  refine h.trans (Real.rpow_le_rpow (by exact measureReal_nonneg) (measureReal_mono ?_
    (compact_slice _ _ _).measure_lt_top.ne) (by positivity))
  rw [ConvexBody.coe_add, ConvexBody.coe_smul, ConvexBody.coe_smul, ha, hb]
  rintro _ ⟨_, ⟨a, ha', rfl⟩, _, ⟨b, hb', rfl⟩, rfl⟩
  refine ⟨_, ⟨_, ha', rfl⟩, _, ⟨_, hb', rfl⟩, ?_⟩
  simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, smul_add, add_smul, mul_smul]
  abel

private theorem outside (K : ConvexBody V) (u : V) (hu : ‖u‖ = 1) (t : ℝ)
    (ht : t ∉ Icc (-bodySupport K (-u)) (bodySupport K u)) : area K u t = 0 := by
  have e : slice K u t = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    change t • u + (x : V) ∈ K at hx
    have he : ⟪t • u + (x : V), u⟫ = t := by
      rw [real_inner_comm, inner_add_right,
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp x.property,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
      ring
    have h1 := inner_le_bodySupport hx u
    have h2 := inner_le_bodySupport hx (-u)
    rw [inner_neg_right, he] at h2
    exact ht ⟨by linarith, he ▸ h1⟩
  simp [area, e]

private theorem quantile (K : ConvexBody V) (hi : (interior (K : Set V)).Nonempty)
    (hk : 0 < volume (K : Set V)) (u : V) (hu : ‖u‖ = 1)
    (F : ℝ) (hF : 0 < F) (hvol : volume.real (K : Set V) = F) :
    let I := heights K u
    let f := area K u
    ∃ x : ℝ → ℝ, x '' U = I ∧
      (∀ t ∈ U, cumulativeMass I f F (x t) = t) ∧
      (∀ t ∈ U, HasDerivAt x (F / f (x t)) t) ∧
      IntegrableOn x U ∧ ContinuousOn (f ∘ x) U ∧ (∀ t ∈ U, 0 < f (x t)) ∧
      (∫ t in U, x t) = ⟪volumeCentroid K hk, u⟫ := by
  intro I f
  obtain ⟨pf, cf, intf, im, mass, hk', mean⟩ := section_profile K hi u hu
  have m : (∫ r in I, f r) = F :=
    (setIntegral_congr_set Ioo_ae_eq_Icc).trans
      ((setIntegral_eq_integral_of_forall_compl_eq_zero (outside K u hu)).trans (mass.trans hvol))
  have ne : I.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, setIntegral_empty] at m
    exact hF.ne m
  obtain ⟨x, _, mx, _, rx, sx, ex, cx, dx, _⟩ :=
    inverseMass I f F isOpen_Ioo (by unfold I heights; infer_instance) ne cf pf intf.integrableOn m hF
  have px : ∀ t ∈ U, 0 < f (x t) := fun t ht => pf _ (mx ht)
  have dw : ∀ t ∈ U, HasDerivWithinAt x (F / f (x t)) U t :=
    fun t ht => (dx t ht).hasDerivWithinAt
  let q := fun r => F⁻¹ * (r * f r)
  have hq : IntegrableOn q (x '' U) := (im.const_mul F⁻¹).integrableOn
  have eq : EqOn (fun t => (F / f (x t)) • q (x t)) x U := by
    intro t ht
    simp only [q, smul_eq_mul]
    have := px t ht
    field_simp
  have ix := (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    measurableSet_Ioo dw sx.monotoneOn q).mp hq
  refine ⟨x, ex, rx, dx, ix.congr_fun eq measurableSet_Ioo,
    cf.comp cx.continuousOn mx, px, ?_⟩
  calc
    _ = ∫ r in x '' U, q r := by
      rw [integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo dw sx.monotoneOn]
      exact setIntegral_congr_fun measurableSet_Ioo eq.symm
    _ = ∫ r, q r := by
      rw [ex]
      unfold I heights
      rw [setIntegral_congr_set Ioo_ae_eq_Icc]
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro r hr
      simp [q, f, outside K u hu r hr]
    _ = _ := by
      change (∫ r, F⁻¹ * (r * f r)) = _
      rw [integral_const_mul, ← hvol]
      exact mean.symm


private theorem matching {I J : Set ℝ} {x y P Q T : ℝ → ℝ}
    (ex : x '' U = I) (ey : y '' U = J)
    (rx : ∀ t ∈ U, P (x t) = t) (ry : ∀ t ∈ U, Q (y t) = t)
    (h : ∀ t ∈ U, y t = T (x t)) (ht : StrictMono T) :
    StrictMonoOn T I ∧ BijOn T I J ∧ ∀ t ∈ I, Q (T t) = P t := by
  subst I J
  refine ⟨ht.strictMonoOn _, ⟨?_, ht.injective.injOn, ?_⟩, ?_⟩
  · rintro _ ⟨t, ht', rfl⟩
    exact ⟨t, ht', h t ht'⟩
  · rintro _ ⟨t, ht', rfl⟩
    exact ⟨x t, mem_image_of_mem _ ht', (h t ht').symm⟩
  · rintro _ ⟨t, ht', rfl⟩
    rw [← h t ht', ry t ht', rx t ht']

end ProfileStep
open ProfileStep

theorem profile_step : GBMProfileStepSpec.profile_step := by
  intro V _ _ _ _ _ hn ih K L hi hj hv s hs C
  have hk := (volume_pos_iff_interior_nonempty _ K.isCompact K.convex).mpr hi
  have hl := (volume_pos_iff_interior_nonempty _ L.isCompact L.convex).mpr hj
  let F := volume.real (K : Set V)
  have hF : 0 < F := ENNReal.toReal_pos hk.ne' K.isCompact.measure_lt_top.ne
  have hc : (interior (C : Set V)).Nonempty := by
    obtain ⟨b, hb⟩ := (s • L : ConvexBody V).nonempty
    have ha : (interior ((↑((1-s) • K)) : Set V)).Nonempty := by
      rw [ConvexBody.coe_smul, interior_smul₀ (sub_pos.mpr hs.2).ne']
      exact hi.smul_set
    let e := Homeomorph.addRight b
    refine (ha.image e).mono (interior_maximal ?_ (e.isOpenMap _ isOpen_interior))
    rintro _ ⟨a, ha', rfl⟩
    exact ⟨a, interior_subset ha', b, hb, rfl⟩
  let p := 1 / ((Module.finrank ℝ V - 1 : ℕ) : ℝ)
  have hp : 0 < p := one_div_pos.mpr (Nat.cast_pos.mpr (by omega))
  have each (u : V) (hu : ‖u‖ = 1) :
      F ≤ volume.real (C : Set V) ∧
      (volume.real (C : Set V) = F →
        let T := fun t : ℝ => t + ⟪volumeCentroid L hl - volumeCentroid K hk, u⟫
        StrictMonoOn T (heights K u) ∧ BijOn T (heights K u) (heights L u) ∧
        ∀ t ∈ heights K u, cumulativeMass (heights L u) (area L u) (volume.real (L : Set V))
          (T t) = cumulativeMass (heights K u) (area K u) F t) := by
    obtain ⟨x, ex, rx, dx, ix, cx, px, ax⟩ := quantile K hi hk u hu F hF rfl
    obtain ⟨y, ey, ry, dy, iy, cy, py, ay⟩ := quantile L hj hl u hu F hF hv.symm
    obtain ⟨_, _, ic, _, mc, _⟩ := section_profile C hc u hu
    have m : (∫ r, area C u r) = volume.real (C : Set V) := mc
    have result := transport (h := area C u) hF hp hs dx dy ix iy cx cy px py ic
      (fun _ => measureReal_nonneg)
      (fun t ht => compare hn ih K L u hu s hs _ _ (px t ht) (py t ht))
    rw [m] at result
    refine ⟨result.1, fun he => ?_⟩
    intro T
    rw [← hv]
    refine matching ex ey rx ry ?_ (fun _ _ h => add_lt_add_left h _)
    intro t ht
    unfold T
    rw [inner_sub_left, ← ax, ← ay]
    exact result.2 he t ht
  let : Nontrivial V := Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank ℝ V)
  obtain ⟨u, hu⟩ := exists_norm_eq V zero_le_one
  exact ⟨(each u hu).1, fun he => ⟨hk, hl, fun v h => (each v h).2 he⟩⟩

end A056.Geometry
