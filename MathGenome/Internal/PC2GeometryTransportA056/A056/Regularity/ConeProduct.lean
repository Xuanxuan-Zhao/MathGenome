import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.ConeProduct
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.TranslationSpine
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Group.Prod

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal InnerProductSpace
namespace A056.Varifold
open ConeProductSpec
namespace ProductProof
variable {N m : ℕ} (L : Submodule ℝ (E N))
local notation "B" => GrassmannBundle (univ : Set (E N)) m

lemma join_plane (S : G N m) (h : L ≤ planeSubspace S) : joined L S := by
  refine ⟨Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection h, ?_⟩
  have hd := Submodule.finrank_add_inf_finrank_orthogonal h
  rw [show Module.finrank ℝ (planeSubspace S) = m from S.property.2] at hd
  omega


section Average
variable {D Y : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D] [MeasurableSpace Y]

lemma average (μ : Measure (D × Y)) [SFinite μ]
    (hinv : ∀ u : D, μ.map (fun p => (p.1 - u, p.2)) = μ)
    (φ : D → ℝ≥0∞) (hf : Measurable φ) (hn : ∫⁻ x, φ x = 1) :
    volume.prod ((μ.withDensity (fun p => φ p.1)).map Prod.snd) = μ := by
  apply Measure.ext_of_lintegral
  intro F hF
  rw [lintegral_prod _ hF.aemeasurable]
  have e (u : D) :
      ∫⁻ y, F (u,y) ∂((μ.withDensity (fun p => φ p.1)).map Prod.snd) =
      ∫⁻ p, φ p.1 * F (u,p.2) ∂μ := by
    rw [lintegral_map (by fun_prop) measurable_snd,
      lintegral_withDensity_eq_lintegral_mul μ (f := fun p => φ p.1) (by fun_prop) (by fun_prop)]
    rfl
  simp_rw [e]
  rw [lintegral_lintegral_swap (by unfold Function.uncurry; fun_prop)]
  calc
    _ = ∫⁻ p, ∫⁻ u : D, φ p.1 * F (u + p.1,p.2) ∂volume ∂μ := by
      exact lintegral_congr fun p => (lintegral_add_right_eq_self
        (fun u => φ p.1 * F (u,p.2)) p.1).symm
    _ = ∫⁻ p, ∫⁻ u : D, φ (p.1 - u) * F p ∂volume ∂μ := by
      rw [lintegral_lintegral_swap (by unfold Function.uncurry; fun_prop), lintegral_lintegral_swap
        (μ := μ) (by unfold Function.uncurry; fun_prop)]
      apply lintegral_congr
      intro u
      conv_lhs => rw [← hinv u, lintegral_map (by fun_prop) (by fun_prop)]
      simp [add_sub_cancel]
    _ = _ := by
      apply lintegral_congr
      intro p
      rw [lintegral_mul_const _ (by fun_prop), lintegral_sub_left_eq_self, hn, one_mul]
end Average


def split (p : B) : L × Fiber L m :=
  (L.orthogonalProjectionOnto p.1.val, Lᗮ.orthogonalProjectionOnto p.1.val, p.2)

lemma ms : Measurable (split (m := m) L) := by unfold split; fun_prop
lemma ca : Continuous (assemble (m := m) L) := by unfold assemble; fun_prop

lemma left (p : B) : assemble L (split L p) = p := by
  exact Prod.ext (Subtype.ext (Submodule.starProjection_add_starProjection_orthogonal
    (K := L) p.1.val)) rfl

lemma right (p : L × Fiber L m) : split L (assemble L p) = p := by
  simp [split, assemble, Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal p.2.1.prop,
    Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero p.1.prop]

variable (C : Varifold (univ : Set (E N)) m)

lemma invariant (h : ∀ y ∈ L, C.TranslationInvariant y) (u : L) :
    (C.val.map (split L)).map (fun p => (p.1 - u, p.2)) = C.val.map (split L) := by
  have he : C.val.map (SpineProof.shift (-(u : E N))) = C.val := h _ (L.neg_mem u.prop)
  conv_rhs => rw [← he]
  rw [Measure.map_map (by fun_prop) (ms L), Measure.map_map (ms L) (SpineProof.shift_meas _)]
  congr 1
  funext p
  simp [split, SpineProof.shift, sub_eq_add_neg,
    Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero u.prop]

def bump : ContDiffBump (0 : L) := ⟨1, 2, one_pos, by norm_num⟩

lemma product (h : ∀ y ∈ L, C.TranslationInvariant y) :
    ∃ W : Measure (Fiber L m), SFinite W ∧ volume.prod W = C.val.map (split L) := by
  have : IsLocallyFiniteMeasure C.val := C.property.2.2.2.1
  let φ := (bump L).normed volume
  have hn : ∫⁻ x, ENNReal.ofReal (φ x) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (bump L).integrable_normed
      (Eventually.of_forall (bump L).nonneg_normed), (bump L).integral_normed, ENNReal.ofReal_one]
  refine ⟨_, ?_, average _ (invariant L C h) _ (bump L).continuous_normed.measurable.ennreal_ofReal hn⟩
  infer_instance


variable (W : Measure (Fiber L m)) [SFinite W]

omit [SFinite W] in
lemma reassemble (hp : volume.prod W = C.val.map (split L)) :
    (volume.prod W).map (assemble L) = C.val := by
  rw [hp, Measure.map_map (ca L).measurable (ms L),
    show assemble L ∘ split (m := m) L = id from funext (left L), Measure.map_id]

lemma radon (hp : volume.prod W = C.val.map (split L)) : IsRadon W := by
  have : CompactSpace (G N m) := compactPlanes N m
  have : IsLocallyFiniteMeasure C.val := C.property.2.2.2.1
  have : IsFiniteMeasureOnCompacts W := by
    constructor
    intro K hk
    let U := closedBall (0 : L) 1
    have hu : IsCompact U := isCompact_closedBall _ _
    have hpos : volume U ≠ 0 := (measure_closedBall_pos volume _ one_pos).ne'
    have hfin : (volume.prod W) (U ×ˢ K) < ∞ := by
      rw [hp, Measure.map_apply (ms L) (hu.prod hk).measurableSet]
      apply lt_of_le_of_lt _ (((hu.prod hk).image (ca L)).measure_lt_top (μ := C.val))
      exact measure_mono fun x hx => ⟨split L x, hx, left L x⟩
    rw [Measure.prod_prod, ENNReal.mul_lt_top_iff] at hfin
    rcases hfin with h | h | h
    · exact h.2
    · contradiction
    · simp [h]
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

set_option maxHeartbeats 600000 in
lemma support (he : (volume.prod W).map (assemble L) = C.val)
    (hj : ∀ p ∈ C.val.support, joined L p.2) :
    ∀ p ∈ W.support, joined L p.2 := by
  have h : ∀ᵐ z ∂volume.prod W, assemble L z ∈ C.val.support := by
    refine ae_of_ae_map (f := assemble (m := m) L) (p := fun z => z ∈ C.val.support) (ca L).measurable.aemeasurable ?_
    rw [he]
    exact Measure.support_mem_ae
  obtain ⟨u,hu⟩ := (Measure.ae_ae_of_ae_prod (p := fun z => assemble L z ∈ C.val.support) h).exists
  intro p hp
  have hcl : IsClosed {q : Fiber L m | assemble L (u,q) ∈ C.val.support} :=
    C.val.isClosed_support.preimage ((ca L).comp (continuous_const.prodMk continuous_id))
  exact hj (assemble L (u,p)) (Measure.support_subset_of_isClosed hcl hu hp)


lemma scale_factor (hd : Module.finrank ℝ L ≤ m)
    (hp : volume.prod W = C.val.map (split L))
    (t : ℝ) (ht : 0 < t) (hc : C.push (dilation 0 t ht) = C.val) :
    ENNReal.ofReal t ^ (m - Module.finrank ℝ L) •
      W.map (fun p => (t • p.1,p.2)) = W := by
  let f : L → L := fun x => t • x
  let g : Fiber L m → Fiber L m := fun p => (t • p.1,p.2)
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  have eq : (Prod.map f g) ∘ split L = split L ∘ SpineProof.scale (m := m) 0 t := by
    funext p
    simp [f,g,split,SpineProof.scale]
  have h : ENNReal.ofReal t ^ m • ((volume.map f).prod (W.map g)) = volume.prod W := by
    rw [Measure.map_prod_map _ _ hf hg, hp,
      Measure.map_map (hf.prodMap hg) (ms L), eq,
      ← Measure.map_map (ms L) (SpineProof.scale_meas _ _),
      ← Measure.map_smul _ (ms L).aemeasurable, ← SpineProof.push_scale C _ t ht, hc]
  have ht' := pow_pos ht (Module.finrank ℝ L)
  have hpow : ENNReal.ofReal t ^ m * (ENNReal.ofReal t ^ Module.finrank ℝ L)⁻¹ =
      ENNReal.ofReal t ^ (m - Module.finrank ℝ L) := by
    conv_lhs => arg 1; rw [← Nat.sub_add_cancel hd, pow_add]
    rw [mul_assoc, ENNReal.mul_inv_cancel (pow_ne_zero _ (ENNReal.ofReal_pos.mpr ht).ne')
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top), mul_one]
  unfold f at h
  rw [Measure.map_addHaar_smul _ ht.ne', abs_of_pos (inv_pos.mpr ht'),
    ENNReal.ofReal_inv_of_pos ht', ENNReal.ofReal_pow ht.le, Measure.prod_smul_left,
    smul_smul, hpow, ← Measure.prod_smul_right] at h
  ext s hs
  apply (ENNReal.mul_right_inj (measure_closedBall_pos volume (0 : L) one_pos).ne'
    (isCompact_closedBall _ _).measure_lt_top.ne).mp
  rw [← Measure.prod_prod, ← Measure.prod_prod, h]


def liftField (φ : L → ℝ) (X : Lᗮ → Lᗮ) : E N → E N :=
  (φ ∘ L.orthogonalProjectionOnto) •
    (Lᗮ.subtypeL ∘ X ∘ Lᗮ.orthogonalProjectionOnto)

lemma liftCompact {φ : L → ℝ} {X : Lᗮ → Lᗮ} (hφ : HasCompactSupport φ)
    (hx : HasCompactSupport X) : HasCompactSupport (liftField L φ X) := by
  let add : L × Lᗮ → E N := fun p => (p.1 : E N) + (p.2 : E N)
  apply HasCompactSupport.of_support_subset_isCompact
    ((IsCompact.prod hφ hx).image (show Continuous add by unfold add; fun_prop))
  intro x h
  refine ⟨(L.orthogonalProjectionOnto x, Lᗮ.orthogonalProjectionOnto x),
    ⟨subset_tsupport _ ?_, subset_tsupport _ ?_⟩,
    Submodule.starProjection_add_starProjection_orthogonal (K := L) x⟩
  · intro he
    exact h (by simp [liftField, he])
  · intro he
    exact h (by simp [liftField, he])

lemma perp (S : G N m) (hs : joined L S) (v : Lᗮ) :
    L.orthogonalProjectionOnto (S.val v) = 0 := by
  have h : L ≤ planeSubspace S := le_sup_left.trans hs.1.le
  have e : S.val = (planeSubspace S).starProjection :=
    (isStarProjection_iff_eq_starProjection_range.mp S.prop.1).choose_spec
  rw [e, Submodule.orthogonalProjectionOnto_starProjection_of_le h,
    Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal v.prop]

set_option maxHeartbeats 600000 in
lemma div_lift {φ : L → ℝ} {X : Lᗮ → Lᗮ} (hφ : ContDiff ℝ 1 φ)
    (hx : ContDiff ℝ 1 X) (S : G N m) (hs : joined L S) (x : E N) :
    tangentialDiv S (liftField L φ X) x =
      φ (L.orthogonalProjectionOnto x) * normalDiv L X (Lᗮ.orthogonalProjectionOnto x,S) := by
  let P := L.orthogonalProjectionOnto
  let Q := Lᗮ.orthogonalProjectionOnto
  let D := (fderiv ℝ φ (P x)).comp P
  let A := S.val.comp (Lᗮ.subtypeL.comp (fderiv ℝ X (Q x)))
  have h1 := (((hφ.differentiable one_ne_zero) (P x)).hasFDerivAt.comp x P.hasFDerivAt)
  have h2 := Lᗮ.subtypeL.hasFDerivAt.comp x
    (((hx.differentiable one_ne_zero) (Q x)).hasFDerivAt.comp x Q.hasFDerivAt)
  have e : (S.val.comp (fderiv ℝ (liftField L φ X) x)).toLinearMap =
      φ (P x) • (A.toLinearMap ∘ₗ Q.toLinearMap) +
      D.toLinearMap.smulRight (S.val (X (Q x))) := by
    rw [show fderiv ℝ (liftField L φ X) x = _ from (h1.smul h2).fderiv]
    ext1 v
    simp [D,A]
  rw [tangentialDiv, e, map_add, map_smul, LinearMap.trace_smulRight,
    LinearMap.trace_comp_comm']
  have hz : D.toLinearMap (S.val (X (Q x))) = 0 := by
    change fderiv ℝ φ (P x) (L.orthogonalProjectionOnto (S.val (X (Q x)))) = 0
    rw [perp L S hs, map_zero]
  rw [hz, add_zero]
  rfl

def equiv : (L × Fiber L m) ≃ᵐ B where
  toFun := assemble L
  invFun := split L
  left_inv := right L
  right_inv := left L
  measurable_toFun := (ca L).measurable
  measurable_invFun := ms L



/-- In the joined coordinates, the compression used in normalDiv acts
as orthogonal projection onto the transverse intersection. -/
lemma compression (S : G N m) (hs : joined L S) (v : Lᗮ) :
    (Lᗮ.orthogonalProjectionOnto (S.val v) : E N) =
      (Lᗮ ⊓ planeSubspace S : Submodule ℝ (E N)).starProjection (v : E N) := by
  have hv : S.val v ∈ Lᗮ :=
    Submodule.orthogonalProjectionOnto_eq_zero_iff.mp (perp L S hs v)
  have e : S.val = (planeSubspace S).starProjection :=
    (isStarProjection_iff_eq_starProjection_range.mp S.prop.1).choose_spec
  change Lᗮ.starProjection (S.val v) = _
  rw [Submodule.starProjection_eq_self_iff.mpr hv]
  symm
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact ⟨hv, (show S.val v ∈ S.val.range from ⟨v, rfl⟩)⟩
  · apply Submodule.orthogonal_le (show Lᗮ ⊓ planeSubspace S ≤ planeSubspace S from inf_le_right)
    rw [e]
    exact Submodule.sub_starProjection_mem_orthogonal _

lemma liftTest {φ : L → ℝ} {X : Lᗮ → Lᗮ} (hφ : ContDiff ℝ 1 φ)
    (hx : ContDiff ℝ 1 X) : ContDiff ℝ 1 (liftField L φ X) := by
  change ContDiff ℝ 1 (fun x => φ (L.orthogonalProjectionOnto x) •
    Lᗮ.subtypeL (X (Lᗮ.orthogonalProjectionOnto x)))
  fun_prop

lemma liftValue {φ : L → ℝ} {X : Lᗮ → Lᗮ} (hφ : ContDiff ℝ 1 φ)
    (hx : ContDiff ℝ 1 X) (p : L × Fiber L m) (hp : joined L p.2.2) :
    φ p.1 * normalDiv L X p.2 =
    tangentialDiv (assemble L p).2 (liftField L φ X) (assemble L p).1.val := by
  refine Eq.trans ?_ (div_lift L hφ hx p.2.2 hp (assemble L p).1.val).symm
  exact congrArg (fun z : L × Fiber L m => φ z.1 * normalDiv L X z.2) (right L p).symm

lemma stationary (hs : C.Stationary) (he : (volume.prod W).map (assemble L) = C.val)
    (hj : ∀ p ∈ W.support, joined L p.2)
    (X : Lᗮ → Lᗮ) (hx : ContDiff ℝ 1 X) (hk : HasCompactSupport X) :
    ∫ p, normalDiv L X p ∂W = 0 := by
  let φ := (bump L).normed volume
  have hφ : ContDiff ℝ 1 φ := (bump L).contDiff_normed
  have h1 : ∫ u, φ u = 1 := (bump L).integral_normed
  have hd := liftTest L hφ hx
  let Y : VariationTest (univ : Set (E N)) := ⟨liftField L φ X, hd,
    liftCompact L (bump L).hasCompactSupport_normed hk, subset_univ _⟩
  refine Eq.trans ?_ (hs Y)
  unfold firstVariation
  have hem : MeasurableEmbedding (assemble (m := m) L) := (equiv L).measurableEmbedding
  rw [← he, hem.integral_map]
  have heq := integral_prod_mul (μ := volume) (ν := W) φ (normalDiv L X)
  rw [h1, one_mul] at heq
  refine heq.symm.trans ?_
  apply integral_congr_ae
  have ha : ∀ᵐ p ∂volume.prod W, p.2 ∈ W.support :=
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure L)) (ν := W)).ae (p := fun q => q ∈ W.support) Measure.support_mem_ae
  filter_upwards [ha] with p hp
  exact liftValue L hφ hx p (hj _ hp)

end ProductProof
open ProductProof

theorem cone_product : ConeProductSpec.statement := by
  intro N m C hm hn hs hi hc L hL
  obtain ⟨ht, M, he, hj, hd⟩ := translation_spine C hm hn hs hi hc
  have eq : M = L := SetLike.coe_injective (he.trans hL.symm)
  subst M
  have hj' : ∀ p ∈ C.val.support, joined L p.2 :=
    fun p hp => join_plane L _ (hj p hp)
  have hinv : ∀ y ∈ L, C.TranslationInvariant y := by
    intro y hy
    have hy' : y ∈ C.spine := hL ▸ (show y ∈ (L : Set (E N)) from hy)
    exact (ht y).2.2.2.mp hy'.2.2
  obtain ⟨W, hw, hp⟩ := product L C hinv
  have ha := reassemble L C W hp
  have hw' := ProductProof.support L C W ha hj'
  refine ⟨hj', W, radon L C W hp, hw', ha, stationary L C W hs ha hw', ?_⟩
  intro t ht
  obtain ⟨M, θ, T, hrep, _⟩ := hi
  exact scale_factor L C W hd hp t ht
    ((constancy_radial C 0 hm hs (SpineProof.constant C hm hs hc 0 rfl)).2
      ⟨M, θ, T, hrep⟩ t ht)

end A056.Varifold

