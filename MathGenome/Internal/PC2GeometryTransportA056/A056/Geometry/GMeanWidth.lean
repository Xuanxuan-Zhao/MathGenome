import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GMeanWidth
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GMotionLaws
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.D01_01
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
open MeasureTheory Set Metric
open scoped Pointwise RealInnerProductSpace Topology
namespace A056.Geometry
namespace MeanWidth
open BMInterior
variable {n : ℕ} [NeZero n]

def H (K : ConvexBody (E n)) : C(UnitSphere n, ℝ) :=
  ⟨fun u => bodySupport K u.val, (continuous_bodySupport K).comp continuous_subtype_val⟩

def mean (K : ConvexBody (E n)) := ∫ u, H K u ∂σ₀ n

def rot (K : ConvexBody (E n)) (g : O n) : ConvexBody (E n) :=
  ⟨g.symm '' (K : Set (E n)), K.convex.linear_image g.symm.toLinearEquiv.toLinearMap,
    K.isCompact.image g.symm.continuous, K.nonempty.image _⟩

lemma rotH (K : ConvexBody (E n)) (g : O n) (u : UnitSphere n) :
    H (rot K g) u = H K (rotateSphere u g) := by
  change sSup ((fun x => ⟪x,u.val⟫) '' (g.symm '' (K : Set (E n)))) =
    sSup ((fun x => ⟪x,g u.val⟫) '' (K : Set (E n)))
  rw [image_image]
  simp only [LinearIsometryEquiv.inner_map_eq_flip, LinearIsometryEquiv.symm_symm]

lemma rotVol (K : ConvexBody (E n)) (g : O n) :
    volume (rot K g : Set (E n)) = volume (K : Set (E n)) := by
  have e : (rot K g : Set (E n)) = g ⁻¹' (K : Set (E n)) := by
    ext x
    exact ⟨by rintro ⟨y,hy,rfl⟩; simpa using hy,
      fun h => ⟨g x,h,g.symm_apply_apply x⟩⟩
  rw [e, g.measurePreserving.measure_preimage K.isCompact.measurableSet.nullMeasurableSet]

lemma invariant (f : C(UnitSphere n, ℝ)) (g : O n) :
    (∫ u, f (rotateSphere u g) ∂σ₀ n) = ∫ u, f u ∂σ₀ n := by
  have hc : Continuous (fun u : UnitSphere n => rotateSphere u g) :=
    (g.continuous.comp continuous_subtype_val).subtype_mk _
  exact (integral_map hc.measurable.aemeasurable f.continuous.aestronglyMeasurable).symm.trans
    (by rw [σ₀_invariant])

lemma intH (K : ConvexBody (E n)) : Integrable (H K) (σ₀ n) :=
  (H K).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma zeroPt (x : E n) : mean (pt x) = 0 := by
  have h := invariant (H (pt x)) (LinearIsometryEquiv.neg ℝ)
  have e : (fun u : UnitSphere n => H (pt x) (rotateSphere u (LinearIsometryEquiv.neg ℝ))) =
      fun u => - H (pt x) u := by
    funext u
    change bodySupport (pt x) (-u.val) = -bodySupport (pt x) u.val
    rw [pt_support, pt_support, inner_neg_right]
  rw [e, integral_neg] at h
  unfold mean
  linarith

lemma nonneg (K : ConvexBody (E n)) : 0 ≤ mean K := by
  obtain ⟨x,hx⟩ := K.nonempty
  rw [← zeroPt x]
  apply integral_mono (intH _) (intH _)
  intro u
  change bodySupport (pt x) u.val ≤ bodySupport K u.val
  rw [pt_support]
  exact inner_le_bodySupport (K := K) hx _

lemma average (hn : 2 ≤ n) (K : ConvexBody (E n)) (S : Set C(UnitSphere n, ℝ))
    (hc : Convex ℝ S) (hs : IsClosed S) (hr : ∀ g : O n, H (rot K g) ∈ S) :
    ContinuousMap.const (UnitSphere n) (mean K) ∈ S := by
  let F : C(SO n × UnitSphere n, ℝ) :=
    ⟨fun p => bodySupport K (p.1.val p.2.val), (continuous_bodySupport K).comp
      (((continuous_orthogonal_operator (E n)).comp (continuous_subtype_val.comp continuous_fst)).clm_apply
        (continuous_subtype_val.comp continuous_snd))⟩
  have hi : Integrable F.curry (rotationHaar n) :=
    F.curry.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e : (∫ g, F.curry g ∂rotationHaar n) = ContinuousMap.const (UnitSphere n) (mean K) := by
    ext u
    rw [ContinuousMap.integral_apply hi]
    have hm : Continuous (fun g : SO n => rotateSphere u g.val) := (continuous_rotateSphere u).comp (continuous_subtype_val (p := fun g => g ∈ SO n))
    change (∫ g : SO n, H K (rotateSphere u g.val) ∂rotationHaar n) = mean K
    unfold mean
    rw [← (rotation_sphere hn u).2, integral_map hm.measurable.aemeasurable
      (H K).continuous.aestronglyMeasurable]
  rw [← e]
  apply hc.integral_mem hs _ hi
  exact Filter.Eventually.of_forall fun g => by
    rw [show F.curry g = H (rot K g.val) from ContinuousMap.ext fun u => (rotH K g.val u).symm]
    exact hr _

lemma dim : 1 ≤ Module.finrank ℝ (E n) := by
  simpa [E] using (NeZero.one_le : 1 ≤ n)

lemma root_le (K L : ConvexBody (E n)) :
    R K ≤ R L ↔ volume.real (K : Set (E n)) ≤ volume.real (L : Set (E n)) := by
  have hp : 0 < (Module.finrank ℝ (E n) : ℝ) := by exact_mod_cast (dim (n := n))
  exact Real.rpow_le_rpow_iff measureReal_nonneg measureReal_nonneg (by positivity)

lemma ballSet (c : E n) {r : ℝ} (hr : 0 ≤ r) :
    (↑(r • unitBody (E n) + pt c) : Set (E n)) = closedBall c r := by
  rw [ConvexBody.coe_add, ConvexBody.coe_smul, show (pt c : Set (E n)) = {c} from rfl,
    show (unitBody (E n) : Set (E n)) = closedBall 0 1 from rfl, smul_unitClosedBall,
    Real.norm_of_nonneg hr, add_singleton, image_add_right]
  ext x
  simp [mem_closedBall, dist_eq_norm]

lemma ballVol (c : E n) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall c r) = (κ n).toReal * r^n := by
  rw [Measure.real, Measure.addHaar_closedBall _ c hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), κ_eq_ω, mul_comm]
  simp [E, ω, euclideanVolume]

lemma bound (hn : 2 ≤ n) (K : ConvexBody (E n)) :
    volume.real (K : Set (E n)) ≤ (κ n).toReal * mean K ^ n := by
  let S := {L : ConvexBody (E n) | R K ≤ R L}
  have hc : Convex ℝ (H '' S) := by
    rintro _ ⟨A,hA,rfl⟩ _ ⟨B,hB,rfl⟩ a b ha hb hab
    refine ⟨a • A + b • B, ?_, ContinuousMap.ext fun u => support_combination A B a b ha hb u.val⟩
    change R K ≤ R (a • A + b • B)
    have h : 1 - b = a := by linarith
    have bm : (1-b)*R A + b*R B ≤ R ((1-b) • A + b • B) :=
      (brunn_minkowski dim A B b ⟨hb,by linarith⟩).1
    rw [h] at bm
    exact le_trans (by
      calc
        R K = a * R K + b * R K := by rw [← add_mul, hab, one_mul]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hA ha) (mul_le_mul_of_nonneg_left hB hb)) bm
  have hm := nonneg K
  let B := mean K • unitBody (E n)
  have hav : H B ∈ closure (H '' S) := by
    have he : H B = ContinuousMap.const (UnitSphere n) (mean K) := by
      ext u
      change bodySupport (mean K • unitBody (E n)) u.val = mean K
      rw [support_smul _ _ hm, support_unitBody _ (by simpa using u.property), mul_one]
    rw [he]
    refine average hn K _ hc.closure isClosed_closure fun g => subset_closure ⟨rot K g, ?_, rfl⟩
    change R K ≤ R (rot K g)
    simp [R, Measure.real, rotVol]
  have hb : B ∈ closure S := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨_,⟨L,hL,rfl⟩,hd⟩ := Metric.mem_closure_iff.mp hav ε hε
    refine ⟨L,hL,lt_of_le_of_lt ((dist_le_iff_support B L _ dist_nonneg).2 ?_) hd⟩
    intro u hu
    exact (Real.dist_eq _ _ ▸ (ContinuousMap.dist_le dist_nonneg).mp le_rfl
      (⟨u,by simpa using hu⟩ : UnitSphere n) : |H B ⟨u,by simpa using hu⟩ - H L ⟨u,by simpa using hu⟩| ≤ _)
  have hv : volume (K : Set (E n)) ≤ volume (B : Set (E n)) := by
    refine closure_minimal (t := {L : ConvexBody (E n) | volume (K : Set (E n)) ≤ volume (L : Set (E n))})
      ?_ (isClosed_le continuous_const continuous_body_volume) hb
    intro L hL
    exact (ENNReal.toReal_le_toReal K.isCompact.measure_lt_top.ne L.isCompact.measure_lt_top.ne).mp
      ((root_le K L).mp hL)
  have he : (B : Set (E n)) = closedBall 0 (mean K) := by
    change (↑(mean K • unitBody (E n)) : Set (E n)) = _
    rw [ConvexBody.coe_smul, show (unitBody (E n) : Set (E n)) = closedBall 0 1 from rfl,
      smul_unitClosedBall, Real.norm_of_nonneg hm]
  rw [← ballVol (0 : E n) hm, ← he]
  exact ENNReal.toReal_mono B.isCompact.measure_lt_top.ne hv

lemma meanSum (K L : ConvexBody (E n)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    mean (a • K + b • L) = a * mean K + b * mean L := by
  have h : ⇑(H (a • K + b • L)) = fun u => a * H K u + b * H L u := by
    funext u
    exact support_combination K L a b ha hb u.val
  unfold mean
  rw [h, integral_add ((intH K).const_mul _) ((intH L).const_mul _),
    integral_const_mul, integral_const_mul]

lemma translate (hn : 2 ≤ n) (K : ConvexBody (E n))
    (hi : (interior (K : Set (E n))).Nonempty)
    (he : volume.real (K : Set (E n)) = (κ n).toReal * mean K ^ n)
    (g : O n) : ∃ b : E n, rot K g = K + pt b := by
  let L := rot K g
  have hv : volume (L : Set (E n)) = volume (K : Set (E n)) := rotVol K g
  have hj := (volume_pos_iff_interior_nonempty _ L.isCompact L.convex).mp
    (hv.symm ▸ (volume_pos_iff_interior_nonempty _ K.isCompact K.convex).mpr hi :
      0 < volume (L : Set (E n)))
  have hm : mean L = mean K := by
    unfold mean
    simp_rw [show ∀ u, H L u = H K (rotateSphere u g) from rotH K g]
    exact invariant _ _
  have hr : R L = R K := by unfold R Measure.real; rw [hv]
  let s : ℝ := 1/2
  have hs : s ∈ Ioo (0 : ℝ) 1 := by norm_num [s]
  let M := (1-s) • K + s • L
  have ht : mean M = mean K := by
    unfold M
    rw [meanSum K L (sub_nonneg.mpr hs.2.le) hs.1.le, hm]
    ring
  have hub : R M ≤ R K := (root_le M K).mpr (by rw [he, ← ht]; exact bound hn M)
  have bm := brunn_minkowski dim K L s (Ioo_subset_Icc_self hs)
  have eq : (1-s) * R K + s * R L = R M :=
    le_antisymm bm.1 (hub.trans (by rw [hr]; exact le_of_eq (by ring)))
  obtain ⟨a,ha,b,hb⟩ := ((bm.2 hs).1 hi hj).mp eq
  have el : L = a • K + pt b := SetLike.ext' (hb.trans (coe_copy K a b).symm)
  rw [el, shift, scale dim K ha.le] at hr
  have ea : a = 1 := mul_right_cancel₀ (Real.rpow_pos_of_pos (positive K hi) _).ne'
    (hr.trans (one_mul (R K)).symm)
  rw [ea, one_smul] at el
  exact ⟨b,el⟩

def linearH : E n →ₗ[ℝ] C(UnitSphere n, ℝ) where
  toFun x := H (pt x)
  map_add' x y := by
    ext u
    change bodySupport (pt (x+y)) u.val = bodySupport (pt x) u.val + bodySupport (pt y) u.val
    simp only [pt_support, inner_add_left]
  map_smul' a x := by
    ext u
    change bodySupport (pt (a • x)) u.val = a * bodySupport (pt x) u.val
    simp only [pt_support, real_inner_smul_left]

lemma rigidity (hn : 2 ≤ n) (K : ConvexBody (E n))
    (hi : (interior (K : Set (E n))).Nonempty)
    (he : volume.real (K : Set (E n)) = (κ n).toReal * mean K ^ n) :
    ∃ c : E n, ∃ r : ℝ, 0 < r ∧ (K : Set (E n)) = closedBall c r := by
  let P := LinearMap.range (linearH (n := n))
  let S := {f : C(UnitSphere n, ℝ) | H K - f ∈ P}
  have hs : IsClosed S := P.closed_of_finiteDimensional.preimage (continuous_const.sub continuous_id)
  have hc : Convex ℝ S := by
    intro f hf g hg a b ha hb hab
    change H K - (a • f + b • g) ∈ P
    have h := P.add_mem (P.smul_mem a (show H K - f ∈ P from hf))
      (P.smul_mem b (show H K - g ∈ P from hg))
    rwa [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul] at h
  have hr (g : O n) : H (rot K g) ∈ S := by
    obtain ⟨b,hb⟩ := translate hn K hi he g
    rw [hb]
    refine ⟨-b, ?_⟩
    ext u
    change bodySupport (pt (-b)) u.val = bodySupport K u.val - bodySupport (K + pt b) u.val
    rw [support_add, pt_support, pt_support, inner_neg_left]
    ring
  obtain ⟨c,hc'⟩ := average hn K S hc hs hr
  have hm : 0 < mean K := by
    refine (nonneg K).lt_of_ne ?_
    intro h
    rw [← h, zero_pow (NeZero.ne n), mul_zero] at he
    exact (positive K hi).ne' he
  refine ⟨c, mean K, hm, ?_⟩
  have e : K = mean K • unitBody (E n) + pt c := by
    apply eq_support
    intro u hu
    have h := DFunLike.congr_fun hc' (⟨u,by simpa using hu⟩ : UnitSphere n)
    change bodySupport (pt c) u = bodySupport K u - mean K at h
    rw [support_add, support_smul _ _ hm.le, support_unitBody u hu, h]
    ring
  exact (congrArg (fun L : ConvexBody (E n) => (L : Set (E n))) e).trans (ballSet c hm.le)

lemma sharp (K : ConvexBody (E n)) (c : E n) {r : ℝ} (hr : 0 < r)
    (he : (K : Set (E n)) = closedBall c r) :
    volume.real (K : Set (E n)) = (κ n).toReal * mean K ^ n := by
  have hu : mean (unitBody (E n)) = 1 := by
    have h : ⇑(H (unitBody (E n))) = fun _ => (1 : ℝ) :=
      funext fun u => support_unitBody _ (by simpa using u.property)
    unfold mean
    rw [h, integral_const]
    simp
  have e : K = r • unitBody (E n) + (1 : ℝ) • pt c := by
    rw [one_smul]
    exact SetLike.ext' (he.trans (ballSet c hr.le).symm)
  have hm : mean K = r := by
    rw [e, meanSum _ _ hr.le zero_le_one, hu, zeroPt]
    ring
  rw [he, hm, ballVol c hr.le]

end MeanWidth

open MeanWidth in
theorem mean_width_inequality : GMeanWidthSpec.mean_width_inequality := by
  intro n _ hn K
  refine ⟨nonneg K, bound hn K, fun hi => ⟨rigidity hn K hi, ?_⟩⟩
  rintro ⟨c,r,hr,he⟩
  exact sharp K c hr he

end A056.Geometry
