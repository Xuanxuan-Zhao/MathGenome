import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C04_01
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GZonoidDifference
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C06_A01
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GBlaschke
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GValuationData
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace Pointwise
namespace A056.Geometry
open private cts from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GRotationDerivatives
namespace Zonoid
variable {n : ℕ}
local instance : IsFiniteMeasure (σ n) := by unfold σ; infer_instance

private def bar (v : E n) : ConvexBody (E n) :=
  ⟨segment ℝ (-v) v, convex_segment _ _, by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop), ⟨v, right_mem_segment _ _ _⟩⟩

private lemma bar_support (v u : E n) : bodySupport (bar v) u = |⟪u,v⟫| := by
  rw [real_inner_comm v u]
  apply le_antisymm
  · obtain ⟨x,hx,he⟩ := (support_max (bar v) u).1
    obtain ⟨a,b,ha,hb,hab,rfl⟩ := (show x ∈ segment ℝ (-v) v from hx)
    dsimp at he
    rw [← he, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_neg_left]
    calc
      _ ≤ a * |⟪v,u⟫| + b * |⟪v,u⟫| :=
        add_le_add (mul_le_mul_of_nonneg_left (neg_le_abs _) ha)
          (mul_le_mul_of_nonneg_left (le_abs_self _) hb)
      _ = _ := by rw [← add_mul, hab, one_mul]
  · rw [abs_eq_max_neg]
    apply max_le
    · exact inner_le_bodySupport (K := bar v) (right_mem_segment ℝ (-v) v) u
    · rw [← inner_neg_left]
      exact inner_le_bodySupport (K := bar v) (left_mem_segment ℝ (-v) v) u

private def H (K : ConvexBody (E n)) : C(UnitSphere n, ℝ) :=
  ⟨fun u => bodySupport K u.val, (continuous_bodySupport K).comp continuous_subtype_val⟩

private lemma iso : Isometry (H (n := n)) := by
  apply Isometry.of_dist_eq
  intro K L
  apply le_antisymm
  · apply (ContinuousMap.dist_le dist_nonneg).2
    intro u
    rw [Real.dist_eq]
    exact (dist_le_iff_support K L _ dist_nonneg).1 le_rfl u.val
      (by simp [Metric.mem_sphere])
  · apply (dist_le_iff_support K L _ dist_nonneg).2
    intro u hu
    rw [← Real.dist_eq]
    exact ContinuousMap.dist_apply_le_dist (f := H K) (g := H L)
      ⟨u, by simpa [Metric.mem_sphere] using hu⟩

private lemma reflect_support (K : ConvexBody (E n)) :
    -(K : Set (E n)) = (K : Set (E n)) ↔ SphereEven (H K) := by
  let L : ConvexBody (E n) := ⟨-(K : Set (E n)), K.convex.neg, K.isCompact.neg, K.nonempty.neg⟩
  have eq (u : UnitSphere n) : H L u = H K (-u) := by
    change bodySupport L u.val = bodySupport K (-u.val)
    unfold bodySupport
    congr 1
    ext t
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨-x, Set.mem_neg.mp hx, by simp⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨-x, Set.mem_neg.mpr (by simpa), by simp⟩
  constructor
  · intro h u
    rw [← eq, show L = K from SetLike.coe_injective h]
  · intro h
    exact congrArg (fun B : ConvexBody (E n) => (B : Set (E n)))
      (iso.injective (show H L = H K from ContinuousMap.ext fun u => (eq u).trans (h u)))

private lemma zero_support (u : E n) : bodySupport 0 u = 0 := by
  obtain ⟨x,hx,he⟩ := (support_max 0 u).1
  have : x = 0 := hx
  dsimp at he
  rw [← he, this, inner_zero_left]

private def finiteBars (n : ℕ) : Set (ConvexBody (E n)) :=
  {P | ∃ (m : ℕ) (a : Fin m → E n),
    (P : Set (E n)) = ∑ i, segment ℝ (-(a i)) (a i)}

private lemma bars_sum {ι : Type} [Fintype ι] (v : ι → E n) :
    (∑ i, bar (v i)) ∈ finiteBars n := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨_, v ∘ e, ?_⟩
  let c : ConvexBody (E n) →+ Set (E n) :=
    ⟨⟨fun K => K, rfl⟩, fun _ _ => rfl⟩
  change c (∑ i, bar (v i)) = _
  rw [map_sum]
  exact (Fintype.sum_equiv e _ _ (fun i => rfl)).symm

private lemma hull_bars (F : UnitSphere n → C(UnitSphere n, ℝ))
    (hF : ∀ v, ∃ r : ℝ, 0 ≤ r ∧ ∀ u : UnitSphere n, F v u = r * |⟪u.val,v.val⟫|) :
    convexHull ℝ (range F) ⊆ H '' finiteBars n := by
  intro x hx
  obtain ⟨ι,inst,w,z,hw,_,hz,rfl⟩ := mem_convexHull_iff_exists_fintype.mp hx
  choose v hv using hz
  choose r hr he using hF
  let a := fun i => (w i * r (v i)) • (v i).val
  refine ⟨_, bars_sum a, ?_⟩
  let T : ConvexBody (E n) →+ C(UnitSphere n, ℝ) :=
    ⟨⟨H, ContinuousMap.ext fun u => zero_support u.val⟩,
      fun K L => ContinuousMap.ext fun u => support_add K L u.val⟩
  change T (∑ i, bar (a i)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  ext u
  change bodySupport (bar (a i)) u.val = w i * z i u
  rw [bar_support, ← hv i, he, ← mul_assoc]
  unfold a
  rw [real_inner_smul_right, abs_mul, abs_of_nonneg (mul_nonneg (hw i) (hr _))]

private lemma approx [NeZero n] (f : UnitSphere n → ℝ) (hf : Continuous f)
    (hp : ∀ v, 0 ≤ f v) :
    ∃ F : C(UnitSphere n, ℝ), (∀ u, F u = cosineTransform f u) ∧
      F ∈ closure (H '' finiteBars n) := by
  let k : C(UnitSphere n × UnitSphere n, ℝ) :=
    ⟨fun p => |⟪p.2.val,p.1.val⟫| * f p.1, by fun_prop⟩
  let A := k.curry
  have hi : Integrable A (σ n) :=
    A.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨∫ v, A v ∂σ n, fun u => ContinuousMap.integral_apply hi u, ?_⟩
  let : NeZero (σ n) := ⟨by unfold σ; exact Measure.toSphere_ne_zero _⟩
  let c := (σ n).real univ
  let B := fun v => c • A v
  have hB : convexHull ℝ (range B) ⊆ H '' finiteBars n := by
    apply hull_bars
    intro v
    refine ⟨c * f v, mul_nonneg measureReal_nonneg (hp v), fun u => ?_⟩
    change c * (|⟪u.val,v.val⟫| * f v) = _
    ring
  have hb := (convex_convexHull ℝ (range B)).closure.average_mem isClosed_closure
    (ae_of_all (σ n) fun v => subset_closure (subset_convexHull ℝ _ (mem_range_self v)))
    (show Integrable B (σ n) from hi.smul c)
  unfold B at hb
  rw [average_const_smul, measure_smul_average] at hb
  exact closure_mono hB hb

private lemma realize_limit {F : C(UnitSphere n, ℝ)}
    (hf : F ∈ closure (H '' finiteBars n)) :
    ∃ K : ConvexBody (E n), H K = F := by
  let r := dist F (H 0) + 1
  have hr : 0 ≤ r := by unfold r; positivity
  let B := r • unitBody (E n)
  obtain ⟨R,hR⟩ := B.isCompact.isBounded.subset_closedBall (0 : E n)
  have hc := ((isCompact_bodies_closedBall (0 : E n) R).image iso.continuous).isClosed
  suffices F ∈ H '' {K : ConvexBody (E n) | (K : Set (E n)) ⊆ Metric.closedBall 0 R} by
    obtain ⟨K,_,hK⟩ := this
    exact ⟨K,hK⟩
  apply hc.closure_subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨_,⟨K,_,rfl⟩,hk⟩ := Metric.mem_closure_iff.mp hf (min ε 1) (by positivity)
  refine ⟨H K, ⟨K, ?_, rfl⟩, (lt_min_iff.mp hk).1⟩
  have hd : dist K 0 ≤ r := by
    rw [← iso.dist_eq K 0]
    refine (dist_triangle (H K) F (H 0)).trans ?_
    rw [dist_comm (H K), add_comm]
    exact add_le_add le_rfl (lt_min_iff.mp hk).2.le
  have hle := ((dist_le_iff_parallel K 0 r hr).mp hd).1
  rw [zero_add] at hle
  exact Subset.trans (show (K : Set (E n)) ⊆ B from hle) hR

private lemma realize [NeZero n] (f : UnitSphere n → ℝ) (hf : Continuous f)
    (hp : ∀ v, 0 ≤ f v) :
    ∃ K, GZonoidDifferenceSpec.realization f K := by
  obtain ⟨F, he, hF⟩ := approx f hf hp
  obtain ⟨K,rfl⟩ := realize_limit hF
  refine ⟨K, ?_, (reflect_support K).mpr ?_, he, ?_⟩
  · apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨_,⟨P,⟨m,a,ha⟩,rfl⟩,hd⟩ := Metric.mem_closure_iff.mp hF ε hε
    exact ⟨P, ⟨m, fun i => -a i, a, ha⟩, by rwa [← iso.dist_eq K P]⟩
  · intro u
    rw [he, he]
    unfold cosineTransform
    apply integral_congr_ae
    filter_upwards with v
    change |⟪-u.val,v.val⟫| * f v = _
    rw [inner_neg_left, abs_neg]
  · intro ε hε
    obtain ⟨_,⟨P,⟨m,a,ha⟩,rfl⟩,hd⟩ := Metric.mem_closure_iff.mp hF ε hε
    refine ⟨P,m,a,ha,fun u => ?_⟩
    rw [← he, ← Real.dist_eq, dist_comm]
    exact lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist (f := H K) (g := H P) u) hd

end Zonoid

open Zonoid in
theorem zonoidDifference : GZonoidDifferenceSpec.difference := by
  intro n hn K hs hk
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨g,hg,eg,inv⟩ := C06_A01.inversion hn (H K) hk ((reflect_support K).mp hs)
  let p := fun v => max (g v) 0
  let m := fun v => max (-g v) 0
  have cp : Continuous p := (cts hg).max continuous_const
  have cm : Continuous m := (cts hg).neg.max continuous_const
  obtain ⟨P,hP⟩ := realize p cp (fun _ => le_max_right _ _)
  obtain ⟨M,hM⟩ := realize m cm (fun _ => le_max_right _ _)
  refine ⟨g,P,M,hg,eg,inv,hP,hM,iso.injective ?_⟩
  apply ContinuousMap.ext
  intro u
  change bodySupport (K + M) u.val = bodySupport P u.val
  rw [support_add, hP.2.2.1, hM.2.2.1]
  change H K u + _ = _
  rw [inv, ← eq_sub_iff_add_eq]
  let k := fun v : UnitSphere n => |⟪u.val,v.val⟫|
  have ck : Continuous k := (continuous_const.inner continuous_subtype_val).abs
  have : IsFiniteMeasure (σ n) := by unfold σ; infer_instance
  have ii (b : UnitSphere n → ℝ) (hb : Continuous b) :
      Integrable (fun v => k v * b v) (σ n) :=
    (ck.mul hb).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold cosineTransform
  rw [← integral_sub (ii p cp) (ii m cm)]
  apply integral_congr_ae
  filter_upwards with v
  change k v * g v = k v * p v - k v * m v
  rw [← mul_sub]
  congr 1
  unfold p m
  rcases le_total 0 (g v) with h|h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

end A056.Geometry
