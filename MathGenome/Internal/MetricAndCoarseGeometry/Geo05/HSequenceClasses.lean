import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HMixedProducts
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HRayClasses
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HSequenceClasses
import Mathlib.Tactic.Linarith

/-! The Gromov sequence boundary and the canonical map from the ray boundary. -/

namespace Geo05

open Metric

universe u

variable {X : Type u} [MetricSpace X] {o p : X} {κ : ℝ}

theorem abs_gromovProduct_sub_le (o p x y : X) :
    |gromovProduct o x y - gromovProduct p x y| ≤ dist o p := by
  rw [abs_le]
  unfold gromovProduct
  have hx := dist_triangle o p x
  have hy := dist_triangle o p y
  have hx' := dist_triangle p o x
  have hy' := dist_triangle p o y
  rw [dist_comm p o] at hx' hy'
  constructor <;> linarith

theorem mixedProductsDiverge_basepoint_iff (o p : X) (a b : ℕ → X) :
    MixedProductsDiverge o a b ↔ MixedProductsDiverge p a b := by
  have transfer (q r : X) (h : MixedProductsDiverge q a b) :
      MixedProductsDiverge r a b := by
    intro R
    obtain ⟨N, hN⟩ := h (R + dist q r)
    refine ⟨N, fun n k hn hk => ?_⟩
    have hprod := hN n k hn hk
    have hdiff := (abs_le.mp (abs_gromovProduct_sub_le q r (a n) (b k))).2
    linarith
  exact ⟨transfer o p, transfer p o⟩

theorem isGromovSequence_basepoint_iff (o p : X) (a : ℕ → X) :
    IsGromovSequence o a ↔ IsGromovSequence p a :=
  mixedProductsDiverge_basepoint_iff o p a a

abbrev sequenceEquivalent (a b : GromovSequence o) : Prop :=
  SequenceClassSpec.sequenceEquivalent a b

theorem sequenceEquivalent_equivalence (h : ProductInequality o κ) :
    Equivalence (@sequenceEquivalent X _ o) := by
  constructor
  · exact fun a => a.property
  · intro a b hab R
    obtain ⟨N, hN⟩ := hab R
    exact ⟨N, fun n k hn hk => gromovProduct_comm o (b.val n) (a.val k) ▸ hN k n hk hn⟩
  · intro a b c hab hbc R
    obtain ⟨N, hN⟩ := hab (R + κ)
    obtain ⟨M, hM⟩ := hbc (R + κ)
    refine ⟨max N M, fun n k hn hk => ?_⟩
    have hab' := hN n (max N M) ((le_max_left N M).trans hn) (le_max_left N M)
    have hbc' := hM (max N M) k (le_max_right N M) ((le_max_right N M).trans hk)
    have hmin := lt_min hab' hbc'
    have hprod := h.2 (a.val n) (b.val (max N M)) (c.val k)
    linarith

abbrev SequenceBoundary (o : X) : Type u :=
  SequenceClassSpec.SequenceBoundary o

abbrev SequenceBoundary.ofSequence (a : GromovSequence o) : SequenceBoundary o :=
  SequenceClassSpec.sequenceClass a

theorem SequenceBoundary.ofSequence_eq_iff (h : ProductInequality o κ)
    (a b : GromovSequence o) :
    ofSequence a = ofSequence b ↔ sequenceEquivalent a b :=
  (sequenceEquivalent_equivalence h).quot_mk_eq_iff a b

private def sequenceAtOrigin (q r : X) (a : GromovSequence q) : GromovSequence r :=
  ⟨a.val, (isGromovSequence_basepoint_iff q r a.val).mp a.property⟩

/-- Change the basepoint while keeping each representing sequence. -/
def SequenceBoundary.changeOrigin (q r : X) : SequenceBoundary q ≃ SequenceBoundary r where
  toFun := Quot.map (sequenceAtOrigin q r)
    (fun {a b} hab => (mixedProductsDiverge_basepoint_iff q r a.val b.val).mp hab)
  invFun := Quot.map (sequenceAtOrigin r q)
    (fun {a b} hab => (mixedProductsDiverge_basepoint_iff r q a.val b.val).mp hab)
  left_inv x := Quot.induction_on x fun a => by
    change ofSequence (sequenceAtOrigin r q (sequenceAtOrigin q r a)) = ofSequence a
    rfl
  right_inv x := Quot.induction_on x fun a => by
    change ofSequence (sequenceAtOrigin q r (sequenceAtOrigin r q a)) = ofSequence a
    rfl

theorem sequenceBoundary_changeOrigin (o p : X) :
    ∃ e : SequenceBoundary o ≃ SequenceBoundary p,
      ∀ (a : GromovSequence o) (b : GromovSequence p), a.val = b.val →
        e (SequenceBoundary.ofSequence a) = SequenceBoundary.ofSequence b := by
  refine ⟨SequenceBoundary.changeOrigin o p, fun a b hab => ?_⟩
  exact congrArg SequenceBoundary.ofSequence (Subtype.ext hab : sequenceAtOrigin o p a = b)

abbrev raySamples (a : GeodesicRay o) : ℕ → X := SequenceClassSpec.raySamples a

private theorem ray_dist (a : GeodesicRay o) (s t : Set.Ici (0 : ℝ)) :
    dist (a.val s) (a.val t) = |(s : ℝ) - (t : ℝ)| :=
  a.property.1.dist_eq s t

private theorem ray_dist_origin (a : GeodesicRay o) (t : Set.Ici (0 : ℝ)) :
    dist o (a.val t) = (t : ℝ) := by
  let z : Set.Ici (0 : ℝ) := ⟨0, Set.mem_Ici.mpr le_rfl⟩
  calc
    dist o (a.val t) = dist (a.val z) (a.val t) :=
      congrArg (fun x => dist x (a.val t)) a.property.2.symm
    _ = |0 - (t : ℝ)| := ray_dist a z t
    _ = (t : ℝ) := by rw [zero_sub, abs_neg, abs_of_nonneg t.property]

private theorem ray_gromovProduct (a : GeodesicRay o) (s t : Set.Ici (0 : ℝ)) :
    gromovProduct o (a.val s) (a.val t) = min (s : ℝ) (t : ℝ) := by
  rw [gromovProduct_eq, ray_dist_origin, ray_dist_origin, ray_dist]
  rcases le_total (s : ℝ) (t : ℝ) with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem raySamples_isGromovSequence (p : X) (a : GeodesicRay o) :
    IsGromovSequence p (raySamples a) := by
  apply (isGromovSequence_basepoint_iff o p _).mp
  intro R
  obtain ⟨N, hN⟩ := exists_nat_gt R
  refine ⟨N, fun n k hn hk => ?_⟩
  change R < gromovProduct o (a.val _) (a.val _)
  rw [ray_gromovProduct]
  exact lt_min (hN.trans_le (Nat.cast_le.mpr hn)) (hN.trans_le (Nat.cast_le.mpr hk))

theorem raySamples_product_lower_bound (h : ProductInequality o κ)
    (a : GeodesicRay o) (b : GeodesicRay p)
    (hab : MixedProductsDiverge o (raySamples a) (raySamples b))
    (t : Set.Ici (0 : ℝ)) :
    (t : ℝ) - dist o p - 2 * κ ≤ gromovProduct o (a.val t) (b.val t) := by
  obtain ⟨N, hN⟩ := hab (t : ℝ)
  obtain ⟨M, hM⟩ := exists_nat_gt (t : ℝ)
  let n := max N M
  let s : Set.Ici (0 : ℝ) := ⟨(n : ℝ), Set.mem_Ici.mpr (Nat.cast_nonneg n)⟩
  have hts : (t : ℝ) ≤ (s : ℝ) := hM.le.trans (Nat.cast_le.mpr (le_max_right N M))
  have hfar : (t : ℝ) < gromovProduct o (a.val s) (b.val s) :=
    hN n n (le_max_left N M) (le_max_left N M)
  have ha : gromovProduct o (a.val t) (a.val s) = (t : ℝ) := by
    rw [ray_gromovProduct, min_eq_left hts]
  have hb : (t : ℝ) - dist o p ≤ gromovProduct o (b.val s) (b.val t) := by
    have hdiff := (abs_le.mp (abs_gromovProduct_sub_le o p (b.val s) (b.val t))).1
    rw [ray_gromovProduct, min_eq_right hts] at hdiff
    linarith
  have h₁ := h.2 (a.val t) (a.val s) (b.val s)
  rw [ha, min_eq_left hfar.le] at h₁
  have hmin : (t : ℝ) - dist o p - κ ≤
      min (gromovProduct o (a.val t) (b.val s)) (gromovProduct o (b.val s) (b.val t)) :=
    le_min (by linarith [dist_nonneg (x := o) (y := p)]) (by linarith [h.1])
  linarith [h.2 (a.val t) (b.val s) (b.val t)]

theorem raySamples_dist_le (h : ProductInequality o κ)
    (a : GeodesicRay o) (b : GeodesicRay p)
    (hab : MixedProductsDiverge o (raySamples a) (raySamples b)) (t : Set.Ici (0 : ℝ)) :
    dist (a.val t) (b.val t) ≤ 3 * dist o p + 4 * κ := by
  have hprod := raySamples_product_lower_bound h a b hab t
  rw [gromovProduct_eq, ray_dist_origin] at hprod
  have hrad := dist_triangle o p (b.val t)
  rw [ray_dist_origin b] at hrad
  linarith

private theorem raySamples_mixedProductsDiverge_of_hausdorffEDist_lt_top
    (a : GeodesicRay o) (b : GeodesicRay p)
    (h : hausdorffEDist (Set.range a.val) (Set.range b.val) < ⊤) :
    MixedProductsDiverge o (raySamples a) (raySamples b) := by
  let D := hausdorffEDist (Set.range a.val) (Set.range b.val)
  let R := D.toReal + 1
  have hD : D < ENNReal.ofReal R := by
    change D < ENNReal.ofReal (D.toReal + 1)
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one,
      ENNReal.ofReal_toReal h.ne, ENNReal.ofReal_one]
    exact ENNReal.lt_add_right h.ne one_ne_zero
  have hequal (s : Set.Ici (0 : ℝ)) : dist (a.val s) (b.val s) ≤ 2 * R + dist o p := by
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := exists_edist_lt_of_hausdorffEDist_lt
      (Set.mem_range_self s) hD
    have hnear := edist_lt_ofReal.mp ht
    have hst : |(s : ℝ) - (t : ℝ)| ≤ dist o p + dist (a.val s) (b.val t) := by
      have h₁ := dist_triangle4 o p (b.val t) (a.val s)
      have h₂ := dist_triangle4 p o (a.val s) (b.val t)
      rw [ray_dist_origin a, ray_dist_origin b, dist_comm (b.val t) (a.val s)] at h₁
      rw [ray_dist_origin a, ray_dist_origin b, dist_comm p o] at h₂
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have htriangle := dist_triangle (a.val s) (b.val t) (b.val s)
    rw [ray_dist b, abs_sub_comm] at htriangle
    linarith
  intro K
  obtain ⟨N, hN⟩ := exists_nat_gt (K + R + dist o p)
  refine ⟨N, fun n k hn hk => ?_⟩
  let s : Set.Ici (0 : ℝ) := ⟨(n : ℝ), Set.mem_Ici.mpr (Nat.cast_nonneg n)⟩
  let t : Set.Ici (0 : ℝ) := ⟨(k : ℝ), Set.mem_Ici.mpr (Nat.cast_nonneg k)⟩
  change K < gromovProduct o (a.val s) (b.val t)
  have hmin : K + R + dist o p < min (s : ℝ) (t : ℝ) :=
    lt_min (hN.trans_le (Nat.cast_le.mpr hn)) (hN.trans_le (Nat.cast_le.mpr hk))
  rw [← ray_gromovProduct b] at hmin
  have hrad := dist_triangle p o (b.val t)
  rw [dist_comm p o, ray_dist_origin b] at hrad
  have htriangle := dist_triangle (a.val s) (b.val s) (b.val t)
  simp only [gromovProduct_eq, ray_dist_origin] at hmin ⊢
  linarith [hequal s]

theorem raySamples_mixedProductsDiverge_iff (h : ProductInequality o κ)
    (a : GeodesicRay o) (b : GeodesicRay p) :
    MixedProductsDiverge o (raySamples a) (raySamples b) ↔
      hausdorffEDist (Set.range a.val) (Set.range b.val) < ⊤ := by
  refine ⟨fun hab => ?_, raySamples_mixedProductsDiverge_of_hausdorffEDist_lt_top a b⟩
  have hR : 0 ≤ 3 * dist o p + 4 * κ := by linarith [h.1, dist_nonneg (x := o) (y := p)]
  refine (hausdorffEDist_le_of_mem_edist (r := ENNReal.ofReal (3 * dist o p + 4 * κ))
    ?_ ?_).trans_lt ENNReal.ofReal_lt_top
  · rintro _ ⟨t, rfl⟩
    exact ⟨b.val t, Set.mem_range_self t, (edist_le_ofReal hR).mpr
      (raySamples_dist_le h a b hab t)⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨a.val t, Set.mem_range_self t, (edist_le_ofReal hR).mpr
      (dist_comm (a.val t) (b.val t) ▸ raySamples_dist_le h a b hab t)⟩

/-- The Gromov sequence obtained by sampling a ray at integer times. -/
def rayGromovSequence (p : X) (a : GeodesicRay o) : GromovSequence p :=
  ⟨raySamples a, raySamples_isGromovSequence p a⟩

/-- Send a ray class to the class of its integer samples. -/
def RayBoundary.toSequenceBoundary (h : ProductInequality o κ) :
    RayBoundary o → SequenceBoundary o :=
  Quot.map (rayGromovSequence o)
    (fun {a b} hab => (raySamples_mixedProductsDiverge_iff h a b).mpr hab)

@[simp]
theorem RayBoundary.toSequenceBoundary_ofRay (h : ProductInequality o κ) (a : GeodesicRay o) :
    toSequenceBoundary h (ofRay a) = SequenceBoundary.ofSequence (rayGromovSequence o a) :=
  rfl

theorem RayBoundary.toSequenceBoundary_injective (h : ProductInequality o κ) :
    Function.Injective (toSequenceBoundary h) := by
  intro x y
  refine Quot.induction_on x (fun a => ?_)
  refine Quot.induction_on y (fun b => ?_)
  change toSequenceBoundary h (ofRay a) = toSequenceBoundary h (ofRay b) → ofRay a = ofRay b
  rw [toSequenceBoundary_ofRay, toSequenceBoundary_ofRay,
    SequenceBoundary.ofSequence_eq_iff h, ofRay_eq_iff]
  exact (raySamples_mixedProductsDiverge_iff h a b).mp

theorem rayBoundary_toSequenceBoundary (h : ProductInequality o κ) :
    ∃ f : RayBoundary o → SequenceBoundary o, Function.Injective f ∧
      ∀ (a : GeodesicRay o) (b : GromovSequence o), raySamples a = b.val →
        f (RayBoundary.ofRay a) = SequenceBoundary.ofSequence b := by
  refine ⟨RayBoundary.toSequenceBoundary h, RayBoundary.toSequenceBoundary_injective h, ?_⟩
  intro a b hab
  rw [RayBoundary.toSequenceBoundary_ofRay]
  exact congrArg SequenceBoundary.ofSequence (Subtype.ext hab : rayGromovSequence o a = b)

end Geo05
