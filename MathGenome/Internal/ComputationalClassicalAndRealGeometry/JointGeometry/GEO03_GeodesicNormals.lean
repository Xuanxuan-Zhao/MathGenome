import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_GeodesicNormals
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_Klein

set_option autoImplicit false

noncomputable section

namespace JointGeometry.GeodesicNormals

open GeodesicNormalsSpecs SpaceFormSpecs LorentzDistanceSpecs
open P202.HyperboloidData (Ambient)
open P202.Geometry.HyperboloidModel (lorentz_add_left lorentz_add_right lorentz_smul_left
  lorentz_smul_right lorentz_comm)
open Set

abbrev normalPlane := GeodesicNormalsSpecs.normalPlane

local notation "B" => P202.Geometry.HyperboloidModel.lorentz
local notation "V" => Ambient 2

private theorem pairing (x y : V) :
    B x y = x.1 0 * y.1 0 + x.1 1 * y.1 1 - x.2 * y.2 := by
  simp [P202.Geometry.HyperboloidModel.lorentz, P202.HyperboloidData.lorentz,
    P202.HyperboloidData.spatialDot, Fin.sum_univ_two]

private theorem ambient_ext {x y : V}
    (h0 : x.1 0 = y.1 0) (h1 : x.1 1 = y.1 1) (ht : x.2 = y.2) : x = y := by
  exact Prod.ext (funext fun i => Fin.cases h0 (fun j => Fin.cases h1 (fun k => k.elim0) j) i) ht

/-- The Lorentz cross product, with the ordinary cross product's time coordinate negated. -/
private def cross (x y : V) : V :=
  (![x.1 1 * y.2 - x.2 * y.1 1, x.2 * y.1 0 - x.1 0 * y.2],
    x.1 1 * y.1 0 - x.1 0 * y.1 1)

private theorem cross_left (x y : V) : B x (cross x y) = 0 := by
  simp [pairing, cross]
  ring

private theorem cross_right (x y : V) : B y (cross x y) = 0 := by
  simp [pairing, cross]
  ring

private theorem cross_sq (x y : V) :
    B (cross x y) (cross x y) = B x y ^ 2 - B x x * B y y := by
  simp [pairing, cross]
  ring

private theorem cross_triple (x y z : V) :
    cross x (cross y z) = B x y • z - B x z • y := by
  apply ambient_ext <;>
    simp [cross, pairing, smul_eq_mul] <;> ring

private theorem cross_swap (x y : V) : cross y x = -cross x y := by
  apply ambient_ext <;> simp [cross] <;> ring

private theorem smul_of_cross_eq_zero {x w : V} (hw : w ≠ 0) (h : cross x w = 0) :
    ∃ a : ℝ, a • w = x := by
  have h0 := congrArg (fun v : V => v.1 0) h
  have h1 := congrArg (fun v : V => v.1 1) h
  have ht := congrArg Prod.snd h
  simp [cross] at h0 h1 ht
  by_cases hw0 : w.1 0 = 0
  · by_cases hw1 : w.1 1 = 0
    · have hwt : w.2 ≠ 0 := fun hwt => hw (ambient_ext hw0 hw1 hwt)
      refine ⟨x.2 / w.2, ambient_ext ?_ ?_ ?_⟩
      · change x.2 / w.2 * w.1 0 = x.1 0
        rw [hw0, mul_zero]
        have hzero : x.1 0 * w.2 = 0 := by
          simpa [hw0] using (sub_eq_zero.mp h1).symm
        exact ((mul_eq_zero.mp hzero).resolve_right hwt).symm
      · change x.2 / w.2 * w.1 1 = x.1 1
        rw [hw1, mul_zero]
        have hzero : x.1 1 * w.2 = 0 := by
          simpa [hw1] using sub_eq_zero.mp h0
        exact ((mul_eq_zero.mp hzero).resolve_right hwt).symm
      · exact div_mul_cancel₀ _ hwt
    · refine ⟨x.1 1 / w.1 1, ambient_ext ?_ (div_mul_cancel₀ _ hw1) ?_⟩
      · change x.1 1 / w.1 1 * w.1 0 = x.1 0
        rw [hw0, mul_zero]
        have hzero : x.1 0 * w.1 1 = 0 := by
          simpa [hw0] using (sub_eq_zero.mp ht).symm
        exact ((mul_eq_zero.mp hzero).resolve_right hw1).symm
      · change x.1 1 / w.1 1 * w.2 = x.2
        rw [div_mul_eq_mul_div, div_eq_iff hw1]
        exact sub_eq_zero.mp h0
  · refine ⟨x.1 0 / w.1 0, ambient_ext (div_mul_cancel₀ _ hw0) ?_ ?_⟩
    · change x.1 0 / w.1 0 * w.1 1 = x.1 1
      rw [div_mul_eq_mul_div, div_eq_iff hw0]
      exact (sub_eq_zero.mp ht).symm
    · change x.1 0 / w.1 0 * w.2 = x.2
      rw [div_mul_eq_mul_div, div_eq_iff hw0]
      exact (sub_eq_zero.mp h1).symm

private theorem perpendicular_iff {x y : V} (hxy : cross x y ≠ 0) (z : V) :
    B x z = 0 ∧ B y z = 0 ↔ ∃ a : ℝ, a • cross x y = z := by
  constructor
  · rintro ⟨hx, hy⟩
    apply smul_of_cross_eq_zero hxy
    rw [cross_triple, lorentz_comm z x, lorentz_comm z y, hx, hy, zero_smul, zero_smul,
      sub_self]
  · rintro ⟨a, rfl⟩
    rw [lorentz_smul_right, lorentz_smul_right, cross_left, cross_right, mul_zero]
    exact ⟨rfl, rfl⟩

private theorem self_hyperboloid (p : Hyperboloid 2) : B p.val p.val = -1 := by
  simpa only [P202.Geometry.HyperboloidModel.lorentz, one_pow] using p.property.1

private theorem time_ne_zero {x : V} (hx : x ≠ 0) (h : B x x ≤ 0) : x.2 ≠ 0 := by
  intro ht
  rw [pairing, ht, zero_mul, sub_zero] at h
  apply hx
  apply ambient_ext _ _ ht
  · change x.1 0 = 0
    nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.1 1)]
  · change x.1 1 = 0
    nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.1 1)]

private theorem future_normalize {x : V} (hx : B x x < 0) :
    ∃ (p : Hyperboloid 2) (a : ℝ), p.val = a • x := by
  have htime : x.2 ≠ 0 := time_ne_zero (by
    intro h
    simp [h, pairing] at hx) hx.le
  let a : ℝ := (if 0 < x.2 then 1 else -1) / Real.sqrt (-B x x)
  have hroot : 0 < Real.sqrt (-B x x) := Real.sqrt_pos.2 (neg_pos.2 hx)
  have hsq : a ^ 2 * (-B x x) = 1 := by
    dsimp [a]
    rw [div_pow, Real.sq_sqrt (neg_pos.2 hx).le, div_mul_cancel₀ _ (neg_pos.2 hx).ne']
    split <;> norm_num
  have hnorm : B (a • x) (a • x) = -1 := by
    rw [lorentz_smul_left, lorentz_smul_right]
    linear_combination -hsq
  have hpos : 0 < (a • x).2 := by
    change 0 < a * x.2
    dsimp [a]
    split
    · exact mul_pos (div_pos zero_lt_one hroot) (by assumption)
    · rename_i h
      exact mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos (by norm_num) hroot)
        (lt_of_le_of_ne (le_of_not_gt h) htime)
  exact ⟨⟨a • x, by simpa only [P202.Geometry.HyperboloidModel.lorentz, one_pow] using hnorm,
    hpos⟩, a, rfl⟩


private theorem mem_normalPlane {m x : V} : x ∈ normalPlane m ↔ B m x = 0 :=
  Iff.rfl

private theorem sub_right (x y z : V) : B x (y - z) = B x y - B x z := by
  simp [pairing]
  ring

private theorem frame_span {p e : V}
    (hp : B p p = -1) (he : B e e = 1) (hpe : B p e = 0) :
    Submodule.span ℝ ({p, e} : Set V) = normalPlane (cross p e) := by
  have hcp : B (cross p e) p = 0 := (lorentz_comm _ _).trans (cross_left p e)
  have hce : B (cross p e) e = 0 := (lorentz_comm _ _).trans (cross_right p e)
  have hcc : B (cross p e) (cross p e) = 1 := by rw [cross_sq, hp, he, hpe]; norm_num
  have hc : cross p e ≠ 0 := by
    intro h
    simp [h, pairing] at hcc
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact hcp
    · rcases Set.mem_singleton_iff.mp hx with rfl
      exact hce
  · intro x hx
    have hx := mem_normalPlane.mp hx
    let y : V := (-B p x) • p + B e x • e
    have hpy : B p (x - y) = 0 := by
      simp only [y, sub_right, lorentz_add_right, lorentz_smul_right, hp, hpe]
      ring
    have hey : B e (x - y) = 0 := by
      simp only [y, sub_right, lorentz_add_right, lorentz_smul_right, he, lorentz_comm e p, hpe]
      ring
    obtain ⟨a, ha⟩ := (perpendicular_iff hc (x - y)).mp ⟨hpy, hey⟩
    have hcy : B (cross p e) (x - y) = 0 := by
      simp only [y, sub_right, lorentz_add_right, lorentz_smul_right, hx, hcp, hce]
      ring
    rw [← ha, lorentz_smul_right, hcc, mul_one] at hcy
    rw [hcy, zero_smul, eq_comm, sub_eq_zero] at ha
    exact Submodule.mem_span_pair.mpr ⟨-B p x, B e x, ha.symm⟩

private theorem future_frame (m : V) (hm : B m m = 1) :
    ∃ (p : Hyperboloid 2) (e : V), B p.val e = 0 ∧ B e e = 1 ∧ cross p.val e = m := by
  let t : V := (0, 1)
  have hmt : B m t = -m.2 := by simp [pairing, t]
  have htm : B t m = -m.2 := (lorentz_comm _ _).trans hmt
  have htt : B t t = -1 := by simp [pairing, t]
  let x := t + m.2 • m
  have hmx : B m x = 0 := by
    simp [x, lorentz_add_right, lorentz_smul_right, hmt, hm]
  have hxx : B x x < 0 := by
    simp only [x, lorentz_add_left, lorentz_add_right, lorentz_smul_left, lorentz_smul_right,
      hmt, htm, htt, hm]
    nlinarith [sq_nonneg m.2]
  obtain ⟨p, a, ha⟩ := future_normalize hxx
  have hmp : B m p.val = 0 := by rw [ha, lorentz_smul_right, hmx, mul_zero]
  have hpm := (lorentz_comm p.val m).trans hmp
  refine ⟨p, cross m p.val, cross_right _ _, ?_, ?_⟩
  · rw [cross_sq, hmp, hm, self_hyperboloid p]
    norm_num
  · rw [cross_triple, hpm, self_hyperboloid p, zero_smul, neg_one_smul, zero_sub, neg_neg]

theorem lorentzPlane_iff : lorentzPlane_iffType := by
  intro W
  constructor
  · rintro ⟨p, e, hp, hpe, he, rfl⟩
    refine ⟨cross p e, ?_, frame_span hp he hpe⟩
    change B (cross p e) (cross p e) = 1
    change B p p = -1 at hp
    change B e e = 1 at he
    change B p e = 0 at hpe
    rw [cross_sq, hp, he, hpe]
    norm_num
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨p, e, hpe, he, hm'⟩ := future_frame m hm
    exact ⟨p.val, e, self_hyperboloid p, hpe, he,
      hm' ▸ (frame_span (self_hyperboloid p) he hpe).symm⟩

theorem geodesicLine_iff : GeodesicNormalsSpecs.geodesicLine_iffType := by
  intro S g C hS hg hC L
  rw [LorentzDistance.geodesicLine_iff hS hg hC L]
  constructor
  · rintro ⟨W, hW, rfl⟩
    obtain ⟨m, hm, rfl⟩ := lorentzPlane_iff W |>.mp hW
    exact ⟨m, hm, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨normalPlane m, (lorentzPlane_iff _).mpr ⟨m, hm, rfl⟩, rfl⟩

private theorem sectionOf_neg (m : V) : sectionOf (-m) = sectionOf m := by
  ext p
  change B (-m) p.val = 0 ↔ B m p.val = 0
  rw [← neg_one_smul ℝ m, lorentz_smul_left, neg_one_mul, neg_eq_zero]

theorem section_eq_iff : section_eq_iffType := by
  intro m n hm hn
  change B m m = 1 at hm
  change B n n = 1 at hn
  constructor
  · intro hsections
    obtain ⟨p, e, hpe, he, hcross⟩ := future_frame m hm
    have hmp : B m p.val = 0 := by rw [← hcross, lorentz_comm, cross_left]
    have hme : B m e = 0 := by rw [← hcross, lorentz_comm, cross_right]
    have hnp : B n p.val = 0 := by
      have hmem : p ∈ sectionOf m := hmp
      rw [hsections] at hmem
      exact hmem
    let a : ℝ := if 0 ≤ e.2 then 1 else -1
    have hasq : a ^ 2 = 1 := by dsimp [a]; split <;> norm_num
    have ha : a ≠ 0 := by
      intro h
      simp [h] at hasq
    have hat : 0 ≤ a * e.2 := by
      dsimp [a]
      split
      · simpa
      · rename_i h
        simpa using (le_of_lt (lt_of_not_ge h))
    have hr : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    let x := Real.sqrt 2 • p.val + a • e
    have hxx : B x x = -1 := by
      simp only [x, lorentz_add_left, lorentz_add_right, lorentz_smul_left, lorentz_smul_right,
        self_hyperboloid p, he, hpe, lorentz_comm e p.val]
      linear_combination hasq - hr
    have hxt : 0 < x.2 := by
      change 0 < Real.sqrt 2 * p.val.2 + a * e.2
      exact add_pos_of_pos_of_nonneg
        (mul_pos (Real.sqrt_pos.2 (by norm_num)) p.property.2) hat
    let q : Hyperboloid 2 := ⟨x, by
      simpa only [P202.Geometry.HyperboloidModel.lorentz, one_pow] using hxx, hxt⟩
    have hq : q ∈ sectionOf m := by
      change B m x = 0
      simp [x, lorentz_add_right, lorentz_smul_right, hmp, hme]
    rw [hsections] at hq
    change B n x = 0 at hq
    have hne : B n e = 0 := by
      simpa [x, lorentz_add_right, lorentz_smul_right, hnp, ha] using hq
    have hm0 : m ≠ 0 := by
      intro hx
      simp [hx, pairing] at hm
    obtain ⟨b, hb⟩ := (perpendicular_iff (by rwa [hcross]) n).mp
      ⟨(lorentz_comm _ _).trans hnp, (lorentz_comm _ _).trans hne⟩
    rw [hcross] at hb
    rw [← hb, lorentz_smul_left, lorentz_smul_right, hm, mul_one] at hn
    have hbval : b = 1 ∨ b = -1 := by
      apply sq_eq_sq_iff_eq_or_eq_neg.mp
      simpa [pow_two] using hn
    rcases hbval with rfl | rfl
    · exact Or.inl (by simpa using hb.symm)
    · exact Or.inr (by simpa using hb.symm)
  · rintro (rfl | rfl)
    · rfl
    · exact (sectionOf_neg m).symm

theorem commonOrthogonal : commonOrthogonalType := by
  intro m n hm hn hne
  change B m m = 1 at hm
  change B n n = 1 at hn
  have hm0 : m ≠ 0 := by
    intro h
    simp [h, pairing] at hm
  have hc : cross m n ≠ 0 := by
    intro h
    have hh : cross n m = 0 := by rw [cross_swap, h, neg_zero]
    obtain ⟨a, ha⟩ := smul_of_cross_eq_zero hm0 hh
    have hnormal : B (a • m) (a • m) = 1 := ha ▸ hn
    rw [lorentz_smul_left, lorentz_smul_right, hm, mul_one] at hnormal
    have hs : a = 1 ∨ a = -1 := by
      apply sq_eq_sq_iff_eq_or_eq_neg.mp
      simpa [pow_two] using hnormal
    apply hne
    exact (section_eq_iff m n hm hn).mpr (by
      rcases hs with rfl | rfl
      · exact Or.inl (by simpa using ha.symm)
      · exact Or.inr (by simpa using ha.symm))
  refine ⟨cross m n, hc, perpendicular_iff hc, ?_, ?_, ?_⟩
  all_goals
    have hs : lorentz (cross m n) (cross m n) = |lorentz m n| ^ 2 - 1 := by
      change B (cross m n) (cross m n) = |B m n| ^ 2 - 1
      rw [cross_sq, hm, hn, mul_one, sq_abs]
    rw [hs]
    constructor <;> intro h <;> nlinarith [abs_nonneg (lorentz m n)]

private theorem sq_smul (a : ℝ) (w : V) : B (a • w) (a • w) = a ^ 2 * B w w := by
  rw [lorentz_smul_left, lorentz_smul_right]
  ring

private theorem unique_future_unit {w : V} (hw : B w w < 0) :
    ∃! p : Hyperboloid 2, ∃ a : ℝ, a • w = p.val := by
  obtain ⟨p, a, hpa⟩ := future_normalize hw
  refine ⟨p, ⟨a, hpa.symm⟩, ?_⟩
  intro q hq
  obtain ⟨b, hbq⟩ := hq
  have hp : B (a • w) (a • w) = -1 := hpa ▸ self_hyperboloid p
  have hq : B (b • w) (b • w) = -1 := hbq ▸ self_hyperboloid q
  have hs : b ^ 2 = a ^ 2 := by
    have h := hq.trans hp.symm
    rw [sq_smul, sq_smul] at h
    exact mul_right_cancel₀ hw.ne h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with rfl | h
  · exact Subtype.ext (hbq.symm.trans hpa.symm)
  · have hp0 := p.property.2
    have hq0 := q.property.2
    rw [hpa] at hp0
    rw [← hbq, h] at hq0
    change 0 < a * w.2 at hp0
    change 0 < -a * w.2 at hq0
    linarith

private abbrev timeOne (k : KleinSpecs.E 2) : V :=
  ((KleinSpecs.spatialCoordinates 2).symm k, 1)

private theorem timeOne_eq_iff (k l : KleinSpecs.E 2) :
    timeOne k = timeOne l ↔ k = l := by
  constructor
  · intro h
    exact (KleinSpecs.spatialCoordinates 2).symm.injective (congrArg Prod.fst h)
  · rintro rfl
    rfl

private theorem ideal_iff (m : V) (hm : B m m = 1) (k : KleinSpecs.E 2) :
    k ∈ idealPoints (sectionOf m) ↔ timeOne k ∈ normalPlane m ∧ B (timeOne k) (timeOne k) = 0 := by
  have hW : IsLorentzPlane (normalPlane m) := (lorentzPlane_iff _).mpr ⟨m, hm, rfl⟩
  change k ∈ closure (KleinSpecs.project '' {p : Hyperboloid 2 | p.val ∈ normalPlane m}) ∩
    Metric.sphere 0 1 ↔ _
  rw [Klein.idealEndpoints (normalPlane m) hW]
  rfl

private theorem unique_timeOne {w : V} (hw : w ≠ 0) (hq : B w w = 0) :
    ∃! k : KleinSpecs.E 2, ∃ a : ℝ, a • w = timeOne k := by
  have ht := time_ne_zero hw hq.le
  let k := KleinSpecs.spatialCoordinates 2 (w.2⁻¹ • w.1)
  have hk : w.2⁻¹ • w = timeOne k := by
    apply Prod.ext
    · change w.2⁻¹ • w.1 = (KleinSpecs.spatialCoordinates 2).symm k
      rw [show k = KleinSpecs.spatialCoordinates 2 (w.2⁻¹ • w.1) from rfl,
        ContinuousLinearEquiv.symm_apply_apply]
    · exact inv_mul_cancel₀ ht
  refine ⟨k, ⟨w.2⁻¹, hk⟩, ?_⟩
  rintro l ⟨a, ha⟩
  have ht' : a * w.2 = 1 := congrArg Prod.snd ha
  have hae : a = w.2⁻¹ := mul_right_cancel₀ ht (ht'.trans (inv_mul_cancel₀ ht).symm)
  exact (timeOne_eq_iff l k).mp (ha.symm.trans (hae ▸ hk))

theorem intersectionCounts : intersectionCountsType := by
  intro m n hm hn hne
  obtain ⟨w, hw, hwspan, htimelike, hnull, hspacelike⟩ := commonOrthogonal m n hm hn hne
  dsimp only
  have hint (p : Hyperboloid 2) :
      (p ∈ sectionOf m ∧ p ∈ sectionOf n) ↔ ∃ a : ℝ, a • w = p.val :=
    hwspan p.val
  have hideal (k : KleinSpecs.E 2) :
      (k ∈ idealPoints (sectionOf m) ∧ k ∈ idealPoints (sectionOf n)) ↔
        (∃ a : ℝ, a • w = timeOne k) ∧ B (timeOne k) (timeOne k) = 0 := by
    rw [ideal_iff m hm, ideal_iff n hn, ← hwspan]
    tauto
  have noInterior (h : 0 ≤ B w w) : Disjoint (sectionOf m) (sectionOf n) := by
    apply Set.disjoint_left.mpr
    intro p hmp hnp
    obtain ⟨a, ha⟩ := (hint p).mp ⟨hmp, hnp⟩
    have hp := self_hyperboloid p
    rw [← ha, sq_smul] at hp
    linarith [mul_nonneg (sq_nonneg a) h]
  have noIdeal (h : B w w ≠ 0) : Disjoint (idealPoints (sectionOf m)) (idealPoints (sectionOf n)) := by
    apply Set.disjoint_left.mpr
    intro k hmk hnk
    obtain ⟨⟨a, ha⟩, hkk⟩ := (hideal k).mp ⟨hmk, hnk⟩
    have ha0 : a ≠ 0 := by
      have ht : a * w.2 = 1 := congrArg Prod.snd ha
      intro hz
      simp [hz] at ht
    rw [← ha, sq_smul] at hkk
    exact (mul_ne_zero (pow_ne_zero 2 ha0) h) hkk
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h := htimelike.mpr h
    exact ⟨(existsUnique_congr hint).mpr (unique_future_unit h), noIdeal h.ne⟩
  · intro h
    have h : B w w = 0 := hnull.mpr h
    refine ⟨noInterior h.ge, ?_⟩
    have hk (k : KleinSpecs.E 2) :
        (k ∈ idealPoints (sectionOf m) ∧ k ∈ idealPoints (sectionOf n)) ↔
          ∃ a : ℝ, a • w = timeOne k := by
      rw [hideal k]
      refine ⟨And.left, ?_⟩
      rintro ⟨a, ha⟩
      exact ⟨⟨a, ha⟩, by rw [← ha, sq_smul, h, mul_zero]⟩
    exact (existsUnique_congr hk).mpr (unique_timeOne hw h)
  · intro h
    have h := hspacelike.mpr h
    exact ⟨noInterior h.le, noIdeal h.ne'⟩

end JointGeometry.GeodesicNormals
