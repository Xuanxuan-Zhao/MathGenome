import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_IntersectionChoices
import MathGenome.Internal.D07.Ch15.QuadraticTowerIffIntersectionCoordinates
import Mathlib.Tactic.FieldSimp

namespace JointGeometry.IntersectionChoices

open D07.Ch15.StraightedgeCompass
open D07.Ch15.QuadraticTowerIffIntersectionCoordinates
open Specs.JointGeometry.IntersectionChoices

private theorem linePoint_injective {M : IntermediateField ℚ ℝ} {a d : M × M}
    (hd : d.1 ≠ 0 ∨ d.2 ≠ 0) : Function.Injective (linePoint a d) := by
  intro s t h
  rcases hd with hx | hy
  · have he := congrArg Prod.fst h
    change (a.1 : ℝ) + s * (d.1 : ℝ) = (a.1 : ℝ) + t * (d.1 : ℝ) at he
    exact mul_right_cancel₀ (by exact_mod_cast hx) (add_left_cancel he)
  · have he := congrArg Prod.snd h
    change (a.2 : ℝ) + s * (d.2 : ℝ) = (a.2 : ℝ) + t * (d.2 : ℝ) at he
    exact mul_right_cancel₀ (by exact_mod_cast hy) (add_left_cancel he)

private theorem mem_range_linePoint {M : IntermediateField ℚ ℝ} (a d : M × M)
    (hd : d.1 ≠ 0 ∨ d.2 ≠ 0) (p : Point) :
    p ∈ Set.range (linePoint a d) ↔
      (d.1 : ℝ) * (p.2 - (a.2 : ℝ)) = (d.2 : ℝ) * (p.1 - (a.1 : ℝ)) := by
  constructor
  · rintro ⟨t, rfl⟩
    dsimp [linePoint]
    ring
  · intro h
    rcases hd with hx | hy
    · have hx' : (d.1 : ℝ) ≠ 0 := by exact_mod_cast hx
      refine ⟨(p.1 - (a.1 : ℝ)) / (d.1 : ℝ), Prod.ext ?_ ?_⟩
      · dsimp [linePoint]
        field_simp
        ring
      · dsimp [linePoint]
        field_simp
        linear_combination -h
    · have hy' : (d.2 : ℝ) ≠ 0 := by exact_mod_cast hy
      refine ⟨(p.2 - (a.2 : ℝ)) / (d.2 : ℝ), Prod.ext ?_ ?_⟩
      · dsimp [linePoint]
        field_simp
        linear_combination h
      · dsimp [linePoint]
        field_simp
        ring

private theorem parametrize_line (M : IntermediateField ℚ ℝ) (a b : Point)
    (ha : HasCoordinates M a) (hb : HasCoordinates M b) (hab : a ≠ b) :
    ∃ x d : M × M, (d.1 ≠ 0 ∨ d.2 ≠ 0) ∧
      (Curve.line a b).locus = Set.range (linePoint x d) ∧
      ∀ t : ℝ, linePoint x d t = (a.1 + t * (b.1 - a.1), a.2 + t * (b.2 - a.2)) := by
  let x : M × M := (⟨a.1, ha.1⟩, ⟨a.2, ha.2⟩)
  let d : M × M := (⟨b.1 - a.1, M.sub_mem hb.1 ha.1⟩, ⟨b.2 - a.2, M.sub_mem hb.2 ha.2⟩)
  have hd : d.1 ≠ 0 ∨ d.2 ≠ 0 := by
    by_contra! h
    have h₁ : b.1 - a.1 = 0 := congrArg Subtype.val h.1
    have h₂ : b.2 - a.2 = 0 := congrArg Subtype.val h.2
    exact hab (Prod.ext (sub_eq_zero.mp h₁).symm (sub_eq_zero.mp h₂).symm)
  refine ⟨x, d, hd, ?_, fun _ ↦ rfl⟩
  ext p
  exact (mem_range_linePoint x d hd p).symm

private theorem second_line_test (a b c d : Point) (t : ℝ) :
    (a.1 + t * (b.1 - a.1), a.2 + t * (b.2 - a.2)) ∈ (Curve.line c d).locus ↔
      (d.1 - c.1) * (a.2 - c.2) - (d.2 - c.2) * (a.1 - c.1) =
        t * directionDet a b c d := by
  change (d.1 - c.1) * (a.2 + t * (b.2 - a.2) - c.2) =
    (d.2 - c.2) * (a.1 + t * (b.1 - a.1) - c.1) ↔ _
  unfold directionDet
  constructor <;> intro h <;> linear_combination h

theorem line_line : LineLine := by
  intro M S a b c d hS ha hc
  obtain ⟨xa, da, _, hL, hp⟩ := parametrize_line M a b (hS a ha.1) (hS b ha.2.1) ha.2.2
  obtain ⟨xc, dc, _, hK, hq⟩ := parametrize_line M c d (hS c hc.1) (hS d hc.2.1) hc.2.2
  let E := (d.1 - c.1) * (a.2 - c.2) - (d.2 - c.2) * (a.1 - c.1)
  have test (t : ℝ) : linePoint xa da t ∈ (Curve.line c d).locus ↔
      E = t * directionDet a b c d := by
    rw [hp]
    exact second_line_test a b c d t
  have hxa : linePoint xa da 0 = a := by rw [hp]; simp
  have hxc : linePoint xc dc 0 = c := by rw [hq]; simp
  have haL : a ∈ (Curve.line a b).locus := by
    rw [hL, ← hxa]
    exact ⟨0, rfl⟩
  constructor
  · intro hdet
    let t₀ := E / directionDet a b c d
    have hroot : E = t₀ * directionDet a b c d :=
      ((eq_div_iff hdet).mp rfl).symm
    have hmemL : linePoint xa da t₀ ∈ (Curve.line a b).locus := by
      rw [hL]
      exact ⟨t₀, rfl⟩
    have hmemK := (test t₀).mpr hroot
    refine ⟨linePoint xa da t₀, ?_, nonparallel_lines M a b c d _
      (hS a ha.1) (hS b ha.2.1) (hS c hc.1) (hS d hc.2.1) hdet hmemL hmemK⟩
    ext p
    constructor
    · rintro ⟨hpl, hpk⟩
      rw [hL] at hpl
      obtain ⟨t, rfl⟩ := hpl
      have ht : t = t₀ := mul_right_cancel₀ hdet (((test t).mp hpk).symm.trans hroot)
      simp [ht]
    · rintro (rfl : p = linePoint xa da t₀)
      exact ⟨hmemL, hmemK⟩
  · intro hdet
    have forward (p : Point) (hpl : p ∈ (Curve.line a b).locus) :
        p ∈ (Curve.line c d).locus ↔ a ∈ (Curve.line c d).locus := by
      rw [hL] at hpl
      obtain ⟨t, rfl⟩ := hpl
      rw [← hxa, test, test, hdet, mul_zero, mul_zero]
    have hdet' : directionDet c d a b = 0 := by
      unfold directionDet at *
      linear_combination -hdet
    have backward (p : Point) (hpk : p ∈ (Curve.line c d).locus) :
        p ∈ (Curve.line a b).locus ↔ c ∈ (Curve.line a b).locus := by
      rw [hK] at hpk
      obtain ⟨t, rfl⟩ := hpk
      have ht (u : ℝ) : linePoint xc dc u ∈ (Curve.line a b).locus ↔
          (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) = 0 := by
        rw [hq, second_line_test, hdet', mul_zero]
      rw [← hxc, ht, ht]
    constructor
    · refine ⟨fun h ↦ h ▸ haL, fun hak ↦ Set.Subset.antisymm ?_ ?_⟩
      · exact fun p hp' ↦ (forward p hp').mpr hak
      · exact fun p hp' ↦ (backward p hp').mpr ((backward a hak).mp haL)
    · refine ⟨fun h hak ↦ Set.disjoint_left.mp h haL hak, fun h ↦ ?_⟩
      exact Set.disjoint_left.mpr fun _ hp' hk' ↦ h ((forward _ hp').mp hk')

private theorem real_discrim {M : IntermediateField ℚ ℝ} (A B C : M) :
    discrim (A : ℝ) (B : ℝ) (C : ℝ) = (discrim A B C : M) := by
  have hfour : ((4 : M) : ℝ) = 4 := map_ofNat (algebraMap M ℝ) 4
  simp [discrim, hfour]

private theorem quadratic_section_of_range (M : IntermediateField ℚ ℝ)
    (a d : M × M) (hd : d.1 ≠ 0 ∨ d.2 ≠ 0) (c : Point) (hc : HasCoordinates M c)
    (r : M) : QuadraticSection M (Set.range (linePoint a d)) c r := by
  let x : M := a.1 - ⟨c.1, hc.1⟩
  let y : M := a.2 - ⟨c.2, hc.2⟩
  let A : M := d.1 ^ 2 + d.2 ^ 2
  let B : M := 2 * (d.1 * x + d.2 * y)
  let C : M := x ^ 2 + y ^ 2 - r
  have hA : 0 < (A : ℝ) := by
    change 0 < (d.1 : ℝ) ^ 2 + (d.2 : ℝ) ^ 2
    rcases hd with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (by exact_mod_cast h)) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (by exact_mod_cast h))
  have expand (t : ℝ) : squaredDistance (linePoint a d t) c - (r : ℝ) =
      (A : ℝ) * (t * t) + (B : ℝ) * t + (C : ℝ) := by
    dsimp [squaredDistance, linePoint, A, B, C, x, y]
    rw [show ((2 : M) : ℝ) = 2 from map_ofNat (algebraMap M ℝ) 2]
    ring
  have mem_test (t : ℝ) : linePoint a d t ∈ circleLocus c r ↔
      (A : ℝ) * (t * t) + (B : ℝ) * t + (C : ℝ) = 0 := by
    change squaredDistance (linePoint a d t) c = (r : ℝ) ↔ _
    rw [← expand, sub_eq_zero]
  refine ⟨a, d, A, B, C, hd, rfl, hA, expand, ?_, ?_, ?_⟩
  · intro hΔ
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro p ⟨⟨t, rfl⟩, h⟩
    have hs := discrim_eq_sq_of_quadratic_eq_zero ((mem_test t).mp h)
    rw [real_discrim] at hs
    linarith [sq_nonneg (2 * (A : ℝ) * t + (B : ℝ))]
  · intro hΔ
    let t₀ : M := -B / (2 * A)
    have root (t : ℝ) : linePoint a d t ∈ circleLocus c r ↔ t = (t₀ : ℝ) := by
      rw [mem_test, quadratic_eq_zero_iff_of_discrim_eq_zero hA.ne' (by rwa [real_discrim])]
      rfl
    refine ⟨linePoint a d t₀, ?_, ?_⟩
    · ext p
      constructor
      · rintro ⟨⟨t, rfl⟩, ht⟩
        rw [(root t).mp ht]
        exact Set.mem_singleton _
      · rintro (rfl : p = linePoint a d t₀)
        exact ⟨⟨t₀, rfl⟩, (root t₀).mpr rfl⟩
    · exact ⟨M.add_mem a.1.2 (M.mul_mem t₀.2 d.1.2),
        M.add_mem a.2.2 (M.mul_mem t₀.2 d.2.2)⟩
  · intro hΔ
    let Δ := discrim A B C
    let s := Real.sqrt (Δ : ℝ)
    let tPlus := (-(B : ℝ) + s) / (2 * (A : ℝ))
    let tMinus := (-(B : ℝ) - s) / (2 * (A : ℝ))
    have hs : 0 < s := Real.sqrt_pos.2 hΔ
    have hsq : discrim (A : ℝ) (B : ℝ) (C : ℝ) = s * s := by
      rw [real_discrim, Real.mul_self_sqrt hΔ.le]
    have root (t : ℝ) : linePoint a d t ∈ circleLocus c r ↔ t = tPlus ∨ t = tMinus := by
      rw [mem_test, quadratic_eq_zero_iff hA.ne' hsq]
    have hne : tPlus ≠ tMinus := by
      intro h
      have he := congrArg (fun z : ℝ ↦ z * (2 * (A : ℝ))) h
      dsimp only [tPlus, tMinus] at he
      rw [div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hA.ne'),
        div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hA.ne')] at he
      linarith
    obtain ⟨hf, hdeg⟩ := sqrt_extension_degree M Δ hΔ.le
    refine ⟨linePoint a d tPlus, linePoint a d tMinus, (linePoint_injective hd).ne hne,
      ?_, hf, hdeg, ?_⟩
    · ext p
      constructor
      · rintro ⟨⟨t, rfl⟩, ht⟩
        rcases (root t).mp ht with rfl | rfl
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
      · intro hp
        rcases Set.mem_insert_iff.mp hp with rfl | hp
        · exact ⟨⟨tPlus, rfl⟩, (root tPlus).mpr (Or.inl rfl)⟩
        · rcases Set.mem_singleton_iff.mp hp with rfl
          exact ⟨⟨tMinus, rfl⟩, (root tMinus).mpr (Or.inr rfl)⟩
    · rintro p ⟨⟨t, rfl⟩, ht⟩
      let K := sqrtExtension M Δ
      have base (z : M) : (z : ℝ) ∈ K := K.algebraMap_mem z
      have hsm : s ∈ K := IntermediateField.mem_adjoin_simple_self M _
      have denom : 2 * (A : ℝ) ∈ K := K.mul_mem (by norm_num) (base A)
      have hm : t ∈ K := by
        rcases (root t).mp ht with rfl | rfl
        · exact K.div_mem (K.add_mem (K.neg_mem (base B)) hsm) denom
        · exact K.div_mem (K.sub_mem (K.neg_mem (base B)) hsm) denom
      exact ⟨K.add_mem (base a.1) (K.mul_mem hm (base d.1)),
        K.add_mem (base a.2) (K.mul_mem hm (base d.2))⟩

theorem line_circle : LineCircle := by
  intro M S a b c u v hS hl hk
  obtain ⟨x, d, hd, heq, _⟩ := parametrize_line M a b (hS a hl.1) (hS b hl.2.1) hl.2.2
  rw [heq]
  exact quadratic_section_of_range M x d hd c (hS c hk.1)
    ⟨squaredDistance u v, squared_distance_mem M u v (hS u hk.2.1) (hS v hk.2.2)⟩

private theorem parametrize_linear_locus {M : IntermediateField ℚ ℝ} (A B C : M)
    (hAB : A ≠ 0 ∨ B ≠ 0) :
    ∃ a d : M × M, (d.1 ≠ 0 ∨ d.2 ≠ 0) ∧
      linearLocus A B C = Set.range (linePoint a d) := by
  let N : M := A ^ 2 + B ^ 2
  let a : M × M := (-A * C / N, -B * C / N)
  let d : M × M := (-B, A)
  have hN : (N : ℝ) ≠ 0 := by
    apply ne_of_gt
    change 0 < (A : ℝ) ^ 2 + (B : ℝ) ^ 2
    rcases hAB with hA | hB
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (by exact_mod_cast hA)) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (by exact_mod_cast hB))
  have ha : (A : ℝ) * (a.1 : ℝ) + (B : ℝ) * (a.2 : ℝ) + (C : ℝ) = 0 := by
    dsimp [a]
    field_simp
    dsimp [N]
    ring
  have hd : d.1 ≠ 0 ∨ d.2 ≠ 0 := by
    simpa [d, or_comm] using hAB
  refine ⟨a, d, hd, ?_⟩
  ext p
  rw [mem_range_linePoint a d hd]
  change (A : ℝ) * p.1 + (B : ℝ) * p.2 + (C : ℝ) = 0 ↔
    -(B : ℝ) * (p.2 - (a.2 : ℝ)) = (A : ℝ) * (p.1 - (a.1 : ℝ))
  constructor <;> intro h <;> linear_combination ha - h

theorem distinct_center_circles : DistinctCenterCircles := by
  intro M S c u v e w z hS hc he hce
  let x : M := ⟨c.1, (hS c hc.1).1⟩
  let y : M := ⟨c.2, (hS c hc.1).2⟩
  let x' : M := ⟨e.1, (hS e he.1).1⟩
  let y' : M := ⟨e.2, (hS e he.1).2⟩
  let r : M := ⟨squaredDistance u v, squared_distance_mem M u v (hS u hc.2.1) (hS v hc.2.2)⟩
  let s : M := ⟨squaredDistance w z, squared_distance_mem M w z (hS w he.2.1) (hS z he.2.2)⟩
  let A : M := x' + x' - (x + x)
  let B : M := y' + y' - (y + y)
  let C : M := x ^ 2 + y ^ 2 - r - (x' ^ 2 + y' ^ 2 - s)
  have hAB : A ≠ 0 ∨ B ≠ 0 := by
    by_contra! h
    have hx : e.1 + e.1 - (c.1 + c.1) = 0 := congrArg Subtype.val h.1
    have hy : e.2 + e.2 - (c.2 + c.2) = 0 := congrArg Subtype.val h.2
    exact hce (Prod.ext (by linarith) (by linarith))
  have haxis (p : Point) : p ∈ linearLocus A B C ↔
      squaredDistance p c - squaredDistance u v = squaredDistance p e - squaredDistance w z := by
    change (A : ℝ) * p.1 + (B : ℝ) * p.2 + (C : ℝ) = 0 ↔ _
    dsimp [A, B, C, x, y, x', y', r, s]
    unfold squaredDistance
    constructor <;> intro h <;> linear_combination h
  refine ⟨A, B, C, hAB, haxis, ?_, ?_⟩
  · ext p
    change (squaredDistance p c = squaredDistance u v ∧ squaredDistance p e = squaredDistance w z) ↔
      p ∈ linearLocus A B C ∧ squaredDistance p c = squaredDistance u v
    rw [haxis]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨by simp [h₁, h₂], h₁⟩
    · rintro ⟨h, h₁⟩
      exact ⟨h₁, by linarith⟩
  · obtain ⟨a, d, hd, hL⟩ := parametrize_linear_locus A B C hAB
    rw [hL]
    exact quadratic_section_of_range M a d hd c (hS c hc.1) r

theorem concentric_circles : ConcentricCircles := by
  intro c u v w z
  refine ⟨?_, concentric_circles_disjoint c u v w z⟩
  intro h
  ext p
  change squaredDistance p c = squaredDistance u v ↔ squaredDistance p c = squaredDistance w z
  rw [h]

theorem zero_radius : ZeroRadius := by
  intro M S c u v hS hc h
  refine ⟨?_, hS c hc.1⟩
  ext p
  rw [Set.mem_singleton_iff]
  change squaredDistance p c = squaredDistance u v ↔ p = c
  rw [h]
  constructor
  · intro hp
    unfold squaredDistance at hp
    have h₁ : (p.1 - c.1) ^ 2 = 0 := by nlinarith [sq_nonneg (p.1 - c.1), sq_nonneg (p.2 - c.2)]
    have h₂ : (p.2 - c.2) ^ 2 = 0 := by nlinarith [sq_nonneg (p.1 - c.1), sq_nonneg (p.2 - c.2)]
    exact Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp h₁)) (sub_eq_zero.mp (sq_eq_zero_iff.mp h₂))
  · rintro rfl
    simp [squaredDistance]

private theorem quadratic_section_finite {M : IntermediateField ℚ ℝ} {L : Set Point}
    {c : Point} {r : ℝ} (h : QuadraticSection M L c r) : (L ∩ circleLocus c r).Finite := by
  obtain ⟨a, d, A, B, C, _, _, _, _, hneg, hzero, hpos⟩ := h
  rcases lt_trichotomy ((discrim A B C : M) : ℝ) 0 with h | h | h
  · rw [hneg h]
    exact Set.finite_empty
  · obtain ⟨p, hp, _⟩ := hzero h
    rw [hp]
    exact Set.finite_singleton p
  · obtain ⟨p, q, _, hpq, _⟩ := hpos h
    rw [hpq]
    exact (Set.finite_singleton q).insert p

theorem distinct_available_intersections : DistinctAvailableIntersections := by
  intro M S k l hS hk hl hne
  have hfinite : (k.locus ∩ l.locus).Finite := by
    cases k with
    | line a b =>
      cases l with
      | line c d =>
        obtain ⟨hn, hz⟩ := line_line M S a b c d hS hk hl
        by_cases h : directionDet a b c d = 0
        · obtain ⟨he, hd⟩ := hz h
          rw [Set.disjoint_iff_inter_eq_empty.mp (hd.mpr (fun hm ↦ hne (he.mpr hm)))]
          exact Set.finite_empty
        · obtain ⟨p, hp, _⟩ := hn h
          rw [hp]
          exact Set.finite_singleton p
      | circle c u v =>
        exact quadratic_section_finite (line_circle M S a b c u v hS hk hl)
    | circle c u v =>
      cases l with
      | line a b =>
        rw [Set.inter_comm]
        exact quadratic_section_finite (line_circle M S a b c u v hS hl hk)
      | circle e w z =>
        by_cases h : c = e
        · subst e
          obtain ⟨he, hd⟩ := concentric_circles c u v w z
          rw [Set.disjoint_iff_inter_eq_empty.mp (hd (fun hm ↦ hne (he hm)))]
          exact Set.finite_empty
        · obtain ⟨A, B, C, _, _, heq, hs⟩ := distinct_center_circles M S c u v e w z hS hk hl h
          rw [heq]
          exact quadratic_section_finite hs
  exact ⟨hfinite, fun p hp ↦ intersection_coordinates M S p hS ⟨k, l, hk, hl, hne, hfinite, hp⟩⟩

end JointGeometry.IntersectionChoices
