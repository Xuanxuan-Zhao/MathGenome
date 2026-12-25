import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_GeneralizedCircles
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_CircleImage
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Circle and line equations in coordinates based at the center of inversion. -/

open scoped InnerProductSpace

namespace JointGeometry.GEO03

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- The extended locus of a circle or line equation in coordinates based at `O`. -/
def circleLocus (O : P) (a : ℝ) (b : V) (c : ℝ) : Set (extendedPlane P) :=
  Specs.GEO03.circleLocus O a b c

@[simp]
theorem infinity_mem_circleLocus (O : P) (a : ℝ) (b : V) (c : ℝ) :
    none ∈ circleLocus O a b c ↔ a = 0 :=
  Iff.rfl

@[simp]
theorem some_mem_circleLocus (O p : P) (a : ℝ) (b : V) (c : ℝ) :
    some p ∈ circleLocus O a b c ↔ a * ‖p -ᵥ O‖ ^ 2 + 2 * ⟪b, p -ᵥ O⟫_ℝ + c = 0 :=
  Iff.rfl

private theorem center_mem_circleLocus (O : P) (a : ℝ) (b : V) (c : ℝ) :
    some O ∈ circleLocus O a b c ↔ c = 0 := by
  simp

private theorem dist_sq_in_coordinates (O p m : P) :
    dist p m ^ 2 = ‖p -ᵥ O‖ ^ 2 - 2 * ⟪m -ᵥ O, p -ᵥ O⟫_ℝ + ‖m -ᵥ O‖ ^ 2 := by
  rw [dist_eq_norm_vsub V, ← vsub_sub_vsub_cancel_right p m O, norm_sub_sq_real,
    real_inner_comm]

private theorem finiteCircle_eq_circleLocus (O m : P) (r : ℝ) (hr : 0 < r) :
    finiteCircle m r hr = circleLocus O 1 (-(m -ᵥ O)) (‖m -ᵥ O‖ ^ 2 - r ^ 2) := by
  ext x
  cases x with
  | none => simp
  | some p =>
    simp only [some_mem_finiteCircle, some_mem_circleLocus, one_mul, inner_neg_left]
    have h := dist_sq_in_coordinates O p m
    constructor
    · intro he
      rw [he] at h
      linarith
    · intro he
      apply (sq_eq_sq₀ dist_nonneg hr.le).mp
      linarith

private theorem circleLocus_eq_finiteCircle (O : P) {a : ℝ} (b : V) (c : ℝ) (ha : a ≠ 0)
    (h : 0 < ‖b‖ ^ 2 - a * c) :
    ∃ (m : P) (r : ℝ) (hr : 0 < r), circleLocus O a b c = finiteCircle m r hr := by
  let m := (-(1 / a) : ℝ) • b +ᵥ O
  let d := (‖b‖ ^ 2 - a * c) / a ^ 2
  have hd : 0 < d := div_pos h (sq_pos_of_ne_zero ha)
  refine ⟨m, Real.sqrt d, Real.sqrt_pos.2 hd, ?_⟩
  ext x
  cases x with
  | none => simp [ha]
  | some p =>
    have hv : m -ᵥ O = (-(1 / a) : ℝ) • b := vadd_vsub _ _
    have he := dist_sq_in_coordinates O p m
    rw [hv, real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at he
    have hmul :
        a * (dist p m ^ 2 - d) = a * ‖p -ᵥ O‖ ^ 2 + 2 * ⟪b, p -ᵥ O⟫_ℝ + c := by
      rw [he]
      dsimp [d]
      field_simp
      ring
    rw [some_mem_circleLocus, some_mem_finiteCircle, ← hmul, mul_eq_zero, or_iff_right ha,
      sub_eq_zero]
    rw [← sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg d), Real.sq_sqrt hd.le]

section Plane

variable [Fact (Module.finrank ℝ V = 2)]

private theorem exists_nonzero_perpendicular {u : V} (hu : u ≠ 0) :
    ∃ b : V, b ≠ 0 ∧ ⟪u, b⟫_ℝ = 0 := by
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ 1
  let K := (Submodule.span ℝ ({u} : Set V))ᗮ
  have hdim : Module.finrank ℝ K = 1 :=
    Submodule.finrank_orthogonal_span_singleton (n := 1) hu
  obtain ⟨b, hb⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := K)).mp
    (by rw [hdim]; decide)
  refine ⟨b, ?_, Submodule.mem_orthogonal_singleton_iff_inner_right.mp b.property⟩
  exact fun e => hb (Subtype.ext e)

private theorem completedLine_eq_circleLocus (O p : P) {u b : V}
    (hu : u ≠ 0) (hb : b ≠ 0) (hbu : ⟪b, u⟫_ℝ = 0) :
    completedLine p u hu = circleLocus O 0 b (-(2 * ⟪b, p -ᵥ O⟫_ℝ)) := by
  ext x
  cases x with
  | none => simp
  | some q =>
    simp only [some_mem_completedLine, some_mem_circleLocus, zero_mul, zero_add, line,
      mem_translatedFlat]
    have he : ⟪b, q -ᵥ p⟫_ℝ = ⟪b, q -ᵥ O⟫_ℝ - ⟪b, p -ᵥ O⟫_ℝ := by
      rw [← vsub_sub_vsub_cancel_right q p O, inner_sub_right]
    constructor
    · intro hq
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hq
      rw [← ht, real_inner_smul_right, hbu, mul_zero] at he
      linarith
    · intro hq
      exact Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero hb hu
        (by linarith) hbu

private theorem circleLocus_eq_completedLine (O : P) {b : V} (hb : b ≠ 0) (c : ℝ) :
    ∃ (p : P) (u : V) (hu : u ≠ 0), circleLocus O 0 b c = completedLine p u hu := by
  obtain ⟨u, hu, hbu⟩ := exists_nonzero_perpendicular hb
  let p := (-(c / (2 * ‖b‖ ^ 2))) • b +ᵥ O
  refine ⟨p, u, hu, ?_⟩
  rw [completedLine_eq_circleLocus O p hu hb hbu]
  have hv : p -ᵥ O = (-(c / (2 * ‖b‖ ^ 2))) • b := vadd_vsub _ _
  have hnorm : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
  congr 1
  rw [hv, real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp

theorem isGeneralizedCircle_iff_circleLocus (O : P) (C : Set (extendedPlane P)) :
    IsGeneralizedCircle C ↔
      ∃ (a : ℝ) (b : V) (c : ℝ), 0 < ‖b‖ ^ 2 - a * c ∧ C = circleLocus O a b c := by
  constructor
  · rintro (⟨m, r, hr, rfl⟩ | ⟨p, u, hu, rfl⟩)
    · refine ⟨1, -(m -ᵥ O), ‖m -ᵥ O‖ ^ 2 - r ^ 2, ?_, finiteCircle_eq_circleLocus O m r hr⟩
      rw [norm_neg, one_mul, sub_sub_cancel]
      positivity
    · obtain ⟨b, hb, hub⟩ := exists_nonzero_perpendicular hu
      have hbu : ⟪b, u⟫_ℝ = 0 := (real_inner_comm _ _).trans hub
      refine ⟨0, b, -(2 * ⟪b, p -ᵥ O⟫_ℝ), ?_, completedLine_eq_circleLocus O p hu hb hbu⟩
      simpa using (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hb))
  · rintro ⟨a, b, c, h, rfl⟩
    by_cases ha : a = 0
    · subst a
      right
      apply circleLocus_eq_completedLine O _ c
      rintro rfl
      simp at h
    · exact Or.inl (circleLocus_eq_finiteCircle O b c ha h)

end Plane

theorem extendedInversion_involutive (O : P) (ρ : ℝ) (hρ : 0 < ρ) :
    Function.Involutive (extendedInversion O ρ hρ) := by
  intro x
  cases x with
  | none => simp
  | some p =>
    by_cases hp : p = O
    · subst p
      simp
    · have hi : EuclideanGeometry.inversion O ρ p ≠ O :=
        fun e => hp ((EuclideanGeometry.inversion_eq_center hρ.ne').mp e)
      rw [extendedInversion_some_of_ne hρ hp, extendedInversion_some_of_ne hρ hi,
        EuclideanGeometry.inversion_inversion O hρ.ne']

theorem extendedInversion_image_circleLocus (O : P) (ρ : ℝ) (hρ : 0 < ρ)
    (a : ℝ) (b : V) (c : ℝ) :
    extendedInversion O ρ hρ '' circleLocus O a b c =
      circleLocus O c (ρ ^ 2 • b) (ρ ^ 4 * a) := by
  rw [(extendedInversion_involutive O ρ hρ).image_eq_preimage_symm]
  ext x
  change extendedInversion O ρ hρ x ∈ circleLocus O a b c ↔
    x ∈ circleLocus O c (ρ ^ 2 • b) (ρ ^ 4 * a)
  cases x with
  | none => simp
  | some p =>
    by_cases hp : p = O
    · subst p
      simp [hρ.ne']
    · rw [extendedInversion_some_of_ne hρ hp, some_mem_circleLocus, some_mem_circleLocus,
        EuclideanGeometry.inversion_vsub_center, dist_eq_norm_vsub V, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs, real_inner_smul_right, real_inner_smul_left]
      have hn : ‖p -ᵥ O‖ ≠ 0 := norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hp)
      have he :
          ‖p -ᵥ O‖ ^ 2 *
            (a * (((ρ / ‖p -ᵥ O‖) ^ 2) ^ 2 * ‖p -ᵥ O‖ ^ 2) +
              2 * ((ρ / ‖p -ᵥ O‖) ^ 2 * ⟪b, p -ᵥ O⟫_ℝ) + c) =
            c * ‖p -ᵥ O‖ ^ 2 + 2 * (ρ ^ 2 * ⟪b, p -ᵥ O⟫_ℝ) + ρ ^ 4 * a := by
        field_simp
        ring
      rw [← he, mul_eq_zero, or_iff_right (pow_ne_zero _ hn)]

section Plane

variable [Fact (Module.finrank ℝ V = 2)]

theorem extendedInversion_image_isGeneralizedCircle (O : P) (ρ : ℝ) (hρ : 0 < ρ)
    (C : Set (extendedPlane P)) (hC : IsGeneralizedCircle C) :
    IsGeneralizedCircle (extendedInversion O ρ hρ '' C) := by
  obtain ⟨a, b, c, h, rfl⟩ := (isGeneralizedCircle_iff_circleLocus O C).mp hC
  rw [extendedInversion_image_circleLocus]
  apply (isGeneralizedCircle_iff_circleLocus O _).mpr
  refine ⟨c, ρ ^ 2 • b, ρ ^ 4 * a, ?_, rfl⟩
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  calc
    0 < ρ ^ 4 * (‖b‖ ^ 2 - a * c) := mul_pos (pow_pos hρ _) h
    _ = _ := by ring

theorem extendedInversion_circle_through_center (O : P) (ρ : ℝ) (hρ : 0 < ρ)
    (m : P) (r : ℝ) (hr : 0 < r) (hO : some O ∈ finiteCircle m r hr) :
    ∃ (p : P) (u : V) (hu : u ≠ 0),
      extendedInversion O ρ hρ '' finiteCircle m r hr = completedLine p u hu ∧
      some O ∉ completedLine p u hu := by
  have hi := extendedInversion_involutive O ρ hρ
  have h := extendedInversion_image_isGeneralizedCircle O ρ hρ _ (Or.inl ⟨m, r, hr, rfl⟩)
  rcases h with ⟨m', r', hr', he⟩ | ⟨p, u, hu, he⟩
  · have hn : none ∈ extendedInversion O ρ hρ '' finiteCircle m r hr := by
      rw [hi.image_eq_preimage_symm]
      exact hO
    rw [he] at hn
    exact (none_notMem_finiteCircle m' hr' hn).elim
  · refine ⟨p, u, hu, he, ?_⟩
    rw [← he, hi.image_eq_preimage_symm]
    change extendedInversion O ρ hρ (some O) ∉ finiteCircle m r hr
    simp

theorem extendedInversion_line_avoiding_center (O : P) (ρ : ℝ) (hρ : 0 < ρ)
    (p : P) (u : V) (hu : u ≠ 0) (hO : some O ∉ completedLine p u hu) :
    ∃ (m : P) (r : ℝ) (hr : 0 < r),
      extendedInversion O ρ hρ '' completedLine p u hu = finiteCircle m r hr ∧
      some O ∈ finiteCircle m r hr := by
  have hi := extendedInversion_involutive O ρ hρ
  have h := extendedInversion_image_isGeneralizedCircle O ρ hρ _ (Or.inr ⟨p, u, hu, rfl⟩)
  rcases h with ⟨m, r, hr, he⟩ | ⟨p', u', hu', he⟩
  · refine ⟨m, r, hr, he, ?_⟩
    rw [← he, hi.image_eq_preimage_symm]
    change extendedInversion O ρ hρ (some O) ∈ completedLine p u hu
    simp
  · apply False.elim
    apply hO
    have hn := none_mem_completedLine p' hu'
    rw [← he, hi.image_eq_preimage_symm] at hn
    exact hn

theorem extendedInversion_line_through_center (O : P) (ρ : ℝ) (hρ : 0 < ρ)
    (p : P) (u : V) (hu : u ≠ 0) (hO : some O ∈ completedLine p u hu) :
    extendedInversion O ρ hρ '' completedLine p u hu = completedLine p u hu := by
  obtain ⟨a, b, c, _, he⟩ :=
    (isGeneralizedCircle_iff_circleLocus O _).mp (Or.inr ⟨p, u, hu, rfl⟩)
  have ha := none_mem_completedLine p hu
  rw [he, infinity_mem_circleLocus] at ha
  rw [he, center_mem_circleLocus] at hO
  subst a
  subst c
  rw [he, extendedInversion_image_circleLocus, mul_zero]
  ext x
  cases x with
  | none => simp
  | some q =>
    simp only [some_mem_circleLocus, zero_mul, zero_add, add_zero, real_inner_smul_left]
    have hn : ρ ^ 2 ≠ 0 := pow_ne_zero _ hρ.ne'
    simp [mul_eq_zero, hn]

end Plane

end JointGeometry.GEO03
