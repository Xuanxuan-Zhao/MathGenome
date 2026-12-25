import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_ForcedCube
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_RelativeTowers
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_CubeObstruction
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.Relrank
import Mathlib.NumberTheory.Real.Irrational

namespace JointGeometry.CubeObstruction

open CubeObstructionSpec hiding initialData
open D07.Ch15.StraightedgeCompass (origin unitPoint)
open FramedArithmeticSpec (affinePoint)
open RealizationSpec
open IntermediateField Polynomial

abbrev initialData := CubeObstructionSpec.initialData

theorem real_root : realRoot := by
  refine ⟨(2 : ℝ) ^ ((3 : ℕ)⁻¹ : ℝ), ?_⟩
  exact Real.rpow_inv_natCast_pow (by norm_num) (by decide)

private theorem rational_cube_ne_two (q : ℚ) : q ^ 3 ≠ 2 := by
  intro h
  have hreal : (q : ℝ) ^ 3 = ((2 : ℤ) : ℝ) := by exact_mod_cast h
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hm : multiplicity (2 : ℤ) 2 = 1 :=
    (Nat.prime_iff_prime_int.mp Nat.prime_two).irreducible.multiplicity_self
  have hi := irrational_nrt_of_n_not_dvd_multiplicity 3 (m := 2) (by decide) 2 hreal
    (by change multiplicity (2 : ℤ) 2 % 3 ≠ 0; rw [hm]; decide)
  exact hi ⟨q, rfl⟩

theorem root_degree : rootDegree := by
  intro a ha
  let f : ℚ[X] := X ^ 3 - C 2
  have hm : f.Monic := monic_X_pow_sub_C 2 (by decide)
  have hz : aeval a f = 0 := by simp [f, ha]
  have hi : IsIntegral ℚ a := ⟨f, hm, hz⟩
  have hirr : Irreducible f := X_pow_sub_C_irreducible_of_prime Nat.prime_three rational_cube_ne_two
  have hmin : f = minpoly ℚ a := minpoly.eq_of_irreducible_of_monic hirr hz hm
  exact ⟨hi, by rw [IntermediateField.adjoin.finrank hi, ← hmin]; exact natDegree_X_pow_sub_C⟩

theorem real_realization : realRealization := by
  obtain ⟨a, ha⟩ := real_root
  obtain ⟨r, hr, _⟩ := ForcedCube.realization_of_root a ha
  exact ⟨r, hr⟩

theorem no_rational_realization : noRationalRealization := by
  rintro ⟨r, hr⟩
  obtain ⟨a, _, ha⟩ := ForcedCube.forces_cube r hr
  exact rational_cube_ne_two a ha

theorem coordinate_field_eq_bot : coordinateFieldEqBot := by
  intro P hP
  apply adjoin_eq_bot_iff.mpr
  rintro x (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
  · exact (hP p hp).1
  · exact (hP p hp).2

theorem initial_data_rational : initialDataRational := by
  intro p hp
  change p ∈ ({origin, unitPoint, (1, 1)} : Set (ℝ × ℝ)) at hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl <;> exact ⟨by first | exact zero_mem _ | exact one_mem _,
    by first | exact zero_mem _ | exact one_mem _⟩

private theorem same_point_coordinates {v w : NonzeroCoordinates ℝ}
    (h : pointOfCoordinates v = pointOfCoordinates w) :
    (∀ j, v.val j = 0 ↔ w.val j = 0) ∧
      (∀ i j, v.val i / v.val j = w.val i / w.val j) := by
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℝ v.val w.val v.property w.property).mp h
  have hcoord (i : Fin 3) : (c : ℝ) * w.val i = v.val i := congrFun hc i
  constructor
  · intro j
    rw [← hcoord, mul_eq_zero]
    simp [Units.ne_zero c]
  · intro i j
    rw [← hcoord i, ← hcoord j, mul_div_mul_left _ _ (Units.ne_zero c)]

theorem fixed_points_in_chart : fixedPointsInChart := by
  intro r hr q hq v hv
  have h := hv.trans (hr.2.2.2.2.1 q hq)
  obtain ⟨hzero, hratio⟩ := same_point_coordinates h
  simp only [ForcedCubeSpec.configuration, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · left
    refine ⟨(hzero 2).not.mpr one_ne_zero, ?_⟩
    rw [hratio 0 2, hratio 1 2]
    change ((0 : ℝ) / 1, (0 : ℝ) / 1) ∈ initialData.points
    simp [CubeObstructionSpec.initialData, origin]
  · right
    refine ⟨(hzero 2).mpr rfl, 0, (hzero 0).not.mpr one_ne_zero, ?_⟩
    intro i
    rw [hratio]
    fin_cases i
    · change (1 : ℝ) / 1 ∈ (⊥ : IntermediateField ℚ ℝ)
      simpa only [div_one] using one_mem (⊥ : IntermediateField ℚ ℝ)
    · change (0 : ℝ) / 1 ∈ (⊥ : IntermediateField ℚ ℝ)
      simpa only [div_one] using zero_mem (⊥ : IntermediateField ℚ ℝ)
  · right
    refine ⟨(hzero 2).mpr rfl, 1, (hzero 1).not.mpr one_ne_zero, ?_⟩
    intro i
    rw [hratio]
    fin_cases i
    · change (0 : ℝ) / 1 ∈ (⊥ : IntermediateField ℚ ℝ)
      simpa only [div_one] using zero_mem (⊥ : IntermediateField ℚ ℝ)
    · change (1 : ℝ) / 1 ∈ (⊥ : IntermediateField ℚ ℝ)
      simpa only [div_one] using one_mem (⊥ : IntermediateField ℚ ℝ)
  · left
    refine ⟨(hzero 2).not.mpr one_ne_zero, ?_⟩
    rw [hratio 0 2, hratio 1 2]
    change ((1 : ℝ) / 1, (1 : ℝ) / 1) ∈ initialData.points
    simp [CubeObstructionSpec.initialData]
  · left
    refine ⟨(hzero 2).not.mpr one_ne_zero, ?_⟩
    rw [hratio 0 2, hratio 1 2]
    change ((1 : ℝ) / 1, (0 : ℝ) / 1) ∈ initialData.points
    simp [CubeObstructionSpec.initialData, unitPoint]

theorem root_outside_towers : rootOutsideTowers := by
  intro a ha hTower
  have hbase := coordinate_field_eq_bot initialData initial_data_rational
  have hBuild := (RelativeTowers.axis_coordinate_criterion initialData a).mpr
    (hbase.symm ▸ hTower)
  obtain ⟨_, n, hn⟩ := RelativeTowers.necessary_degree initialData a hBuild
  have hnBot : Module.finrank (⊥ : IntermediateField ℚ ℝ) (⊥ : IntermediateField ℚ ℝ)⟮a⟯ = 2 ^ n :=
    Eq.mp (congrArg (fun K : IntermediateField ℚ ℝ => Module.finrank K K⟮a⟯ = 2 ^ n) hbase) hn
  rw [← extendScalars_adjoin (bot_le : (⊥ : IntermediateField ℚ ℝ) ≤ ℚ⟮a⟯),
    ← relfinrank_eq_finrank_of_le, relfinrank_bot_left, (root_degree a ha).2] at hnBot
  have hdiv : 3 ∣ 2 ^ n := hnBot ▸ dvd_rfl
  exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hdiv)

theorem forced_coordinate_unobtainable : forcedCoordinateUnobtainable := by
  intro P hP r hr
  obtain ⟨a, hp, ha⟩ := ForcedCube.forces_cube r hr
  refine ⟨a, ha, hp, ?_, ?_⟩
  · intro h
    have ht := (RelativeTowers.obtainable_coordinate_criterion P a).mp h
    rw [coordinate_field_eq_bot P hP] at ht
    exact root_outside_towers a ha ht
  · intro v hv
    let w : NonzeroCoordinates ℝ :=
      ⟨![a, 0, 1], fun h => one_ne_zero (congrFun h (2 : Fin 3))⟩
    have heq : pointOfCoordinates v = pointOfCoordinates w := hv.trans hp
    obtain ⟨hzero, hratio⟩ := same_point_coordinates heq
    exact ⟨(hzero 2).not.mpr one_ne_zero,
      by simpa [w] using hratio 0 2,
      by simpa [w] using hratio 1 2⟩

end JointGeometry.CubeObstruction
