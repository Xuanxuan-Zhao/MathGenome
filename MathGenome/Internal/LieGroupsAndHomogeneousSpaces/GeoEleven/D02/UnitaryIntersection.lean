import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.UnitaryIntersection
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.SU2Sphere
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.LieCoverCriterion
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.CirclePeriod

open scoped ContDiff Manifold Matrix Matrix.Norms.Operator
open Matrix Function Set
open Specs.GeoEleven MatrixModels QuaternionMatrices

namespace GeoEleven.D02.UnitaryIntersection

open Specs.GeoEleven.D02.UnitaryIntersection
open Specs.GeoEleven.IsometryMatrices Specs.GeoEleven.ClassicalGroups

noncomputable section

def cover : coverType := coverValue


private theorem uMatrix_injective : Injective uMatrix :=
  fun _ _ h => Subtype.ext (Units.ext h)

private theorem scalar_apply_matrix (z : Circle) :
    uMatrix (scalarCircle z) = Matrix.scalar (Fin 2) (z : ℂ) := rfl

private theorem scalar_det (z : Circle) :
    (uMatrix (scalarCircle z)).det = (z : ℂ) ^ 2 := by
  rw [scalar_apply_matrix, Matrix.scalar_apply, Matrix.det_diagonal]
  simp [pow_two]

private theorem su_det (a : SU₂) : (suMatrix a).det = 1 :=
  (GeoEleven.MatrixModels.mem_SU (a : GLValue 2 ℂ)).mp a.property |>.2

private theorem cover_matrix (x : RealSU₂) :
    uMatrix (coverValue x) =
      Matrix.scalar (Fin 2) (Circle.exp x.1.toAdd : ℂ) * suMatrix x.2 := by
  change uMatrix (scalarCircle (Circle.exp x.1.toAdd) * specialInclusion x.2) = _
  rw [map_mul, scalar_apply_matrix]
  rfl

private theorem det_cover (x : RealSU₂) :
    (uMatrix (coverValue x)).det = (Circle.exp (2 * x.1.toAdd) : ℂ) := by
  rw [cover_matrix, Matrix.det_mul, su_det, mul_one, ← scalar_apply_matrix, scalar_det,
    two_mul, Circle.exp_add, Circle.coe_mul, pow_two]

private theorem mem_range_specialInclusion (u : U₂) :
    u ∈ Set.range specialInclusion ↔ (uMatrix u).det = 1 := by
  constructor
  · rintro ⟨a, rfl⟩
    exact su_det a
  · intro hu
    have h : (u : GLValue 2 ℂ) ∈ SU₂ := ⟨u.property, (GeoEleven.MatrixModels.mem_SL _).mpr hu⟩
    exact ⟨⟨u, h⟩, rfl⟩

private theorem det_unit_norm (u : U₂) : ‖(uMatrix u).det‖ = 1 := by
  have hu := (GeoEleven.MatrixModels.mem_isometrySubgroup (u : GLValue 2 ℂ)).mp u.property
  change (uMatrix u)ᴴ * uMatrix u = 1 at hu
  have h := congrArg Matrix.det hu
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one, Complex.star_def, mul_comm,
    Complex.mul_conj'] at h
  have hreal : ‖(uMatrix u).det‖ ^ 2 = (1 : ℝ) := by exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hreal)

theorem surjective : surjectiveType := by
  intro u
  let z : Circle := ⟨(uMatrix u).det, mem_sphere_zero_iff_norm.mpr (det_unit_norm u)⟩
  obtain ⟨s, hs⟩ := Circle.exp_surjective z
  let t := s / 2
  have hroot : (Circle.exp t : ℂ) ^ 2 = (uMatrix u).det := by
    rw [pow_two, ← Circle.coe_mul, ← Circle.exp_add, show t + t = s by dsimp [t]; ring, hs]
  let b := scalarCircle (Circle.exp t)
  have hb : (uMatrix b).det = (uMatrix u).det := (scalar_det _).trans hroot
  have hdet : (uMatrix (b⁻¹ * u)).det = 1 := by
    have he : (uMatrix b⁻¹).det * (uMatrix b).det = 1 := by
      rw [← Matrix.det_mul, ← map_mul, inv_mul_cancel, map_one, Matrix.det_one]
    rw [map_mul, Matrix.det_mul, ← hb, he]
  obtain ⟨a, ha⟩ := (mem_range_specialInclusion _).mpr hdet
  refine ⟨(Multiplicative.ofAdd t, a), ?_⟩
  change b * specialInclusion a = u
  rw [ha, mul_inv_cancel_left]

private theorem exp_int_pi (m : ℤ) :
    (Circle.exp ((m : ℝ) * Real.pi) : ℂ) = (-1 : ℂ) ^ m := by
  rw [← zsmul_eq_mul, Circle.exp_zsmul, Circle.coe_zpow, Circle.coe_exp, Complex.exp_pi_mul_I]

theorem kernel : kernelType := by
  intro x
  let z := Circle.exp x.1.toAdd
  let b := scalarCircle z
  constructor
  · intro hx
    change coverValue x = 1 at hx
    have hd := det_cover x
    rw [hx, map_one, Matrix.det_one] at hd
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.mp (Circle.coe_eq_one.mp hd.symm)
    have ht : x.1.toAdd = (m : ℝ) * Real.pi := by linarith only [hm]
    refine ⟨m, ht, ?_⟩
    have ha : specialInclusion x.2 = b⁻¹ := eq_inv_of_mul_eq_one_right hx
    change uMatrix (specialInclusion x.2) = _
    rw [ha, ← map_inv, scalar_apply_matrix, Circle.coe_inv]
    change Matrix.scalar (Fin 2) (↑(Circle.exp x.1.toAdd) : ℂ)⁻¹ = _
    rw [ht, exp_int_pi, ← _root_.inv_zpow, inv_neg, inv_one]
  · rintro ⟨m, ht, ha⟩
    change coverValue x = 1
    apply uMatrix_injective
    rw [cover_matrix, ht, exp_int_pi, ha, ← map_mul, map_one, ← mul_zpow]
    simp

theorem intersection : intersectionType := by
  have hplus : (1 : Mat₂) ∈ Set.range (uMatrix.comp scalarCircle) ∩ Set.range suMatrix :=
    ⟨⟨1, map_one _⟩, ⟨1, map_one _⟩⟩
  have hminusScalar : uMatrix (scalarCircle (Circle.exp Real.pi)) = -1 := by
    rw [scalar_apply_matrix, Circle.coe_exp, Complex.exp_pi_mul_I, map_neg, map_one]
  have hminus : (-1 : Mat₂) ∈ Set.range (uMatrix.comp scalarCircle) ∩ Set.range suMatrix := by
    refine ⟨⟨_, hminusScalar⟩, ?_⟩
    have hd : (uMatrix (scalarCircle (Circle.exp Real.pi))).det = 1 := by
      rw [scalar_det, Circle.coe_exp, Complex.exp_pi_mul_I]
      norm_num
    obtain ⟨a, ha⟩ := (mem_range_specialInclusion _).mpr hd
    exact ⟨a, (congrArg uMatrix ha).trans hminusScalar⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    rcases Set.mem_insert_iff.mp ha with rfl | h
    · exact ⟨1, map_one _⟩
    · rw [Set.mem_singleton_iff] at h
      exact ⟨scalarCircle (Circle.exp Real.pi), hminusScalar.trans h.symm⟩
  · ext A
    constructor
    · rintro ⟨⟨z, rfl⟩, ⟨a, ha⟩⟩
      have hd := su_det a
      rw [ha] at hd
      change (uMatrix (scalarCircle z)).det = 1 at hd
      rw [scalar_det] at hd
      change uMatrix (scalarCircle z) ∈ ({1, -1} : Set Mat₂)
      rw [scalar_apply_matrix]
      rcases (sq_eq_one_iff.mp hd) with h | h
      · rw [h, map_one]
        exact Set.mem_insert _ _
      · rw [h, map_neg, map_one]
        exact Set.mem_insert_of_mem _ rfl
    · intro h
      rcases Set.mem_insert_iff.mp h with rfl | h
      · exact hplus
      · rw [Set.mem_singleton_iff] at h
        exact h ▸ hminus
  · intro h
    have h' := congrArg (fun A : Mat₂ => A 0 0) h
    norm_num at h'
  · ext u
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨Circle.exp t, by simp [coverValue]⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      exact ⟨t, by simp [coverValue]⟩
  · ext u
    simp [coverValue, Set.mem_range]


attribute [local instance] LieRing.ofAssociativeRing

private theorem imaginaryScalar_skew (t : ℝ) :
    star (imaginaryScalar t) = -imaginaryScalar t := by
  have h : star ((t : ℂ) * Complex.I) = -((t : ℂ) * Complex.I) := by
    simp
  rw [imaginaryScalar, ← map_neg]
  simp [Matrix.scalar_apply, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, h]

private theorem imaginaryScalar_trace (t : ℝ) :
    Matrix.trace (imaginaryScalar t) = 2 * ((t : ℂ) * Complex.I) := by
  simp [imaginaryScalar, Matrix.scalar_apply, two_mul]

private theorem imaginaryScalar_central (t : ℝ) (X : Mat₂) :
    ⁅X, imaginaryScalar t⁆ = 0 := by
  exact sub_eq_zero.mpr (Matrix.scalar_comm _ (Commute.all _) X).symm

private def scalarCoefficient (X : UnitaryAlgebra) : ℝ :=
  (Matrix.trace (X : Mat₂)).im / 2

private theorem trace_real_zero (X : UnitaryAlgebra) : (Matrix.trace (X : Mat₂)).re = 0 := by
  have hx : star (X : Mat₂) = -(X : Mat₂) := X.property
  have h₀ := congrArg (fun M : Mat₂ => (M 0 0).re) hx
  have h₁ := congrArg (fun M : Mat₂ => (M 1 1).re) hx
  simp at h₀ h₁
  rw [Matrix.trace_fin_two, Complex.add_re]
  linarith only [h₀, h₁]

private theorem trace_scalarCoefficient (X : UnitaryAlgebra) :
    Matrix.trace (imaginaryScalar (scalarCoefficient X)) = Matrix.trace (X : Mat₂) := by
  rw [imaginaryScalar_trace]
  apply Complex.ext
  · simp [Complex.mul_re, trace_real_zero]
  · simp [Complex.mul_im, scalarCoefficient]
    ring

private def traceFree : UnitaryAlgebra →ₗ⁅ℝ⁆ SpecialUnitaryAlgebra where
  toFun X := ⟨(X : Mat₂) - imaginaryScalar (scalarCoefficient X), by
    change star (_ - _) = -(_ - _) ∧ Matrix.trace (_ - _) = 0
    have hx : star (X : Mat₂) = -(X : Mat₂) := X.property
    rw [star_sub, hx, imaginaryScalar_skew, neg_sub, Matrix.trace_sub, trace_scalarCoefficient,
      sub_self]
    exact ⟨by abel, rfl⟩⟩
  map_add' X Y := by
    apply Subtype.ext
    change (X : Mat₂) + (Y : Mat₂) - imaginaryScalar (scalarCoefficient (X + Y)) =
      ((X : Mat₂) - imaginaryScalar (scalarCoefficient X)) +
        ((Y : Mat₂) - imaginaryScalar (scalarCoefficient Y))
    have h : scalarCoefficient (X + Y) = scalarCoefficient X + scalarCoefficient Y := by
      simp [scalarCoefficient, Matrix.trace_add, Complex.add_im, add_div]
    rw [h]
    simp only [imaginaryScalar, Complex.ofReal_add, add_mul, map_add]
    abel
  map_smul' t X := by
    apply Subtype.ext
    have h : scalarCoefficient (t • X) = t * scalarCoefficient X := by
      simp [scalarCoefficient, Matrix.trace_smul, Complex.real_smul, Complex.mul_im, mul_div_assoc]
    change (_ : Mat₂) - imaginaryScalar (scalarCoefficient (t • X)) = _
    rw [h]
    have hscalar : imaginaryScalar (t * scalarCoefficient X) =
        t • imaginaryScalar (scalarCoefficient X) := by
      rw [imaginaryScalar, Complex.ofReal_mul, mul_assoc]
      ext i j
      by_cases hij : i = j <;>
        simp [Matrix.scalar_apply, imaginaryScalar, hij, Complex.real_smul]
    rw [hscalar]
    change t • (X : Mat₂) - t • imaginaryScalar (scalarCoefficient X) =
      t • ((X : Mat₂) - imaginaryScalar (scalarCoefficient X))
    rw [smul_sub]
  map_lie' {X Y} := by
    apply Subtype.ext
    have ht : scalarCoefficient ⁅X, Y⁆ = 0 := by
      change (Matrix.trace ((X : Mat₂) * (Y : Mat₂) - (Y : Mat₂) * (X : Mat₂))).im / 2 = 0
      rw [Matrix.trace_sub, Matrix.trace_mul_comm (X : Mat₂) (Y : Mat₂), sub_self]
      simp
    change (_ : Mat₂) - imaginaryScalar (scalarCoefficient ⁅X, Y⁆) =
      ⁅(X : Mat₂) - imaginaryScalar (scalarCoefficient X),
        (Y : Mat₂) - imaginaryScalar (scalarCoefficient Y)⁆
    rw [ht, show imaginaryScalar 0 = 0 by simp [imaginaryScalar], sub_zero, sub_lie, lie_sub,
      imaginaryScalar_central, sub_zero, lie_sub, ← lie_skew
        (imaginaryScalar (scalarCoefficient X)) (Y : Mat₂), imaginaryScalar_central, neg_zero,
      imaginaryScalar_central, sub_zero, sub_zero]
    rfl

private def includeTraceFree : SpecialUnitaryAlgebra →ₗ⁅ℝ⁆ UnitaryAlgebra where
  toFun X := ⟨X, X.property.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

private theorem traceFree_include (X : SpecialUnitaryAlgebra) :
    traceFree (includeTraceFree X) = X := by
  apply Subtype.ext
  have hx : Matrix.trace (X : Mat₂) = 0 := X.property.2
  change (X : Mat₂) - imaginaryScalar ((Matrix.trace (X : Mat₂)).im / 2) = _
  simp [hx, imaginaryScalar]

private theorem pure_quaternion_mem (a b c : ℝ) :
    quaternionMatrixValue (⟨0, a, b, c⟩ : Quaternion ℝ) ∈ SpecialUnitaryAlgebra := by
  change star (quaternionEntries _) = -quaternionEntries _ ∧ Matrix.trace (quaternionEntries _) = 0
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [quaternionEntries, Complex.ext_iff]
  · simp [Matrix.trace_fin_two, quaternionEntries, Complex.ext_iff]

private theorem traceFree_as_quaternion (X : SpecialUnitaryAlgebra) :
    ∃ a b c : ℝ, (X : Mat₂) = quaternionMatrixValue (⟨0, a, b, c⟩ : Quaternion ℝ) := by
  have hx : star (X : Mat₂) = -(X : Mat₂) := X.property.1
  have ht : Matrix.trace (X : Mat₂) = 0 := X.property.2
  have h₀ := congrArg (fun M : Mat₂ => M 0 0) hx
  have h₁ := congrArg (fun M : Mat₂ => M 1 0) hx
  simp at h₀ h₁
  rw [Matrix.trace_fin_two, add_eq_zero_iff_eq_neg] at ht
  refine ⟨(X.val 0 0).im, (X.val 0 1).re, (X.val 0 1).im, ?_⟩
  have hr : (X.val 0 0).re = 0 := by
    have he := congrArg Complex.re h₀
    simp at he
    linarith
  have h10 : X.val 1 0 = -star (X.val 0 1) := by
    have h := congrArg Neg.neg h₁
    simpa [Complex.star_def] using h.symm
  have h11 : X.val 1 1 = -X.val 0 0 := by
    rwa [eq_comm, neg_eq_iff_eq_neg] at ht
  change (X : Mat₂) = quaternionEntries _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quaternionEntries, Complex.ext_iff, hr, h10, h11]


open scoped Quaternion in
private theorem semisimple_su : LieAlgebra.HasTrivialRadical ℝ SpecialUnitaryAlgebra := by
  apply (LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals ℝ SpecialUnitaryAlgebra).mpr
  intro J hJ
  apply eq_bot_iff.mpr
  intro X hx
  rw [LieSubmodule.mem_bot]
  obtain ⟨a, b, c, he⟩ := traceFree_as_quaternion X
  let q : ℍ := ⟨0, a, b, c⟩
  have hq : (X : Mat₂) = quaternionMatrixValue q := he
  have hDouble (i j k : ℝ) :
      let p : ℍ := ⟨0, i, j, k⟩
      q * (p*q - q*p) - (p*q - q*p)*q = 0 := by
    dsimp only
    let p : ℍ := ⟨0, i, j, k⟩
    let Y : SpecialUnitaryAlgebra := ⟨quaternionMatrixValue p, pure_quaternion_mem i j k⟩
    have hyx : ⁅Y, X⁆ ∈ J := J.lie_mem hx
    have hab := hJ.trivial (⟨X, hx⟩ : J) (⟨⁅Y, X⁆, hyx⟩ : J)
    have hz : (X : Mat₂) * ((Y : Mat₂) * X - (X : Mat₂) * Y) -
        ((Y : Mat₂) * X - (X : Mat₂) * Y) * X = 0 :=
      congrArg (fun z : J => ((z : SpecialUnitaryAlgebra) : Mat₂)) hab
    have hinj : Injective quaternionMatrixValue := by
      apply Function.LeftInverse.injective (g := matrixQuaternionValue)
      intro x
      apply QuaternionAlgebra.ext <;> rfl
    apply hinj
    simpa only [map_sub, map_mul, map_zero, ← hq, ← show (Y : Mat₂) = quaternionMatrixValue p from rfl]
      using hz
  have hbc := congrArg QuaternionAlgebra.imI (hDouble 1 0 0)
  have hac := congrArg QuaternionAlgebra.imJ (hDouble 0 1 0)
  simp only [q, QuaternionAlgebra.mk_mul_mk, QuaternionAlgebra.mk_sub_mk,
    QuaternionAlgebra.imI_zero, QuaternionAlgebra.imJ_zero] at hbc hac
  ring_nf at hbc hac
  have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg c]
  have hb : b = 0 := by nlinarith [sq_nonneg b, sq_nonneg c]
  have hc : c = 0 := by nlinarith [sq_nonneg b, sq_nonneg c]
  apply Subtype.ext
  simpa [ha, hb, hc, show (⟨0, (0 : ℝ), 0, 0⟩ : ℍ) = 0 from rfl] using he

private theorem scalar_mem_radical (t : ℝ) :
    (⟨imaginaryScalar t, imaginaryScalar_skew t⟩ : UnitaryAlgebra) ∈
      LieAlgebra.radical ℝ UnitaryAlgebra := by
  apply LieAlgebra.center_le_radical
  rw [LieAlgebra.center, LieModule.mem_maxTrivSubmodule]
  intro X
  exact Subtype.ext (imaginaryScalar_central t (X : Mat₂))

private theorem radical_scalar (X : UnitaryAlgebra) :
    X ∈ LieAlgebra.radical ℝ UnitaryAlgebra ↔ ∃ t : ℝ, (X : Mat₂) = imaginaryScalar t := by
  constructor
  · intro h
    let R := LieAlgebra.radical ℝ UnitaryAlgebra
    let S := R.map traceFree
    have hp : Surjective traceFree := fun X => ⟨includeTraceFree X, traceFree_include X⟩
    let f : R →ₗ⁅ℝ⁆ S :=
      { toFun := fun x => ⟨traceFree x, R.mem_map x.property⟩
        map_add' x y := Subtype.ext (map_add traceFree (x : UnitaryAlgebra) (y : UnitaryAlgebra))
        map_smul' t x := Subtype.ext (map_smul traceFree t (x : UnitaryAlgebra))
        map_lie' := Subtype.ext (traceFree.map_lie _ _) }
    have hf : Surjective f := by
      intro x
      obtain ⟨y, hy⟩ := LieIdeal.mem_map_of_surjective (I := R) hp x.property
      exact ⟨y, Subtype.ext hy⟩
    have : LieAlgebra.IsSolvable S := hf.lieAlgebra_isSolvable
    have := semisimple_su
    have hS : S = ⊥ := LieAlgebra.HasTrivialRadical.eq_bot_of_isSolvable S
    have hx : traceFree X ∈ S := R.mem_map h
    rw [hS, LieSubmodule.mem_bot] at hx
    have he := congrArg Subtype.val hx
    exact ⟨scalarCoefficient X, sub_eq_zero.mp he⟩
  · rintro ⟨t, ht⟩
    rw [show X = ⟨imaginaryScalar t, imaginaryScalar_skew t⟩ from Subtype.ext ht]
    exact scalar_mem_radical t


private theorem scalar_zero_of_trace {t : ℝ} (h : Matrix.trace (imaginaryScalar t) = 0) :
    t = 0 := by
  rw [imaginaryScalar_trace] at h
  have hi := congrArg Complex.im h
  simp [Complex.mul_im] at hi
  exact hi

theorem leviAlgebra : leviAlgebraType := by
  let R := LieAlgebra.radical ℝ UnitaryAlgebra
  let L := includeTraceFree.range
  have hL (X : UnitaryAlgebra) : X ∈ L ↔ Matrix.trace (X : Mat₂) = 0 := by
    constructor
    · rintro ⟨Y, rfl⟩
      exact Y.property.2
    · intro h
      refine ⟨traceFree X, Subtype.ext ?_⟩
      change (X : Mat₂) - imaginaryScalar ((Matrix.trace (X : Mat₂)).im / 2) = _
      simp [h, imaginaryScalar]
  let q := LieSubmodule.Quotient.mk' R
  refine ⟨semisimple_su.radical_eq_bot, radical_scalar, L, hL, ?_, ?_⟩
  · intro X Y h
    change q (X : UnitaryAlgebra) = q (Y : UnitaryAlgebra) at h
    have hm : (X : UnitaryAlgebra) - (Y : UnitaryAlgebra) ∈ R := by
      apply (LieSubmodule.Quotient.mk_eq_zero R).mp
      change q (_ - _) = 0
      rw [map_sub, h, sub_self]
    obtain ⟨t, ht⟩ := (radical_scalar _).mp hm
    change ((X : UnitaryAlgebra) : Mat₂) - ((Y : UnitaryAlgebra) : Mat₂) = _ at ht
    have hz : Matrix.trace (imaginaryScalar t) = 0 := by
      rw [← ht, Matrix.trace_sub, (hL X).mp X.property, (hL Y).mp Y.property, sub_self]
    apply Subtype.ext
    apply Subtype.ext
    exact sub_eq_zero.mp (by simpa [scalar_zero_of_trace hz, imaginaryScalar] using ht)
  · intro y
    obtain ⟨X, rfl⟩ := LieSubmodule.Quotient.surjective_mk' R y
    refine ⟨⟨includeTraceFree (traceFree X), ⟨_, rfl⟩⟩, ?_⟩
    change q (includeTraceFree (traceFree X)) = q X
    have hm : X - includeTraceFree (traceFree X) ∈ R := by
      apply (radical_scalar _).mpr
      exact ⟨scalarCoefficient X, by change (X : Mat₂) - ((X : Mat₂) - _) = _; abel⟩
    have hz := (LieSubmodule.Quotient.mk_eq_zero R).mpr hm
    change q (_ - _) = 0 at hz
    rw [map_sub, sub_eq_zero] at hz
    exact hz.symm


set_option backward.isDefEq.respectTransparency false in
private theorem smooth_of_matrix_composition
    {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [SecondCountableTopology M]
    [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N]
    {i : M → Mat₂} {g : N → M}
    (hi : GeoEleven.SmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Mat₂) i)
    (hg : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, Mat₂) ∞ (i ∘ g)) :
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ g := by
  have hc : Continuous g := hi.2.continuous_iff.mpr hg.continuous
  intro x
  obtain ⟨_, a, b, ha, _, hb, _, _, hform⟩ :=
    GeoEleven.immersionNormalForm (x := g x) hi.1.1 (hi.1.2 (g x))
  let d := Module.finrank ℝ E
  let l : GeoEleven.RankCoordinates d (Module.finrank ℝ Mat₂ - d) →
      GeoEleven.RankCoordinates d (Module.finrank ℝ E - d) := fun z => (z.1, 0)
  have hl : ContDiff ℝ ∞ l := contDiff_fst.prodMk contDiff_const
  have heq (y : M) (hy : y ∈ a.source) : l (b (i y)) = a y := by
    rw [hform y hy]
    have : Subsingleton (EuclideanSpace ℝ (Fin (Module.finrank ℝ E - d))) := by
      unfold d
      rw [Nat.sub_self]
      infer_instance
    exact Prod.ext rfl (Subsingleton.elim _ _)
  have hbase := (b.contMDiffOn.contMDiffAt (b.open_source.mem_nhds hb)).comp x hg.contMDiffAt
  have hlocal := hl.contMDiff.contMDiffAt.comp x hbase
  have hat : l (b (i (g x))) ∈ a.target := heq (g x) ha ▸ a.map_source ha
  have hsmooth := (a.symm.contMDiffOn.contMDiffAt (a.open_target.mem_nhds hat)).comp x hlocal
  refine hsmooth.congr_of_eventuallyEq ?_
  filter_upwards [hc.continuousAt.preimage_mem_nhds (a.open_source.mem_nhds ha)] with y hy
  change g y = a.symm (l (b (i (g y))))
  rw [heq (g y) hy]
  exact (a.left_inv hy).symm

private def complexScalar : ℂ →L[ℝ] Mat₂ :=
  (Matrix.scalarAlgHom (Fin 2) ℝ).toLinearMap.toContinuousLinearMap

private theorem simplyConnected_product {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [SimplyConnectedSpace A] [SimplyConnectedSpace B] :
    SimplyConnectedSpace (A × B) := by
  apply simply_connected_iff_paths_homotopic'.mpr
  refine ⟨inferInstance, ?_⟩
  intro x y p q
  obtain ⟨F⟩ := SimplyConnectedSpace.paths_homotopic (p.map continuous_fst) (q.map continuous_fst)
  obtain ⟨G⟩ := SimplyConnectedSpace.paths_homotopic (p.map continuous_snd) (q.map continuous_snd)
  refine ⟨{ toFun := fun z => (F z, G z)
            continuous_toFun := F.continuous.prodMk G.continuous
            map_zero_left := fun t => Prod.ext (F.apply_zero t) (G.apply_zero t)
            map_one_left := fun t => Prod.ext (F.apply_one t) (G.apply_one t)
            prop' := ?_ }⟩
  intro t z hz
  exact Prod.ext (F.prop' t z hz) (G.prop' t z hz)

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
theorem universalCover : universalCoverType := by
  let : StarModule ℝ Mat₂ := realStarModule ℂ Mat₂
  obtain ⟨c, d, _, hU, hSU, _, _, _, _, _⟩ :=
    GeoEleven.unitaryMatrixGroups 2 (by decide)
  let : ChartedSpace UnitaryModel U₂ := c
  let : ChartedSpace SpecialUnitaryModel SU₂ := d
  let : ChartedSpace ℝ (Multiplicative ℝ) := chartedSpaceSelf ℝ
  let : ChartedSpace (ℝ × SpecialUnitaryModel) RealSU₂ :=
    prodChartedSpace ℝ (Multiplicative ℝ) SpecialUnitaryModel SU₂
  let I := 𝓘(ℝ, ℝ × SpecialUnitaryModel)
  let J := 𝓘(ℝ, UnitaryModel)
  let K := 𝓘(ℝ, SpecialUnitaryModel)
  let M := 𝓘(ℝ, Mat₂)
  have gU := hU
  have gSU := hSU
  obtain ⟨tU, scU, mU, embU, lU, eU, heU⟩ := hU
  obtain ⟨tSU, scSU, mSU, embSU, lSU, eSU, heSU⟩ := hSU
  let : SimplyConnectedSpace SU₂ := GeoEleven.SU2Sphere.su2SimplyConnected
  let : SimplyConnectedSpace (Multiplicative ℝ) := inferInstanceAs (SimplyConnectedSpace ℝ)
  let : T2Space (Multiplicative ℝ) := inferInstanceAs (T2Space ℝ)
  let : SecondCountableTopology (Multiplicative ℝ) := inferInstanceAs (SecondCountableTopology ℝ)
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (Multiplicative ℝ) :=
    inferInstanceAs (IsManifold 𝓘(ℝ, ℝ) ∞ ℝ)
  let : LieGroup 𝓘(ℝ, ℝ) ∞ (Multiplicative ℝ) :=
    { contMDiff_mul := by
        change ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × ℝ => p.1 + p.2)
        exact contMDiff_fst.add contMDiff_snd
      contMDiff_inv := by
        change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun x : ℝ => -x)
        exact contMDiff_neg 𝓘(ℝ, ℝ) ∞ }
  let : IsManifold I ∞ RealSU₂ := by
    dsimp only [I]
    rw [modelWithCornersSelf_prod]
    exact inferInstanceAs (IsManifold (𝓘(ℝ, ℝ).prod K) ∞ RealSU₂)
  let : LieGroup I ∞ RealSU₂ := by
    dsimp only [I]
    rw [modelWithCornersSelf_prod]
    exact inferInstanceAs (LieGroup (𝓘(ℝ, ℝ).prod K) ∞ RealSU₂)
  have hAngle : ContDiff ℝ ∞ (fun t : ℝ => (Circle.exp t : ℂ)) := by
    simp only [Circle.coe_exp, ← Complex.real_smul]
    exact Complex.contDiff_exp.comp (contDiff_id.smul contDiff_const)
  have hscalar : ContMDiff 𝓘(ℝ, ℝ) M ∞
      (fun t : Multiplicative ℝ => complexScalar (Circle.exp t.toAdd : ℂ)) :=
    (complexScalar.contDiff.comp hAngle).contMDiff
  have hf : ContMDiff I M ∞ (uMatrix ∘ coverValue) := by
    dsimp only [I]
    rw [modelWithCornersSelf_prod]
    let : ContMDiffMul M ∞ Mat₂ := ⟨by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact (contDiff_mul (𝕜 := ℝ) (𝔸 := Mat₂) (n := ∞)).contMDiff⟩
    have h := (hscalar.comp contMDiff_fst).mul (embSU.1.1.comp contMDiff_snd)
    exact h.congr fun x => (cover_matrix x).symm
  have hcover := smooth_of_matrix_composition embU hf
  have diff : ∀ v : TangentSpace I (1 : RealSU₂),
      mvfderiv I (uMatrix ∘ coverValue) 1 v =
        imaginaryScalar v.1 + mvfderiv K suMatrix 1 v.2 := by
    have hleft : (fun t : Multiplicative ℝ => uMatrix (coverValue (t, 1))) =
        fun t => complexScalar (Circle.exp t.toAdd : ℂ) := by
      funext t
      simp only [cover_matrix, map_one, mul_one]
      rfl
    have hright : (fun a : SU₂ => uMatrix (coverValue (1, a))) = suMatrix := by
      funext a
      simp [cover_matrix]
    have hd := GeoEleven.CirclePeriod.angleDerivative 0
    have hd' : HasDerivAt (fun t : ℝ => (Circle.exp t : ℂ)) Complex.I 0 := by simpa using hd
    have hcl : HasFDerivAt (fun t : ℝ => complexScalar (Circle.exp t : ℂ))
        (complexScalar.comp (ContinuousLinearMap.toSpanSingleton ℝ Complex.I)) 0 :=
      complexScalar.hasFDerivAt.comp 0 hd'.hasFDerivAt
    dsimp only [I] at *
    rw [modelWithCornersSelf_prod] at hf ⊢
    intro v
    simp only [mvfderiv, ContinuousLinearMap.comp_apply]
    rw [mfderiv_prod_eq_add_apply (hf.mdifferentiableAt (by simp)), map_add]
    change mvfderiv 𝓘(ℝ, ℝ) (fun t : Multiplicative ℝ => uMatrix (coverValue (t, 1))) 1 v.1 +
      mvfderiv K (fun a : SU₂ => uMatrix (coverValue (1, a))) 1 v.2 =
        imaginaryScalar v.1 + mvfderiv K suMatrix 1 v.2
    rw [hleft, hright]
    change mvfderiv 𝓘(ℝ, ℝ) (fun t : ℝ => complexScalar (Circle.exp t : ℂ)) 0 v.1 + _ = _
    rw [mvfderiv_eq_fderiv, hcl.fderiv]
    rfl
  have hbij : Bijective (LieGroups.groupHomDifferentialValue (E := ℝ × SpecialUnitaryModel)
      (F := UnitaryModel) coverValue) := by
    let D := LieGroups.groupHomDifferentialValue (E := ℝ × SpecialUnitaryModel)
      (F := UnitaryModel) coverValue
    have hmark (v : TangentSpace I (1 : RealSU₂)) :
        (eU (D v) : Mat₂) = imaginaryScalar v.1 + (eSU v.2 : Mat₂) := by
      have hchain := mvfderiv_comp_apply_of_eq (I' := I) (I := J) (f := coverValue) (g := uMatrix) 1
        (embU.1.1.mdifferentiableAt (by simp) (x := (1 : U₂)))
        (hcover.mdifferentiableAt (by simp)) coverValue.map_one v
      have htransport {y : U₂} (hy : y = 1)
          (d' : TangentSpace I (1 : RealSU₂) →L[ℝ] TangentSpace J y) :
          ((Eq.rec (motive := fun z _ =>
              TangentSpace I (1 : RealSU₂) →L[ℝ] TangentSpace J z) d' hy) v :
                UnitaryModel) = (d' v : UnitaryModel) := by
        cases hy
        rfl
      have hv : (D v : UnitaryModel) = (mfderiv I J coverValue 1 v : UnitaryModel) :=
        htransport coverValue.map_one _
      calc
        (eU (D v) : Mat₂) = mvfderiv J uMatrix 1 (D v) := heU _
        _ = mvfderiv I (uMatrix ∘ coverValue) 1 v :=
          (congrArg (fun w : UnitaryModel => mvfderiv J uMatrix 1 w) hv).trans hchain.symm
        _ = imaginaryScalar v.1 + (eSU v.2 : Mat₂) :=
          (diff v).trans (congrArg (imaginaryScalar v.1 + ·)
            (show (eSU v.2 : Mat₂) = mvfderiv K suMatrix 1 v.2 from heSU _).symm)
    change Bijective D
    constructor
    · intro v w hvw
      have he := (hmark v).symm.trans ((congrArg (fun y => (eU y : Mat₂)) hvw).trans (hmark w))
      have ht := congrArg Matrix.trace he
      rw [Matrix.trace_add, Matrix.trace_add, (eSU v.2).property.2, (eSU w.2).property.2,
        add_zero, add_zero, imaginaryScalar_trace, imaginaryScalar_trace] at ht
      have ht' := congrArg Complex.im ht
      simp [Complex.mul_im] at ht'
      have hr : v.1 = w.1 := by linarith
      rw [hr, add_right_inj] at he
      exact Prod.ext hr (eSU.injective (Subtype.ext he))
    · intro w
      let X := eU w
      let v : TangentSpace I (1 : RealSU₂) :=
        (scalarCoefficient X, eSU.symm (traceFree X))
      refine ⟨v, eU.injective (Subtype.ext ?_)⟩
      change (eU (D v) : Mat₂) = (eU w : Mat₂)
      rw [hmark]
      change imaginaryScalar (scalarCoefficient X) + (eSU (eSU.symm (traceFree X)) : Mat₂) = _
      rw [eSU.apply_symm_apply]
      change imaginaryScalar (scalarCoefficient X) + ((X : Mat₂) - imaginaryScalar _) = _
      abel
  let : SimplyConnectedSpace RealSU₂ := simplyConnected_product
  let : ConnectedSpace U₂ := surjective.connectedSpace hcover.continuous
  obtain ⟨_, htop, hlocal, _, _⟩ := GeoEleven.D02.lieCoverCriterion coverValue hcover hbij
  exact ⟨c, d, gU, gSU, inferInstance, inferInstance, coverValue.map_one,
    surjective, hcover, htop, hlocal, diff⟩

end
end GeoEleven.D02.UnitaryIntersection
