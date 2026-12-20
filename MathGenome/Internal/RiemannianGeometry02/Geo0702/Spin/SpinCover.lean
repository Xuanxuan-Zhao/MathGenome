import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinAction
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.OrthogonalGroup
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.SpinCover
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

noncomputable section

open scoped InnerProductSpace Matrix Matrix.Norms.Elementwise ContDiff Topology
open Geo0702.SpinCoverSpec
open Geo0702.SpinCoverSpec.MatrixGroup (Mat)
open LinearAlgebraicGroups.Arithmetic.RealDefiniteSpinSpec

open private q_definite unit_q so_det
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinAction

open private vector_injective
  from MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Arithmetic.RealDefiniteSpin

namespace Geo0702.Spin

private abbrev frameBasis (n : ℕ) := EuclideanSpace.basisFun (Fin n) ℝ

private def matrixCoordinates (n : ℕ) : Module.End ℝ (V n) ≃ₐ[ℝ] Mat n :=
  LinearMap.toMatrixAlgEquiv (frameBasis n).toBasis

private theorem matrixCoordinates_apply {n : ℕ} (L : Module.End ℝ (V n)) (i j : Fin n) :
    matrixCoordinates n L i j = ⟪axis n i, L (axis n j)⟫_ℝ := by
  change L.toMatrix (frameBasis n).toBasis (frameBasis n).toBasis i j = _
  simp [LinearMap.toMatrix_apply, OrthonormalBasis.repr_apply_apply, axis, EuclideanSpace.basisFun_apply]

private def frameHom (n : ℕ) : SO n →* MatrixGroup.SO n where
  toFun g := ⟨matrixCoordinates n g.val.toLinearMap, by
    rw [Matrix.mem_specialOrthogonalGroup_iff]
    refine ⟨g.val.toMatrix_mem_unitaryGroup (frameBasis n) (frameBasis n), ?_⟩
    change (g.val.toLinearMap.toMatrix (frameBasis n).toBasis (frameBasis n).toBasis).det = 1
    rw [LinearMap.det_toMatrix]
    exact (so_det g.val).mp g.property⟩
  map_one' := Subtype.ext (map_one (matrixCoordinates n))
  map_mul' g h := Subtype.ext (map_mul (matrixCoordinates n) g.val.toLinearMap h.val.toLinearMap)

private theorem frameHom_val {n : ℕ} (g : SO n) : (frameHom n g).val = frameMatrix g :=
  Matrix.ext (matrixCoordinates_apply g.val.toLinearMap)

private theorem frameHom_bijective (n : ℕ) : Function.Bijective (frameHom n) := by
  constructor
  · intro g h eq
    apply Subtype.ext
    apply LinearIsometryEquiv.ext
    have he := (matrixCoordinates n).injective (congrArg Subtype.val eq)
    exact fun v => LinearMap.congr_fun he v
  · intro m
    let b := (frameBasis n).toBasis
    obtain ⟨ho, hd⟩ := Matrix.mem_specialOrthogonalGroup_iff.mp m.property
    have hleft := (Matrix.mem_orthogonalGroup_iff' _ _).mp ho
    have hright := (Matrix.mem_orthogonalGroup_iff _ _).mp ho
    let L := Matrix.toLinOfInv b b hright hleft
    have hm : matrixCoordinates n L.toLinearMap = m.val := by
      change LinearMap.toMatrix b b (Matrix.toLin b b m.val) = m.val
      exact LinearMap.toMatrix_toLin _ _ _
    have ha : L.toLinearMap.adjoint * L.toLinearMap = 1 := by
      apply (matrixCoordinates n).injective
      rw [map_mul, map_one, hm]
      change (LinearMap.toMatrix b b L.toLinearMap.adjoint) * m.val = 1
      rw [show LinearMap.toMatrix b b L.toLinearMap.adjoint =
          (LinearMap.toMatrix b b L.toLinearMap)ᴴ from
        LinearMap.toMatrix_adjoint (frameBasis n) (frameBasis n) _]
      change (matrixCoordinates n L.toLinearMap)ᴴ * m.val = 1
      simpa only [hm, Matrix.conjTranspose_eq_transpose_of_trivial] using hleft
    let g : V n ≃ₗᵢ[ℝ] V n :=
      { L with
        norm_map' := fun v => by
          have h := LinearMap.congr_fun ha v
          change L.toLinearMap.adjoint (L v) = v at h
          have hi : ⟪L v, L v⟫_ℝ = ⟪v, v⟫_ℝ := by
            exact (LinearMap.adjoint_inner_right L.toLinearMap v (L v)).symm.trans (by rw [h])
          rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hi
          nlinarith [norm_nonneg (L v), norm_nonneg v] }
    have hg : g ∈ SpinActionSpec.specialOrthogonal n := by
      apply (so_det g).mpr
      change LinearMap.det L.toLinearMap = 1
      rw [← LinearMap.det_toMatrix b]
      exact congrArg Matrix.det hm |>.trans hd
    exact ⟨⟨g, hg⟩, Subtype.ext hm⟩

theorem frameIdentification : FrameIdentification := by
  intro n
  exact ⟨MulEquiv.ofBijective (frameHom n) (frameHom_bijective n), frameHom_val⟩

private theorem axis_norm {n : ℕ} (i : Fin n) : ‖axis n i‖ = 1 := by
  simp [axis]

private theorem axis_inner {n : ℕ} (i j : Fin n) :
    ⟪axis n i, axis n j⟫_ℝ = if j = i then 1 else 0 := by
  classical
  simp [axis, EuclideanSpace.inner_single_left, PiLp.single_apply, eq_comm]

private theorem axis_polar {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    (quadraticForm n).polarBilin (axis n i) (axis n j) = 0 := by
  rw [QuadraticMap.polarBilin_apply_apply, quadraticForm_polar, axis_inner, ite_eq_right h.symm, mul_zero]

private theorem spinVal_injective (n : ℕ) : Function.Injective (@spinVal n) :=
  fun _ _ h => Subtype.ext (Units.ext h)

theorem planeLifts : PlaneLifts := by
  intro n hn p
  classical
  let a := p.val.1
  let b := p.val.2
  have hab : a ≠ b := ne_of_lt p.property
  obtain ⟨_, P, hc, hzero, _, hp⟩ :=
    LinearAlgebraicGroups.Arithmetic.RealDefiniteSpin.planeLift (quadraticForm n)
      (q_definite n) (-1) (axis n a) (axis n b) (by norm_num)
      (unit_q _ (axis_norm a)) (unit_q _ (axis_norm b)) (axis_polar hab)
  let lift : ℝ → SpinGroup n := fun t => ⟨P t, by
    rw [show P t ∈ spinSubgroup n ↔ P t ∈ spinPoints (quadraticForm n) from
      Set.ext_iff.mp (spinPoints_eq n hn) (P t)]
    exact (hp t).1⟩
  refine ⟨lift, continuous_induced_rng.mpr hc, spinVal_injective n hzero, fun t => (hp t).2.1, ?_⟩
  intro t
  obtain ⟨g, hg, hga, hgb, hgperp⟩ := (hp t).2.2
  have hq (v : V n) : (q n hn (lift t)).val v = g v :=
    vector_injective (quadraticForm n) ((q_conjugation n hn (lift t) v).trans (hg v).symm)
  ext i j
  change ⟪axis n i, (q n hn (lift t)).val (axis n j)⟫_ℝ = _
  rw [hq]
  simp only [MatrixGroup.rotate, Specs.Geo0702.Core.OrthogonalGroup.rotate,
    Specs.Geo0702.Core.OrthogonalGroup.planeGenerator, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.one_apply, Matrix.single_apply, smul_eq_mul]
  change _ = (if i = j then 1 else 0) +
    (Real.cos t - 1) * ((if a = i ∧ a = j then 1 else 0) + (if b = i ∧ b = j then 1 else 0)) +
    Real.sin t * ((if b = i ∧ a = j then 1 else 0) - (if a = i ∧ b = j then 1 else 0))
  by_cases hja : j = a
  · subst j
    rw [hga, inner_sub_right, real_inner_smul_right, real_inner_smul_right, axis_inner, axis_inner]
    by_cases hia : i = a <;> by_cases hib : i = b <;>
      simp_all [eq_comm]
  by_cases hjb : j = b
  · subst j
    rw [hgb, inner_add_right, real_inner_smul_right, real_inner_smul_right, axis_inner, axis_inner]
    by_cases hia : i = a <;> by_cases hib : i = b <;>
      simp_all [eq_comm]
  rw [hgperp _ (axis_polar (Ne.symm hja)) (axis_polar (Ne.symm hjb)), axis_inner]
  simp [hja, hjb, eq_comm]


private instance cliffordModuleTopology (n : ℕ) : IsModuleTopology ℝ (Cl n) := ⟨rfl⟩

private instance cliffordTopologicalRing (n : ℕ) : IsTopologicalRing (Cl n) := by
  let := clifford_finite n
  exact IsModuleTopology.isTopologicalRing ℝ (Cl n)

private theorem spinVal_inv {n : ℕ} (hn : 2 ≤ n) (s : SpinGroup n) :
    spinVal s⁻¹ = CliffordAlgebra.reverse (spinVal s) := by
  have hs : s.val ∈ spinPoints (quadraticForm n) :=
    Set.ext_iff.mp (spinPoints_eq n hn) s.val |>.mp s.property
  have hr : CliffordAlgebra.reverse (spinVal s) * (s.val : Cl n) = 1 := hs.2.1
  change (↑s.val⁻¹ : Cl n) = CliffordAlgebra.reverse (spinVal s)
  calc
    (↑s.val⁻¹ : Cl n) = (CliffordAlgebra.reverse (spinVal s) * ↑s.val) * ↑s.val⁻¹ := by
      rw [hr, one_mul]
    _ = _ := by rw [mul_assoc, Units.mul_inv, mul_one]

private theorem spin_mul_continuous (n : ℕ) :
    Continuous (fun xy : SpinGroup n × SpinGroup n => xy.1 * xy.2) := by
  have hv : Continuous (@spinVal n) := continuous_induced_dom
  exact continuous_induced_rng.mpr ((hv.comp continuous_fst).mul (hv.comp continuous_snd))

private theorem spin_inv_continuous {n : ℕ} (hn : 2 ≤ n) :
    Continuous (fun s : SpinGroup n => s⁻¹) := by
  apply continuous_induced_rng.mpr
  simpa only [Function.comp_def, spinVal_inv hn] using
    (IsModuleTopology.continuous_of_linearMap (CliffordAlgebra.reverse (Q := quadraticForm n))).comp
      (continuous_induced_dom : Continuous (@spinVal n))

private theorem frameCover_continuous {n : ℕ} (hn : 2 ≤ n)
    {e : SO n ≃* MatrixGroup.SO n} (he : IsFrameEquiv e) :
    Continuous (frameCover hn e) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  let back := (ι n).leftInverse
  have hback := LinearMap.leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot.mpr (vector_injective (quadraticForm n)))
  have hc : Continuous (fun s : SpinGroup n => spinVal s * ι n (axis n j) *
      CliffordAlgebra.reverse (spinVal s)) := by
    have hv : Continuous (@spinVal n) := continuous_induced_dom
    exact (hv.mul continuous_const).mul <|
      (IsModuleTopology.continuous_of_linearMap (CliffordAlgebra.reverse (Q := quadraticForm n))).comp hv
  have hr := (IsModuleTopology.continuous_of_linearMap ((innerₗ (V n) (axis n i)).comp back)).comp hc
  refine hr.congr ?_
  intro s
  change ⟪axis n i, back (spinVal s * ι n (axis n j) * CliffordAlgebra.reverse (spinVal s))⟫_ℝ =
    (e (q n hn s)).val i j
  rw [he, ← spinVal_inv hn]
  have hq := q_conjugation n hn s (axis n j)
  change ι n ((q n hn s).val (axis n j)) = spinVal s * ι n (axis n j) * spinVal s⁻¹ at hq
  rw [← hq]
  exact congrArg (fun x => ⟪axis n i, x⟫_ℝ) (hback _)

private theorem frameCover_surjective {n : ℕ} (hn : 2 ≤ n)
    (e : SO n ≃* MatrixGroup.SO n) : Function.Surjective (frameCover hn e) :=
  e.surjective.comp (q_surjective n hn)

private theorem frameCover_ker {n : ℕ} (hn : 2 ≤ n) (e : SO n ≃* MatrixGroup.SO n)
    (s : SpinGroup n) :
    frameCover hn e s = 1 ↔ spinVal s = 1 ∨ spinVal s = -1 := by
  change e (q n hn s) = 1 ↔ _
  rw [← map_one e, e.injective.eq_iff]
  exact q_kernel n hn s


private def cliffordCoordinates (n : ℕ) :
    Cl n ≃ₗ[ℝ] (Module.Basis.ofVectorSpaceIndex ℝ (Cl n) → ℝ) := by
  let := clifford_finite n
  exact (Module.Basis.ofVectorSpace ℝ (Cl n)).equivFun

private def cliffordHomeomorph (n : ℕ) :
    Cl n ≃ₜ (Module.Basis.ofVectorSpaceIndex ℝ (Cl n) → ℝ) := by
  let := clifford_finite n
  exact
    { toEquiv := (cliffordCoordinates n).toEquiv
      continuous_toFun := IsModuleTopology.continuous_of_linearMap (cliffordCoordinates n).toLinearMap
      continuous_invFun :=
        IsModuleTopology.continuous_of_linearMap (cliffordCoordinates n).symm.toLinearMap }

private instance (n : ℕ) : T2Space (Cl n) := (cliffordHomeomorph n).isEmbedding.t2Space

private instance (n : ℕ) : T2Space (SpinGroup n) :=
  (show Topology.IsEmbedding (@spinVal n) from ⟨⟨rfl⟩, spinVal_injective n⟩).t2Space

private def circleMatrix (z : Circle) : Mat 2 :=
  !![(z : ℂ).re, -(z : ℂ).im; (z : ℂ).im, (z : ℂ).re]

private def circleRotation : Circle →* MatrixGroup.SO 2 where
  toFun z := ⟨circleMatrix z, by
    rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff]
    simp [circleMatrix]
    simpa only [Complex.normSq_apply, pow_two] using z.normSq_coe⟩
  map_one' := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [circleMatrix]
  map_mul' z w := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [circleMatrix, Complex.mul_re, Complex.mul_im] <;> ring

private theorem circleRotation_bijective : Function.Bijective circleRotation := by
  constructor
  · intro z w h
    apply Circle.ext
    apply Complex.ext
    · exact congrArg (fun m : MatrixGroup.SO 2 => m.val 0 0) h
    · exact congrArg (fun m : MatrixGroup.SO 2 => m.val 1 0) h
  · intro m
    obtain ⟨hdiag, hoff, hs⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp m.property
    have hh : m.val 0 0 * m.val 0 0 + m.val 1 0 * m.val 1 0 = 1 := by
      rw [hoff, neg_sq] at hs
      simpa only [pow_two] using hs
    let z : Circle := ⟨⟨m.val 0 0, m.val 1 0⟩, by
      apply mem_sphere_zero_iff_norm.mpr
      change Complex.normSq ⟨m.val 0 0, m.val 1 0⟩ = 1 at hh
      rw [← Complex.sq_norm] at hh
      nlinarith [norm_nonneg (⟨m.val 0 0, m.val 1 0⟩ : ℂ)]⟩
    refine ⟨z, Subtype.ext ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [circleRotation, circleMatrix, z, hdiag, hoff]

private theorem circleRotation_continuous : Continuous circleRotation := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have hr := Complex.continuous_re.comp (continuous_subtype_val : Continuous ((↑) : Circle → ℂ))
  have hi := Complex.continuous_im.comp (continuous_subtype_val : Continuous ((↑) : Circle → ℂ))
  fin_cases i <;> fin_cases j
  exacts [hr, hi.neg, hi, hr]

private def rankTwoPlane : MatrixGroup.Plane 2 := ⟨(0, 1), by decide⟩

private theorem rankTwo_rotation (t : ℝ) :
    MatrixGroup.rotate rankTwoPlane t = circleMatrix (Circle.exp t) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [circleMatrix, rankTwoPlane, Specs.Geo0702.Core.OrthogonalGroup.rotate,
      Specs.Geo0702.Core.OrthogonalGroup.planeGenerator, Matrix.smul_apply]

private theorem rankTwo_bivector_square :
    let B := ι 2 (axis 2 0) * ι 2 (axis 2 1)
    B * B = -1 := by
  exact (LinearAlgebraicGroups.Arithmetic.RealDefiniteSpin.planeLift (quadraticForm 2)
    (q_definite 2) (-1) (axis 2 0) (axis 2 1) (by norm_num)
      (unit_q _ (axis_norm 0)) (unit_q _ (axis_norm 1)) (axis_polar (by decide))).1

theorem circleDoubleCover : CircleDoubleCover := by
  intro e he
  obtain ⟨lift, _, _, hl, hq⟩ := planeLifts 2 (by decide) rankTwoPlane
  let J := Complex.liftAux _ rankTwo_bivector_square
  let a₀ : Circle → SpinGroup 2 := fun z => lift (2 * (z : ℂ).arg)
  have ha (z : Circle) : spinVal (a₀ z) = J (z : ℂ) := by
    have hre : (z : ℂ).re = Real.cos ((z : ℂ).arg) := by
      rw [← Complex.exp_ofReal_mul_I_re, ← Circle.coe_exp, Circle.exp_arg]
    have him : (z : ℂ).im = Real.sin ((z : ℂ).arg) := by
      rw [← Complex.exp_ofReal_mul_I_im, ← Circle.coe_exp, Circle.exp_arg]
    simpa [a₀, J, hre, him, rankTwoPlane, Algebra.algebraMap_eq_smul_one] using hl (2 * (z : ℂ).arg)
  let a : Circle →* SpinGroup 2 :=
    { toFun := a₀
      map_one' := spinVal_injective 2 (by rw [ha, Circle.coe_one, map_one]; rfl)
      map_mul' := fun z w => spinVal_injective 2 <| by
        change spinVal (a₀ (z * w)) = spinVal (a₀ z) * spinVal (a₀ w)
        rw [ha, ha, ha, Circle.coe_mul, map_mul] }
  have hcomm (z : Circle) : frameCover (by decide) e (a z) = circleRotation (z ^ 2) := by
    apply Subtype.ext
    change (e (q 2 (by decide) (a₀ z))).val = circleMatrix (z ^ 2)
    change (e (q 2 (by decide) (lift (2 * (z : ℂ).arg)))).val = _
    rw [he, hq, rankTwo_rotation]
    congr 1
    rw [← Circle.exp_arg z, ← Circle.exp_nsmul]
    rw [Circle.exp_arg]
    congr 1
    ring
  have ha_inj : Function.Injective a := by
    intro z w h
    apply Circle.ext
    apply J.injective
    change J (z : ℂ) = J (w : ℂ)
    exact (ha z).symm.trans ((congrArg spinVal h).trans (ha w))
  have ha_surj : Function.Surjective a := by
    intro s
    obtain ⟨w, hw⟩ := circleRotation_bijective.2 (frameCover (by decide) e s)
    let z := Circle.exp ((w : ℂ).arg / 2)
    have hz : z ^ 2 = w := by
      change Circle.exp ((w : ℂ).arg / 2) ^ 2 = w
      rw [← Circle.exp_nsmul, two_smul, show (w : ℂ).arg / 2 + (w : ℂ).arg / 2 = (w : ℂ).arg by ring,
        Circle.exp_arg]
    have hk : frameCover (by decide) e ((a z)⁻¹ * s) = 1 := by
      rw [map_mul, map_inv, hcomm, hz, hw, inv_mul_cancel]
    rcases (frameCover_ker (by decide) e _).mp hk with hv | hv
    · refine ⟨z, ?_⟩
      have hh : (a z)⁻¹ * s = 1 := spinVal_injective 2 hv
      simpa using (inv_mul_eq_iff_eq_mul.mp hh).symm
    · have hv' : spinVal s = -spinVal (a z) := by
        have h := congrArg (spinVal (a z) * ·) hv
        change spinVal (a z * ((a z)⁻¹ * s)) = spinVal (a z) * -1 at h
        simpa [← mul_assoc] using h
      refine ⟨-z, spinVal_injective 2 ?_⟩
      change spinVal (a₀ (-z)) = spinVal s
      rw [ha, Circle.coe_neg, map_neg, hv', show spinVal (a z) = J (z : ℂ) from ha z]
  have hac : Continuous a := continuous_induced_rng.mpr <| by
    let := (isModuleTopologyOfFiniteDimensional : IsModuleTopology ℝ ℂ)
    apply ((IsModuleTopology.continuous_of_linearMap J.toLinearMap).comp
      (continuous_subtype_val : Continuous ((↑) : Circle → ℂ))).congr
    exact fun z => (ha z).symm
  let A := MulEquiv.ofBijective a ⟨ha_inj, ha_surj⟩
  let B := MulEquiv.ofBijective circleRotation circleRotation_bijective
  refine ⟨A, B, hac, ?_, circleRotation_continuous, ?_, ?_, fun _ => rfl, hcomm⟩
  · exact Continuous.continuous_symm_of_equiv_compact_to_t2 (f := A.toEquiv) hac
  · exact Continuous.continuous_symm_of_equiv_compact_to_t2 (f := B.toEquiv) circleRotation_continuous
  · intro z
    change spinVal (a₀ z) = _
    simpa [J, Algebra.algebraMap_eq_smul_one] using ha z


open Specs.Geo0702.Core.OrthogonalGroup (Plane rotate planeGenerator uncayley cayley dim)
open private generator_entry smooth_matrix_mul smooth_matrix_inv det_two_ne_zero
  matrixEntries reindexCoord coordinates_skewMatrix from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.OrthogonalGroup

private abbrev Angles (n : ℕ) := Plane n → ℝ

private def matrixProduct {n : ℕ} (l : List (Plane n)) (x : Angles n) : Mat n :=
  (l.map fun p => rotate p (x p)).prod

private theorem rotate_zero {n : ℕ} (p : Plane n) : rotate p 0 = 1 := by
  simp [rotate]

private theorem matrixProduct_zero {n : ℕ} (l : List (Plane n)) :
    matrixProduct l 0 = 1 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    change rotate p 0 * matrixProduct l 0 = 1
    rw [rotate_zero, ih, mul_one]

private theorem matrixProduct_smooth {n : ℕ} (l : List (Plane n)) (x : Angles n) :
    ContDiffAt ℝ ∞ (matrixProduct l) x := by
  induction l with
  | nil => exact contDiffAt_const
  | cons p l ih =>
    exact smooth_matrix_mul
      ((Geo0702.OrthogonalGroup.planeRotation n p).2.1.contDiffAt.comp x
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Plane n => ℝ) p).contDiff.contDiffAt) ih

private def rotationDerivative {n : ℕ} (p : Plane n) : Angles n →L[ℝ] Mat n :=
  (ContinuousLinearMap.proj p).smulRight (planeGenerator p)

private def matrixProductDerivative {n : ℕ} (l : List (Plane n)) : Angles n →L[ℝ] Mat n :=
  (l.map rotationDerivative).sum

private theorem matrixProduct_hasFDerivAt {n : ℕ} (l : List (Plane n)) :
    HasFDerivAt (matrixProduct l) (matrixProductDerivative l) 0 := by
  induction l with
  | nil => exact hasFDerivAt_const _ _
  | cons p l ih =>
    let pr := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Plane n => ℝ) p
    have hpr : HasDerivAt (rotate p) (planeGenerator p) (pr 0) := by
      simpa only [map_zero] using (Geo0702.OrthogonalGroup.planeRotation n p).2.2
    have hp : HasFDerivAt (fun x : Angles n => rotate p (x p)) (rotationDerivative p) 0 := by
      have h := hpr.hasFDerivAt.comp (0 : Angles n) pr.hasFDerivAt
      change HasFDerivAt (fun x : Angles n => rotate p (x p)) _ 0 at h
      exact h
    let mul := (LinearMap.mul ℝ (Mat n)).toContinuousBilinearMap
    have h := mul.hasFDerivAt_of_bilinear hp ih
    change HasFDerivAt (matrixProduct (p :: l)) _ 0 at h
    refine h.congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
    change rotate p 0 * (matrixProductDerivative l) x + (rotationDerivative p) x * matrixProduct l 0 =
      (rotationDerivative p) x + (matrixProductDerivative l) x
    rw [rotate_zero, matrixProduct_zero, Matrix.one_mul, Matrix.mul_one, add_comm]

private def planeEntries (n : ℕ) : Mat n →L[ℝ] Angles n :=
  ({ toFun := fun A p => A p.val.2 p.val.1
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : Mat n →ₗ[ℝ] Angles n).toContinuousLinearMap

private theorem planeEntries_derivative {n : ℕ} (l : List (Plane n)) (hl : l.Nodup)
    (x : Angles n) (p : Plane n) :
    planeEntries n (matrixProductDerivative l x) p = if p ∈ l then x p else 0 := by
  classical
  induction l with
  | nil => simp [matrixProductDerivative]
  | cons q l ih =>
    have hn := List.nodup_cons.mp hl
    change x q * planeGenerator q p.val.2 p.val.1 +
      planeEntries n (matrixProductDerivative l x) p = _
    rw [generator_entry, ih hn.2]
    by_cases h : q = p
    · subst q
      simp [hn.1]
    · simp [h, Ne.symm h]

private theorem inverse_two_matrix (n : ℕ) :
    (1 + 1 : Mat n)⁻¹ = (2 : ℝ)⁻¹ • (1 : Mat n) := by
  apply Matrix.inv_eq_left_inv
  rw [mul_add, Matrix.mul_one, ← add_smul]
  norm_num

private theorem angle_map_derivative (n : ℕ) :
    let l := (Finset.univ : Finset (Plane n)).toList
    HasFDerivAt (fun x => planeEntries n (uncayley (matrixProduct l x)))
      ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (Angles n)) 0 := by
  classical
  intro l
  let R := matrixProduct l
  have hR0 : R 0 = 1 := matrixProduct_zero l
  let D := matrixProductDerivative l
  have hR : HasFDerivAt R D 0 := matrixProduct_hasFDerivAt l
  have hinv : ContDiffAt ℝ ∞ (fun x => (R x + 1)⁻¹) 0 :=
    smooth_matrix_inv ((matrixProduct_smooth l 0).add contDiffAt_const) (by
      rw [hR0, one_add_one_eq_two]
      exact det_two_ne_zero n)
  let J := fderiv ℝ (fun x => (R x + 1)⁻¹) 0
  have hJ : HasFDerivAt (fun x => (R x + 1)⁻¹) J 0 :=
    (hinv.differentiableAt (by norm_num)).hasFDerivAt
  let mul := (LinearMap.mul ℝ (Mat n)).toContinuousBilinearMap
  have h := mul.hasFDerivAt_of_bilinear (hR.sub_const 1) hJ
  have h' := (planeEntries n).hasFDerivAt.comp 0 h
  change HasFDerivAt (fun x => planeEntries n (uncayley (matrixProduct l x))) _ 0 at h'
  convert h' using 1
  ext x p
  change (2 : ℝ)⁻¹ * x p =
    planeEntries n ((R 0 - 1) * J x + D x * (R 0 + 1)⁻¹) p
  rw [hR0, sub_self, Matrix.zero_mul, zero_add, inverse_two_matrix, Matrix.mul_smul,
    Matrix.mul_one, map_smul]
  change _ = (2 : ℝ)⁻¹ * planeEntries n (D x) p
  rw [planeEntries_derivative l (Finset.nodup_toList _) x p]
  simp [l]


open Set Filter
open private smooth_matrix_det smooth_uncayley skewMatrix_coordinates skewMatrix
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.OrthogonalGroup

private def angleMap (n : ℕ) (x : Angles n) : Angles n :=
  planeEntries n (uncayley (matrixProduct (Finset.univ : Finset (Plane n)).toList x))

private theorem angleMap_smooth {n : ℕ} {x : Angles n}
    (hx : (matrixProduct (Finset.univ : Finset (Plane n)).toList x + 1).det ≠ 0) :
    ContDiffAt ℝ ∞ (angleMap n) x :=
  (planeEntries n).contDiff.contDiffAt.comp x
    (smooth_uncayley (matrixProduct_smooth _ x) hx)

private theorem angleMap_zero (n : ℕ) : angleMap n 0 = 0 := by
  simp [angleMap, matrixProduct_zero, uncayley]

/-- The inverse function theorem in plane-entry coordinates for the Cayley chart. -/
private theorem angle_inverse (n : ℕ) :
    ∃ H : OpenPartialHomeomorph (Angles n) (Angles n), ∃ U : Set (Angles n),
      (H : Angles n → Angles n) = angleMap n ∧
      IsOpen U ∧ 0 ∈ U ∧ H.symm 0 = 0 ∧
      ∀ y ∈ U, y ∈ H.target ∧
        (matrixProduct (Finset.univ : Finset (Plane n)).toList (H.symm y) + 1).det ≠ 0 ∧
        ContDiffAt ℝ ∞ H.symm y := by
  let e : Angles n ≃L[ℝ] Angles n :=
    (LinearEquiv.smulOfNeZero ℝ (Angles n) (2 : ℝ)⁻¹ (by norm_num)).toContinuousLinearEquiv
  have he : e.toContinuousLinearMap = (2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (Angles n) := by
    ext x p
    rfl
  have hd : HasFDerivAt (angleMap n) e.toContinuousLinearMap 0 := by
    rw [he]
    exact angle_map_derivative n
  have hs : ContDiffAt ℝ ∞ (angleMap n) 0 :=
    angleMap_smooth (by rw [matrixProduct_zero, one_add_one_eq_two]; exact det_two_ne_zero n)
  let H := hs.toOpenPartialHomeomorph _ hd (by norm_num)
  have hh : (H : Angles n → Angles n) = angleMap n := rfl
  have hm := hs.mem_toOpenPartialHomeomorph_source hd (by norm_num)
  have hz : H 0 = 0 := angleMap_zero n
  have ht : 0 ∈ H.target := hz ▸ H.map_source hm
  have hi : H.symm 0 = 0 := by simpa only [hz] using H.left_inv hm
  have huv : ∀ᶠ x in 𝓝 (0 : Angles n),
      (matrixProduct (Finset.univ : Finset (Plane n)).toList x + 1).det ≠ 0 :=
    (smooth_matrix_det ((matrixProduct_smooth _ 0).add contDiffAt_const)).continuousAt.eventually_ne
      (by rw [matrixProduct_zero, one_add_one_eq_two]; exact det_two_ne_zero n)
  have hunit : IsUnit (fderiv ℝ (angleMap n) (0 : Angles n)) := by
    rw [hd.fderiv, ContinuousLinearMap.isUnit_iff_bijective]
    exact e.bijective
  have hv : ∀ᶠ x in 𝓝 (0 : Angles n), IsUnit (fderiv ℝ (angleMap n) x) :=
    (hs.continuousAt_fderiv (by norm_num)).eventually (Units.isOpen.mem_nhds hunit)
  obtain ⟨V, hV, hVo, h0V⟩ := eventually_nhds_iff.mp (huv.and hv)
  let U := H.symm ⁻¹' V ∩ H.target
  have ho : IsOpen U :=
    by simpa only [U, inter_comm] using H.isOpen_inter_preimage_symm hVo
  refine ⟨H, U, hh, ho, ⟨show H.symm 0 ∈ V by rw [hi]; exact h0V, ht⟩, hi, ?_⟩
  intro y hy
  obtain ⟨hv, hu⟩ := hV _ hy.1
  have hs' := angleMap_smooth hv
  have hdu := (hs'.differentiableAt (by norm_num)).hasFDerivAt
  obtain ⟨d, hd'⟩ := hu
  refine ⟨hy.2, hv, H.contDiffAt_symm hy.2 (f₀' := ContinuousLinearEquiv.ofUnit d) ?_ ?_⟩
  · rw [hh]
    change HasFDerivAt _ (d : Angles n →L[ℝ] Angles n) _
    rw [hd']
    exact hdu
  · rw [hh]
    exact hs'


private def liftProduct {n : ℕ} (lift : Plane n → ℝ → SpinGroup n)
    (l : List (Plane n)) (x : Angles n) : SpinGroup n :=
  (l.map fun p => lift p (x p)).prod

private theorem liftProduct_zero {n : ℕ} {lift : Plane n → ℝ → SpinGroup n}
    (h : ∀ p, lift p 0 = 1) (l : List (Plane n)) : liftProduct lift l 0 = 1 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    change lift p 0 * liftProduct lift l 0 = 1
    rw [h, ih, mul_one]

private theorem liftProduct_cover {n : ℕ} {f : SpinGroup n →* MatrixGroup.SO n}
    {lift : Plane n → ℝ → SpinGroup n} (hf : ∀ p t, (f (lift p t)).val = rotate p t)
    (l : List (Plane n)) (x : Angles n) :
    (f (liftProduct lift l x)).val = matrixProduct l x := by
  induction l with
  | nil => exact congrArg Subtype.val (map_one f)
  | cons p l ih =>
    change (f (lift p (x p) * liftProduct lift l x)).val = rotate p (x p) * matrixProduct l x
    rw [map_mul]
    change (f (lift p (x p))).val * (f (liftProduct lift l x)).val = _
    rw [hf, ih]

private theorem liftProduct_continuous {n : ℕ} {lift : Plane n → ℝ → SpinGroup n}
    (h : ∀ p, Continuous (lift p)) (l : List (Plane n)) :
    Continuous (liftProduct lift l) := by
  induction l with
  | nil => exact continuous_const
  | cons p l ih =>
    exact (spin_mul_continuous n).comp (((h p).comp (continuous_apply p)).prodMk ih)

private theorem liftProduct_smooth {n : ℕ} {lift : Plane n → ℝ → SpinGroup n}
    (h : ∀ p t, spinVal (lift p t) =
      Real.cos (t / 2) • (1 : Cl n) +
        Real.sin (t / 2) • (ι n (axis n p.val.1) * ι n (axis n p.val.2)))
    (l : List (Plane n)) :
    ContDiff ℝ ∞ (fun x => cliffordCoordinates n (spinVal (liftProduct lift l x))) := by
  let e := cliffordCoordinates n
  let mul : ((Module.Basis.ofVectorSpaceIndex ℝ (Cl n) → ℝ)) →L[ℝ]
      ((Module.Basis.ofVectorSpaceIndex ℝ (Cl n) → ℝ)) →L[ℝ]
      (Module.Basis.ofVectorSpaceIndex ℝ (Cl n) → ℝ) :=
    ((LinearMap.mul ℝ (Cl n)).compr₂ e.toLinearMap |>.compl₁₂
      e.symm.toLinearMap e.symm.toLinearMap).toContinuousBilinearMap
  have hmul (x y : Cl n) : mul (e x) (e y) = e (x * y) := by
    change e (e.symm (e x) * e.symm (e y)) = _
    simp
  induction l with
  | nil =>
    change ContDiff ℝ ∞ (fun _ : Angles n => e (spinVal (1 : SpinGroup n)))
    exact contDiff_const
  | cons p l ih =>
    have hp : ContDiff ℝ ∞ (fun x : Angles n => e (spinVal (lift p (x p)))) := by
      have hpr : ContDiff ℝ ∞ (fun x : Angles n => x p) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Plane n => ℝ) p).contDiff
      have hu := hpr.div_const (2 : ℝ)
      simp only [h, map_add, map_smul]
      exact (Real.contDiff_cos.comp hu).smul contDiff_const |>.add
        ((Real.contDiff_sin.comp hu).smul contDiff_const)
    have hb := mul.isBoundedBilinearMap.contDiff.comp (hp.prodMk ih)
    convert hb using 1
    funext x
    exact (hmul _ _).symm

private theorem planeEntries_inj_uncayley {n : ℕ} (g h : MatrixGroup.SO n)
    (hg : (g.val + 1).det ≠ 0) (hh : (h.val + 1).det ≠ 0)
    (eq : planeEntries n (uncayley g.val) = planeEntries n (uncayley h.val)) : g = h := by
  let G : Specs.Geo0702.Core.OrthogonalGroup.O n :=
    ⟨g.val, (Matrix.mem_specialOrthogonalGroup_iff.mp g.property).1⟩
  let H : Specs.Geo0702.Core.OrthogonalGroup.O n :=
    ⟨h.val, (Matrix.mem_specialOrthogonalGroup_iff.mp h.property).1⟩
  obtain ⟨hg', _, hcg⟩ := (Geo0702.OrthogonalGroup.cayleyIdentities n).2 G hg
  obtain ⟨hh', _, hch⟩ := (Geo0702.OrthogonalGroup.cayleyIdentities n).2 H hh
  have eq' : matrixEntries n (uncayley g.val) = matrixEntries n (uncayley h.val) :=
    congrArg (reindexCoord n).symm eq
  have eq'' := congrArg (fun x => cayley (skewMatrix n x)) eq'
  rw [skewMatrix_coordinates hg', skewMatrix_coordinates hh', hcg, hch] at eq''
  exact Subtype.ext eq''

private structure IdentitySection (n : ℕ) (f : SpinGroup n →* MatrixGroup.SO n) where
  base : Set (MatrixGroup.SO n)
  open_base : IsOpen base
  mem_base : 1 ∈ base
  lift : MatrixGroup.SO n → SpinGroup n
  lift_one : lift 1 = 1
  right_inv : ∀ g ∈ base, f (lift g) = g
  continuousOn_lift : ContinuousOn lift base
  smooth_lift : ∀ {g : SmoothManifolds.ModelData.Euclidean (dim n) → MatrixGroup.SO n} {x},
    g x ∈ base → ContDiffAt ℝ ∞ (fun z => (g z).val) x →
    ContDiffAt ℝ ∞ (fun z => cliffordCoordinates n (spinVal (lift (g z)))) x

private theorem identitySection {n : ℕ} (hn : 2 ≤ n) {e : SO n ≃* MatrixGroup.SO n}
    (he : IsFrameEquiv e) : Nonempty (IdentitySection n (frameCover hn e)) := by
  classical
  let f := frameCover hn e
  choose lift hc hl0 hl hq using planeLifts n hn
  have hf (p : Plane n) (t : ℝ) : (f (lift p t)).val = rotate p t :=
    (he _).trans (hq p t)
  let l := (Finset.univ : Finset (Plane n)).toList
  obtain ⟨H, U, hH, hUo, hU0, hH0, hU⟩ := angle_inverse n
  let entry (g : MatrixGroup.SO n) := planeEntries n (uncayley g.val)
  have hec {g : MatrixGroup.SO n} (hg : (g.val + 1).det ≠ 0) :
      ContinuousAt entry g :=
    ((planeEntries n).contDiff.contDiffAt.comp g.val (smooth_uncayley contDiffAt_id hg)).continuousAt.comp
      continuous_subtype_val.continuousAt
  let V := {g : MatrixGroup.SO n | (g.val + 1).det ≠ 0 ∧ entry g ∈ U}
  have hVo : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro g hg
    have hd : Continuous (fun q : MatrixGroup.SO n => (q.val + 1).det) := by
      apply (show Continuous (fun m : Mat n => (m + 1).det) from ?_).comp continuous_subtype_val
      exact continuous_iff_continuousAt.mpr fun _ =>
        (smooth_matrix_det (contDiffAt_id.add contDiffAt_const)).continuousAt
    exact (hd.continuousAt.eventually_ne hg.1).and ((hec hg.1).eventually (hUo.mem_nhds hg.2))
  have hentry : entry 1 = 0 := by
    change planeEntries n (uncayley 1) = 0
    simp [uncayley]
  have hV1 : 1 ∈ V := ⟨by change (1 + 1 : Mat n).det ≠ 0; rw [one_add_one_eq_two]; exact det_two_ne_zero n,
    by rw [hentry]; exact hU0⟩
  let σ (g : MatrixGroup.SO n) := liftProduct lift l (H.symm (entry g))
  refine ⟨⟨V, hVo, hV1, σ, ?_, ?_, ?_, ?_⟩⟩
  · change liftProduct lift l (H.symm (entry 1)) = 1
    rw [hentry, hH0, liftProduct_zero hl0]
  · intro g hg
    have hu' := hU _ hg.2
    have hr : (f (σ g)).val = matrixProduct l (H.symm (entry g)) := liftProduct_cover hf l _
    apply planeEntries_inj_uncayley (f (σ g)) g (hr ▸ hu'.2.1) hg.1
    rw [hr]
    change angleMap n (H.symm (entry g)) = entry g
    rw [← hH]
    exact H.right_inv hu'.1
  · intro g hg
    exact ((liftProduct_continuous hc l).continuousAt.comp
      ((H.continuousAt_symm (hU _ hg.2).1).comp (hec hg.1))).continuousWithinAt
  · intro g x hg hs
    have hx : ContDiffAt ℝ ∞ (fun z => entry (g z)) x :=
      (planeEntries n).contDiff.contDiffAt.comp x (smooth_uncayley hs hg.1)
    exact (liftProduct_smooth hl l).contDiffAt.comp x ((hU _ hg.2).2.2.comp x hx)


private theorem spinTopologicalGroup {n : ℕ} (hn : 2 ≤ n) : IsTopologicalGroup (SpinGroup n) :=
  { continuous_mul := spin_mul_continuous n
    continuous_inv := spin_inv_continuous hn }

private def fiberCoordinates {G B : Type} [Group G] [Group B]
    [TopologicalSpace G] [TopologicalSpace B] [IsTopologicalGroup G]
    (f : G →* B) (hf : Continuous f) (U : Set B)
    (σ : B → G) (hc : ContinuousOn σ U) (hs : ∀ u ∈ U, f (σ u) = u) :
    (f ⁻¹' U) ≃ₜ U × f.ker := by
  let base (s : f ⁻¹' U) : U := ⟨f s.val, s.property⟩
  let sheet (s : f ⁻¹' U) : f.ker :=
    ⟨(σ (f s.val))⁻¹ * s.val, by
      change f ((σ (f s.val))⁻¹ * s.val) = 1
      rw [map_mul, map_inv, hs _ s.property, inv_mul_cancel]⟩
  let inv (u : U × f.ker) : f ⁻¹' U :=
    ⟨σ u.1.val * u.2.val, by
      change f (σ u.1.val * u.2.val) ∈ U
      rw [map_mul, hs _ u.1.property, MonoidHom.mem_ker.mp u.2.property, mul_one]
      exact u.1.property⟩
  have hbase : Continuous base := (hf.comp continuous_subtype_val).subtype_mk _
  have hσ : Continuous (fun u : U => σ u.val) :=
    continuousOn_iff_continuous_domRestrict.mp hc
  refine
    { toFun := fun s => (base s, sheet s)
      invFun := inv
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := hbase.prodMk ?_
      continuous_invFun := ((hσ.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).subtype_mk _ }
  · intro s
    apply Subtype.ext
    change σ (f s.val) * ((σ (f s.val))⁻¹ * s.val) = s.val
    exact mul_inv_cancel_left _ _
  · intro u
    have heq : f (inv u).val = u.1.val := by
      change f (σ u.1.val * u.2.val) = _
      rw [map_mul, hs _ u.1.property, MonoidHom.mem_ker.mp u.2.property, mul_one]
    apply Prod.ext
    · exact Subtype.ext heq
    · apply Subtype.ext
      change (σ (f (inv u).val))⁻¹ * (σ u.1.val * u.2.val) = u.2.val
      rw [heq, inv_mul_cancel_left]
  · exact (((hσ.comp hbase).inv).mul continuous_subtype_val).subtype_mk _

private theorem kernel_two {n : ℕ} (hn : 2 ≤ n) (e : SO n ≃* MatrixGroup.SO n) :
    Nonempty ((frameCover hn e).ker ≃ₜ Fin 2) := by
  classical
  let f := frameCover hn e
  obtain ⟨d, hd⟩ := neg_one_mem_spin n hn
  have hdk : d ∈ f.ker := (frameCover_ker hn e d).mpr (Or.inr hd)
  let D : f.ker := ⟨d, hdk⟩
  have hD : (1 : f.ker) ≠ D := by
    intro he
    have h := congrArg (fun s : f.ker => spinVal s.val) he
    change (1 : Cl n) = spinVal d at h
    have hh : (algebraMap ℝ (Cl n)) 1 = (algebraMap ℝ (Cl n)) (-1) := by
      simpa only [map_one, map_neg] using h.trans hd
    have := (algebraMap ℝ (Cl n)).injective hh
    norm_num at this
  let k : Fin 2 → f.ker := fun i => if i = 0 then 1 else D
  have hk : Function.Bijective k := by
    constructor
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [k, Ne.symm hD]
    · intro s
      rcases (frameCover_ker hn e s.val).mp s.property with hs | hs
      · exact ⟨0, by simpa only [k, ite_eq_left rfl] using
          (Subtype.ext ((spinVal_injective n hs).symm) : (1 : f.ker) = s)⟩
      · exact ⟨1, by simpa [k] using
          (Subtype.ext (spinVal_injective n (hd.trans hs.symm)) : D = s)⟩
  let equiv := Equiv.ofBijective k hk
  let := Finite.of_equiv (Fin 2) equiv
  exact ⟨equiv.symm.toHomeomorphOfDiscrete⟩

private theorem evenlyCovered_at {n : ℕ} (hn : 2 ≤ n) {e : SO n ≃* MatrixGroup.SO n}
    (he : IsFrameEquiv e) (I : IdentitySection n (frameCover hn e)) (g : MatrixGroup.SO n) :
    IsEvenlyCovered (frameCover hn e) g (Fin 2) := by
  let := spinTopologicalGroup hn
  let f := frameCover hn e
  obtain ⟨s, hs⟩ := frameCover_surjective hn e g
  obtain ⟨K⟩ := kernel_two hn e
  let U := (fun y : MatrixGroup.SO n => g⁻¹ * y) ⁻¹' I.base
  let σ (y : MatrixGroup.SO n) := s * I.lift (g⁻¹ * y)
  have hc : Continuous (fun y : MatrixGroup.SO n => g⁻¹ * y) :=
    (Geo0702.OrthogonalGroup.specialOrthogonalAtlas n).mul_continuous.comp
      (continuous_const.prodMk continuous_id)
  have hσ : ContinuousOn σ U :=
    continuousOn_const.mul (I.continuousOn_lift.comp hc.continuousOn (fun _ h => h))
  have hs' : ∀ y ∈ U, f (σ y) = y := by
    intro y hy
    change f (s * I.lift (g⁻¹ * y)) = y
    rw [map_mul, hs, I.right_inv _ hy, mul_inv_cancel_left]
  have hU : IsOpen U := I.open_base.preimage hc
  let H := fiberCoordinates f (frameCover_continuous hn he) U σ hσ hs'
  refine ⟨inferInstance, U, ?_, hU, hU.preimage (frameCover_continuous hn he),
    H.trans (Homeomorph.prodCongr (Homeomorph.refl U) K), fun _ => rfl⟩
  change g⁻¹ * g ∈ I.base
  rw [inv_mul_cancel]
  exact I.mem_base


open SmoothManifolds.ModelData SmoothManifolds.AtlasData

private abbrev SOAtlas (n : ℕ) :=
  MatrixGroup.CayleyGroupAtlas n (Matrix.specialOrthogonalGroup (Fin n) ℝ)

private abbrev Coord (n : ℕ) := Euclidean (dim n)
private abbrev Model (n : ℕ) := ModelSpace (dim n) .euclidean

private def point {n : ℕ} (x : Coord n) : Model n := ⟨x, mem_univ x⟩

private theorem point_continuous {n : ℕ} : Continuous (@point n) := continuous_id.subtype_mk _

section Chart

variable {n : ℕ} [IsTopologicalGroup (SpinGroup n)]
  {f : SpinGroup n →* MatrixGroup.SO n}

private def identitySheet (I : IdentitySection n f) (hf : Continuous f)
    [DiscreteTopology f.ker] : OpenPartialHomeomorph (SpinGroup n) (MatrixGroup.SO n) where
  toFun := f
  invFun := I.lift
  source := {s | f s ∈ I.base ∧ I.lift (f s) = s}
  target := I.base
  map_source' _ h := h.1
  map_target' g hg := by
    change f (I.lift g) ∈ I.base ∧ I.lift (f (I.lift g)) = I.lift g
    rw [I.right_inv g hg]
    exact ⟨hg, rfl⟩
  left_inv' _ h := h.2
  right_inv' := I.right_inv
  open_source := by
    let H := fiberCoordinates f hf I.base I.lift I.continuousOn_lift I.right_inv
    let pr : (f ⁻¹' I.base) → f.ker := fun s => (H s).2
    have hp : Continuous pr := continuous_snd.comp H.continuous
    have ho : IsOpen (pr ⁻¹' ({1} : Set f.ker)) := (isOpen_discrete _).preimage hp
    have hh := (I.open_base.preimage hf).isOpenEmbedding_subtypeVal.isOpenMap _ ho
    convert hh using 1
    ext s
    constructor
    · rintro ⟨hs, he⟩
      refine ⟨⟨s, hs⟩, ?_, rfl⟩
      apply Subtype.ext
      change (I.lift (f s))⁻¹ * s = 1
      rw [he, inv_mul_cancel]
    · rintro ⟨⟨s, hs⟩, he, rfl⟩
      have he' := congrArg Subtype.val (show pr ⟨s, hs⟩ = 1 from he)
      change (I.lift (f s))⁻¹ * s = 1 at he'
      exact ⟨hs, by simpa using (inv_mul_eq_iff_eq_mul.mp he').symm⟩
  open_target := I.open_base
  continuousOn_toFun := hf.continuousOn
  continuousOn_invFun := I.continuousOn_lift

private def translatedSheet (I : IdentitySection n f) (hf : Continuous f)
    [DiscreteTopology f.ker] (s : SpinGroup n) :
    OpenPartialHomeomorph (SpinGroup n) (MatrixGroup.SO n) :=
  ((Homeomorph.mulLeft s⁻¹).toOpenPartialHomeomorph.trans (identitySheet I hf)).trans
    (Homeomorph.mulLeft (f s)).toOpenPartialHomeomorph

private theorem translatedSheet_apply (I : IdentitySection n f) (hf : Continuous f)
    [DiscreteTopology f.ker] (s u : SpinGroup n) : translatedSheet I hf s u = f u := by
  change f s * f (s⁻¹ * u) = f u
  rw [map_mul, map_inv, mul_inv_cancel_left]

private theorem translatedSheet_symm (I : IdentitySection n f) (hf : Continuous f)
    [DiscreteTopology f.ker] (s : SpinGroup n) (g : MatrixGroup.SO n) :
    (translatedSheet I hf s).symm g = s * I.lift ((f s)⁻¹ * g) := by
  change s⁻¹⁻¹ * I.lift ((f s)⁻¹ * g) = _
  rw [inv_inv]

private theorem translatedSheet_center (I : IdentitySection n f) (hf : Continuous f)
    [DiscreteTopology f.ker] (s : SpinGroup n) : s ∈ (translatedSheet I hf s).source := by
  simp only [translatedSheet, OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
    Set.mem_inter_iff, Set.mem_preimage, Set.mem_univ, and_true, true_and]
  change f (s⁻¹ * s) ∈ I.base ∧ I.lift (f (s⁻¹ * s)) = s⁻¹ * s
  rw [inv_mul_cancel, map_one, I.lift_one]
  exact ⟨I.mem_base, rfl⟩

private def spinChart (I : IdentitySection n f) (hf : Continuous f) [DiscreteTopology f.ker]
    (A : SOAtlas n) (s : SpinGroup n) : ModelChart (dim n) .euclidean (SpinGroup n) :=
  (translatedSheet I hf s).trans (A.chart (f s))

private theorem spinChart_coord (I : IdentitySection n f) (hf : Continuous f)
    [DiscreteTopology f.ker] (A : SOAtlas n) (s u : SpinGroup n) :
    spinChart I hf A s u = A.chart (f s) (f u) :=
  congrArg (A.chart (f s)) (translatedSheet_apply I hf s u)

private theorem spinChart_source (I : IdentitySection n f) (hf : Continuous f)
    [DiscreteTopology f.ker] (A : SOAtlas n) {s u : SpinGroup n}
    (hu : u ∈ (spinChart I hf A s).source) : f u ∈ (A.chart (f s)).source := by
  have hm : translatedSheet I hf s u ∈ (A.chart (f s)).source := hu.2
  rwa [translatedSheet_apply] at hm

private theorem spinChart_target (I : IdentitySection n f) (hf : Continuous f)
    [DiscreteTopology f.ker] (A : SOAtlas n) {s : SpinGroup n} {x : Model n}
    (hx : x ∈ (spinChart I hf A s).target) :
    x ∈ (A.chart (f s)).target ∧ (f s)⁻¹ * (A.chart (f s)).symm x ∈ I.base := by
  refine ⟨hx.1, ?_⟩
  have hy : (A.chart (f s)).symm x ∈ (translatedSheet I hf s).target := hx.2
  exact hy.2.1

private theorem spinChart_inverse (I : IdentitySection n f) (hf : Continuous f)
    [DiscreteTopology f.ker] (A : SOAtlas n) {s : SpinGroup n} {x : Model n}
    (hx : x ∈ (spinChart I hf A s).target) :
    f ((spinChart I hf A s).symm x) = (A.chart (f s)).symm x := by
  let c := spinChart I hf A s
  rcases spinChart_target I hf A hx with ⟨hx', hb⟩
  change f ((translatedSheet I hf s).symm ((A.chart (f s)).symm x)) = _
  rw [translatedSheet_symm, map_mul, I.right_inv _ hb, mul_inv_cancel_left]


omit [IsTopologicalGroup (SpinGroup n)] in
private theorem matrix_transition (A : SOAtlas n) (p q : MatrixGroup.SO n) {x : Model n}
    (hx : x ∈ (A.chart p).target) (hy : (A.chart p).symm x ∈ (A.chart q).source) :
    ContDiffAt ℝ ∞ (fun z : Coord n => (A.chart q ((A.chart p).symm (point z))).val) x.val := by
  let J : Coord n →ₗ[ℝ] Mat n :=
    { toFun := fun v => (A.skewCoordinates v).val
      map_add' := fun v w => congrArg Subtype.val (map_add A.skewCoordinates v w)
      map_smul' := fun r v => congrArg Subtype.val (map_smul A.skewCoordinates r v) }
  have hJ : Function.Injective J := fun _ _ h => A.skewCoordinates.injective (Subtype.ext h)
  let curve (z : Coord n) := (A.chart p).symm (point z)
  have hc : ContinuousAt curve x.val :=
    ((A.chart p).continuousAt_symm hx).comp point_continuous.continuousAt
  have hmem : ∀ᶠ z in 𝓝 x.val, curve z ∈ (A.chart q).source :=
    hc.eventually ((A.chart q).open_source.mem_nhds hy)
  have hn : (q.valᵀ * (curve x.val).val + 1).det ≠ 0 := by
    have h := hy
    rw [A.source_eq] at h
    exact h
  have hs := smooth_uncayley (smooth_matrix_mul contDiffAt_const (A.inclusion_smooth p x hx)) hn
  apply (J.leftInverse.toContinuousLinearMap.contDiff.contDiffAt.comp x.val hs).congr_of_eventuallyEq
  filter_upwards [hmem] with z hz
  have h := A.coord q (curve z) hz
  change J (A.chart q (curve z)).val = _ at h
  change (A.chart q (curve z)).val = J.leftInverse (uncayley (q.valᵀ * (curve z).val))
  rw [← h, LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hJ)]

variable (I : IdentitySection n f) (hf : Continuous f) [DiscreteTopology f.ker] (A : SOAtlas n)

private theorem spinChart_inverse_eventually {s : SpinGroup n} {x : Model n}
    (hx : x ∈ (spinChart I hf A s).target) :
    (fun z : Coord n => f ((spinChart I hf A s).symm (point z))) =ᶠ[𝓝 x.val]
      fun z => (A.chart (f s)).symm (point z) := by
  have hm := point_continuous.continuousAt.eventually
    ((spinChart I hf A s).open_target.mem_nhds hx)
  exact hm.mono (fun _ hy => spinChart_inverse I hf A hy)

private theorem spinChart_transition (p q : SpinGroup n) {x : Model n}
    (hx : x ∈ (spinChart I hf A p).target)
    (hy : (spinChart I hf A p).symm x ∈ (spinChart I hf A q).source) :
    ContDiffAt ℝ ∞ (fun z : Coord n =>
      (spinChart I hf A q ((spinChart I hf A p).symm (point z))).val) x.val := by
  have hm := spinChart_source I hf A hy
  rw [spinChart_inverse I hf A hx] at hm
  apply (matrix_transition A (f p) (f q) (spinChart_target I hf A hx).1 hm).congr_of_eventuallyEq
  filter_upwards [spinChart_inverse_eventually I hf A hx] with z hz
  rw [spinChart_coord, hz]

private theorem spinChart_compatible (p q : SpinGroup n) :
    ContDiffCompatible ⊤ (spinChart I hf A p) (spinChart I hf A q) := by
  have aux (s t : SpinGroup n) :
      ContDiffOnModel ⊤ ((spinChart I hf A s).symm.trans (spinChart I hf A t))
        ((spinChart I hf A s).symm.trans (spinChart I hf A t)).source := by
    intro x hx
    let C := (spinChart I hf A s).symm.trans (spinChart I hf A t)
    refine ⟨point ⁻¹' C.source, C.open_source.preimage point_continuous, hx,
      fun z => (C (point z)).val, ?_, fun _ _ _ => rfl⟩
    intro y hy
    exact (spinChart_transition I hf A s t (x := point y) hy.1 hy.2).contDiffWithinAt
  exact ⟨aux p q, aux q p⟩

private theorem spinChart_center (s : SpinGroup n) : s ∈ (spinChart I hf A s).source :=
  ⟨translatedSheet_center I hf s, by
    change translatedSheet I hf s s ∈ (A.chart (f s)).source
    rw [translatedSheet_apply]
    exact A.center _⟩

private theorem spinChart_inclusion (s : SpinGroup n) {x : Model n}
    (hx : x ∈ (spinChart I hf A s).target) (l : Cl n →ₗ[ℝ] ℝ) :
    ContDiffAt ℝ ∞ (fun z : Coord n => l (spinVal ((spinChart I hf A s).symm (point z)))) x.val := by
  let g (z : Coord n) := (f s)⁻¹ * (A.chart (f s)).symm (point z)
  rcases spinChart_target I hf A hx with ⟨hx', hmem⟩
  have hg : ContDiffAt ℝ ∞ (fun z => (g z).val) x.val :=
    smooth_matrix_mul contDiffAt_const (A.inclusion_smooth (f s) x hx')
  have hσ := I.smooth_lift (g := g) hmem hg
  let test := (l.comp (LinearMap.mulLeft ℝ (spinVal s))).comp (cliffordCoordinates n).symm.toLinearMap
  have ht := test.toContinuousLinearMap.contDiff.contDiffAt.comp x.val hσ
  convert ht using 1
  funext z
  change l (spinVal ((translatedSheet I hf s).symm ((A.chart (f s)).symm (point z)))) = _
  rw [translatedSheet_symm]
  change l (spinVal s * spinVal (I.lift (g z))) =
    l (spinVal s * (cliffordCoordinates n).symm (cliffordCoordinates n (spinVal (I.lift (g z)))))
  rw [LinearEquiv.symm_apply_apply]

private theorem spinChart_mul (p q s : SpinGroup n) {x y : Model n}
    (hx : x ∈ (spinChart I hf A p).target) (hy : y ∈ (spinChart I hf A q).target)
    (hu : (spinChart I hf A p).symm x * (spinChart I hf A q).symm y ∈
      (spinChart I hf A s).source) :
    ContDiffAt ℝ ∞ (fun z : Coord n × Coord n =>
      (spinChart I hf A s ((spinChart I hf A p).symm (point z.1) *
        (spinChart I hf A q).symm (point z.2))).val) (x.val, y.val) := by
  have hm := spinChart_source I hf A hu
  rw [map_mul, spinChart_inverse I hf A hx, spinChart_inverse I hf A hy] at hm
  apply (A.mul_smooth (f p) (f q) (f s) x y
    (spinChart_target I hf A hx).1 (spinChart_target I hf A hy).1 hm).congr_of_eventuallyEq
  have he₁ := (spinChart_inverse_eventually I hf A hx).comp_tendsto
    (continuous_fst.continuousAt (x := (x.val, y.val)))
  have he₂ := (spinChart_inverse_eventually I hf A hy).comp_tendsto
    (continuous_snd.continuousAt (x := (x.val, y.val)))
  filter_upwards [he₁, he₂] with z hz₁ hz₂
  change f ((spinChart I hf A p).symm (point z.1)) = _ at hz₁
  change f ((spinChart I hf A q).symm (point z.2)) = _ at hz₂
  rw [spinChart_coord, map_mul, hz₁, hz₂]
  rfl

private theorem spinChart_inv (p q : SpinGroup n) {x : Model n}
    (hx : x ∈ (spinChart I hf A p).target)
    (hu : ((spinChart I hf A p).symm x)⁻¹ ∈ (spinChart I hf A q).source) :
    ContDiffAt ℝ ∞ (fun z : Coord n =>
      (spinChart I hf A q (((spinChart I hf A p).symm (point z))⁻¹)).val) x.val := by
  have hm := spinChart_source I hf A hu
  rw [map_inv, spinChart_inverse I hf A hx] at hm
  apply (A.inv_smooth (f p) (f q) x (spinChart_target I hf A hx).1 hm).congr_of_eventuallyEq
  filter_upwards [spinChart_inverse_eventually I hf A hx] with z hz
  rw [spinChart_coord, map_inv, hz]
  rfl

private def constructedSpinAtlas : SpinGroupAtlas n f A := by
  let c := spinChart I hf A
  haveI : SecondCountableTopology (Cl n) :=
    (cliffordHomeomorph n).isInducing.secondCountableTopology
  haveI : SecondCountableTopology (SpinGroup n) :=
    (show Topology.IsInducing (@spinVal n) from ⟨rfl⟩).secondCountableTopology
  have cover : IsAtlas (range c) := fun s => ⟨c s, mem_range_self s, spinChart_center I hf A s⟩
  have hc : IsContDiffAtlas ⊤ (range c) :=
    ⟨cover, by rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩; exact spinChart_compatible I hf A p q⟩
  exact
    { manifold :=
        { topologicalManifold := ⟨inferInstance, inferInstance, range c, cover⟩
          smoothStructure := ⟨maximalExtension ⊤ (range c), SmoothManifolds.maximalExtension_isMaximal hc⟩ }
      chart := c
      atlas_eq := rfl
      maximal_eq := rfl
      center := spinChart_center I hf A
      cover_source := fun _ _ => spinChart_source I hf A
      cover_coord := fun s u _ => spinChart_coord I hf A s u
      inclusion_smooth := fun s _ => spinChart_inclusion I hf A s
      mul_continuous := continuous_mul
      inv_continuous := continuous_inv
      mul_smooth := fun p q s _ _ => spinChart_mul I hf A p q s
      inv_smooth := fun p q _ => spinChart_inv I hf A p q }

end Chart

theorem smoothDoubleCover : SmoothDoubleCover := by
  intro n hn e he
  let := spinTopologicalGroup hn
  obtain ⟨I⟩ := identitySection hn he
  obtain ⟨K⟩ := kernel_two hn e
  let := K.symm.discreteTopology
  let A := Geo0702.OrthogonalGroup.specialOrthogonalAtlas n
  exact ⟨A, ⟨constructedSpinAtlas I (frameCover_continuous hn he) A⟩,
    evenlyCovered_at hn he I, spin_pathConnected n hn⟩

end Geo0702.Spin
