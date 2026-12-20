import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Topology.FibreGenerator
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.ComplexProjectiveRing
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Topology.Instances.Matrix

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open P202Specs.RelativeSingularChains P202Specs.SingularChains P202Specs.SpheresDisks
open P202Specs.PrismHomotopy
open P202.SpheresDisks

namespace Geo0702.FibreGenerator

open Spec

variable {V W : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

private theorem enclosingSimplex_comp {d : ℕ} (b : Module.Basis (Fin d) ℝ V)
    (a : InteriorWeights d) (e : V ≃ₗ[ℝ] W) :
    enclosingSimplex b a ≫ linearPairMap e = enclosingSimplex (b.map e) a := by
  apply PairMap.ext
  apply TopCat.ext
  intro x
  change e (b.equivFun.symm _) = (b.map e).equivFun.symm _
  rw [Module.Basis.equivFun_symm_apply, Module.Basis.equivFun_symm_apply, map_sum]
  simp

private def linearPairIso (e : V ≃ₗ[ℝ] W) : fibrePair V ≅ fibrePair W where
  hom := linearPairMap e
  inv := linearPairMap e.symm
  hom_inv_id := by
    apply PairMap.ext
    apply TopCat.ext
    intro x
    exact e.symm_apply_apply x
  inv_hom_id := by
    apply PairMap.ext
    apply TopCat.ext
    intro x
    exact e.apply_symm_apply x

private theorem evaluation_pullback (R : Type) [CommRing R]
    {P Q : Pair.{0}} (f : P ⟶ Q) (n : ℕ)
    (c : Geo0702.Cohomology.Spec.Relative R Q n) (z : relativeHomology R R P n) :
    Geo0702.Cohomology.Spec.relativeEval R P n
        (Geo0702.Cohomology.Spec.relativePullback R f n c) z =
      Geo0702.Cohomology.Spec.relativeEval R Q n c
        ((relativeHomologyFunctor R R (n : ℤ)).map f z) := by
  open P202Specs.UniversalCoefficientsCohomology in
  have h := P202.UniversalCoefficientsCohomology.evaluation_natural R R R
    (relativeMap (ordinaryFunctor R R) f) LinearMap.id n c z
  rw [P202.UniversalCoefficientsCohomology.dualMap_id] at h
  exact h

theorem positivePullback : positivePullback_type := by
  intro R _ V W _ _ _ _ _ _ d e o c hc b hb a
  have hbo : (b.map e).orientation = Orientation.map (Fin d) e o := by
    rw [Module.Basis.orientation_map, hb]
  obtain ⟨hz, he⟩ := hc (b.map e) hbo a
  refine ⟨hz, ?_⟩
  rw [evaluation_pullback R (linearPairMap e) d, ← ModuleCat.comp_apply,
    ← (relativeHomologyFunctor R R (d : ℤ)).map_comp, enclosingSimplex_comp]
  exact he

open P202.ComplexProjectiveRing P202Specs.ComplexProjectiveRing
open P202Specs.LocalOrientation

private def boundaryInterpolation {d : ℕ} (a : InteriorWeights d) (t : unitInterval)
    (x : P202.Cellular.StandardSimplex d) (i : Fin d) : ℝ :=
  x.weights i.succ - ((1 - (t : ℝ)) * x.weights 0 + (t : ℝ) * a.tail i)

private theorem boundaryInterpolation_ne_zero {d : ℕ} (a : InteriorWeights d)
    (t : unitInterval) (x : P202.Cellular.StandardSimplex d)
    (hx : x ∈ (simplexPair d).subspace) : boundaryInterpolation a t x ≠ 0 := by
  intro h
  have he (i : Fin d) :
      x.weights i.succ = (1 - (t : ℝ)) * x.weights 0 + (t : ℝ) * a.tail i :=
    sub_eq_zero.mp (congrFun h i)
  have hsum : x.weights 0 + ∑ i : Fin d, x.weights i.succ = 1 := by
    rw [← Fin.sum_univ_succ]
    exact (Finsupp.sum_fintype _ (fun _ r => r) (fun _ => rfl)).symm.trans x.total
  have h0 : 0 < x.weights 0 := by
    by_contra! hn
    have hz := le_antisymm hn (x.nonneg 0)
    simp only [he, hz, mul_zero, zero_add, ← Finset.mul_sum] at hsum
    have hle := mul_le_of_le_one_left
      (show 0 ≤ ∑ i, a.tail i from Finset.sum_nonneg fun i _ => (a.pos i).le) t.property.2
    linarith [a.sum_lt]
  have hpos : ∀ i : Fin (d+1), 0 < x.weights i := by
    intro i
    refine Fin.cases h0 ?_ i
    intro j
    rw [he]
    by_cases ht : (t : ℝ) = 0
    · simpa [ht] using h0
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.property.2) h0.le)
      (mul_pos (lt_of_le_of_ne t.property.1 (Ne.symm ht)) (a.pos j))
  obtain ⟨i, hi⟩ := hx
  exact (ne_of_gt (hpos i)) hi

private def standardSimplexHomotopy {d : ℕ} (b : Module.Basis (Fin d) ℝ V)
    (a : InteriorWeights d) :
    PairHomotopy (positiveRealLocalSimplex d ≫ linearPairMap b.equivFun.symm)
      (enclosingSimplex b a) := by
  have hc : Continuous (fun z : unitInterval × P202.Cellular.StandardSimplex d =>
      boundaryInterpolation a z.1 z.2) := by
    apply continuous_pi
    intro k
    unfold boundaryInterpolation
    have hw := Convexity.StdSimplex.continuous_weights_apply ℝ (M := Fin (d+1))
    exact ((hw k.succ).comp continuous_snd).sub
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        ((hw 0).comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const))
  refine ⟨⟨⟨_, b.equivFun.symm.toContinuousLinearEquiv.continuous.comp hc⟩, ?_, ?_⟩, ?_⟩
  · intro x
    change b.equivFun.symm (boundaryInterpolation a 0 x) =
      b.equivFun.symm (positiveSimplexCoordinates d x)
    congr 1
    funext i
    simp [boundaryInterpolation, positiveSimplexCoordinates]
  · intro x
    change b.equivFun.symm (boundaryInterpolation a 1 x) = b.equivFun.symm _
    congr 1
    funext i
    simp [boundaryInterpolation]
  · intro t x h
    exact boundaryInterpolation_ne_zero a t x.val x.property
      (b.equivFun.symm.injective (h.trans b.equivFun.symm.map_zero.symm))

variable (R : Type) [CommRing R]

private theorem standardSimplex_homologyIsIso (d : ℕ) (j : ℤ) :
    IsIso ((relativeHomologyFunctor R R j).map (positiveRealLocalSimplex d)) := by
  apply P202.LocalOrientation.relative_isIso_of_homology_isIso
  · intro k
    exact (P202.PrismHomotopy.homologyIso R R
      (positiveRealLocalSimplex d).restrict (TopCat.ofHom (radialBoundaryRetraction d))
      (radialBoundaryLeftHomotopy d) (radialBoundaryRightHomotopy d) k).1
  · intro k
    haveI := simplex_contractible d
    let f : simplex d ⟶ TopCat.of (Fin d → ℝ) := (positiveRealLocalSimplex d).map
    let g : TopCat.of (Fin d → ℝ) ⟶ simplex d :=
      TopCat.ofHom (ContinuousMap.const _ (Convexity.StdSimplex.single 0))
    exact (P202.PrismHomotopy.homologyIso R R f g
      (Classical.choice (homotopic_of_contractible_target (g.hom.comp f.hom) (ContinuousMap.id _)))
      (Classical.choice (homotopic_of_contractible_target (f.hom.comp g.hom) (ContinuousMap.id _))) k).1

theorem enclosingSimplex_homologyIsIso {d : ℕ} (b : Module.Basis (Fin d) ℝ V)
    (a : InteriorWeights d) (j : ℤ) :
    IsIso ((relativeHomologyFunctor R R j).map (enclosingSimplex b a)) := by
  rw [← (P202.PrismHomotopy.relativeHomology R R (standardSimplexHomotopy b a) j).1,
    (relativeHomologyFunctor R R j).map_comp]
  haveI := standardSimplex_homologyIsIso R d j
  change IsIso (_ ≫ (relativeHomologyFunctor R R j).map (linearPairIso b.equivFun.symm).hom)
  infer_instance

/-- The image of the vertex-ordered relative simplex with coefficient one. -/
def enclosingClass {d : ℕ} (b : Module.Basis (Fin d) ℝ V) (a : InteriorWeights d) :
    relativeHomology R R (fibrePair V) d :=
  (relativeHomologyFunctor R R (d : ℤ)).map (enclosingSimplex b a) (affineClassLinear R R d 1)

theorem evaluatesTo_iff {d : ℕ} (b : Module.Basis (Fin d) ℝ V) (a : InteriorWeights d)
    (c : FibreCohomology R V d) (r : R) :
    EvaluatesTo R b a c r ↔
      Geo0702.Cohomology.Spec.relativeEval R (fibrePair V) d c (enclosingClass R b a) = r := by
  unfold EvaluatesTo enclosingClass
  rw [affineClassLinear_apply]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨relativeAffineChain_cycle R R d 1, h⟩⟩

theorem enclosingClass_weights_independent {d : ℕ} (b : Module.Basis (Fin d) ℝ V)
    (a a' : InteriorWeights d) : enclosingClass R b a = enclosingClass R b a' := by
  unfold enclosingClass
  rw [← (P202.PrismHomotopy.relativeHomology R R (standardSimplexHomotopy b a) d).1,
    ← (P202.PrismHomotopy.relativeHomology R R (standardSimplexHomotopy b a') d).1]


private def equalInteriorWeights (d : ℕ) : InteriorWeights d where
  tail := fun _ => ((d : ℝ) + 1)⁻¹
  pos := fun _ => by positivity
  sum_lt := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← div_eq_mul_inv]
    exact (div_lt_one (by positivity)).mpr (lt_add_one _)

private def homologyCoordinate {d : ℕ} (b : Module.Basis (Fin d) ℝ V)
    (a : InteriorWeights d) : R ≃ₗ[R] relativeHomology R R (fibrePair V) d := by
  haveI := enclosingSimplex_homologyIsIso R b a (d : ℤ)
  let e := LinearEquiv.ofBijective (affineClassLinear R R d)
    (SimplexOrientation.affineClassLinear_ring_bijective R d)
  exact e.trans (asIso ((relativeHomologyFunctor R R (d : ℤ)).map
    (enclosingSimplex b a))).toLinearEquiv

private theorem fibreHomology_isZero {d : ℕ} (b : Module.Basis (Fin d) ℝ V)
    (j : ℕ) (hj : j ≠ d) : IsZero (relativeHomology R R (fibrePair V) j) := by
  haveI := enclosingSimplex_homologyIsIso R b (equalInteriorWeights d) (j : ℤ)
  exact (asIso ((relativeHomologyFunctor R R (j : ℤ)).map
    (enclosingSimplex b (equalInteriorWeights d)))).isZero_iff.mp (simplexVanishing R R d j hj)

open P202Specs.UniversalCoefficientsCohomology P202Specs.CohomologyPairs

private theorem evaluationBijective [IsDomain R] [IsPrincipalIdealRing R]
    {d : ℕ} (b : Module.Basis (Fin d) ℝ V) (n : ℕ) :
    Function.Bijective (Geo0702.Cohomology.Spec.relativeEval R (fibrePair V) n) := by
  let C := ordinary R R (fibrePair V)
  let k := previousDegree n
  haveI : Module.Free R (C.homology k) := by
    cases n with
    | zero =>
      change Module.Free R (C.homology (-1))
      haveI := ModuleCat.subsingleton_of_isZero
        (P202.RelativeSingularChains.ordinary_negative R R (fibrePair V) (-1) (by omega)).2
      exact Module.Free.of_subsingleton _ _
    | succ n =>
      change Module.Free R (relativeHomology R R (fibrePair V) n)
      by_cases h : n = d
      · subst n
        exact Module.Free.of_equiv (homologyCoordinate R b (equalInteriorWeights d))
      · haveI := ModuleCat.subsingleton_of_isZero (fibreHomology_isZero R b n h)
        exact Module.Free.of_subsingleton _ _
  let res := AlgebraicExt.resolutionFamily R (C.homology k)
  haveI : Subsingleton (actualExt R R C k) :=
    P103.Ch11.VanishingAndFlatness.ext_projective R (C.homology k) R Module.Projective.of_free
      res.val res.property 0
  obtain ⟨α, σ, hα, hexact, hsurj, hσ⟩ :=
    (P202.UniversalCoefficientsCohomology.all_degrees R R).2 (fibrePair V) n
  refine ⟨?_, hsurj⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨z, rfl⟩ := (hexact x).mp hx
  rw [show z = 0 from Subsingleton.elim _ _, map_zero]

theorem fibreCohomology_isZero [IsDomain R] [IsPrincipalIdealRing R]
    {d : ℕ} (b : Module.Basis (Fin d) ℝ V) (j : ℕ) (hj : j ≠ d) :
    IsZero (FibreCohomology R V j) := by
  haveI := ModuleCat.subsingleton_of_isZero (fibreHomology_isZero R b j hj)
  haveI : Subsingleton (FibreCohomology R V j) :=
    (evaluationBijective R b j).injective.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

/-- Evaluation on an enclosing simplex is a linear coordinate in the top degree. -/
def fibreCohomologyCoordinate [IsDomain R] [IsPrincipalIdealRing R] {d : ℕ}
    (b : Module.Basis (Fin d) ℝ V) (a : InteriorWeights d) : FibreCohomology R V d ≃ₗ[R] R :=
  (LinearEquiv.ofBijective _ (evaluationBijective R b d)).trans
    ((LinearEquiv.arrowCongr (homologyCoordinate R b a).symm (LinearEquiv.refl R R)).trans
      (LinearMap.ringLmapEquivSelf R R R))

theorem fibreCohomologyCoordinate_apply [IsDomain R] [IsPrincipalIdealRing R] {d : ℕ}
    (b : Module.Basis (Fin d) ℝ V) (a : InteriorWeights d) (c : FibreCohomology R V d) :
    fibreCohomologyCoordinate R b a c =
      Geo0702.Cohomology.Spec.relativeEval R (fibrePair V) d c (enclosingClass R b a) := rfl

theorem complexLine : complexLine_type := by
  intro R _ _ _
  let a := equalInteriorWeights 2
  let e := fibreCohomologyCoordinate R Complex.basisOneI a
  refine ⟨e.symm 1, ?_, ?_⟩
  · intro a'
    rw [evaluatesTo_iff, enclosingClass_weights_independent R _ a' a,
      ← fibreCohomologyCoordinate_apply]
    exact e.apply_symm_apply 1
  · intro c hc
    apply e.injective
    rw [e.apply_symm_apply]
    exact (evaluatesTo_iff R _ a c 1).mp (hc a)


open scoped Matrix

section MatrixPaths

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private def MatrixPath (A : Matrix ι ι ℝ) : Prop :=
  ∃ p : C(unitInterval, Matrix ι ι ℝ), p 0 = 1 ∧ p 1 = A ∧ ∀ t, (p t).det ≠ 0

private theorem matrixPath_mul {A B : Matrix ι ι ℝ}
    (hA : MatrixPath A) (hB : MatrixPath B) : MatrixPath (A * B) := by
  obtain ⟨p, hp0, hp1, hp⟩ := hA
  obtain ⟨q, hq0, hq1, hq⟩ := hB
  exact ⟨⟨fun t => p t * q t, p.continuous.mul q.continuous⟩,
    by simp [hp0, hq0], by simp [hp1, hq1],
    fun t => by simpa [Matrix.det_mul] using mul_ne_zero (hp t) (hq t)⟩

private theorem matrixPath_transvection {i j : ι} (hij : i ≠ j) (c : ℝ) :
    MatrixPath (Matrix.transvection i j c) := by
  have hc : Continuous fun t : unitInterval => Matrix.transvection i j ((t : ℝ) * c) := by
    apply continuous_matrix
    intro k l
    unfold Matrix.transvection
    simp only [Matrix.add_apply, Matrix.single, Matrix.of_apply]
    split <;> fun_prop
  exact ⟨⟨_, hc⟩, by simp, by simp, fun t => by simp [Matrix.det_transvection_of_ne i j hij]⟩

private theorem diag2n_eq_transvections {i j : ι} (hij : i ≠ j) (c : ℝ) (hc : c ≠ 0) :
    (SpecialLinearGroup.diag2n hij c hc).1 =
      Matrix.transvection i j c * Matrix.transvection j i (-c⁻¹) *
      Matrix.transvection i j (c - 1) * Matrix.transvection j i 1 *
      Matrix.transvection i j (-1) := by
  have he (k l : ι) : (Matrix.transvection i j c) k l =
      (if k = l then 1 else 0) + (if k = i ∧ l = j then c else 0) := by
    simp [Matrix.transvection, Matrix.single_apply, Matrix.one_apply, eq_comm (a := i), eq_comm (a := j)]
  ext k l
  rcases eq_or_ne l i with hl | hl
  · subst l
    rcases eq_or_ne k i with hk | hk
    · subst k
      simp [SpecialLinearGroup.diag2n_coe, hij, hij.symm, he, hc]
    · rcases eq_or_ne k j with hj | hj
      · subst k
        simp [SpecialLinearGroup.diag2n_coe, hij, hij.symm, he, mul_add]
        field_simp
        ring
      · simp [SpecialLinearGroup.diag2n_coe, hij, hij.symm, hk, hj, he]
  · rcases eq_or_ne l j with hj | hj
    · subst l
      rcases eq_or_ne k i with hk | hk
      · subst k
        simp [SpecialLinearGroup.diag2n_coe, hij, hij.symm, he, hc]
      · rcases eq_or_ne k j with hk' | hk'
        · subst k
          simp [SpecialLinearGroup.diag2n_coe, hij, hij.symm, he, mul_add]
          ring
        · simp [SpecialLinearGroup.diag2n_coe, hij, hij.symm, hk, hk', he]
    · by_cases hkl : k = l
      · subst k
        simp [SpecialLinearGroup.diag2n_coe, hl, hj, he]
      · simp [SpecialLinearGroup.diag2n_coe, hl, hj, hkl, he]

private theorem matrixPath_specialLinear [Nonempty ι] (A : SpecialLinearGroup ι ℝ) :
    MatrixPath A.1 := by
  cases subsingleton_or_nontrivial ι with
  | inl h =>
    letI := h
    letI : Unique ι := uniqueOfSubsingleton (Classical.arbitrary ι)
    have hA : A.1 = 1 := by
      ext i j
      have hdet := A.2
      rw [Matrix.det_unique] at hdet
      rw [Subsingleton.elim i default, Subsingleton.elim j default, Matrix.one_apply_eq]
      exact hdet
    exact ⟨ContinuousMap.const _ 1, rfl, hA.symm, by simp⟩
  | inr h =>
    letI := h
    apply SpecialLinearGroup.diagonal_transvection_induction'
      (fun B : SpecialLinearGroup ι ℝ => MatrixPath B.1) A
    · intro i j hij c hc
      rw [diag2n_eq_transvections hij c hc]
      repeat' apply matrixPath_mul
      all_goals first | exact matrixPath_transvection hij _ | exact matrixPath_transvection hij.symm _
    · intro i j hij c
      exact matrixPath_transvection hij c
    · intro B C hB hC
      exact matrixPath_mul hB hC

private def scaleCoordinate (i : ι) (r : ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun j => if j = i then r else 1)

private theorem det_scaleCoordinate (i : ι) (r : ℝ) : (scaleCoordinate i r).det = r := by
  rw [scaleCoordinate, Matrix.det_diagonal, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

private theorem matrixPath_scaleCoordinate (i : ι) {r : ℝ} (hr : 0 < r) :
    MatrixPath (scaleCoordinate i r) := by
  let p (t : unitInterval) := scaleCoordinate i (1 - (t : ℝ) + (t : ℝ) * r)
  have hp : Continuous p := by
    apply Continuous.matrix_diagonal
    apply continuous_pi
    intro j
    by_cases hj : j = i
    · simp only [hj, ite_true]
      fun_prop
    · simp only [hj, ite_false]
      exact continuous_const
  refine ⟨⟨p, hp⟩, ?_, ?_, ?_⟩
  · simp [p, scaleCoordinate, Matrix.diagonal_one]
  · simp [p]
  · intro t
    change (p t).det ≠ 0
    simp only [p, det_scaleCoordinate]
    have := t.property
    by_cases ht : (t : ℝ) = 0
    · simp [ht]
    · exact (add_pos_of_nonneg_of_pos (sub_nonneg.mpr this.2)
        (mul_pos (lt_of_le_of_ne this.1 (Ne.symm ht)) hr)).ne'

private theorem matrixPath_of_det_pos [Nonempty ι] (A : Matrix ι ι ℝ) (hA : 0 < A.det) :
    MatrixPath A := by
  let i : ι := Classical.arbitrary ι
  let B : SpecialLinearGroup ι ℝ :=
    ⟨A * scaleCoordinate i A.det⁻¹, by rw [Matrix.det_mul, det_scaleCoordinate,
      mul_inv_cancel₀ hA.ne']⟩
  have he : scaleCoordinate i A.det⁻¹ * scaleCoordinate i A.det = 1 := by
    rw [scaleCoordinate, scaleCoordinate, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext j
    by_cases hj : j = i <;> simp [hj, hA.ne']
  have hm : B.1 * scaleCoordinate i A.det = A := by
    change (A * scaleCoordinate i A.det⁻¹) * scaleCoordinate i A.det = A
    rw [Matrix.mul_assoc, he, Matrix.mul_one]
  rw [← hm]
  exact matrixPath_mul (matrixPath_specialLinear B) (matrixPath_scaleCoordinate i hA)

end MatrixPaths


private theorem positiveLinear_homotopy {d : ℕ} (hd : 0 < d)
    (b : Module.Basis (Fin d) ℝ V) (e : V ≃ₗ[ℝ] V)
    (he : 0 < LinearMap.det (e : V →ₗ[ℝ] V)) :
    Nonempty (PairHomotopy (𝟙 (fibrePair V)) (linearPairMap e)) := by
  haveI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let A := LinearMap.toMatrix b b (e : V →ₗ[ℝ] V)
  obtain ⟨p, hp0, hp1, hdet⟩ := matrixPath_of_det_pos A (by
    simpa only [A, LinearMap.det_toMatrix] using he)
  let F (z : unitInterval × V) := b.equivFun.symm (p z.1 *ᵥ b.equivFun z.2)
  have hF : Continuous F := b.equivFun.symm.toContinuousLinearEquiv.continuous.comp
    ((p.continuous.comp continuous_fst).matrix_mulVec
      (b.equivFun.toContinuousLinearEquiv.continuous.comp continuous_snd))
  refine ⟨⟨⟨⟨F, hF⟩, ?_, ?_⟩, ?_⟩⟩
  · intro x
    change F (0, x) = x
    simp [F, hp0]
  · intro x
    change F (1, x) = e x
    simp only [F, hp1]
    apply b.equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    exact LinearMap.toMatrix_mulVec_repr b b (e : V →ₗ[ℝ] V) x
  · intro t x h
    change F (t, x.val) = 0 at h
    apply x.property
    apply b.equivFun.injective
    apply Matrix.mulVec_injective_of_det_ne_zero (hdet t)
    have hh := b.equivFun.symm.injective (h.trans b.equivFun.symm.map_zero.symm)
    simpa [F, map_zero] using hh

theorem enclosingClass_eq_of_orientation {d : ℕ} (hd : 0 < d)
    (b b' : Module.Basis (Fin d) ℝ V) (h : b'.orientation = b.orientation)
    (a a' : InteriorWeights d) : enclosingClass R b a = enclosingClass R b' a' := by
  let e := b.equivFun.trans b'.equivFun.symm
  have hb : b.map e = b' := by
    ext i
    change b'.equivFun.symm (b.equivFun (b i)) = b' i
    apply b'.equivFun.injective
    simp only [LinearEquiv.apply_symm_apply]
    funext j
    rw [b.equivFun_self, b'.equivFun_self]
  have he := (b.orientation_comp_linearEquiv_eq_iff_det_pos e).mp (by rw [hb]; exact h)
  obtain ⟨H⟩ := positiveLinear_homotopy hd b e he
  rw [enclosingClass_weights_independent R b a a']
  unfold enclosingClass
  rw [← hb, ← enclosingSimplex_comp,
    (relativeHomologyFunctor R R (d : ℤ)).map_comp,
    ← (P202.PrismHomotopy.relativeHomology R R H (d : ℤ)).1, (relativeHomologyFunctor R R (d : ℤ)).map_id,
    Category.comp_id]

theorem localCohomology : localCohomology_type := by
  intro R _ _ _ V _ _ _ d hd hdim o
  haveI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let b := o.someBasis (by simpa using hdim.symm)
  have hb : b.orientation = o := Orientation.someBasis_orientation _ _
  let a := equalInteriorWeights d
  let e := fibreCohomologyCoordinate R b a
  refine ⟨fun j hj => fibreCohomology_isZero R b j hj, e, ?_, ?_⟩
  · intro b' hb' a' c
    rw [evaluatesTo_iff, ← enclosingClass_eq_of_orientation R hd b b' (hb'.trans hb.symm) a a']
    exact (fibreCohomologyCoordinate_apply R b a c).symm
  · intro e' he'
    ext c
    exact ((evaluatesTo_iff R b a c (e' c)).mp (he' b hb a c)).symm


/-- The orientation determines a unique class evaluating to one on every
positively ordered affine simplex enclosing the origin. -/
theorem existsUnique_positive [IsDomain R] [IsPrincipalIdealRing R]
    {d : ℕ} (hd : 0 < d) (hrank : Module.finrank ℝ V = d)
    (o : Orientation ℝ V (Fin d)) : ∃! c : FibreCohomology R V d, IsPositive R o c := by
  obtain ⟨_, e, he, _⟩ := localCohomology R V d hd hrank o
  refine ⟨e.symm 1, ?_, ?_⟩
  · intro b hb a
    simpa only [LinearEquiv.apply_symm_apply] using he b hb a (e.symm 1)
  · intro c hc
    haveI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    let b := o.someBasis (by simpa using hrank.symm)
    have hb : b.orientation = o := Orientation.someBasis_orientation _ _
    let a := equalInteriorWeights d
    apply e.injective
    rw [e.apply_symm_apply]
    exact ((evaluatesTo_iff R b a c (e c)).mp (he b hb a c)).symm.trans
      ((evaluatesTo_iff R b a c 1).mp (hc b hb a))

/-- The positive orientation generator in the actual relative cohomology group. -/
def positiveGenerator [IsDomain R] [IsPrincipalIdealRing R] {d : ℕ}
    (hd : 0 < d) (hrank : Module.finrank ℝ V = d) (o : Orientation ℝ V (Fin d)) :
    FibreCohomology R V d :=
  Classical.choose (existsUnique_positive R hd hrank o).exists

theorem positiveGenerator_isPositive [IsDomain R] [IsPrincipalIdealRing R] {d : ℕ}
    (hd : 0 < d) (hrank : Module.finrank ℝ V = d) (o : Orientation ℝ V (Fin d)) :
    IsPositive R o (positiveGenerator R hd hrank o) :=
  Classical.choose_spec (existsUnique_positive R hd hrank o).exists

section Coefficients

open Geo0702.Cohomology.Spec in
private theorem forget_homologyπ {T : Type} [CommRing T]
    (K : CochainComplex (ModuleCat T) ℤ) (n : ℤ) :
    (asAb T K).homologyπ n ≫ (homologyAbIso T K n).hom =
      ((K.sc n).mapCyclesIso (forget₂ _ Ab)).hom ≫ (forget₂ _ Ab).map (K.homologyπ n) := by
  let S := K.sc n
  let U := forget₂ (ModuleCat T) Ab
  let h := S.leftHomologyData
  change (S.map U).homologyπ ≫ (S.mapHomologyIso U).hom =
    (S.mapCyclesIso U).hom ≫ U.map S.homologyπ
  rw [h.mapHomologyIso_eq U, h.mapCyclesIso_eq U]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
    (h.map U).homologyπ_comp_homologyIso_hom_assoc, ← U.map_comp]
  rw [← h.π_comp_homologyIso_inv]
  rfl

open Geo0702.Cohomology.Spec in
private theorem coefficient_cocycle {T U : Type} [CommRing T] [CommRing U]
    {K : CochainComplex (ModuleCat T) ℤ} {L : CochainComplex (ModuleCat U) ℤ}
    (F : asAb T K ⟶ asAb U L) (n : ℤ) (a : K.cycles n) :
    ∃ b : L.cycles n, L.homologyπ n b = inducedCoefficientMap F n (K.homologyπ n a) ∧
      L.iCycles n b = F.f n (K.iCycles n a) := by
  let KT := (K.sc n).mapCyclesIso (forget₂ (ModuleCat T) Ab)
  let LU := (L.sc n).mapCyclesIso (forget₂ (ModuleCat U) Ab)
  let x : (asAb T K).cycles n := KT.inv a
  let y : (asAb U L).cycles n := cyclesMap F n x
  let b : L.cycles n := LU.hom y
  refine ⟨b, ?_, ?_⟩
  · have hK := congrArg (fun f => f x) (forget_homologyπ K n)
    have hL := congrArg (fun f => f y) (forget_homologyπ L n)
    change (homologyAbIso T K n).hom ((asAb T K).homologyπ n x) =
      K.homologyπ n (KT.hom x) at hK
    rw [show KT.hom x = a from Iso.inv_hom_id_apply KT a] at hK
    change (homologyAbIso U L n).hom ((asAb U L).homologyπ n y) = L.homologyπ n b at hL
    rw [← hL]
    change _ = (homologyAbIso U L n).hom
      (homologyMap F n ((homologyAbIso T K n).inv (K.homologyπ n a)))
    rw [← hK, Iso.hom_inv_id_apply]
    exact congrArg (fun f => (homologyAbIso U L n).hom (f x))
      (homologyπ_naturality F n).symm
  · have hK := congrArg (fun f => f x)
      ((K.sc n).mapCyclesIso_hom_iCycles (forget₂ (ModuleCat T) Ab))
    have hL := congrArg (fun f => f y)
      ((L.sc n).mapCyclesIso_hom_iCycles (forget₂ (ModuleCat U) Ab))
    change K.iCycles n (KT.hom x) = (asAb T K).iCycles n x at hK
    rw [show KT.hom x = a from Iso.inv_hom_id_apply KT a] at hK
    change L.iCycles n b = (asAb U L).iCycles n y at hL
    rw [hL, hK]
    exact congrArg (fun f => f x) (cyclesMap_i F n)

private theorem evaluation_classOf_general {T : Type} [CommRing T]
    (K : ChainComplex (ModuleCat T) ℤ) (n : ℤ)
    (a : (dualChain T T K).cycles n) (z : K.X n) (hz : K.d n (n-1) z = 0) :
    evaluation T T K n ((dualChain T T K).homologyπ n a) (classOf T K n z hz) =
      (show K.X n →ₗ[T] T from (dualChain T T K).iCycles n a) z := by
  let D := dualChain T T K
  let y := K.cyclesMk z (n-1) ((ComplexShape.down ℤ).next_eq' (by simp)) hz
  let a' := (D.sc n).moduleCatCyclesIso.hom a
  let z' := (K.sc n).moduleCatCyclesIso.hom y
  have ha := P202.UniversalCoefficientsCohomology.cycleClass_eq T D n a'
  have hz' := P202.UniversalCoefficientsCohomology.cycleClass_eq T K n z'
  simp only [a', z', Iso.hom_inv_id_apply] at ha hz'
  change evaluation T T K n (D.homologyπ n a) (K.homologyπ n y) = _
  rw [← ha, ← hz', P202.UniversalCoefficientsCohomology.evaluation_formula]
  have hvalA : a'.val = D.iCycles n a :=
    congrArg (fun f => f a) (D.sc n).moduleCatCyclesIso_hom_i
  have hvalZ : z'.val = z :=
    (congrArg (fun f => f y) (K.sc n).moduleCatCyclesIso_hom_i).trans (K.i_cyclesMk _ _ _ _)
  rw [hvalA, hvalZ]

private def projectedSingle (T : Type) [CommRing T] (P : Pair.{0}) (n : ℕ)
    (s : Simplex P.space n) : (ordinary T T P).X (n : ℤ) :=
  P202.TransverseThomProduct.relativeChainProjection T P n (Finsupp.single s 1)

private theorem value_projectedSingle (T : Type) [CommRing T] (P : Pair.{0}) (n : ℕ)
    (a : (relativeCochains T T P).X (n : ℤ)) (s : Simplex P.space n) :
    (show (ordinary T T P).X (n : ℤ) →ₗ[T] T from a) (projectedSingle T P n s) =
      Geo0702.Cohomology.Spec.relativeSimplexValue P n a s :=
  (P202.CohomologyPairs.quotient_identification T T P n a (Finsupp.single s 1)).symm

private theorem mappedAffineChain (T : Type) [CommRing T] {P : Pair.{0}} {n : ℕ}
    (f : simplexPair n ⟶ P) :
    (relativeMap (ordinaryFunctor T T) f).f (n : ℤ) (relativeAffineChain T T n 1) =
      projectedSingle T P n ((TopCat.toSSet.map f.map).app _ (affineSimplex n)) := by
  have h := congrArg (fun ff => ff.f (n : ℤ) (affineChainZ T T n 1))
    (projection_map (ordinaryFunctor T T) f)
  simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply] at h
  change (relativeMap (ordinaryFunctor T T) f).f (n : ℤ) (relativeAffineChain T T n 1) = (projection (ordinaryFunctor T T) P).f (n : ℤ)
    (((ordinaryFunctor T T).map f.map).f (n : ℤ) (affineChainZ T T n 1)) at h
  have hf := congrArg (fun ff => ff (affineChain T n 1))
    (P202.CupProduct.ordinary_chainMap_degree T f.map n)
  change ((ordinaryFunctor T T).map f.map).f (n : ℤ) (affineChainZ T T n 1) =
    (ordinaryNonnegativeIso T T P.space n).inv (((chainMap T T f.map).f n).hom
      (affineChain T n 1)) at hf
  rw [h, hf]
  unfold affineChain
  rw [P202.SingularChains.chainMap_single]
  rfl

private theorem evaluate_mappedAffine (T : Type) [CommRing T] {P : Pair.{0}} {n : ℕ}
    (f : simplexPair n ⟶ P) (a : (relativeCochains T T P).cycles (n : ℤ)) :
    Geo0702.Cohomology.Spec.relativeEval T P n ((relativeCochains T T P).homologyπ n a)
      ((relativeHomologyFunctor T T (n : ℤ)).map f (affineClassLinear T T n 1)) =
      Geo0702.Cohomology.Spec.relativeSimplexValue P n ((relativeCochains T T P).iCycles n a)
        ((TopCat.toSSet.map f.map).app _ (affineSimplex n)) := by
  let C := ordinary T T P
  let F := relativeMap (ordinaryFunctor T T) f
  let z := relativeAffineChain T T n 1
  have hz : (ordinary T T (simplexPair n)).d (n : ℤ) ((n : ℤ) - 1) z = 0 :=
    relativeAffineChain_cycle T T n 1
  have hfz : C.d (n : ℤ) ((n : ℤ)-1) (F.f (n : ℤ) z) = 0 := by
    change (F.f (n : ℤ) ≫ C.d (n : ℤ) ((n : ℤ)-1)) z = 0
    rw [F.comm, ModuleCat.comp_apply, hz, map_zero]
  rw [affineClassLinear_apply]
  change evaluation T T C n ((relativeCochains T T P).homologyπ n a)
    (homologyMap F n (P202Specs.MayerVietoris.classOf _ _ z hz)) = _
  rw [P202.MayerVietoris.classOf_map F _ _ hz hfz]
  change evaluation T T C n ((relativeCochains T T P).homologyπ n a)
    (classOf T C n (F.f (n : ℤ) z) hfz) = _
  refine (evaluation_classOf_general C (n : ℤ) a (F.f (n : ℤ) z) hfz).trans ?_
  change (show C.X (n : ℤ) →ₗ[T] T from (relativeCochains T T P).iCycles n a)
    ((relativeMap (ordinaryFunctor T T) f).f (n : ℤ) (relativeAffineChain T T n 1)) = _
  rw [mappedAffineChain, value_projectedSingle]

theorem positiveCoefficientChange : positiveCoefficientChange_type := by
  intro V _ _ _ d o F c hc b hb a
  have hc' := (evaluatesTo_iff ℤ b a c 1).mp (hc b hb a)
  rw [evaluatesTo_iff]
  let K := relativeCochains ℤ ℤ (fibrePair V)
  let L := relativeCochains ℝ ℝ (fibrePair V)
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ (d : ℤ))).mp inferInstance c
  obtain ⟨z', hz', hval⟩ := coefficient_cocycle (F.relative (fibrePair V)) (d : ℤ) z
  change Geo0702.Cohomology.Spec.relativeEval ℝ (fibrePair V) d
    (Geo0702.Cohomology.Spec.inducedCoefficientMap (F.relative (fibrePair V)) (d : ℤ)
      (K.homologyπ (d : ℤ) z)) (enclosingClass ℝ b a) = _
  rw [← hz']
  unfold enclosingClass at *
  rw [evaluate_mappedAffine] at hc' ⊢
  rw [hval, F.relative_value, hc']
  simp [intToReal]

end Coefficients

end Geo0702.FibreGenerator
