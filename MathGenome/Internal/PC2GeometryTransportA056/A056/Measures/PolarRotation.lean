import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.PolarRotation
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.GaussianNull
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.HaarGeometry

noncomputable section
open MeasureTheory Matrix
open scoped MatrixOrder InnerProductSpace Matrix.Norms.L2Operator
namespace A056.PolarRotation
open GaussianNull
variable {d : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H]

private lemma abs_det {A : Mat d} (h : IsUnit A) : IsUnit (CFC.abs A).det := by
  have h' := (isUnit_iff_isUnit_det _).mp (h.star.mul h)
  rw [← CFC.abs_mul_abs, det_mul] at h'
  exact isUnit_of_mul_isUnit_left h'

private lemma polar_unitary {A : Mat d} (h : IsUnit A) :
    A * (CFC.abs A)⁻¹ ∈ unitary (Mat d) := by
  have he : star (A * (CFC.abs A)⁻¹) * (A * (CFC.abs A)⁻¹) = 1 := by
    rw [star_mul, ← mul_assoc, mul_assoc (star _), ← CFC.abs_mul_abs,
      mul_assoc, mul_assoc (CFC.abs A), mul_nonsing_inv _ (abs_det h), mul_one]
    have hs := congrArg star (mul_nonsing_inv _ (abs_det h))
    rw [star_mul, (IsSelfAdjoint.of_nonneg (CFC.abs_nonneg A)).star_eq, star_one] at hs
    exact hs
  exact ⟨he, mul_eq_one_comm.mp he⟩

private lemma array_ae (d : ℕ) : ∀ᵐ x ∂law d d, IsUnit (array x) := by
  filter_upwards [block_det (Function.Embedding.refl (Fin d)) (Function.Embedding.refl (Fin d))
    1 1 (by simp) (by simp)] with x hx
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  simpa [rotate, array] using hx

private lemma array_cont (d : ℕ) : Continuous (@array d) :=
  continuous_matrix fun i j => continuous_apply (i,j)

private lemma coord_unitary (b : E d ≃ₗᵢ[ℝ] H) {A : Mat d} (h : A ∈ unitary (Mat d)) :
    coordinates b A ∈ unitary (H →L[ℝ] H) := by
  rw [Unitary.mem_iff, ← map_star, ← map_mul, ← map_mul, h.1, h.2, map_one]
  exact ⟨rfl,rfl⟩

-- On invertible inputs CFC.abs A is the positive square root of A* A.
-- The identity on the singular locus gives a Borel extension into the group.
private lemma polar_exists (b : E d ≃ₗᵢ[ℝ] H) : ∃ f, IsPolar b f := by
  classical
  let s := {x : Entries d d | IsUnit (array x)}
  let p := fun x : Entries d d => coordinates b (array x * (CFC.abs (array x))⁻¹)
  let F := s.piecewise p (fun _ => 1)
  have hF (x) : F x ∈ unitary (H →L[ℝ] H) := by
    by_cases h : x ∈ s
    · rw [show F x = p x from Set.piecewise_eq_of_mem _ _ _ h]
      exact coord_unitary b (polar_unitary h)
    · simp [F,h]
  let f := fun x => (toUnitary H).symm ⟨F x,hF x⟩
  have eq (x) : (f x : H →L[ℝ] H) = F x :=
    congrArg Subtype.val ((toUnitary H).apply_symm_apply _)
  refine ⟨f, ?_, array_ae d, fun x hx => (eq x).trans ?_⟩
  · have hs : MeasurableSet s := by
      simp only [s, isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      exact (isOpen_ne_fun (array_cont d).matrix_det continuous_const).measurableSet
    have hp : ContinuousOn p s := by
      have hc : Continuous (coordinates b) := (coordinates b).toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
      apply hc.comp_continuousOn
      apply (array_cont d).continuousOn.mul
      intro x hx
      have hi := continuousAt_matrix_inv _ (show ContinuousAt Ring.inverse (CFC.abs (array x)).det by
        simp_rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
        exact continuousAt_inv₀ (abs_det hx).ne_zero)
      exact (hi.comp (f := CFC.abs ∘ array) (CFC.continuous_abs.comp (array_cont d)).continuousAt).continuousWithinAt
    have hm : Measurable F := hp.measurable_piecewise continuousOn_const hs
    have hc : Continuous (toUnitary H).symm :=
      (toUnitary_embedding H).isInducing.continuous_iff.mpr (by simp [Function.comp_def]; exact continuous_id)
    exact hc.measurable.comp hm.subtype_mk
  · exact Set.piecewise_eq_of_mem _ _ _ (show x ∈ s from hx)

private lemma rot_cont (U V : Mat d) : Continuous (GaussianNull.rotate U V) :=
  continuous_pi fun i => (continuous_const.mul (array_cont d) |>.mul continuous_const).matrix_elem i.1 i.2

private lemma left_equiv (b : E d ≃ₗᵢ[ℝ] H) (f : Entries d d → Orthogonal H)
    (hf : IsPolar b f) (g : Orthogonal H) :
    ((law d d).map f).map (g * ·) = (law d d).map f := by
  let U := (coordinates b).symm ((toUnitary H g).val)
  have hu : star U * U = 1 := by
    unfold U
    rw [← map_star, ← map_mul, (toUnitary H g).property.1, map_one]
  have hi : IsUnit U := (isUnit_iff_isUnit_det _).mpr (isUnit_det_of_left_inverse hu)
  have ht : Uᵀ * U = 1 := by simpa [star_eq_conjTranspose] using hu
  rw [Measure.map_map (measurable_const_mul g) hf.1]
  calc
    _ = (law d d).map (f ∘ GaussianNull.rotate U 1) := by
      apply Measure.map_congr
      filter_upwards [hf.2.1] with x hx
      have he : array (GaussianNull.rotate U 1 x) = U * array x := by
        simp [array, GaussianNull.rotate]
        rfl
      have hab : CFC.abs (U * array x) = CFC.abs (array x) := by
        rw [CFC.abs, CFC.abs, star_mul, mul_assoc, ← mul_assoc (star U), hu, one_mul]
      apply (toUnitary H).injective
      rw [Function.comp_apply, map_mul, Function.comp_apply]
      apply Subtype.ext
      change (toUnitary H g).val * (f x : H →L[ℝ] H) =
        (f (GaussianNull.rotate U 1 x) : H →L[ℝ] H)
      rw [hf.2.2 _ hx, hf.2.2 _ (he.symm ▸ hi.mul hx), he, hab, mul_assoc, map_mul (coordinates b) U]
      rw [show coordinates b U = _ from (coordinates b).apply_symm_apply _]
    _ = _ := by
      rw [← Measure.map_map hf.1 (rot_cont U 1).measurable, invariant U 1 ht (by simp)]


private instance law_prob (d : ℕ) : IsProbabilityMeasure (law d d) := by
  unfold law
  infer_instance

/-- Left equivariance suffices by uniqueness of normalized Haar measure.
Right invariance then follows from the existing Haar geometry theorem. -/
theorem polar_law (b : E d ≃ₗᵢ[ℝ] H) :
    ∃ f, IsPolar b f ∧ (law d d).map f = orthogonalHaar H := by
  obtain ⟨f,hf⟩ := polar_exists b
  refine ⟨f,hf,?_⟩
  let μ := (law d d).map f
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hf.1.aemeasurable).mpr inferInstance
  have : μ.IsMulLeftInvariant := ⟨left_equiv b f hf⟩
  let K : TopologicalSpace.PositiveCompacts (Orthogonal H) :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  have hK : μ K = 1 := measure_univ
  have h := Measure.haarMeasure_unique μ K
  rw [hK, one_smul] at h
  exact h

theorem stabilizer_polar {n : ℕ} (W : Submodule ℝ (E n)) :
    ∃ (b : E (Module.finrank ℝ ↥Wᗮ) ≃ₗᵢ[ℝ] ↥Wᗮ) (f : Entries _ _ → Orthogonal ↥Wᗮ),
      IsPolar b f ∧ (law _ _).map (extendRotation W ∘ f) = stabilizerLaw W := by
  let b := (stdOrthonormalBasis ℝ ↥Wᗮ).repr.symm
  obtain ⟨f,hf,he⟩ := polar_law b
  refine ⟨b,f,hf,?_⟩
  rw [← Measure.map_map (continuous_extendRotation W).measurable hf.1, he, stabilizerLaw]

-- In a basis each entry is a linear polynomial in the Gaussian variables.
-- A single input mapping to the identity witnesses a nonzero determinant.
open MvPolynomial in
private lemma generic_injective (F : Entries d d →ₗ[ℝ] (H →ₗ[ℝ] H))
    (w : Entries d d) (hw : F w = 1) :
    ∀ᵐ x ∂law d d, Function.Injective (F x) := by
  classical
  let b := Module.finBasis ℝ H
  let L := (LinearMap.toMatrix b b).toLinearMap.comp F
  let B : Matrix (Fin (Module.finrank ℝ H)) (Fin (Module.finrank ℝ H))
      (MvPolynomial (Fin d × Fin d) ℝ) :=
    Matrix.of fun i j => ∑ k, MvPolynomial.X k * C (L (Pi.single k 1) i j)
  have ev (x : Entries d d) : eval x B.det = LinearMap.det (F x) := by
    rw [RingHom.map_det, ← LinearMap.det_toMatrix b]
    have hx : ∑ k, x k • (Pi.single k 1 : Entries d d) = x := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    congr 1
    ext i j
    change eval x (B i j) = L x i j
    conv_rhs => rw [← hx, map_sum]
    simp [B, Matrix.sum_apply]
  have hn : B.det ≠ 0 := by
    intro h
    have he := ev w
    rw [h, map_zero, hw, map_one] at he
    exact zero_ne_one he
  have ac : law d d ≪ volume := by
    rw [density]
    exact withDensity_absolutelyContinuous _ _
  have ha : ∀ᵐ x ∂law d d, eval x B.det ≠ 0 := by
    rw [ae_iff]
    simp only [not_ne_iff]
    exact ac (polynomial_null _ hn)
  filter_upwards [ha] with x hx
  rw [ev, Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot] at hx
  exact hx

variable {n m : ℕ}

private def gaussianOp (n : ℕ) : Entries n n →ₗ[ℝ] (E n →L[ℝ] E n) :=
  (coordinates (LinearIsometryEquiv.refl ℝ (E n))).toAlgEquiv.toLinearEquiv.toLinearMap.comp
    ({ toFun := array
       map_add' := by intros; rfl
       map_smul' := by intros; rfl } : Entries n n →ₗ[ℝ] Mat n)

private lemma op_surj (n : ℕ) : Function.Surjective (gaussianOp n) := by
  intro T
  obtain ⟨A,hA⟩ := (coordinates (LinearIsometryEquiv.refl ℝ (E n))).surjective T
  exact ⟨fun p => A p.1 p.2, hA⟩

private def compression (S : Submodule ℝ (E n)) (g : O n) (x : Entries n n) :
    S →L[ℝ] S :=
  S.orthogonalProjectionOnto.comp ((g : E n →L[ℝ] E n).comp ((gaussianOp n x).comp S.subtypeL))

private lemma compression_ae (S : Submodule ℝ (E n)) (g : O n) :
    ∀ᵐ x ∂law n n, Function.Injective (compression S g x) := by
  let F : Entries n n →ₗ[ℝ] (S →ₗ[ℝ] S) :=
    { toFun := fun x => (compression S g x).toLinearMap
      map_add' := by
        intro x y
        ext v
        simp [compression]
      map_smul' := by
        intro a x
        ext v
        simp [compression] }
  obtain ⟨w,hw⟩ := op_surj n (g.symm : E n →L[ℝ] E n)
  have he : F w = 1 := by
    apply LinearMap.ext
    intro v
    change S.orthogonalProjectionOnto (g (gaussianOp n w v)) = v
    rw [hw]
    simp
  exact generic_injective F w he

-- Exchange the Gaussian and Haar quantifiers before forming a plane.
-- This avoids any measurable choice of bases for the random images.
private lemma good_image (S : Submodule ℝ (E n)) :
    ∃ x : Entries n n, ∀ᵐ g ∂orthogonalHaar (E n), Function.Injective (compression S g x) := by
  have hc : Continuous (fun p : O n × Entries n n => compression S p.1 p.2) :=
    continuous_const.clm_comp (((continuous_orthogonal_operator (E n)).comp continuous_fst).clm_comp
      (((gaussianOp n).continuous_of_finiteDimensional.comp continuous_snd).clm_comp continuous_const))
  have hm : MeasurableSet {p : O n × Entries n n | Function.Injective (compression S p.1 p.2)} :=
    (ContinuousLinearMap.isOpen_injective.preimage hc).measurableSet
  exact ((Measure.ae_ae_comm (μ := orthogonalHaar (E n)) (ν := law n n)
    (p := fun g x => Function.Injective (compression S g x)) hm).mp
      (ae_of_all _ (compression_ae S))).exists

private lemma injective_projection (S : Submodule ℝ (E n)) (Q : G n m)
    (hs : ∀ v : S, ∃ w ∈ planeSubspace Q, S.orthogonalProjectionOnto w = v) :
    Function.Injective (Q.val.comp S.subtypeL) := by
  apply (LinearMap.ker_eq_bot (f := (Q.val.comp S.subtypeL).toLinearMap)).mp
  rw [LinearMap.ker_eq_bot']
  intro v hv
  change Q.val v = 0 at hv
  rw [plane_projection Q] at hv
  obtain ⟨w,hw,he⟩ := hs v
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  calc
    inner ℝ v v = inner ℝ v (S.orthogonalProjectionOnto w) := by rw [he]
    _ = inner ℝ (v : E n) w := S.inner_orthogonalProjectionOnto_eq_of_mem_left v w
    _ = inner ℝ ((planeSubspace Q).starProjection v) w := by
      rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hw]
    _ = 0 := by rw [hv, inner_zero_left]

/-- Choose T with P g T restricted to P invertible for almost every g.
Then Q = g(T(P)) projects onto P, so the adjoint projection is injective.
The law of Q is independent of the chosen starting plane. -/
theorem projection_rank (P V : G n m) : ∀ᵐ Q ∂planeLaw V,
    Module.finrank ℝ (Q.val.toLinearMap.comp (planeSubspace P).subtype).range = m := by
  let S := planeSubspace P
  obtain ⟨x,hx⟩ := good_image S
  let T := ((gaussianOp n x).comp S.subtypeL).toLinearMap
  have ht : Function.Injective T := by
    obtain ⟨g,hg⟩ := hx.exists
    intro u v h
    exact hg (congrArg (fun y => S.orthogonalProjectionOnto (g y)) h)
  obtain ⟨R,hR⟩ := plane_exists T.range ((LinearMap.finrank_range_of_inj ht).trans P.property.2)
  have ha : ∀ᵐ Q ∂planeLaw V, Function.Injective (Q.val.comp S.subtypeL) := by
    rw [← (plane_geometry V).2.1 R, planeLaw]
    have hc : Continuous (fun Q : G n m => Q.val.comp S.subtypeL) :=
      continuous_subtype_val.clm_comp continuous_const
    apply (ae_map_iff (μ := orthogonalHaar (E n)) (p := fun Q => Function.Injective (Q.val.comp S.subtypeL)) (continuous_rotatePlane R).measurable.aemeasurable
      (ContinuousLinearMap.isOpen_injective.preimage hc).measurableSet).mpr
    filter_upwards [hx] with g hg
    apply injective_projection S
    intro v
    obtain ⟨u,hu⟩ := (LinearMap.injective_iff_surjective
      (f := (compression S g x).toLinearMap)).mp hg v
    refine ⟨g (T u), ?_, hu⟩
    rw [rotatePlane_subspace, hR]
    exact ⟨T u, ⟨u,rfl⟩, rfl⟩
  filter_upwards [ha] with Q hQ
  exact (LinearMap.finrank_range_of_inj (f := Q.val.toLinearMap.comp S.subtype) hQ).trans
    P.property.2

end A056.PolarRotation
