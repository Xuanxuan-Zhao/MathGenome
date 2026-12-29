import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.PlaneFrames
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.RotationMeasure
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.FrameIntegrals
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.FiberVolume

noncomputable section
open MeasureTheory JointExpansions.AN19
open scoped InnerProductSpace ENNReal ContDiff Matrix Matrix.Norms.Frobenius Topology
namespace JointExpansions.AN16.PlaneFrames
open RotationMeasure
set_option maxHeartbeats 900000
variable {d n : ℕ}

theorem integrals : Expected.integrals := by
  intro m n V W e
  have h := FiberVolume.fiberIsometry e.toIsometryEquiv
  have he := e.toHomeomorph.measurableEmbedding
  exact ⟨fun f => h.integral_comp he f, fun f => by
    rw [← h.map_eq]
    exact (he.lintegral_map f).symm⟩

lemma plane_ext {V W : Plane d n} (h : V.space = W.space) : V = W := by
  cases V
  cases W
  congr

lemma rotate_space (Q : O n) (V : Plane d n) :
    (rotatePlane Q V).space = V.space.map (rotation Q).toLinearEquiv.toLinearMap := by
  ext y
  exact ⟨fun ⟨x,h⟩ => ⟨x.val,x.property,h⟩, fun ⟨x,h,e⟩ => ⟨⟨x,h⟩,e⟩⟩

lemma rot_mul (Q P : O n) (x : E n) : rotation (Q*P) x = rotation Q (rotation P x) := by
  change (Q.val * P.val).toEuclideanLin x = _
  rw [matmul]
  rfl

lemma rotate_mul (Q P : O n) (V : Plane d n) :
    rotatePlane (Q*P) V = rotatePlane Q (rotatePlane P V) := by
  apply plane_ext
  rw [rotate_space, rotate_space, rotate_space, ← Submodule.map_comp]
  congr 1
  exact LinearMap.ext (rot_mul Q P)

/-- Extend an isometry of the two planes before changing to matrix coordinates. -/
lemma move (V W : Plane d n) : ∃ Q : O n, rotatePlane Q V = W := by
  let e := (stdOrthonormalBasis ℝ V.space).equiv (stdOrthonormalBasis ℝ W.space)
    (finCongr (V.rank.trans W.rank.symm))
  let L := W.space.subtypeₗᵢ.comp e.toLinearIsometry
  let A := L.extend.toLinearIsometryEquiv rfl
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let Q : O n := ⟨_, A.toMatrix_mem_unitaryGroup b b⟩
  have h (x : V.space) : Q.val.toEuclideanLin x.val = (e x).val := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    change Matrix.toLin b.toBasis b.toBasis (LinearMap.toMatrix b.toBasis b.toBasis
      A.toLinearEquiv.toLinearMap) x.val = _
    rw [Matrix.toLin_toMatrix]
    exact L.extend_apply x
  refine ⟨Q, plane_ext ?_⟩
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    change Q.val.toEuclideanLin x.val ∈ W.space
    rw [h]
    exact (e x).property
  · intro hy
    obtain ⟨x,hx⟩ := e.surjective ⟨y,hy⟩
    exact ⟨x, (h x).trans (congrArg Subtype.val hx)⟩

def op (Q : O n) : E n →L[ℝ] E n := (rotation Q).toContinuousLinearEquiv.toContinuousLinearMap

lemma op_cont : Continuous (@op n) := by
  let L : M n ≃ₗ[ℝ] (E n →L[ℝ] E n) :=
    Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap
  exact L.toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val

lemma op_inv (Q : O n) (x : E n) : op Q⁻¹ x = (rotation Q).symm x := by
  apply (rotation Q).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  change rotation Q (rotation Q⁻¹ x) = x
  rw [← rot_mul, mul_inv_cancel]
  change (1 : M n).toEuclideanLin x = _
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one]
  rfl

lemma action_cont : Continuous (Function.uncurry (@rotatePlane d n)) := by
  have hp : Continuous (@planeProjection d n) := continuous_induced_dom
  apply continuous_induced_rng.mpr
  have he : planeProjection ∘ Function.uncurry (@rotatePlane d n) =
      fun p : O n × Plane d n => (op p.1).comp ((planeProjection p.2).comp (op p.1⁻¹)) := by
    funext p
    ext1 x
    change (rotatePlane p.1 p.2).space.starProjection x =
      op p.1 (planeProjection p.2 (op p.1⁻¹ x))
    rw [rotate_space, Submodule.starProjection_map_apply, op_inv]
    rfl
  rw [he]
  exact (op_cont.comp continuous_fst).clm_comp
    ((hp.comp continuous_snd).clm_comp (op_cont.comp continuous_fst.inv))

lemma orbit_cont (V : Plane d n) : Continuous (fun Q => rotatePlane Q V) :=
  action_cont.comp (continuous_id.prodMk continuous_const)

theorem geometry : Expected.geometry := by
  intro d n _ hn
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hc, _⟩ := haar n
  refine ⟨?_, action_cont, move⟩
  rcases isEmpty_or_nonempty (Plane d n) with h | hv
  · infer_instance
  obtain ⟨V⟩ := hv
  exact Function.Surjective.compactSpace (orbit_cont V) (move V)

theorem probability : Expected.probability := by
  intro d n hd hn V
  have : NeZero n := ⟨by omega⟩
  obtain ⟨_, _, _, _, _, hp, ht, _⟩ := haar n
  have hm := (orbit_cont V).measurable
  refine ⟨⟨by rw [planeProbability, Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩, ?_, ?_⟩
  · intro W
    obtain ⟨P,rfl⟩ := move V W
    have h := congrArg (Measure.map (fun Q => rotatePlane Q V)) (ht P).2.map_eq
    rw [Measure.map_map hm (ht P).2.measurable] at h
    simpa only [planeProbability, Function.comp_def, rotate_mul] using h.symm
  · intro P
    have hc : Continuous (rotatePlane P (d := d)) :=
      action_cont.comp (continuous_const.prodMk continuous_id)
    refine ⟨hc.measurable, ?_⟩
    unfold planeProbability
    rw [Measure.map_map hc.measurable hm]
    have h := congrArg (Measure.map (fun Q => rotatePlane Q V)) (ht P).1.map_eq
    rw [Measure.map_map hm (ht P).1.measurable] at h
    simpa only [Function.comp_def, rotate_mul] using h

def orth (V : Plane d n) : Plane (n-d) n :=
  ⟨V.spaceᗮ, by
    have h := V.space.finrank_add_finrank_orthogonal
    rw [V.rank, finrank_euclideanSpace_fin] at h
    omega⟩

theorem complement : Expected.complement := by
  intro d n hd hn
  have hc : Continuous (@orth d n) := by
    apply continuous_induced_rng.mpr
    have hp : Continuous (@planeProjection d n) := continuous_induced_dom
    have he : planeProjection ∘ (@orth d n) = fun V => 1 - planeProjection V :=
      funext fun V => Submodule.starProjection_orthogonal' V.space
    rw [he]
    exact continuous_const.sub hp
  refine ⟨orth, fun _ => rfl, fun V W => ⟨hc.measurable, ?_⟩⟩
  rw [← (probability (d := n-d) (by omega) (by omega) (orth V)).2.1 W]
  unfold planeProbability
  rw [Measure.map_map hc.measurable (orbit_cont V).measurable]
  congr 1
  funext Q
  apply plane_ext
  change (rotatePlane Q V).spaceᗮ = (rotatePlane Q (orth V)).space
  rw [rotate_space, rotate_space]
  exact (Submodule.map_orthogonal_equiv _ _).symm

def line (v : Direction n) : Plane 1 n :=
  ⟨Submodule.span ℝ {v.val}, finrank_span_singleton (by
    have hv : ‖v.val‖ = 1 := by simp
    exact norm_ne_zero_iff.mp (by rw [hv]; norm_num))⟩

lemma line_cont : Continuous (@line n) := by
  apply continuous_induced_rng.mpr
  apply continuous_clm_apply.mpr
  intro y
  change Continuous (fun v : Direction n => (Submodule.span ℝ {v.val}).starProjection y)
  simp only [Submodule.starProjection_singleton, norm_eq_of_mem_sphere, one_pow]
  fun_prop

theorem directions : Expected.directions := by
  intro n hn
  have : NeZero n := ⟨by omega⟩
  have hp := (RotationMeasure.sphere n).1
  obtain ⟨v⟩ := nonempty_of_isProbabilityMeasure (normalized (surfaceMeasure n))
  have hl (V : Plane 1 n) :
      MeasurePreserving line (normalized (surfaceMeasure n)) (planeProbability V) := by
    refine ⟨line_cont.measurable, ?_⟩
    have ha : Continuous (fun Q : O n => RotationMeasure.act Q v) := by
      apply continuous_induced_rng.mpr
      exact op_cont.clm_apply (continuous_const (y := v.val))
    rw [← sphereOrbit v, Measure.map_map line_cont.measurable ha.measurable,
      ← (probability (by decide) (by omega) (line v)).2.1 V]
    unfold planeProbability
    congr 1
    funext Q
    apply plane_ext
    rw [rotate_space]
    change _ = (Submodule.span ℝ {v.val}).map _
    rw [Submodule.map_span, Set.image_singleton]
    rfl
  obtain ⟨C,hC,hpC⟩ := complement (d := 1) (n := n) (by decide) (by omega)
  refine ⟨line, C ∘ line, ?_, hl, fun W => (hpC (line v) W).comp (hl (line v))⟩
  intro w
  refine ⟨rfl, hC _, ⟨LinearIsometryEquiv.refl ℝ _, fun _ => rfl,
    LinearIsometryEquiv.measurePreserving _⟩, ?_⟩
  have he : (Submodule.span ℝ {w.val}) = planeOffset (C (line w)) := by
    unfold planeOffset
    rw [hC]
    exact (Submodule.orthogonal_orthogonal _).symm
  let e := (LinearIsometryEquiv.toSpanUnitSingleton (𝕜 := ℝ) w.val (by simp)).trans
    (LinearIsometryEquiv.ofEq _ _ he)
  exact ⟨e, fun _ => rfl, e.measurePreserving⟩

open InnerProductSpace
section Frames
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- The residual at each step stays nonzero by pointwise linear independence. -/
lemma smoothGS {k : ℕ} (f : A → Fin k → E n)
    (hi : ∀ a, LinearIndependent ℝ (f a)) (hs : ∀ i, ContDiff ℝ ∞ (fun a => f a i))
    (i : Fin k) : ContDiff ℝ ∞ (fun a => gramSchmidtNormed ℝ (f a) i) := by
  have hg (j : Fin k) : ContDiff ℝ ∞ (fun a => gramSchmidt ℝ (f a) j) := by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      simp only [gramSchmidt_def ℝ _ j]
      refine (hs j).sub (ContDiff.sum ?_)
      intro l hl
      have h := ih l (Finset.mem_Iio.mp hl)
      simp only [Submodule.starProjection_singleton, RCLike.ofReal_real_eq_id, id_eq]
      exact ((h.inner ℝ (hs j)).div ((h.norm ℝ (fun a => gramSchmidt_ne_zero l (hi a))).pow 2)
        fun a => pow_ne_zero _ (norm_ne_zero_iff.mpr (gramSchmidt_ne_zero l (hi a)))).smul h
  exact (((hg i).norm ℝ (fun a => gramSchmidt_ne_zero i (hi a))).inv
    (fun a => norm_ne_zero_iff.mpr (gramSchmidt_ne_zero i (hi a)))).smul (hg i)

lemma smoothFrame (V : Submodule ℝ (E n)) (W : A → Submodule ℝ (E n))
    (T : A → V →ₗ[ℝ] E n) (hi : ∀ a, Function.Injective (T a))
    (hm : ∀ a x, T a x ∈ W a)
    (hr : ∀ a, Module.finrank ℝ V = Module.finrank ℝ (W a))
    (hs : ∀ x, ContDiff ℝ ∞ (fun a => T a x)) :
    ∃ F : (a : A) → V ≃ₗᵢ[ℝ] W a, ∀ x, ContDiff ℝ ∞ (fun a => (F a x).val) := by
  let b := stdOrthonormalBasis ℝ V
  let f (a : A) := T a ∘ b
  have hf (a : A) : LinearIndependent ℝ (f a) :=
    b.orthonormal.linearIndependent.map' (T a) (LinearMap.ker_eq_bot.mpr (hi a))
  let u (a : A) := gramSchmidtNormed ℝ (f a)
  have hu (a : A) (i) : u a i ∈ W a := by
    have ht : Submodule.span ℝ (Set.range (u a)) ≤ W a := by
      unfold u
      rw [span_gramSchmidtNormed_range, span_gramSchmidt]
      exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun j => hm a _)
    exact ht (Submodule.subset_span (Set.mem_range_self i))
  let L (a : A) := b.toBasis.constr ℝ (u a)
  have ho (a : A) : Orthonormal ℝ (L a ∘ b.toBasis) := by
    have he : L a ∘ b.toBasis = u a := by ext1 i; simp [L]
    rw [he]
    exact gramSchmidtNormed_orthonormal (hf a)
  let I (a : A) := (L a).isometryOfOrthonormal (v := b.toBasis) b.orthonormal (ho a)
  have hmem (a : A) (x : V) : I a x ∈ W a := by
    change L a x ∈ W a
    rw [show L a = b.toBasis.constr ℝ (u a) from rfl, Module.Basis.constr_apply_fintype]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hu a i)
  let J (a : A) : V →ₗᵢ[ℝ] W a := ⟨(L a).codRestrict (W a) (hmem a), (I a).norm_map⟩
  refine ⟨fun a => (J a).toLinearIsometryEquiv (hr a), fun x => ?_⟩
  change ContDiff ℝ ∞ (fun a => b.toBasis.constr ℝ (u a) x)
  simp only [Module.Basis.constr_apply_fintype]
  exact ContDiff.sum fun i _ => (show ContDiff ℝ ∞ (fun _ : A => b.toBasis.equivFun x i) from contDiff_const).smul (smoothGS f hf (fun j => hs (b j)) i)
end Frames


lemma graphFrame (V : Plane d n) :
    ∃ F : (a : graphModel V) → V.space ≃ₗᵢ[ℝ] (graphPlane V a).space,
      ∀ x, ContDiff ℝ ∞ (fun a => (F a x).val) := by
  let T (a : graphModel V) := V.space.subtype + (planeOffset V).subtype.comp a.toLinearMap
  refine smoothFrame _ _ T ?_ (fun a x => ⟨x,rfl⟩) (fun a =>
    V.rank.trans (graphPlane V a).rank.symm) ?_
  · intro a
    have h : Function.LeftInverse V.space.orthogonalProjectionOnto (T a) :=
      fun x => Subtype.ext (Submodule.eq_starProjection_of_mem_orthogonal'
        x.property (a x).property rfl)
    exact h.injective
  · intro x
    change ContDiff ℝ ∞ (fun a : graphModel V => x.val + (planeOffset V).subtypeL (a x))
    fun_prop

/-- The normal space is parametrized by y ↦ y − A* y. -/
lemma normalFrame (V : Plane d n) :
    ∃ F : planeFrame V, ∀ y, ContDiff ℝ ∞ (fun a => (F a y).val) := by
  let T (a : graphModel V) := (planeOffset V).subtype -
    V.space.subtype.comp (ContinuousLinearMap.adjoint a).toLinearMap
  refine smoothFrame (planeOffset V) (fun a => planeOffset (graphPlane V a)) T ?_ ?_
    (fun a => (orth V).rank.trans (orth (graphPlane V a)).rank.symm) ?_
  · intro a
    have hi : Function.LeftInverse (planeOffset V).orthogonalProjectionOnto (T a) := by
      intro y
      change (planeOffset V).orthogonalProjectionOnto
        (y.val - (ContinuousLinearMap.adjoint a y).val) = y
      rw [map_sub, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
        Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
          (V.space.le_orthogonal_orthogonal (ContinuousLinearMap.adjoint a y).property), sub_zero]
    exact hi.injective
  · intro a y
    apply (Submodule.mem_orthogonal _ _).mpr
    rintro _ ⟨x,rfl⟩
    change inner ℝ (x.val + (a x).val) (y.val - (ContinuousLinearMap.adjoint a y).val) = 0
    rw [inner_add_left, inner_sub_right, inner_sub_right,
      Submodule.inner_right_of_mem_orthogonal x.property y.property,
      Submodule.inner_left_of_mem_orthogonal (ContinuousLinearMap.adjoint a y).property (a x).property]
    change 0 - inner ℝ x (ContinuousLinearMap.adjoint a y) + (inner ℝ (a x) y - 0) = 0
    rw [ContinuousLinearMap.adjoint_inner_right]
    abel
  · intro y
    let L : graphModel V →L[ℝ] (planeOffset V →L[ℝ] V.space) :=
      ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
    change ContDiff ℝ ∞ (fun a : graphModel V => y.val - V.space.subtypeL (L a y))
    fun_prop

lemma liftGraph (V : Plane d n) :
    ∃ s : graphModel V → O n, ContDiff ℝ ∞ (fun a => (s a).val) ∧
      ∀ a, rotatePlane (s a) V = graphPlane V a := by
  obtain ⟨F,hF⟩ := graphFrame V
  obtain ⟨G,hG⟩ := normalFrame V
  let L (a : graphModel V) : E n →ₗ[ℝ] E n :=
    ((graphPlane V a).space.subtype.comp (F a).toLinearEquiv.toLinearMap).comp
      V.space.orthogonalProjectionOnto.toLinearMap +
    ((planeOffset (graphPlane V a)).subtype.comp (G a).toLinearEquiv.toLinearMap).comp
      (planeOffset V).orthogonalProjectionOnto.toLinearMap
  have hl (a : graphModel V) (x : E n) : ‖L a x‖ = ‖x‖ := by
    let y := V.space.orthogonalProjectionOnto x
    let z := (planeOffset V).orthogonalProjectionOnto x
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖(F a y).val + (G a z).val‖ ^ 2 = _
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
      (Submodule.inner_right_of_mem_orthogonal (F a y).property (G a z).property), ← sq, ← sq]
    change ‖F a y‖ ^ 2 + ‖G a z‖ ^ 2 = _
    rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
    exact (Submodule.norm_sq_eq_add_norm_sq_projection x V.space).symm
  let A (a : graphModel V) := (⟨L a, hl a⟩ : E n →ₗᵢ[ℝ] E n).toLinearIsometryEquiv rfl
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let s (a : graphModel V) : O n := ⟨_, (A a).toMatrix_mem_unitaryGroup b b⟩
  refine ⟨s, ?_, ?_⟩
  · let B : (E n →L[ℝ] E n) ≃ₗ[ℝ] M n :=
      (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).symm
    have hL : ContDiff ℝ ∞ (fun a => (L a).toContinuousLinearMap) := by
      apply contDiff_clm_apply_iff.mpr
      intro x
      exact (hF (V.space.orthogonalProjectionOnto x)).add (hG ((planeOffset V).orthogonalProjectionOnto x))
    have he (a : graphModel V) : (s a).val = B (L a).toContinuousLinearMap := by
      apply Matrix.toEuclideanLin.injective
      have hb : Matrix.toEuclideanLin (B (L a).toContinuousLinearMap) = L a :=
        LinearMap.toContinuousLinearMap.injective (B.symm_apply_apply _)
      rw [hb, Matrix.toEuclideanLin_eq_toLin_orthonormal]
      exact Matrix.toLin_toMatrix b.toBasis b.toBasis (L a)
    simp_rw [he]
    exact B.toLinearMap.toContinuousLinearMap.contDiff.comp hL
  · intro a
    have hx (x : V.space) : (s a).val.toEuclideanLin x.val = (F a x).val := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
      change Matrix.toLin b.toBasis b.toBasis (LinearMap.toMatrix b.toBasis b.toBasis (L a)) x.val = _
      rw [Matrix.toLin_toMatrix]
      change (F a (V.space.orthogonalProjectionOnto x.val)).val +
        (G a (V.spaceᗮ.orthogonalProjectionOnto x.val)).val = _
      rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
        Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
          (V.space.le_orthogonal_orthogonal x.property), map_zero]
      simp
    apply plane_ext
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      change (s a).val.toEuclideanLin x.val ∈ _
      rw [hx]
      exact (F a x).property
    · intro hy
      obtain ⟨x,h⟩ := (F a).surjective ⟨y,hy⟩
      exact ⟨x, (hx x).trans (congrArg Subtype.val h)⟩


lemma graph_zero (V : Plane d n) : graphPlane V 0 = V := by
  apply plane_ext
  apply Submodule.eq_of_le_of_finrank_eq _ ((graphPlane V 0).rank.trans V.rank.symm)
  rintro _ ⟨x,rfl⟩
  change x.val + ((0 : graphModel V) x).val ∈ V.space
  simp

lemma graph_inj (V : Plane d n) : Function.Injective (graphPlane V) := by
  intro a b h
  ext1 x
  have hx : x.val + (a x).val ∈ (graphPlane V b).space := h ▸
    (show x.val + (a x).val ∈ (graphPlane V a).space from ⟨x,rfl⟩)
  obtain ⟨y,hy⟩ := hx
  change y.val + (b y).val = x.val + (a x).val at hy
  have he : y = x := by
    apply Subtype.ext
    exact (Submodule.eq_starProjection_of_mem_orthogonal' y.property (b y).property hy.symm).symm.trans
      (Submodule.eq_starProjection_of_mem_orthogonal' x.property (a x).property rfl)
  subst y
  exact Subtype.ext (add_left_cancel hy.symm)

lemma graph_cont (V : Plane d n) : Continuous (graphPlane V) := by
  obtain ⟨s,hs,he⟩ := liftGraph V
  rw [← funext he]
  exact (orbit_cont V).comp (continuous_induced_rng.mpr hs.continuous)

/-- The upper left block of the moving orthogonal projector relative to V ⊕ Vᗮ. -/
def block (V W : Plane d n) : V.space →L[ℝ] V.space :=
  V.space.orthogonalProjectionOnto.comp ((planeProjection W).comp V.space.subtypeL)

def coords (V W : Plane d n) : graphModel V :=
  ((planeOffset V).orthogonalProjectionOnto.comp
    ((planeProjection W).comp V.space.subtypeL)).comp (Ring.inverse (block V W))

/-- Apply the moving projector after inverting its upper left block. The result has prescribed V-component and lies in W. Equal ranks give equality of the planes. -/
lemma recover (V W : Plane d n) (h : IsUnit (block V W)) :
    graphPlane V (coords V W) = W := by
  apply plane_ext
  apply Submodule.eq_of_le_of_finrank_eq _ ((graphPlane V _).rank.trans W.rank.symm)
  rintro _ ⟨x,rfl⟩
  let y := planeProjection W ((Ring.inverse (block V W) x).val)
  have he : V.space.orthogonalProjectionOnto y = x := by
    change (block V W * Ring.inverse (block V W)) x = x
    rw [Ring.mul_inverse_cancel _ h]
    rfl
  change x.val + (planeOffset V).starProjection y ∈ W.space
  rw [← congrArg Subtype.val he]
  change V.space.starProjection y + V.spaceᗮ.starProjection y ∈ W.space
  rw [Submodule.starProjection_add_starProjection_orthogonal]
  exact (W.space.orthogonalProjectionOnto _).property

lemma chart (V : Plane d n) : ∃ e : OpenPartialHomeomorph (graphModel V) (Plane d n),
    (0 : graphModel V) ∈ e.source ∧ e 0 = V ∧ ∀ a, e a = graphPlane V a := by
  have hp : Continuous (@planeProjection d n) := continuous_induced_dom
  have hb : Continuous (block V) :=
    continuous_const.clm_comp (hp.clm_comp continuous_const)
  let t := {W | IsUnit (block V W)}
  have ht : IsOpen t := (Units.isOpen (R := V.space →L[ℝ] V.space)).preimage hb
  have hc : ContinuousOn (coords V) t := by
    intro W hW
    have hi : ContinuousAt Ring.inverse (block V W) := by
      obtain ⟨u,hu⟩ := (show IsUnit (block V W) from hW)
      rw [← hu]
      exact NormedRing.inverse_continuousAt (R := V.space →L[ℝ] V.space) u
    have hc : Continuous (fun W : Plane d n => (planeOffset V).orthogonalProjectionOnto.comp
        ((planeProjection W).comp V.space.subtypeL)) :=
      continuous_const.clm_comp (hp.clm_comp continuous_const)
    exact (hc.continuousAt.clm_comp (hi.comp hb.continuousAt)).continuousWithinAt
  let e : OpenPartialHomeomorph (graphModel V) (Plane d n) :=
    { toFun := graphPlane V
      invFun := coords V
      source := graphPlane V ⁻¹' t
      target := t
      map_source' := fun _ h => h
      map_target' := fun W h => show graphPlane V (coords V W) ∈ t from (recover V W h).symm ▸ h
      left_inv' := fun a ha => graph_inj V (recover V _ ha)
      right_inv' := fun W h => recover V W h
      continuousOn_toFun := (graph_cont V).continuousOn
      continuousOn_invFun := hc
      open_source := ht.preimage (graph_cont V)
      open_target := ht }
  refine ⟨e, ?_, graph_zero V, fun _ => rfl⟩
  change IsUnit (block V (graphPlane V 0))
  have he : block V V = 1 := by
    ext1 x
    change V.space.orthogonalProjectionOnto (V.space.orthogonalProjectionOnto x.val).val = x
    simp
  rw [graph_zero, he]
  exact isUnit_one

theorem sections : Expected.sections := by
  intro d n _ _ W V
  obtain ⟨e,he,h0,hg⟩ := chart V
  obtain ⟨s,hs,h⟩ := liftGraph V
  obtain ⟨P,hP⟩ := move W V
  refine ⟨e,fun a => s a * P,he,h0,hg,(hs.mul (contDiff_const (c := P.val))).contDiffOn,?_⟩
  intro a _
  rw [rotate_mul,hP,h,hg]

open private pull from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.FrameIntegrals

def emb {V : Plane d n} (G : planeFrame V) (a : graphModel V) :
    planeOffset V →L[ℝ] E n :=
  ((planeOffset (graphPlane V a)).subtypeₗᵢ.comp (G a).toLinearIsometry).toContinuousLinearMap

lemma emb_inv {V : Plane d n} (G : planeFrame V) (a : graphModel V)
    (y : planeOffset (graphPlane V a)) :
    (emb G a).adjoint y.val = (G a).symm y := by
  obtain ⟨z,rfl⟩ := (G a).surjective y
  rw [LinearIsometryEquiv.symm_apply_apply]
  let L := (planeOffset (graphPlane V a)).subtypeₗᵢ.comp (G a).toLinearIsometry
  change (L.toContinuousLinearMap.adjoint.comp L.toContinuousLinearMap) z = z
  rw [L.adjoint_comp_self]
  rfl

lemma smooth_emb {V : Plane d n} {G : planeFrame V}
    (h : ∀ y, ContDiff ℝ ∞ (fun a => (G a y).val)) :
    ContDiff ℝ ∞ (emb G) := contDiff_clm_apply_iff.mpr h

lemma nice_chart (f : SchwartzMap (E n) ℂ) (V : Plane d n) (G : planeFrame V)
    (h : ∀ y, ContDiff ℝ ∞ (fun a => (G a y).val))
    {K : Set (graphModel V)} (hk : IsCompact K) :
    offsetSchwartzOn K (planeChart (Td f) V G) := by
  obtain ⟨F,hF⟩ := graphFrame V
  let Z (a : graphModel V) : V.space →L[ℝ] E n :=
    ((graphPlane V a).space.subtypeₗᵢ.comp (F a).toLinearIsometry).toContinuousLinearMap
  have hz : ContDiff ℝ ∞ Z := contDiff_clm_apply_iff.mpr hF
  let Q (a : graphModel V) := (emb G a).coprod (Z a)
  have hs : ContDiff ℝ ∞ (fun p : graphModel V × planeOffset V × V.space => Q p.1 p.2) :=
    ((smooth_emb h |>.comp contDiff_fst).clm_apply (contDiff_fst.comp contDiff_snd)).add
      ((hz.comp contDiff_fst).clm_apply (contDiff_snd.comp contDiff_snd))
  have he : planeChart (Td f) V G =
      fun p : graphModel V × planeOffset V => ∫ z : V.space, f (Q p.1 (p.2,z)) := by
    funext p
    exact ((integrals (F p.1)).1 (fun z => f ((G p.1 p.2).val + z.val))).symm
  rw [he]
  refine (FrameIntegrals.integrate K Q f hk (fun _ _ => Filter.Eventually.of_forall
    fun a w => ⟨FrameIntegrals.splitting_bound (Q a) ?_ ?_ ?_ w, hs.contDiffAt⟩)).1
  · intro y
    change ‖emb G a y + Z a 0‖ = _
    rw [map_zero, add_zero]
    exact (G a).norm_map _
  · intro z
    change ‖emb G a 0 + Z a z‖ = _
    rw [map_zero, zero_add]
    exact (F a).norm_map _
  · intro y z
    change inner ℝ (emb G a y + Z a 0) (emb G a 0 + Z a z) = _
    rw [map_zero, map_zero, add_zero, zero_add]
    exact Submodule.inner_left_of_mem_orthogonal (F a z).property (G a y).property

lemma adj_smooth {V : Plane d n} {G : planeFrame V}
    (h : ∀ y, ContDiff ℝ ∞ (fun a => (G a y).val)) :
    ContDiff ℝ ∞ (fun a => (emb G a).adjoint) := by
  let L : (planeOffset V →L[ℝ] E n) →L[ℝ] (E n →L[ℝ] planeOffset V) :=
    ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
  have hL : ContDiff ℝ ∞ L := by fun_prop
  exact hL.comp (smooth_emb h)

/-- Transfer the integral estimate from a global smooth frame using the adjoint of its ambient inclusion. This only needs pointwise smoothness of F along K. -/
lemma all_chart (f : SchwartzMap (E n) ℂ) (V : Plane d n) (F : planeFrame V)
    (K : Set (graphModel V)) (hk : IsCompact K)
    (hf : ∀ a ∈ K, ∀ y, ContDiffAt ℝ ∞ (fun b => (F b y).val) a) :
    offsetSchwartzOn K (planeChart (Td f) V F) := by
  obtain ⟨G,hG⟩ := normalFrame V
  have hc := nice_chart f V G hG hk
  let L (a : graphModel V) := (emb G a).adjoint.comp (emb F a)
  have hl (a : graphModel V) (y : planeOffset V) : L a y = (G a).symm (F a y) :=
    emb_inv G a (F a y)
  let T (p : graphModel V × planeOffset V) := (p.1, L p.1 p.2)
  have he : planeChart (Td f) V F = planeChart (Td f) V G ∘ T := by
    funext p
    simp [Function.comp, T, planeChart, hl]
  rw [he]
  apply pull hk
  · intro p y r
    ext1 <;> simp [T, map_add, sub_smul, smul_add]
    exact add_comm _ _
  · intro a ha y
    have h : ContDiffAt ℝ ∞ (emb F) a := by
      rw [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]
      exact fun z => (hf a ha z).contDiffWithinAt
    have hL : ContDiffAt ℝ ∞ L a := (adj_smooth hG).contDiffAt.clm_comp h
    exact contDiffAt_fst.prodMk ((hL.comp (a,y) contDiffAt_fst).clm_apply contDiffAt_snd)
  · exact fun a ha y => hc.1 a ha _
  · intro i N
    obtain ⟨C,hC⟩ := hc.2 i N
    refine ⟨C,fun a ha y => ?_⟩
    simpa only [T,hl,LinearIsometryEquiv.norm_map] using hC a ha (L a y)


lemma cover [CompactSpace (Plane d n)] (f : SchwartzMap (E n) ℂ) :
    uniformSchwartzPlane (d := d) (Td f) := by
  choose e he h0 hg using (chart (d := d) (n := n))
  let U (V : Plane d n) := (e V).source ∩ Metric.ball 0 1
  have ho (V : Plane d n) : IsOpen (U V) := (e V).open_source.inter Metric.isOpen_ball
  have hc (V : Plane d n) : IsCompact (closure (U V)) := by
    have hsub : closure (U V) ⊆ Metric.closedBall (0 : graphModel V) 1 :=
      (closure_mono (show U V ⊆ Metric.ball (0 : graphModel V) 1 from Set.inter_subset_right)).trans
        Metric.closure_ball_subset_closedBall
    have : ProperSpace (graphModel V) := FiniteDimensional.proper ℝ (graphModel V)
    have hb : IsCompact (Metric.closedBall (0 : graphModel V) 1) := isCompact_closedBall _ _
    exact IsCompact.of_isClosed_subset (t := closure (U V)) hb isClosed_closure hsub
  have hO (V : Plane d n) : IsOpen (graphPlane V '' U V) := by
    rw [← funext (hg V)]
    exact (e V).isOpen_image_of_subset_source (ho V) Set.inter_subset_left
  have hs : Set.univ ⊆ ⋃ V : Plane d n, graphPlane V '' U V := by
    intro V _
    exact Set.mem_iUnion.mpr ⟨V,0,⟨he V,Metric.mem_ball_self one_pos⟩,graph_zero V⟩
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover _ hO hs
  refine ⟨t,U,fun V => ?_,fun V _ => ?_⟩
  · obtain ⟨W,hW,hV⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ V))
    exact ⟨W,hW,hV⟩
  obtain ⟨G,hG⟩ := normalFrame V
  exact ⟨ho V,hc V,G,fun _ _ y => (hG y).contDiffAt,nice_chart f V G hG (hc V)⟩

def data (f : SchwartzMap (E n) ℂ) (p : planeBundle d n) :=
  Td f p.val.1 ⟨p.val.2,p.property⟩

lemma data_graph (f : SchwartzMap (E n) ℂ) {V : Plane d n} (G : planeFrame V)
    (a : graphModel V) (p : planeBundle d n) (h : graphPlane V a = p.val.1) :
    data f p = planeChart (Td f) V G (a,(emb G a).adjoint p.val.2) := by
  rcases p with ⟨⟨W,y⟩,hy⟩
  change graphPlane V a = W at h
  subst W
  let z : planeOffset (graphPlane V a) := ⟨y,hy⟩
  change Td f _ z = Td f _ (G a ((emb G a).adjoint z.val))
  rw [emb_inv,LinearIsometryEquiv.apply_symm_apply]

/-- Use the inverse graph chart and the adjoint frame to recover both coordinates locally. -/
lemma data_cont (f : SchwartzMap (E n) ℂ) : Continuous (data (d := d) f) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let V := p.val.1
  obtain ⟨e,he,h0,hg⟩ := chart V
  obtain ⟨G,hG⟩ := normalFrame V
  have ht : V ∈ e.target := Eq.mp (congrArg (fun W => W ∈ e.target) h0) (e.map_source he)
  let a (q : planeBundle d n) := e.symm q.val.1
  have hb : ContinuousAt (fun q : planeBundle d n => q.val.1) p :=
    (continuous_fst.comp continuous_subtype_val).continuousAt
  have ha : ContinuousAt a p := (e.continuousAt_symm ht).comp (f := fun q : planeBundle d n => q.val.1) hb
  let T (q : planeBundle d n) := (a q, (emb G (a q)).adjoint q.val.2)
  have hT : ContinuousAt T p := ha.prodMk
    (((adj_smooth hG).continuous.continuousAt.comp ha).clm_apply
      (continuous_snd.comp continuous_subtype_val).continuousAt)
  have hc : ContinuousAt (planeChart (Td f) V G) (T p) :=
    ((nice_chart f V G hG (isCompact_singleton (x := a p))).1 _ (Set.mem_singleton _) _).continuousAt
  apply (hc.comp hT).congr
  filter_upwards [hb.preimage_mem_nhds (e.open_target.mem_nhds ht)] with q hq
  exact (data_graph f G (a q) q ((hg _).symm.trans (e.right_inv hq))).symm

theorem regularity : Expected.regularity := by
  intro d n hd hn f
  have := (geometry hd hn).1
  have hu := cover (d := d) f
  refine ⟨(data_cont f).measurable, ?_,hu,all_chart f⟩
  obtain ⟨t,U,hc,h⟩ := hu
  refine ⟨t,U,hc,fun V hV => ?_⟩
  obtain ⟨ho,hk,G,hG,hb⟩ := h V hV
  exact ⟨ho,hk,G,hG,hb.1⟩

end JointExpansions.AN16.PlaneFrames
