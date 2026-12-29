import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.SimplexStokes
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.PolyhedralData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.GramVolumes
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Comparison.AmbientSimplexStokes
import Mathlib.MeasureTheory.Function.Jacobian

noncomputable section
open MeasureTheory TopologicalSpace Set
open SmoothManifolds SmoothManifolds.CornerData
  SmoothManifolds.SmoothSingularData SmoothManifolds.LocalStokesData
  SmoothManifolds.AmbientSimplexData
namespace A056.SimplexStokes
variable {N k : ℕ}

theorem degenerate : SimplexStokesSpec.degenerate := orderedSimplex_degenerate

theorem point : SimplexStokesSpec.point := by
  intro N v
  refine ⟨ContinuousLinearMap.ext fun α => ?_, currentBoundary_degreeZero _⟩
  rw [orderedSimplex_apply v (linearIndependent_empty_type), pointCurrent_apply,
    euclideanVolume, volume_euclideanSpace_eq_dirac]
  have he : parameterSimplex 0 = univ := eq_univ_of_forall fun x => by
    rw [Subsingleton.elim x 0]
    exact subset_convexHull ℝ _ (Set.mem_insert _ _)
  rw [he, setIntegral_univ, integral_dirac]
  simp only [simplexParam, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  exact congrArg (α (v 0)) (funext fun i : Fin 0 => i.elim0)

def L (v : Fin (k+1) → E N) : Euclidean k →L[ℝ] E N :=
  ∑ i, (ContinuousLinearMap.proj (R := ℝ) i).smulRight (simplexEdges v i)

def F (v : Fin (k+1) → E N) (x : Euclidean k) := v 0 + L v x

lemma L_apply (v : Fin (k+1) → E N) (x : Euclidean k) :
    L v x = ∑ i, x i • simplexEdges v i := by
  simp [L]

lemma L_frame (v : Fin (k+1) → E N) (i : Fin k) : L v (frame k i) = simplexEdges v i := by
  simp [L_apply, frame, Pi.single_apply, ite_smul]

lemma bary (v : Fin (k+1) → E N) (x : Euclidean k) :
    F v x = ∑ i, simplexBarycentric x i • v i := by
  rw [Fin.sum_univ_succ]
  simp [F, L_apply, simplexEdges, simplexBarycentric, smul_sub, Finset.sum_sub_distrib,
    sub_smul, Finset.sum_smul]
  abel

lemma face_eq (v : Fin (k+2) → E N) (j : Fin (k+2)) (x : Euclidean k) :
    F v (faceAmbient j x) = F (j.removeNth v) x := by
  rw [bary, bary, Fin.sum_univ_succAbove _ j]
  simp [SmoothSingular.barycentric_faceAmbient, Fin.removeNth]

lemma face_edges (v : Fin (k+2) → E N) (j : Fin (k+2)) (x : Euclidean k) :
    L v ∘ (fun i => fderiv ℝ (faceAmbient j) x (frame k i)) = simplexEdges (j.removeNth v) := by
  funext i
  rw [Function.comp_apply, AmbientSimplexStokes.face_derivative, map_sub,
    ← add_sub_add_left_eq_sub (L v _) (L v _) (v 0)]
  change F v (faceAmbient j (frame k i)) - F v (faceAmbient j 0) = _
  rw [face_eq, face_eq, F, F, L_frame, map_zero, add_zero, add_sub_cancel_left]


lemma simplex_hull (k : ℕ) :
    simplexSet k = convexHull ℝ (insert 0 (range (frame k))) := by
  apply Subset.antisymm
  · intro x hx
    let z : Fin (k+1) → Euclidean k := Fin.cons 0 (frame k)
    have he : x = ∑ i, simplexBarycentric x i • z i := by
      rw [Fin.sum_univ_succ]
      ext i
      simp [z, simplexBarycentric, frame, Finset.sum_apply, Pi.single_apply]
    rw [he]
    apply (convex_convexHull ℝ _).sum_mem
    · intro i _
      cases i using Fin.cases
      · exact sub_nonneg.mpr hx.2
      · exact hx.1 _
    · simp [Fin.sum_univ_succ, simplexBarycentric]
    · intro i _
      apply subset_convexHull
      cases i using Fin.cases
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ (mem_range_self _)
  · apply convexHull_min _ (AmbientSimplexStokes.simplex_convex k)
    rintro x (rfl | ⟨i, rfl⟩)
    · simp [simplexSet]
    · simp [simplexSet, frame, Pi.single_apply]
      intro j; split <;> norm_num

def coord (k : ℕ) : Euclidean k ≃L[ℝ] E k :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).symm

lemma coord_frame (i : Fin k) : coord k (frame k i) = EuclideanSpace.basisFun (Fin k) ℝ i := by
  ext j
  simp [coord, frame, EuclideanSpace.basisFun_apply, PiLp.single_apply]

lemma coord_image (k : ℕ) : coord k '' simplexSet k = parameterSimplex k := by
  rw [simplex_hull]
  change (coord k).toLinearEquiv.toLinearMap '' _ = _
  rw [LinearMap.image_convexHull, image_insert_eq, map_zero, ← range_comp]
  have e : (coord k).toLinearEquiv.toLinearMap ∘ frame k = EuclideanSpace.basisFun (Fin k) ℝ :=
    funext coord_frame
  rw [e]; rfl

lemma apply_all (v : Fin (k+1) → E N) (α : TestForm (⊤ : Opens (E N)) k) :
    orderedSimplex v α = ∫ x in simplexSet k, α (F v x) (simplexEdges v) := by
  by_cases h : LinearIndependent ℝ (simplexEdges v)
  · rw [orderedSimplex_apply v h, euclideanVolume, ← (PiLp.volume_preserving_toLp (Fin k)).map_eq]
    change (∫ t in parameterSimplex k, α (simplexParam v t) (simplexEdges v)
      ∂Measure.map (coord k) volume) = _
    erw [(coord k).toHomeomorph.measurableEmbedding.setIntegral_map, ← coord_image,
      preimage_image_eq _ (coord k).injective]
    simp_rw [F, L_apply]
    rfl
  · rw [orderedSimplex_degenerate v h]
    have e (x : E N) : α x (simplexEdges v) = 0 :=
      (α x).toAlternatingMap.map_linearDependent _ h
    simp [e]

set_option maxHeartbeats 1000000 in
theorem boundary : SimplexStokesSpec.boundary := by
  intro N k v α
  let β : CoordinateForm (k+1) k := fun x => (α (F v x)).compContinuousLinearMap (L v)
  have hf : ContDiff ℝ 2 (F v) := contDiff_const.add (L v).contDiff
  have hb : ContDiff ℝ 1 β :=
    (ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin k) (F := ℝ)
      (L v)).contDiff.comp ((α.contDiff.of_le (by simp)).comp (hf.of_le (by norm_num)))
  have hs := (AmbientSimplexStokes.stokes k β (fun x =>
    ⟨univ, isOpen_univ, mem_univ _, β, hb.contDiffOn, fun _ _ => rfl⟩)).2.2
  rw [apply_all]
  refine Eq.trans ?_ (hs.trans ?_)
  · apply setIntegral_congr_fun (AmbientSimplexStokes.simplex_isCompact _).measurableSet
    intro x hx
    have hd (y : Euclidean (k+1)) : fderiv ℝ (F v) y = L v :=
      ((L v).hasFDerivAt.const_add (v 0)).fderiv
    have he := extDeriv_pullback (n := k) (ω := ⇑α) (f := F v) (x := x)
      (α.contDiff.differentiable (by simp) _) hf.contDiffAt (by simp)
    simp_rw [hd] at he
    have hframe : L v ∘ frame (k+1) = simplexEdges v := funext (L_frame v)
    unfold AmbientSimplexData.bulkCoefficient extDerivWithin
    rw [fderivWithin_eq_fderiv (AmbientSimplexStokes.simplex_uniqueDiffOn _ x hx)
      (hb.differentiable (by simp) x)]
    change _ = extDeriv β x (frame (k+1))
    erw [he]
    refine Eq.trans (congrArg (fun a : Covector N (↑k+1) => a (simplexEdges v))
      (formD_apply α (F v x))) ?_
    exact congrArg (extDeriv (n := k) α (F v x)) hframe.symm
  · apply Finset.sum_congr rfl
    intro j _
    rw [apply_all]
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    unfold faceCoefficient β
    rw [face_eq]
    exact congrArg (α (F (j.removeNth v) x)) (face_edges v j x)


abbrev basis (k : ℕ) := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis

lemma factor (v : Fin (k+1) → E N) (h : LinearIndependent ℝ (simplexEdges v)) :
    ∃ (f : E k →ᵃⁱ[ℝ] E N) (B : E k ≃L[ℝ] E k),
      f 0 = v 0 ∧ ∀ i, f.linearIsometry (B (basis k i)) = simplexEdges v i := by
  let A := (basis k).constr ℝ (simplexEdges v)
  let e := LinearEquiv.ofInjective A ((basis k).injective_constr_of_linearIndependent (R₂ := ℝ) h)
  have hr : Module.finrank ℝ A.range = k :=
    e.finrank_eq.symm.trans finrank_euclideanSpace_fin
  let u := ((stdOrthonormalBasis ℝ A.range).reindex (finCongr hr)).repr
  let g := A.range.subtypeₗᵢ.comp u.symm.toLinearIsometry
  let f := (AffineIsometryEquiv.vaddConst ℝ (v 0)).toAffineIsometry.comp g.toAffineIsometry
  refine ⟨f, (e.trans u.toLinearEquiv).toContinuousLinearEquiv, ?_, ?_⟩
  · change g 0 + v 0 = _
    rw [map_zero, zero_add]
  · intro i
    change (u.symm (u (e (basis k i)))).val = _
    rw [u.symm_apply_apply]
    exact (basis k).constr_basis ℝ _ _

lemma plane (f : E k →ᵃⁱ[ℝ] E N) (P : Set (E k)) (g : E N → ℝ) :
    (∫ x in f '' P, g x ∂H k) = ∫ y in P, g (f y) := by
  have he : (H (k : ℝ)).restrict (f '' P) = (planeVolume f).restrict (f '' P) := by
    apply Measure.ext
    intro s hs
    rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
    exact H_eq_planeVolume f _ (inter_subset_right.trans (image_subset_range _ _))
  rw [he, planeVolume, f.isometry.isClosedEmbedding.setIntegral_map,
    preimage_image_eq _ f.injective]

lemma geom (v : Fin (k+1) → E N) (f : E k →ᵃⁱ[ℝ] E N) (B : E k ≃L[ℝ] E k)
    (h0 : f 0 = v 0) (h : ∀ i, f.linearIsometry (B (basis k i)) = simplexEdges v i) :
    FullPolytope (B '' parameterSimplex k) ∧
    f '' (B '' parameterSimplex k) = convexHull ℝ (range v) ∧
    ∀ t, f (B t) = simplexParam v t := by
  have hb : B '' parameterSimplex k =
      convexHull ℝ (insert 0 (range (fun i => B (basis k i)))) := by
    change B.toLinearEquiv.toLinearMap '' convexHull ℝ (insert 0 (range (basis k))) = _
    rw [LinearMap.image_convexHull, image_insert_eq, map_zero, ← range_comp]
    rfl
  refine ⟨⟨⟨_, (finite_range _).insert 0, hb⟩, ?_⟩, ?_, ?_⟩
  · rw [← coord_image, image_image]
    let e := ((coord k).trans B).toHomeomorph
    change (interior (e '' simplexSet k)).Nonempty
    rw [← e.image_interior]
    exact (AmbientSimplexStokes.simplex_interior_nonempty k).image _
  · rw [hb]
    change f.toAffineMap '' _ = _
    rw [AffineMap.image_convexHull, image_insert_eq, ← range_comp]
    have e (i : Fin k) : f (B (basis k i)) = v i.succ := by
      have a : f (B (basis k i)) = f.linearIsometry (B (basis k i)) + v 0 := by
        simpa [h0] using f.map_vadd 0 (B (basis k i))
      rw [a, h, simplexEdges, sub_add_cancel]
    change convexHull ℝ (insert (f 0) (range (fun i => f (B (basis k i))))) = _
    simp_rw [h0, e]
    congr 1
    ext x
    constructor
    · rintro (rfl | ⟨i, rfl⟩)
      · exact mem_range_self _
      · exact mem_range_self _
    · rintro ⟨i, rfl⟩
      cases i using Fin.cases
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ (mem_range_self _)
  · intro t
    have a : f (B t) = f.linearIsometry (B t) + v 0 := by
      simpa [h0] using f.map_vadd 0 (B t)
    have b : (∑ i, t i • basis k i) = t := (EuclideanSpace.basisFun (Fin k) ℝ).sum_repr t
    rw [a, add_comm]
    conv_lhs => rw [← b]
    simp only [map_sum, map_smul, h, simplexParam]

lemma alt_det (a : Covector N k) (f : E k →ᵃⁱ[ℝ] E N) (B : E k ≃L[ℝ] E k) :
    a (fun i => f.linearIsometry (B (basis k i))) =
      B.toContinuousLinearMap.det * a (fun i => f.linearIsometry (basis k i)) := by
  let c : E k [⋀^Fin k]→ₗ[ℝ] ℝ :=
    a.toAlternatingMap.compLinearMap f.linearIsometry.toLinearMap
  change c (B.toLinearEquiv.toLinearMap ∘ basis k) =
    LinearMap.det B.toLinearEquiv.toLinearMap * c (basis k)
  conv_lhs => rw [c.eq_smul_basis_det (basis k)]
  rw [smul_apply, Module.Basis.det_comp, Module.Basis.det_self, mul_one,
    smul_eq_mul, mul_comm]

set_option maxHeartbeats 1000000 in
theorem identification : SimplexStokesSpec.identification := by
  intro N k v hv
  obtain ⟨f, B, h0, h⟩ := factor v hv
  obtain ⟨hp, hi, he⟩ := geom v f B h0 h
  refine ⟨f, _, hp, hi, ?_⟩
  let d := B.toContinuousLinearMap.det
  let G := fun (α : TestForm (⊤ : Opens (E N)) k) (x : E N) =>
    α x (fun i => f.linearIsometry (basis k i))
  have hs : MeasurableSet (parameterSimplex k) :=
    ((Set.finite_range (EuclideanSpace.basisFun (Fin k) ℝ)).insert 0).isCompact_convexHull ℝ
      |>.measurableSet
  have ep (α : TestForm (⊤ : Opens (E N)) k) :
      polytopeCurrent f (B '' parameterSimplex k) α =
        ∫ t in parameterSimplex k, |d| * G α (simplexParam v t) := by
    rw [polytopeCurrent_apply f _ hp, plane]
    have hd : ∀ t ∈ parameterSimplex k, HasFDerivWithinAt B B.toContinuousLinearMap
        (parameterSimplex k) t := fun t _ => B.hasFDerivAt.hasFDerivWithinAt
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs hd B.injective.injOn]
    simp_rw [he]
    rfl
  have eo (α : TestForm (⊤ : Opens (E N)) k) :
      orderedSimplex v α = ∫ t in parameterSimplex k, d * G α (simplexParam v t) := by
    rw [orderedSimplex_apply v hv]
    apply integral_congr_ae
    filter_upwards with t
    have e := alt_det (α (simplexParam v t)) f B
    exact (congrArg (α (simplexParam v t)) (funext h).symm).trans e
  rcases le_total 0 d with hd | hd
  · left
    apply ContinuousLinearMap.ext
    intro α
    rw [eo, ep, abs_of_nonneg hd]
  · right
    apply ContinuousLinearMap.ext
    intro α
    rw [neg_apply, eo, ep, abs_of_nonpos hd]
    simp_rw [neg_mul, integral_neg, neg_neg]

private lemma transport_boundary {U : Opens (E N)} {i j m : ℤ} (h : i = j)
    (g : i+1 = m) (u : j+1 = m) (T : Current U m) (α : TestForm U j) :
    (h ▸ T.comp (Eq.mp (congrArg (fun r => TestForm U i →L[ℝ] TestForm U r) g)
      (formD U i)) : Current U j) α =
      T ((Eq.mp (congrArg (fun r => TestForm U j →L[ℝ] TestForm U r) u) (formD U j)) α) := by
  subst j m
  rfl

theorem boundary_current (v : Fin (k+2) → E N) :
    (add_sub_cancel_right (k : ℤ) 1 ▸ currentBoundary (m := (k : ℤ)+1)
      (orderedSimplex v) : Current (⊤ : Opens (E N)) k) =
      ∑ i : Fin (k+2), (-1 : ℤ) ^ i.val • orderedSimplex (i.removeNth v) := by
  apply ContinuousLinearMap.ext
  intro α
  refine (transport_boundary (add_sub_cancel_right (k : ℤ) 1)
    (sub_add_cancel _ _) rfl (orderedSimplex v) α).trans ?_
  refine (boundary v α).trans ?_
  simp [ContinuousLinearMap.sum_apply, zsmul_eq_mul]

end A056.SimplexStokes
