import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PTCollapse_Closed
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Tube
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MO
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_BordismGroup
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeEmbedding
import Batteries.Tactic.OpenPrivate

/-! Closed-manifold collapse, comparison of choices, and normal stabilization. -/

namespace JointGeometry.PTCollapse.Closed

open JointGeometry.PTCollapse.Specs JointGeometry.Smooth JointGeometry.UniversalBundle JointGeometry.Spectra.Specs
open JointGeometry.MO.Specs _root_.Specs.JointGeometry.GEO13_Tube
open SmoothManifolds.ModelData (Euclidean)
open SmoothManifolds.EuclideanTubularData (NormalTotal normalAddition)
open SmoothManifolds.EuclideanTubular (isCompl_dotOrthogonal)
open Matrix Set Topology CategoryTheory Limits
open scoped unitInterval

noncomputable section

variable {d n : ℕ} {E : Embedded d n}

private def tube (E : Embedded d n) : UniformTube E.manifold E.ambient :=
  (JointGeometry.Tube.uniformTube E.manifold E.compact E.ambient E.standard E.embedding).some

private def projectorMatrix (E : Embedded d n) (x : E.carrier) :
    Matrix (Fin (d + n)) (Fin (d + n)) ℝ :=
  LinearMap.toMatrix' ((tube E).projector x).toLinearMap

private theorem projectorMatrix_mulVec (x : E.carrier) (v : Euclidean (d + n)) :
    projectorMatrix E x *ᵥ v = (tube E).projector x v := by
  change (projectorMatrix E x).toLin' v = _
  simp [projectorMatrix]

private theorem projectorMatrix_symm (x : E.carrier) :
    (projectorMatrix E x)ᵀ = projectorMatrix E x := by
  let T := ambientTangent E.manifold Subtype.val x
  let N := normalFiber E.manifold Subtype.val x
  let H := T.prodEquivOfIsCompl N (isCompl_dotOrthogonal T)
  let P := (tube E).projector x
  have hsplit (v : Euclidean (d + n)) :
      v = (H.symm v).1.val + (H.symm v).2.val :=
    (H.apply_symm_apply v).symm
  have hPv (v : Euclidean (d + n)) : P v = (H.symm v).2.val := by
    calc
      P v = P ((H.symm v).1.val + (H.symm v).2.val) := congrArg P (hsplit v)
      _ = (H.symm v).2.val := by
        rw [map_add, (tube E).isProjector.2.1 x _ (H.symm v).1.property,
          (tube E).isProjector.2.2.1 x _ (H.symm v).2.property, zero_add]
  have hpair (v w : Euclidean (d + n)) : P v ⬝ᵥ w = v ⬝ᵥ P w := by
    have hx : (H.symm v).2.val ⬝ᵥ (H.symm w).1.val = 0 :=
      (H.symm v).2.property _ (H.symm w).1.property
    have hy : (H.symm v).1.val ⬝ᵥ (H.symm w).2.val = 0 := by
      rw [dotProduct_comm]
      exact (H.symm w).2.property _ (H.symm v).1.property
    rw [hPv v, hPv w]
    calc
      _ = (H.symm v).2.val ⬝ᵥ (H.symm w).2.val := by
        conv_lhs => rw [hsplit w]
        rw [dotProduct_add, hx, zero_add]
      _ = _ := by
        conv_rhs => rw [hsplit v]
        rw [add_dotProduct, hy, zero_add]
  ext i j
  have h := hpair (Pi.single i 1) (Pi.single j 1)
  simpa [projectorMatrix, LinearMap.toMatrix'_apply, Matrix.transpose_apply,
    dotProduct_single, single_dotProduct] using h

private theorem projectorMatrix_idempotent (x : E.carrier) :
    projectorMatrix E x * projectorMatrix E x = projectorMatrix E x := by
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul]
  apply LinearMap.ext
  intro v
  funext i
  change (projectorMatrix E x *ᵥ (projectorMatrix E x *ᵥ v)) i =
    (projectorMatrix E x *ᵥ v) i
  simp only [projectorMatrix_mulVec]
  exact congrFun ((tube E).isProjector.2.2.1 x _ ((tube E).isProjector.1 x v)) i

private theorem projectorMatrix_trace (x : E.carrier) :
    (projectorMatrix E x).trace = (n : ℝ) := by
  have he : (projectorMatrix E x).toLin' = ((tube E).projector x).toLinearMap := by
    simp [projectorMatrix]
  have h : IsIdempotentElem (projectorMatrix E x).toLin' := by
    change (projectorMatrix E x).toLin' ∘ₗ (projectorMatrix E x).toLin' = _
    rw [← Matrix.toLin'_mul, projectorMatrix_idempotent]
  have ht := ((LinearMap.isProj_range_iff_isIdempotentElem _).2 h).trace (R := ℝ)
  rw [Matrix.trace_toLin'_eq, he, (tube E).projectorRank, Nat.add_sub_cancel_left] at ht
  exact ht

private def gauss (E : Embedded d n) : GaussMap E where
  toContinuousMap := ⟨fun x => ⟨projectorMatrix E x,
    projectorMatrix_symm x, projectorMatrix_idempotent x, projectorMatrix_trace x⟩, by
      apply Continuous.subtype_mk
      apply continuous_matrix
      intro i j
      simp only [projectorMatrix, LinearMap.toMatrix'_apply]
      exact (continuous_apply i).comp (continuous_iff_continuousAt.mpr
        fun x => ((tube E).isProjector.2.2.2 (Pi.single j 1) x).1)⟩
  plane_eq := by
    intro x
    ext v
    rw [JointGeometry.UniversalBundle.memPlane]
    change projectorMatrix E x *ᵥ v = v ↔ _
    rw [projectorMatrix_mulVec]
    exact ⟨fun he => he ▸ (tube E).isProjector.1 x v, (tube E).isProjector.2.2.1 x v⟩

theorem gaussMapExists : Specs.gaussMapExistsType :=
  fun E => ⟨gauss E⟩

private theorem coordinate_sq_le {q : ℕ} (v : Euclidean q) (i : Fin q) :
    (v i)^2 ≤ squaredLength v :=
  Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)

private theorem abs_coordinate_le {q : ℕ} {v : Euclidean q} {r : ℝ}
    (hr : 0 ≤ r) (hv : squaredLength v ≤ r^2) (i : Fin q) : |v i| ≤ r := by
  apply (sq_le_sq₀ (abs_nonneg _) hr).mp
  rw [sq_abs]
  exact (coordinate_sq_le v i).trans hv

theorem placementExists : Specs.placementExistsType := by
  intro d n E
  let U := tube E
  obtain ⟨R, hR⟩ := E.compact.isBounded.subset_closedBall (0 : Euclidean (d + n))
  let r := U.radius / 2
  let L := max R 0 + r + 1
  have hr : 0 < r := half_pos U.positive
  refine ⟨⟨U, r, hr, half_lt_self U.positive, L, by dsimp [L]; positivity, ?_⟩⟩
  intro z hz i
  have hnorm : ‖z.val.1.val‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hR z.val.1.property
  have hx : |z.val.1.val i| ≤ R :=
    (Real.norm_eq_abs _ ▸ norm_le_pi_norm z.val.1.val i).trans hnorm
  change |z.val.1.val i + z.val.2 i| < L
  have hv := abs_coordinate_le hr.le hz i
  have hle := abs_add_le (z.val.1.val i) (z.val.2 i)
  dsimp [L]
  linarith [le_max_left R 0]

private abbrev ClosedDisk (E : Embedded d n) (r : ℝ) :=
  {z : NormalTotal E.manifold Subtype.val // squaredLength z.val.2 ≤ r^2}

private theorem continuous_squaredLength {q : ℕ} : Continuous (squaredLength (ι := Fin q)) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2

private theorem closedDisk_compact (G : GaussMap E) {r : ℝ} (hr : 0 ≤ r) :
    CompactSpace (ClosedDisk E r) := by
  let : CompactSpace E.carrier := isCompact_iff_compactSpace.mp E.compact
  let S : Set (E.carrier × Euclidean (d + n)) :=
    {z | (G.toContinuousMap z.1).val *ᵥ z.2 = z.2} ∩
    {z | squaredLength z.2 ≤ r^2}
  have hS : IsClosed S := by
    apply IsClosed.inter
    · exact isClosed_eq ((continuous_subtype_val.comp
        (G.toContinuousMap.continuous.comp continuous_fst)).matrix_mulVec continuous_snd)
        continuous_snd
    · exact isClosed_le (continuous_squaredLength.comp continuous_snd) continuous_const
  have hsub : S ⊆ univ ×ˢ Metric.closedBall (0 : Euclidean (d + n)) r := by
    intro z hz
    refine ⟨mem_univ _, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr]
    exact fun i => (Real.norm_eq_abs _).symm ▸ abs_coordinate_le hr hz.2 i
  have hc : IsCompact S := (isCompact_univ.prod (isCompact_closedBall _ _)).of_isClosed_subset hS hsub
  let : CompactSpace S := isCompact_iff_compactSpace.mp hc
  let p (z : S) : ClosedDisk E r :=
    ⟨⟨z.val, by
      change z.val.2 ∈ JointGeometry.Smooth.normalFiber E.manifold Subtype.val z.val.1
      rw [← G.plane_eq, JointGeometry.UniversalBundle.memPlane]
      exact z.property.1⟩, z.property.2⟩
  have hp : Continuous p := (continuous_subtype_val.subtype_mk _).subtype_mk _
  have hsurj : Function.Surjective p := by
    intro z
    refine ⟨⟨z.val.val, ?_, z.property⟩, rfl⟩
    change (G.toContinuousMap z.val.val.1).val *ᵥ z.val.val.2 = z.val.val.2
    rw [← JointGeometry.UniversalBundle.memPlane, G.plane_eq]
    exact z.val.property
  refine ⟨?_⟩
  rw [← hsurj.range_eq]
  exact isCompact_range hp

/-- Extend a map on a compact embedded disk by the basepoint off its interior. -/
private theorem extend_from_closed_disk
    {D X Y : Type} [TopologicalSpace D] [CompactSpace D]
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    (j : C(D, X)) (hj : Function.Injective j)
    (s : Set X) (hs : IsOpen s) (hss : s ⊆ range j) (b : C(D, Y)) (y : Y)
    (hb : ∀ z, j z ∉ s → b z = y) :
    ∃ f : C(X, Y), (∀ z, f (j z) = b z) ∧ (∀ x ∉ s, f x = y) := by
  classical
  let h := (j.continuous.isClosedEmbedding hj).isEmbedding.toHomeomorph
  let p : X → Y := fun x => if hx : x ∈ range j then b (h.symm ⟨x, hx⟩) else y
  have hp (z : D) : p (j z) = b z := by
    change (if hx : j z ∈ range j then b (h.symm ⟨j z, hx⟩) else y) = _
    rw [dite_eq_left (mem_range_self z)]
    exact congrArg b (h.symm_apply_apply z)
  have hpy (x : X) (hx : x ∉ s) : p x = y := by
    by_cases hx' : x ∈ range j
    · obtain ⟨z, rfl⟩ := hx'
      exact (hp z).trans (hb z hx)
    · exact dite_eq_right hx'
  have hjc : IsClosed (range j) := isCompact_range j.continuous |>.isClosed
  have hpc : ContinuousOn p (range j) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (b.continuous.comp h.symm.continuous).congr fun x => by
      change b (h.symm x) = p x.val
      symm
      unfold p
      rw [dite_eq_left x.property]
  have hp' : Continuous p := by
    let : DecidablePred (· ∈ range j) := Classical.decPred _
    have hpw : (range j).piecewise p (fun _ => y) = p := by
      funext x
      by_cases hx : x ∈ range j
      · simp [Set.piecewise, hx]
      · rw [Set.piecewise_eq_of_notMem _ _ _ hx]
        symm
        unfold p
        rw [dite_eq_right hx]
    rw [← hpw]
    apply continuous_piecewise
    · intro x hx
      apply hpy
      rw [frontier, hjc.closure_eq] at hx
      intro hxs
      exact hx.2 (interior_maximal hss hs hxs)
    · rwa [hjc.closure_eq]
    · exact continuousOn_const
  exact ⟨⟨p, hp'⟩, hp, hpy⟩

private theorem squaredLength_eq_dotProduct {q : ℕ} (v : Euclidean q) :
    squaredLength v = v ⬝ᵥ v := by simp [squaredLength, dotProduct, pow_two]

private theorem normalMap_transpose_mulVec {N : ℕ} {G : GaussMap E} (A : NormalMap G N)
    (z : NormalTotal E.manifold Subtype.val) :
    (A.matrix z.val.1)ᵀ *ᵥ (A.matrix z.val.1 *ᵥ z.val.2) = z.val.2 := by
  rw [Matrix.mulVec_mulVec, A.initial]
  apply (JointGeometry.UniversalBundle.memPlane _ _).mp
  rw [G.plane_eq]
  exact z.property

private theorem normalMap_length {N : ℕ} {G : GaussMap E} (A : NormalMap G N)
    (z : NormalTotal E.manifold Subtype.val) :
    squaredLength (A.matrix z.val.1 *ᵥ z.val.2) = squaredLength z.val.2 := by
  rw [squaredLength_eq_dotProduct, squaredLength_eq_dotProduct,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, normalMap_transpose_mulVec A]

private def normalizedDisk {N : ℕ} {G : GaussMap E} (A : NormalMap G N) {r : ℝ}
    (hr : 0 < r) (z : ClosedDisk E r) : Disk n (Fin N) :=
  ⟨⟨(A.classifying z.val.val.1, r⁻¹ • (A.matrix z.val.val.1 *ᵥ z.val.val.2)), by
      change (A.classifying z.val.val.1).val *ᵥ
        (r⁻¹ • (A.matrix z.val.val.1 *ᵥ z.val.val.2)) =
        r⁻¹ • (A.matrix z.val.val.1 *ᵥ z.val.val.2)
      rw [Matrix.mulVec_smul, ← A.final, ← Matrix.mulVec_mulVec,
        normalMap_transpose_mulVec A z.val]⟩, by
    change squaredLength (r⁻¹ • (A.matrix z.val.val.1 *ᵥ z.val.val.2)) ≤ 1
    rw [squaredLength_smul, normalMap_length A z.val]
    calc
      r⁻¹ ^ 2 * squaredLength z.val.val.2 ≤ r⁻¹ ^ 2 * r ^ 2 :=
        mul_le_mul_of_nonneg_left z.property (sq_nonneg _)
      _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hr.ne', one_pow]⟩

private theorem continuous_normalizedDisk {N : ℕ} {G : GaussMap E} (A : NormalMap G N)
    {r : ℝ} (hr : 0 < r) : Continuous (normalizedDisk A hr) := by
  have hc : Continuous (fun z : ClosedDisk E r => z.val.val.1) :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hv : Continuous (fun z : ClosedDisk E r => z.val.val.2) :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact (A.classifying.continuous.comp hc).prodMk
    ((show Continuous (fun _ : ClosedDisk E r => r⁻¹) from continuous_const).smul
      ((A.matrix.continuous.comp hc).matrix_mulVec hv))

private theorem normalizedDisk_onSphere {N : ℕ} {G : GaussMap E} (A : NormalMap G N)
    {r : ℝ} (hr : 0 < r) (z : ClosedDisk E r) (hz : squaredLength z.val.val.2 = r^2) :
    onSphere (normalizedDisk A hr z) := by
  change squaredLength (r⁻¹ • (A.matrix z.val.val.1 *ᵥ z.val.val.2)) = 1
  rw [squaredLength_smul, normalMap_length A z.val, hz, ← mul_pow,
    inv_mul_cancel₀ hr.ne', one_pow]

private theorem continuous_finiteDiskClass (n N : ℕ) :
    Continuous (fun p : Disk n (Fin N) => diskClass onSphere p) :=
  continuous_quot_mk.comp continuous_inr

private theorem universalDiskClass_boundary {N : ℕ} {p : Disk n (Fin N)}
    (hp : onSphere p) :
    finiteToUniversalThom n N (diskClass onSphere p) = (thomStage n).point := by
  have he : diskClass onSphere p = basepoint onSphere := Quot.sound ⟨hp, trivial⟩
  rw [he]
  rfl

private theorem normalDisk_eq {q : ℕ} {Q : Set (Euclidean q)} (S : Manifold d .euclidean Q)
    (r : ℝ) (z : NormalTotal S Subtype.val) :
    z ∈ normalDisk S r ↔ squaredLength z.val.2 < r^2 := by
  change z.val.2 ⬝ᵥ z.val.2 < r^2 ↔ _
  rw [squaredLength_eq_dotProduct]

private theorem closedDisk_mem_tube (U : Placement E) (z : ClosedDisk E U.radius) :
    z.val ∈ normalDisk E.manifold U.tube.radius := by
  change z.val.val.2 ⬝ᵥ z.val.val.2 < U.tube.radius ^ 2
  rw [← squaredLength_eq_dotProduct]
  exact z.property.trans_lt ((sq_lt_sq₀ U.radius_pos.le U.tube.positive.le).mpr U.radius_lt)

private def diskAddition (U : Placement E) : C(ClosedDisk E U.radius, Euclidean (d + n)) where
  toFun z := normalAddition E.manifold Subtype.val z.val
  continuous_toFun :=
    (continuous_subtype_val.comp (continuous_fst.comp
      (continuous_subtype_val.comp continuous_subtype_val))).add
      (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))

private theorem diskAddition_injective (U : Placement E) :
    Function.Injective (diskAddition U) := by
  intro z w he
  apply Subtype.val_injective
  have h'' : U.tube.addition ⟨z.val, closedDisk_mem_tube U z⟩ =
      U.tube.addition ⟨w.val, closedDisk_mem_tube U w⟩ :=
    Subtype.ext (by
      rw [U.tube.addition_eq, U.tube.addition_eq]
      exact he)
  exact congrArg (fun a : normalDisk E.manifold U.tube.radius => a.val) (U.tube.addition.injective h'')

private def innerImage (U : Placement E) : Set (Euclidean (d + n)) :=
  {x | ∃ z : NormalTotal E.manifold Subtype.val,
    squaredLength z.val.2 < U.radius ^ 2 ∧ x = normalAddition E.manifold Subtype.val z}

private theorem innerImage_open (U : Placement E) : IsOpen (innerImage U) := by
  let D : Set (normalDisk E.manifold U.tube.radius) :=
    {z | squaredLength z.val.val.2 < U.radius ^ 2}
  have hd : IsOpen D := isOpen_lt
    (continuous_squaredLength.comp (continuous_snd.comp
      (continuous_subtype_val.comp continuous_subtype_val))) continuous_const
  have h : IsOpenMap (fun z => (U.tube.addition z).val) :=
    U.tube.openNeighborhood.isOpenMap_subtype_val.comp U.tube.addition.isOpenMap
  convert h D hd using 1
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    let w : ClosedDisk E U.radius := ⟨z, hz.le⟩
    let w' : normalDisk E.manifold U.tube.radius := ⟨z, closedDisk_mem_tube U w⟩
    exact ⟨w', hz, U.tube.addition_eq w'⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z.val, hz, U.tube.addition_eq z⟩

private theorem collapseAmbient {N : ℕ} {G : GaussMap E}
    (U : Placement E) (A : NormalMap G N) :
    ∃ c : C(Euclidean (d + n), thomStage n),
      (∀ z : ClosedDisk E U.radius, c (diskAddition U z) =
        finiteToUniversalThom n N (diskClass onSphere (normalizedDisk A U.radius_pos z))) ∧
      ∀ x ∉ innerImage U, c x = (thomStage n).point := by
  let := closedDisk_compact G U.radius_pos.le
  let b : C(ClosedDisk E U.radius, thomStage n) :=
    ⟨_, ((JointGeometry.UniversalBundle.continuousThomInclusion n N).2.comp
       (continuous_finiteDiskClass n N)).comp (continuous_normalizedDisk A U.radius_pos)⟩
  refine extend_from_closed_disk (diskAddition U) (diskAddition_injective U)
    (innerImage U) (innerImage_open U) ?_ b (thomStage n).point ?_
  · rintro x ⟨z, hz, rfl⟩
    exact ⟨⟨z, hz.le⟩, rfl⟩
  · intro z hz
    apply universalDiskClass_boundary
    apply normalizedDisk_onSphere
    refine z.property.antisymm (le_of_not_gt ?_)
    exact fun h => hz ⟨z.val, h, rfl⟩

private theorem continuous_cubePoint {q : ℕ} (L : ℝ) :
    Continuous (cubePoint (q := q) L) := by
  unfold cubePoint
  fun_prop

private theorem cubePoint_boundary {q : ℕ} {L : ℝ} (hL : 0 < L)
    {x : Fin q → I} (hx : x ∈ Cube.boundary (Fin q)) :
    ∃ i, |cubePoint L x i| = L := by
  obtain ⟨i, hi | hi⟩ := hx
  · exact ⟨i, by rw [cubePoint, hi]; simp [abs_of_pos hL]⟩
  · exact ⟨i, by rw [cubePoint, hi]; norm_num [abs_of_pos hL]⟩

theorem collapseExists : Specs.collapseExistsType := by
  intro d n E G U N A
  obtain ⟨c, hc, hbase⟩ := collapseAmbient U A
  let f : CubicalLoop (d + n) (thomStage n) :=
    ⟨c.comp ⟨cubePoint U.extent, continuous_cubePoint _⟩, by
      intro x hx
      apply hbase
      rintro ⟨z, hz, he⟩
      obtain ⟨i, hi⟩ := cubePoint_boundary U.extent_pos hx
      have ht := U.inside z hz.le i
      change cubePoint U.extent x = _ at he
      rw [← he, hi] at ht
      exact (lt_irrefl _ ht)⟩
  refine ⟨f, ?_, ?_⟩
  · intro x z hz he
    let w : ClosedDisk E U.radius := ⟨z, hz⟩
    refine ⟨normalizedDisk A U.radius_pos w, rfl, rfl, ?_⟩
    change c (cubePoint U.extent x) = _
    rw [he]
    exact hc w
  · intro x hx
    exact hbase _ hx

private def inclusionNormalMap (G : GaussMap E) : NormalMap G (d + n) where
  classifying := G.toContinuousMap
  matrix := ⟨fun x => (G.toContinuousMap x).val,
    continuous_subtype_val.comp G.toContinuousMap.continuous⟩
  initial x := by
    change (G.toContinuousMap x).valᵀ * (G.toContinuousMap x).val = _
    rw [(G.toContinuousMap x).property.1, (G.toContinuousMap x).property.2.1]
  final x := by
    change (G.toContinuousMap x).val * (G.toContinuousMap x).valᵀ = _
    rw [(G.toContinuousMap x).property.1, (G.toContinuousMap x).property.2.1]

theorem gaussCollapseExists : Specs.gaussCollapseExistsType := by
  intro d n E
  obtain ⟨G⟩ := gaussMapExists E
  obtain ⟨U⟩ := placementExists E
  obtain ⟨f, hf⟩ := collapseExists U (inclusionNormalMap G)
  exact ⟨f, G, U, inclusionNormalMap G, fun _ => ⟨rfl, rfl⟩, hf⟩

private def scaleNormal (r : ℝ) (z : NormalTotal E.manifold Subtype.val) :
    NormalTotal E.manifold Subtype.val :=
  ⟨(z.val.1, r • z.val.2), (normalFiber E.manifold Subtype.val z.val.1).smul_mem r z.property⟩

private theorem scaleNormal_comp (a b : ℝ) (z : NormalTotal E.manifold Subtype.val) :
    scaleNormal a (scaleNormal b z) = scaleNormal (a * b) z := by
  apply Subtype.ext
  exact Prod.ext rfl (smul_smul _ _ _)

private theorem scaleNormal_one (z : NormalTotal E.manifold Subtype.val) : scaleNormal 1 z = z :=
  Subtype.ext (Prod.ext rfl (one_smul _ _))

private theorem scaleNormal_length (r : ℝ) (z : NormalTotal E.manifold Subtype.val) :
    squaredLength (scaleNormal r z).val.2 = r^2 * squaredLength z.val.2 :=
  squaredLength_smul r z.val.2

private theorem scaleNormal_lt {r : ℝ} (hr : 0 < r)
    (z : NormalTotal E.manifold Subtype.val) :
    squaredLength (scaleNormal r z).val.2 < r^2 ↔ squaredLength z.val.2 < 1 := by
  rw [scaleNormal_length]
  simpa only [mul_one] using (mul_lt_mul_iff_right₀ (sq_pos_of_pos hr) :
    r^2 * squaredLength z.val.2 < r^2 * 1 ↔ squaredLength z.val.2 < 1)

private theorem scaleNormal_le {r : ℝ} (hr : 0 < r)
    (z : NormalTotal E.manifold Subtype.val) :
    squaredLength (scaleNormal r z).val.2 ≤ r^2 ↔ squaredLength z.val.2 ≤ 1 := by
  rw [scaleNormal_length]
  simpa only [mul_one] using (mul_le_mul_iff_right₀ (sq_pos_of_pos hr) :
    r^2 * squaredLength z.val.2 ≤ r^2 * 1 ↔ squaredLength z.val.2 ≤ 1)

private theorem scaleNormal_surj {r : ℝ} (hr : 0 < r) :
    Function.Surjective (scaleNormal (E := E) r) := by
  intro z
  exact ⟨scaleNormal r⁻¹ z, by rw [scaleNormal_comp, mul_inv_cancel₀ hr.ne', scaleNormal_one]⟩

private def movingAddition (r : C(I, ℝ)) :
    C(I × ClosedDisk E 1, I × Euclidean (d + n)) :=
  ⟨fun p => (p.1, normalAddition E.manifold Subtype.val (scaleNormal (r p.1) p.2.val)), by
    apply continuous_fst.prodMk
    change Continuous (fun p : I × ClosedDisk E 1 => p.2.val.val.1.val + r p.1 • p.2.val.val.2)
    exact (continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_snd)))).add
      ((r.continuous.comp continuous_fst).smul (continuous_snd.comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))))⟩

private def movingInterior (E : Embedded d n) (r : C(I, ℝ)) :
    Set (I × Euclidean (d + n)) :=
  {p | ∃ z : NormalTotal E.manifold Subtype.val, squaredLength z.val.2 < (r p.1)^2 ∧
    p.2 = normalAddition E.manifold Subtype.val z}

private theorem movingInterior_open {r : C(I, ℝ)} (hr : ∀ t, 0 < r t)
    (T : UniformTube E.manifold E.ambient) (hrt : ∀ t, r t < T.radius) :
    IsOpen (movingInterior E r) := by
  let j : I × T.neighborhood → I × Euclidean (d + n) := Prod.map id Subtype.val
  have hj : IsOpenMap j := IsOpenMap.id.prodMap T.openNeighborhood.isOpenMap_subtype_val
  let W : Set (I × T.neighborhood) :=
    {p | squaredLength (T.addition.symm p.2).val.val.2 < (r p.1)^2}
  have hW : IsOpen W := by
    apply isOpen_lt _ ((r.continuous.comp continuous_fst).pow 2)
    exact continuous_squaredLength.comp (continuous_snd.comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp (T.addition.symm.continuous.comp continuous_snd))))
  convert hj W hW using 1
  ext p
  constructor
  · rintro ⟨z, hz, he⟩
    have hzT : z ∈ normalDisk E.manifold T.radius :=
      (normalDisk_eq _ _ _).mpr
        (hz.trans ((sq_lt_sq₀ (hr p.1).le T.positive.le).mpr (hrt p.1)))
    let z' : normalDisk E.manifold T.radius := ⟨z, hzT⟩
    refine ⟨(p.1, T.addition z'), ?_, Prod.ext rfl ?_⟩
    · change squaredLength (T.addition.symm (T.addition z')).val.val.2 < (r p.1)^2
      rwa [T.addition.symm_apply_apply]
    · exact (T.addition_eq z').trans he.symm
  · rintro ⟨p, hp, rfl⟩
    refine ⟨(T.addition.symm p.2).val, hp, ?_⟩
    change p.2.val = normalAddition E.manifold Subtype.val (T.addition.symm p.2).val
    rw [← T.addition_eq, T.addition.apply_symm_apply]

private theorem movingAddition_injective {r : C(I, ℝ)} (hr : ∀ t, 0 < r t)
    (T : UniformTube E.manifold E.ambient) (hrt : ∀ t, r t < T.radius) :
    Function.Injective (movingAddition (E := E) r) := by
  rintro ⟨t, z⟩ ⟨s, w⟩ h
  have ht : t = s := congrArg Prod.fst h
  subst s
  have hfit (z : ClosedDisk E 1) : scaleNormal (r t) z.val ∈ normalDisk E.manifold T.radius :=
    (normalDisk_eq _ _ _).mpr (((scaleNormal_le (hr t) z.val).mpr
      (by simpa only [one_pow] using z.property)).trans_lt
        ((sq_lt_sq₀ (hr t).le T.positive.le).mpr (hrt t)))
  have he : T.addition ⟨scaleNormal (r t) z.val, hfit z⟩ =
      T.addition ⟨scaleNormal (r t) w.val, hfit w⟩ := by
    apply Subtype.ext
    rw [T.addition_eq, T.addition_eq]
    exact congrArg Prod.snd h
  have he' := congrArg (fun a : normalDisk E.manifold T.radius => scaleNormal (r t)⁻¹ a.val)
    (T.addition.injective he)
  change scaleNormal (r t)⁻¹ (scaleNormal (r t) z.val) =
    scaleNormal (r t)⁻¹ (scaleNormal (r t) w.val) at he'
  simp only [scaleNormal_comp, inv_mul_cancel₀ (hr t).ne', scaleNormal_one] at he'
  exact Prod.ext rfl (Subtype.ext he')

private theorem movingInterior_subset_range {r : C(I, ℝ)} (hr : ∀ t, 0 < r t) :
    movingInterior E r ⊆ range (movingAddition (E := E) r) := by
  rintro ⟨t, x⟩ ⟨z, hz, rfl⟩
  obtain ⟨w, rfl⟩ := scaleNormal_surj (hr t) z
  have hw : squaredLength w.val.2 ≤ (1 : ℝ)^2 := by
    simpa only [one_pow] using ((scaleNormal_lt (hr t) w).mp hz).le
  exact ⟨(t, ⟨w, hw⟩), rfl⟩

/-- A continuous family of compact normal disks gives simultaneous collapse,
with any family of maps on those disks that sends their spheres to the point. -/
private theorem movingCollapse {Y : Type} [TopologicalSpace Y] (y : Y) (G : GaussMap E)
    {r : C(I, ℝ)} (hr : ∀ t, 0 < r t)
    (T : UniformTube E.manifold E.ambient) (hrt : ∀ t, r t < T.radius)
    (b : C(I × ClosedDisk E 1, Y))
    (hb : ∀ p : I × ClosedDisk E 1, squaredLength p.2.val.val.2 = 1 → b p = y) :
    ∃ F : C(I × Euclidean (d + n), Y),
      (∀ p : I × ClosedDisk E 1, F (movingAddition r p) = b p) ∧
      ∀ p ∉ movingInterior E r, F p = y := by
  let : CompactSpace (ClosedDisk E 1) := closedDisk_compact G zero_le_one
  refine extend_from_closed_disk (movingAddition r) (movingAddition_injective hr T hrt)
    (movingInterior E r) (movingInterior_open hr T hrt) (movingInterior_subset_range hr) b y ?_
  rintro ⟨t, z⟩ hz
  apply hb
  refine (by simpa only [one_pow] using z.property : squaredLength z.val.val.2 ≤ 1).antisymm
    (le_of_not_gt ?_)
  exact fun h => hz ⟨scaleNormal (r t) z.val, (scaleNormal_lt (hr t) z.val).mpr h, rfl⟩

private def diskPayload {N : ℕ} {G : GaussMap E} (A : NormalMap G N) :
    C(ClosedDisk E 1, thomStage n) :=
  ⟨_, ((JointGeometry.UniversalBundle.continuousThomInclusion n N).2.comp
    (continuous_finiteDiskClass n N)).comp (continuous_normalizedDisk A zero_lt_one)⟩

private theorem diskPayload_boundary {N : ℕ} {G : GaussMap E} (A : NormalMap G N)
    (z : ClosedDisk E 1) (hz : squaredLength z.val.val.2 = 1) :
    diskPayload A z = (thomStage n).point :=
  universalDiskClass_boundary (normalizedDisk_onSphere A zero_lt_one z (by simpa using hz))

private theorem collapse_scaled {N : ℕ} {G : GaussMap E} {U : Placement E}
    {A : NormalMap G N} {f : CubicalLoop (d + n) (thomStage n)} (hf : IsCollapse U A f)
    {x : Fin (d + n) → I} (z : ClosedDisk E 1)
    (hx : cubePoint U.extent x =
      normalAddition E.manifold Subtype.val (scaleNormal U.radius z.val)) :
    f x = diskPayload A z := by
  have hlen : squaredLength (scaleNormal U.radius z.val).val.2 ≤ U.radius ^ 2 :=
    (scaleNormal_le U.radius_pos z.val).mpr (by simpa using z.property)
  obtain ⟨p, hp, hv, he⟩ := hf.1 x _ hlen hx
  have heq : p = normalizedDisk A zero_lt_one z := by
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext hp ?_
    change p.val.val.2 = (1 : ℝ)⁻¹ • (A.matrix z.val.val.1 *ᵥ z.val.val.2)
    rw [hv]
    change U.radius⁻¹ • (A.matrix z.val.val.1 *ᵥ (U.radius • z.val.val.2)) = _
    rw [Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ U.radius_pos.ne', inv_one]
  rw [he, heq]
  rfl

private def intervalMix (a b : ℝ) : C(I, ℝ) :=
  ⟨fun t => (1 - (t : ℝ)) * a + (t : ℝ) * b, by fun_prop⟩

@[simp] private theorem intervalMix_zero (a b : ℝ) : intervalMix a b 0 = a := by
  change (1 - ((0 : I) : ℝ)) * a + ((0 : I) : ℝ) * b = a
  norm_num

@[simp] private theorem intervalMix_one (a b : ℝ) : intervalMix a b 1 = b := by
  change (1 - ((1 : I) : ℝ)) * a + ((1 : I) : ℝ) * b = b
  norm_num

private theorem intervalMix_lt {a b c e : ℝ} (h₀ : a < c) (h₁ : b < e) (t : I) :
    intervalMix a b t < intervalMix c e t := by
  change (1 - (t : ℝ)) * a + (t : ℝ) * b < (1 - (t : ℝ)) * c + (t : ℝ) * e
  by_cases ht : (t : ℝ) = 1
  · simpa [ht] using h₁
  · exact add_lt_add_of_lt_of_le
      (mul_lt_mul_of_pos_left h₀ (sub_pos.mpr (lt_of_le_of_ne t.property.2 ht)))
      (mul_le_mul_of_nonneg_left h₁.le t.property.1)

private theorem intervalMix_inside (U V : Placement E) (t : I) (z : ClosedDisk E 1)
    (i : Fin (d + n)) :
    |normalAddition E.manifold Subtype.val
      (scaleNormal (intervalMix U.radius V.radius t) z.val) i| <
    intervalMix U.extent V.extent t := by
  have h (P : Placement E) :=
    P.inside (scaleNormal P.radius z.val) ((scaleNormal_le P.radius_pos z.val).mpr
      (by simpa using z.property)) i
  have hU := abs_lt.mp (h U)
  have hV := abs_lt.mp (h V)
  apply abs_lt.mpr
  have hadd : normalAddition E.manifold Subtype.val
      (scaleNormal (intervalMix U.radius V.radius t) z.val) i =
    intervalMix (normalAddition E.manifold Subtype.val (scaleNormal U.radius z.val) i)
      (normalAddition E.manifold Subtype.val (scaleNormal V.radius z.val) i) t := by
    change z.val.val.1.val i + ((1 - (t : ℝ)) * U.radius + (t : ℝ) * V.radius) * z.val.val.2 i =
      (1 - (t : ℝ)) * (z.val.val.1.val i + U.radius * z.val.val.2 i) +
        (t : ℝ) * (z.val.val.1.val i + V.radius * z.val.val.2 i)
    ring
  rw [hadd]
  refine ⟨?_, intervalMix_lt hU.2 hV.2 t⟩
  have hl := intervalMix_lt hU.1 hV.1 t
  have he : intervalMix (-U.extent) (-V.extent) t = -intervalMix U.extent V.extent t := by
    change (1 - (t : ℝ)) * (-U.extent) + (t : ℝ) * (-V.extent) =
      -((1 - (t : ℝ)) * U.extent + (t : ℝ) * V.extent)
    ring
  rwa [he] at hl

private theorem homotopic_of_payload {N M : ℕ} {G G' : GaussMap E}
    {A : NormalMap G N} {A' : NormalMap G' M}
    {U V : Placement E} {f g : CubicalLoop (d + n) (thomStage n)}
    (hf : IsCollapse U A f) (hg : IsCollapse V A' g)
    (B : C(I × ClosedDisk E 1, thomStage n))
    (hB : ∀ p : I × ClosedDisk E 1, squaredLength p.2.val.val.2 = 1 →
      B p = (thomStage n).point)
    (h₀ : ∀ z, B (0, z) = diskPayload A z)
    (h₁ : ∀ z, B (1, z) = diskPayload A' z) : GenLoop.Homotopic f g := by
  let r := intervalMix U.radius V.radius
  let L := intervalMix U.extent V.extent
  have hr (t : I) : 0 < r t := by
    simpa [r, intervalMix] using intervalMix_lt U.radius_pos V.radius_pos t
  have hL (t : I) : 0 < L t := by
    simpa [L, intervalMix] using intervalMix_lt U.extent_pos V.extent_pos t
  have hT : ∃ T : UniformTube E.manifold E.ambient, U.radius < T.radius ∧ V.radius < T.radius := by
    rcases le_total U.tube.radius V.tube.radius with h | h
    · exact ⟨V.tube, U.radius_lt.trans_le h, V.radius_lt⟩
    · exact ⟨U.tube, U.radius_lt, V.radius_lt.trans_le h⟩
  obtain ⟨T, hu, hv⟩ := hT
  have hrt (t : I) : r t < T.radius := by
    have h := intervalMix_lt hu hv t
    have he : intervalMix T.radius T.radius t = T.radius := by
      change (1 - (t : ℝ)) * T.radius + (t : ℝ) * T.radius = T.radius
      ring
    simpa only [r, he] using h
  obtain ⟨F, hF, hbase⟩ := movingCollapse (thomStage n).point G hr T hrt B hB
  let H : C(I × (Fin (d + n) → I), thomStage n) :=
    F.comp ⟨fun p => (p.1, cubePoint (L p.1) p.2), by
      apply continuous_fst.prodMk
      apply continuous_pi
      intro i
      change Continuous (fun p : I × (Fin (d + n) → I) => L p.1 * (2 * (p.2 i : ℝ) - 1))
      exact (L.continuous.comp continuous_fst).mul ((continuous_const.mul
        (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))).sub continuous_const)⟩
  have hend {K : ℕ} {G'' : GaussMap E} {D : NormalMap G'' K}
      (P : Placement E) (a : CubicalLoop (d + n) (thomStage n))
      (ha : IsCollapse P D a) (t : I) (hrt' : r t = P.radius) (hLt' : L t = P.extent)
      (ht : ∀ z, B (t, z) = diskPayload D z) (x : Fin (d + n) → I) : H (t, x) = a x := by
    change F (t, cubePoint (L t) x) = a x
    rw [hLt']
    by_cases h : ∃ z : NormalTotal E.manifold Subtype.val,
        squaredLength z.val.2 < P.radius^2 ∧
        cubePoint P.extent x = normalAddition E.manifold Subtype.val z
    · obtain ⟨z, hz, he⟩ := h
      obtain ⟨w, rfl⟩ := scaleNormal_surj P.radius_pos z
      have hw : squaredLength w.val.2 ≤ (1 : ℝ)^2 := by
        simpa using ((scaleNormal_lt P.radius_pos w).mp hz).le
      let v : ClosedDisk E 1 := ⟨w, hw⟩
      have he' : (t, cubePoint P.extent x) = movingAddition r (t, v) := by
        refine Prod.ext ?_ ?_
        · rfl
        change cubePoint P.extent x = normalAddition E.manifold Subtype.val (scaleNormal (r t) w)
        rwa [hrt']
      exact (congrArg F he').trans ((hF (t, v)).trans ((ht v).trans (collapse_scaled ha v he).symm))
    · rw [ha.2 x h]
      apply hbase
      simpa only [movingInterior, Set.mem_ofPred_eq, hrt'] using h
  refine ⟨{ toFun := H
            continuous_toFun := H.continuous
            map_zero_left := hend U f hf 0 (intervalMix_zero _ _) (intervalMix_zero _ _) h₀
            map_one_left := hend V g hg 1 (intervalMix_one _ _) (intervalMix_one _ _) h₁
            prop' := ?_ }⟩
  intro t x hx
  change F (t, cubePoint (L t) x) = f x
  rw [GenLoop.boundary f x hx]
  apply hbase
  rintro ⟨z, hz, he⟩
  obtain ⟨w, rfl⟩ := scaleNormal_surj (hr t) z
  have hw : squaredLength w.val.2 ≤ (1 : ℝ)^2 := by
    simpa using ((scaleNormal_lt (hr t) w).mp hz).le
  obtain ⟨i, hi⟩ := cubePoint_boundary (hL t) hx
  have hinside := intervalMix_inside U V t ⟨w, hw⟩ i
  change cubePoint (L t) x = normalAddition E.manifold Subtype.val (scaleNormal (r t) w) at he
  change |normalAddition E.manifold Subtype.val (scaleNormal (r t) w) i| < L t at hinside
  rw [← he, hi] at hinside
  exact (lt_irrefl _ hinside)

/-- A change of normal-addition tube, cutoff radius or source cube leaves the
class unchanged for a fixed normal bundle map. -/
theorem homotopic_of_placements {N : ℕ} {G : GaussMap E} {A : NormalMap G N}
    {U V : Placement E} {f g : CubicalLoop (d + n) (thomStage n)}
    (hf : IsCollapse U A f) (hg : IsCollapse V A g) : GenLoop.Homotopic f g :=
  homotopic_of_payload hf hg ((diskPayload A).comp ⟨Prod.snd, continuous_snd⟩)
    (fun p hp => diskPayload_boundary A p.2 hp) (fun _ => rfl) (fun _ => rfl)

private theorem gauss_unique {G G' : GaussMap E} (x : E.carrier) :
    G.toContinuousMap x = G'.toContinuousMap x := by
  let P := G.toContinuousMap x
  let Q := G'.toContinuousMap x
  have he : plane P = plane Q := (G.plane_eq x).trans (G'.plane_eq x).symm
  apply Subtype.ext
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  have hP : P.val *ᵥ v ∈ plane P := ⟨v, rfl⟩
  have hQ : Q.val *ᵥ v ∈ plane Q := ⟨v, rfl⟩
  let w := P.val *ᵥ v - Q.val *ᵥ v
  have hwP : w ∈ plane P := (plane P).sub_mem hP (he.symm ▸ hQ)
  have hwQ : w ∈ plane Q := he ▸ hwP
  have hz : w ⬝ᵥ w = 0 := by
    have hp := JointGeometry.UniversalBundle.orthogonalProjection P w v hwP
    have hq := JointGeometry.UniversalBundle.orthogonalProjection Q w v hwQ
    rw [dotProduct_sub] at hp hq
    change w ⬝ᵥ (P.val *ᵥ v - Q.val *ᵥ v) = 0
    rw [dotProduct_sub]
    linarith
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hz)

open private pushDisk coordinateMatrix coordinate_mulVec_range coordinate_mulVec_outside
  coordinatePlacementHomotopy finiteToUniversal_pushDisk_castLE
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MO

private def stackMatrices {N M q : ℕ} (a b : ℝ)
    (A : Matrix (Fin N) (Fin q) ℝ) (B : Matrix (Fin M) (Fin q) ℝ) :
    Matrix (Fin (N + M)) (Fin q) ℝ :=
  Matrix.of fun i j => Fin.addCases (fun k => a * A k j) (fun k => b * B k j) i

private theorem stackMatrices_left {N M q : ℕ}
    (A : Matrix (Fin N) (Fin q) ℝ) (B : Matrix (Fin M) (Fin q) ℝ) :
    stackMatrices 1 0 A B = (coordinateMatrix (Fin.castLEEmb (Nat.le_add_right N M))).val * A := by
  ext i j
  change Fin.addCases (fun k => 1 * A k j) (fun k => 0 * B k j) i =
    ((coordinateMatrix (Fin.castLEEmb (Nat.le_add_right N M))).val *ᵥ fun k => A k j) i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · rw [Fin.addCases_left, one_mul]
    exact (coordinate_mulVec_range (Fin.castLEEmb (Nat.le_add_right N M)) (fun l => A l j) k).symm
  · rw [Fin.addCases_right, zero_mul, coordinate_mulVec_outside]
    rintro ⟨l, hl⟩
    have h := congrArg Fin.val hl
    change l.val = N + k.val at h
    omega

private theorem stackMatrices_right {N M q : ℕ}
    (A : Matrix (Fin N) (Fin q) ℝ) (B : Matrix (Fin M) (Fin q) ℝ) :
    stackMatrices 0 1 A B = (coordinateMatrix (Fin.natAddEmb N (m := M))).val * B := by
  ext i j
  change Fin.addCases (fun k => 0 * A k j) (fun k => 1 * B k j) i =
    ((coordinateMatrix (Fin.natAddEmb N (m := M))).val *ᵥ fun k => B k j) i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · rw [Fin.addCases_left, zero_mul, coordinate_mulVec_outside]
    rintro ⟨l, hl⟩
    have h := congrArg Fin.val hl
    change N + l.val = k.val at h
    omega
  · rw [Fin.addCases_right, one_mul]
    exact (coordinate_mulVec_range (Fin.natAddEmb N (m := M)) (fun l => B l j) k).symm

private theorem stackMatrices_gram {N M q : ℕ} (a b : ℝ)
    (A : Matrix (Fin N) (Fin q) ℝ) (B : Matrix (Fin M) (Fin q) ℝ) :
    (stackMatrices a b A B)ᵀ * stackMatrices a b A B =
      a^2 • (Aᵀ * A) + b^2 • (Bᵀ * B) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_add, stackMatrices,
    Matrix.of_apply, Fin.addCases_left, Fin.addCases_right, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  congr 1 <;> rw [Finset.mul_sum] <;> apply Finset.sum_congr rfl <;> intro k _ <;> ring

private def rotateMatrices {N M : ℕ} {G G' : GaussMap E}
    (A : NormalMap G N) (B : NormalMap G' M) (p : I × E.carrier) :
    Matrix (Fin (N + M)) (Fin (d + n)) ℝ :=
  stackMatrices (Real.sqrt (1 - (p.1 : ℝ))) (Real.sqrt (p.1 : ℝ))
    (A.matrix p.2) (B.matrix p.2)

private theorem continuous_rotateMatrices {N M : ℕ} {G G' : GaussMap E}
    (A : NormalMap G N) (B : NormalMap G' M) : Continuous (rotateMatrices A B) := by
  apply continuous_matrix
  intro i j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · simp only [rotateMatrices, stackMatrices, Matrix.of_apply, Fin.addCases_left]
    exact (Real.continuous_sqrt.comp (continuous_const.sub
      (continuous_subtype_val.comp continuous_fst))).mul
      ((A.matrix.continuous.matrix_elem k j).comp continuous_snd)
  · simp only [rotateMatrices, stackMatrices, Matrix.of_apply, Fin.addCases_right]
    exact (Real.continuous_sqrt.comp (continuous_subtype_val.comp continuous_fst)).mul
      ((B.matrix.continuous.matrix_elem k j).comp continuous_snd)

private theorem rotateMatrices_gram {N M : ℕ} {G G' : GaussMap E}
    (A : NormalMap G N) (B : NormalMap G' M) (p : I × E.carrier) :
    (rotateMatrices A B p)ᵀ * rotateMatrices A B p = (G.toContinuousMap p.2).val := by
  rw [rotateMatrices, stackMatrices_gram, A.initial, B.initial, gauss_unique (G := G') (G' := G),
    Real.sq_sqrt (sub_nonneg.mpr p.1.property.2), Real.sq_sqrt p.1.property.1,
    ← add_smul, sub_add_cancel, one_smul]

private theorem matrix_mul_of_gram {q N : ℕ}
    (P : Grassmannian n q) {A : Matrix (Fin N) (Fin q) ℝ} (h : Aᵀ * A = P.val) :
    A * P.val = A := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  let u := P.val *ᵥ v - v
  have hu : P.val *ᵥ u = 0 := by
    change P.val *ᵥ (P.val *ᵥ v - v) = 0
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, P.property.2.1, sub_self]
  have hAu : A *ᵥ u = 0 := by
    apply dotProduct_self_eq_zero.mp
    rw [← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, h, hu, dotProduct_zero]
  have he : A *ᵥ (P.val *ᵥ v) - A *ᵥ v = 0 := by
    rw [← Matrix.mulVec_sub]
    exact hAu
  rw [← Matrix.mulVec_mulVec]
  exact sub_eq_zero.mp he

private theorem projector_of_gram {q N : ℕ}
    (P : Grassmannian n q) {A : Matrix (Fin N) (Fin q) ℝ} (h : Aᵀ * A = P.val) :
    ProjectorCondition n (A * Aᵀ) :=
  ⟨by rw [Matrix.transpose_mul, Matrix.transpose_transpose],
    by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ A Aᵀ, h,
      ← Matrix.mul_assoc, matrix_mul_of_gram P h],
    by rw [Matrix.trace_mul_comm, h]; exact P.property.2.2⟩

private def rotatedNormalMap {N M : ℕ} {G G' : GaussMap E}
    (A : NormalMap G N) (B : NormalMap G' M) (t : I) : NormalMap G (N + M) where
  matrix := ⟨fun x => rotateMatrices A B (t, x),
    (continuous_rotateMatrices A B).comp (continuous_const.prodMk continuous_id)⟩
  classifying := ⟨fun x => ⟨rotateMatrices A B (t, x) * (rotateMatrices A B (t, x))ᵀ,
    projector_of_gram _ (rotateMatrices_gram A B (t, x))⟩,
    (Continuous.matrix_mul
      ((continuous_rotateMatrices A B).comp (continuous_const.prodMk continuous_id))
      ((continuous_rotateMatrices A B).comp (continuous_const.prodMk continuous_id)).matrix_transpose).subtype_mk _⟩
  initial x := rotateMatrices_gram A B (t, x)
  final _ := rfl

private theorem continuous_rotatedDisk {N M : ℕ} {G G' : GaussMap E}
    (A : NormalMap G N) (B : NormalMap G' M) :
    Continuous (fun p : I × ClosedDisk E 1 => normalizedDisk (rotatedNormalMap A B p.1)
      zero_lt_one p.2) := by
  have hx : Continuous (fun p : I × ClosedDisk E 1 => p.2.val.val.1) :=
    continuous_fst.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
  have hv : Continuous (fun p : I × ClosedDisk E 1 => p.2.val.val.2) :=
    continuous_snd.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
  have hA := (continuous_rotateMatrices A B).comp (continuous_fst.prodMk hx)
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact ((hA.matrix_mul hA.matrix_transpose).subtype_mk _).prodMk
    ((show Continuous (fun _ : I × ClosedDisk E 1 => (1 : ℝ)⁻¹) from continuous_const).smul
      (hA.matrix_mulVec hv))

private theorem normalizedDisk_push {L K : ℕ} {G G' : GaussMap E}
    (A : NormalMap G L) (B : NormalMap G' K) (C : IsometricEmbedding L K)
    (he : ∀ x, B.matrix x = C.val * A.matrix x) (z : ClosedDisk E 1) :
    normalizedDisk B zero_lt_one z = pushDisk C (normalizedDisk A zero_lt_one z) := by
  apply Subtype.ext
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · apply Subtype.ext
    change (B.classifying z.val.val.1).val = C.val * (A.classifying z.val.val.1).val * C.valᵀ
    rw [← B.final, he, Matrix.transpose_mul, ← A.final]
    simp only [Matrix.mul_assoc]
  · change (1 : ℝ)⁻¹ • (B.matrix z.val.val.1 *ᵥ z.val.val.2) =
      C.val *ᵥ ((1 : ℝ)⁻¹ • (A.matrix z.val.val.1 *ᵥ z.val.val.2))
    rw [he, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul]

theorem tubeAndNormalIndependence : Specs.tubeAndNormalIndependenceType := by
  intro d n E f g hf hg
  obtain ⟨G, U, N, A, hf⟩ := hf
  obtain ⟨G', V, M, B, hg⟩ := hg
  let D := ClosedDisk E 1
  let faces : D → Prop := fun z => squaredLength z.val.val.2 = 1
  let C := fun t => rotatedNormalMap A B t
  let F (t : I) : C(D, thomStage n) := diskPayload (C t)
  have h₀ (z : D) : F 0 z = diskPayload A z := by
    have hd := normalizedDisk_push A (C 0) (coordinateMatrix (Fin.castLEEmb (Nat.le_add_right N M)))
      (fun x => by
        change stackMatrices (Real.sqrt (1 - ((0 : I) : ℝ))) (Real.sqrt ((0 : I) : ℝ))
          (A.matrix x) (B.matrix x) = _
        simpa using
          stackMatrices_left (A.matrix x) (B.matrix x)) z
    change finiteToUniversalThom n (N + M) (diskClass onSphere (normalizedDisk (C 0) zero_lt_one z)) = _
    rw [hd, finiteToUniversal_pushDisk_castLE]
    rfl
  let e : Fin M ↪ Fin (N + M) := Fin.natAddEmb N
  have h₁ (z : D) :
      normalizedDisk (C 1) zero_lt_one z = pushDisk (coordinateMatrix e)
        (normalizedDisk B zero_lt_one z) :=
    normalizedDisk_push B (C 1) (coordinateMatrix e) (fun x => by
      change stackMatrices (Real.sqrt (1 - ((1 : I) : ℝ))) (Real.sqrt ((1 : I) : ℝ))
        (A.matrix x) (B.matrix x) = _
      simpa using
        stackMatrices_right (A.matrix x) (B.matrix x)) z
  obtain ⟨K, J, hJ, hJ₀, hJ₁⟩ := coordinatePlacementHomotopy
    (K := N + M) faces ⟨normalizedDisk B zero_lt_one, continuous_normalizedDisk B zero_lt_one⟩
    (fun z hz => normalizedDisk_onSphere B zero_lt_one z (by simpa using hz))
    (Nat.le_add_left M N) e le_rfl
  let H : (diskPayload A).HomotopyRel (F 1) {z | faces z} :=
    ⟨⟨⟨fun p => F p.1 p.2, ((JointGeometry.UniversalBundle.continuousThomInclusion n (N + M)).2.comp
      (continuous_finiteDiskClass n (N + M))).comp (continuous_rotatedDisk A B)⟩,
      h₀, fun _ => rfl⟩, fun t z hz => by
        change diskPayload (C t) z = diskPayload A z
        exact (diskPayload_boundary _ _ hz).trans (diskPayload_boundary _ _ hz).symm⟩
  let J' : (diskPayload B).HomotopyRel (F 1) {z | faces z} :=
    ⟨⟨⟨fun p => finiteToUniversalThom n K (J (p.1, diskClass faces p.2)),
      (JointGeometry.UniversalBundle.continuousThomInclusion n K).2.comp
        (J.continuous.comp (continuous_fst.prodMk
          ((continuous_quot_mk.comp continuous_inr).comp continuous_snd)))⟩,
      hJ₀, fun z => by
        change finiteToUniversalThom n K (J (1, diskClass faces z)) =
          finiteToUniversalThom n (N + M) (diskClass onSphere (normalizedDisk (C 1) zero_lt_one z))
        rw [h₁]
        exact hJ₁ z⟩, fun t z hz => by
        change finiteToUniversalThom n K (J (t, diskClass faces z)) = diskPayload B z
        have he : diskClass faces z = basepoint faces := Quot.sound ⟨hz, trivial⟩
        rw [he, hJ, diskPayload_boundary B z hz]
        rfl⟩
  let W := H.trans J'.symm
  exact homotopic_of_payload hf hg W.toContinuousMap
    (fun p hp => (W.eq_fst p.1 hp).trans (diskPayload_boundary A p.2 hp))
    W.apply_zero W.apply_one

section Representatives

open _root_.Specs.JointGeometry.GEO13_Bordism
open _root_.Specs.JointGeometry.GEO13_BordismGroup
open SmoothManifolds (manifoldContDiff_comp)
open SmoothManifolds.DifferentialData (IsDifferential)
open SmoothManifolds.TransversePreimage (exists_manifold_diffeomorph)
open private onePieceHomeomorph finiteDiffeomorph_trans finiteDiffeomorph_symm hasBordism_changeEnds
  disjointUnionDiffeomorph from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_BordismGroup

private def onePieceDiffeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Manifold d .euclidean X} {T : Manifold d .euclidean Y}
    (e : JointGeometry.Smooth.Diffeomorph S T) :
    (onePiece S).Diffeomorph (onePiece T) where
  toEquiv := (onePieceHomeomorph S).toEquiv.trans
    (e.toEquiv.trans (onePieceHomeomorph T).toEquiv.symm)
  smooth_toFun := fun _ x => ⟨(0 : Fin 1), e.toEquiv, e.contDiff_toFun x, Filter.EventuallyEq.rfl⟩
  smooth_invFun := fun _ x => ⟨(0 : Fin 1), e.toEquiv.symm, e.contDiff_invFun x, Filter.EventuallyEq.rfl⟩

private theorem embeddedImage {X : Type} [TopologicalSpace X] [CompactSpace X]
    (S : Manifold d .euclidean X) (T : Manifold (d + n) .euclidean (Euclidean (d + n)))
    (hT : SmoothManifolds.EmbeddedData.euclideanChart (d + n) ∈ T.smoothStructure.val)
    (j : X → Euclidean (d + n)) (hj : IsSmoothEmbedding S T j) :
    ∃ (E : Embedded d n) (e : JointGeometry.Smooth.Diffeomorph S E.manifold),
      E.carrier = range j ∧ ∀ x, (e.toEquiv x).val = j x := by
  obtain ⟨e, he⟩ := hj.2.2.2
  obtain ⟨Q, D, hD⟩ := exists_manifold_diffeomorph S e
  let Di : JointGeometry.Smooth.Diffeomorph Q S :=
    ⟨D.toEquiv.symm, D.contDiff_invFun, D.contDiff_toFun⟩
  let j' : range j → Euclidean (d + n) := j ∘ Di.toEquiv
  have hj' : j' = Subtype.val := by
    funext x
    change j (D.toEquiv.symm x) = x.val
    rw [hD]
    change j (e.symm x) = x.val
    rw [← he, e.apply_symm_apply]
  have hs : IsSmoothMap Q T j' :=
    manifoldContDiff_comp ⊤ _ _ _ S.smoothStructure.property.1.1 _ _ Di.contDiff_toFun hj.1
  have hjemb : IsSmoothEmbedding Q T j' := by
    refine ⟨hs, hj.2.1.comp Di.toEquiv.injective, ?_, ?_⟩
    · intro p
      obtain ⟨L, hL⟩ := SmoothManifolds.differential_diffeomorph Q S Di p
      obtain ⟨J, hJ, _⟩ := SmoothManifolds.differential_exists S T j hj.1 (Di.toEquiv p)
      have hJinj := (SmoothManifolds.MapClasses.smooth_tangent_invariants S T j hj.1
        (Di.toEquiv p) J hJ).2.1.mp (hj.2.2.1 (Di.toEquiv p))
      have hJL : IsDifferential Q T j' p (J.comp L.toLinearMap) :=
        SmoothManifolds.differential_comp Q S T Di.toEquiv j Di.contDiff_toFun hj.1
          p L.toLinearMap J hL hJ
      exact (SmoothManifolds.MapClasses.smooth_tangent_invariants Q T j' hs p
        (J.comp L.toLinearMap) hJL).2.1.mpr (hJinj.comp L.injective)
    · rw [hj']
      exact ⟨IsEmbedding.subtypeVal.toHomeomorph, fun _ => rfl⟩
  have hc : IsCompact (range j) :=
    isCompact_range (continuous_iff_continuousAt.mpr (fun x => (hj.1 x).1))
  exact ⟨⟨range j, Q, hc, T, hT, hj' ▸ hjemb⟩, D, rfl,
    fun x => (congrArg (fun E' : X ≃ range j => (E' x).val) hD).trans (he x)⟩

private theorem embedClosed {X : Type} [TopologicalSpace X] [CompactSpace X]
    (S : Manifold d .euclidean X) (h : 2 * d + 1 ≤ d + n) :
    ∃ E : Embedded d n, IsRealization E (onePiece S) := by
  obtain ⟨T, hT, j, hj⟩ := JointGeometry.Smooth.compactEuclideanEmbedding S h
  obtain ⟨E, e, _, _⟩ := embeddedImage S T hT j hj
  exact ⟨E, ⟨onePieceDiffeomorph e⟩⟩

theorem representative_realization (A : Representative d) (h : 2 * d + 1 ≤ d + n) :
    ∃ E : Embedded d n, IsRealization E A.manifold := by
  obtain ⟨S, hS, ⟨D⟩⟩ := JointGeometry.Bordism.realize A
  let := hS.1
  obtain ⟨E, ⟨D'⟩⟩ := embedClosed S h
  exact ⟨E, ⟨finiteDiffeomorph_trans D D'⟩⟩

theorem gaussCollapse_isEmbeddedCollapse {f : CubicalLoop (d + n) (thomStage n)}
    (hf : IsGaussCollapse E f) : IsEmbeddedCollapse E f := by
  obtain ⟨G, U, A, _, hf⟩ := hf
  exact ⟨G, U, d + n, A, hf⟩

theorem stableClass_of_homotopic (maps : StructureMaps) (hn : tailStart (d : ℤ) ≤ n)
    {f g : CubicalLoop (d + n) (thomStage n)} (h : GenLoop.Homotopic f g) :
    stableClass maps hn f = stableClass maps hn g := by
  have hq : (Quotient.mk'' f : HomotopyGroup.Pi (d + n) (thomStage n) (thomStage n).point) =
      Quotient.mk'' g := Quotient.sound h
  unfold stableClass
  rw [hq]

private theorem collapse_empty {f : CubicalLoop (d + n) (thomStage n)}
    (hE : IsEmpty E.carrier) (hf : IsEmbeddedCollapse E f) :
    ∀ x, f x = (thomStage n).point := by
  obtain ⟨G, U, N, A, hf⟩ := hf
  intro x
  exact hf.2 x (fun ⟨z, _, _⟩ => hE.false z.val.1)

private theorem cast_constantLoop {a b : ℕ} {X Y : BasedSpace.{0}}
    (h : a = b) (h' : X = Y) :
    cast (by rw [h, h'] : Additive (HomotopyGroup.Pi a X X.point) =
      Additive (HomotopyGroup.Pi b Y Y.point))
      (Additive.ofMul (Quotient.mk'' (GenLoop.const : CubicalLoop a X))) =
    Additive.ofMul (Quotient.mk'' (GenLoop.const : CubicalLoop b Y)) := by
  cases h
  cases h'
  rfl

private theorem stableClass_const (maps : StructureMaps) (hn : tailStart (d : ℤ) ≤ n) :
    stableClass maps hn (GenLoop.const : CubicalLoop (d + n) (thomStage n)) = 0 := by
  let k := n - tailStart (d : ℤ)
  have hstage : tailStart (d : ℤ) + k = n := by dsimp [k]; omega
  have hdegree : excessDegree (d : ℤ) + k + 2 = d + n := by
    have h := tail_degree (d : ℤ) k
    rw [hstage] at h
    omega
  unfold stableClass
  simp only [eq_mpr_eq_cast, cast_cast]
  rw [cast_constantLoop hdegree.symm (congrArg thomStage hstage.symm)]
  exact map_zero _

/-- Descent to the bordism quotient from the geometric invariance and sum identities. -/
theorem descends_of_invariance (hbord : bordismInvarianceType) (hadd : additivityType) :
    descendsType := by
  intro d maps hm
  let n := 2 * d + 3
  have hn : tailStart (d : ℤ) ≤ n := by unfold tailStart; dsimp [n]; omega
  have hdn : 2 * d + 1 ≤ d + n := by dsimp [n]; omega
  have hex (A : Representative d) : ∃ (E : Embedded d n)
      (f : CubicalLoop (d + n) (thomStage n)), IsRealization E A.manifold ∧ IsGaussCollapse E f := by
    obtain ⟨E, hE⟩ := representative_realization A hdn
    obtain ⟨f, hf⟩ := gaussCollapseExists E
    exact ⟨E, f, hE, hf⟩
  choose E f hE hf using hex
  let c (A : Representative d) := stableClass maps hn (f A)
  have hcompare (A B : Representative d) (h : bordantValue A B) {m k : ℕ}
      (hm' : tailStart (d : ℤ) ≤ m) (hk : tailStart (d : ℤ) ≤ k)
      {E' : Embedded d m} {F' : Embedded d k}
      {a : CubicalLoop (d + m) (thomStage m)} {b : CubicalLoop (d + k) (thomStage k)}
      (hEA : IsRealization E' A.manifold) (hFB : IsRealization F' B.manifold)
      (ha : IsEmbeddedCollapse E' a) (hb : IsEmbeddedCollapse F' b) :
      stableClass maps hm' a = stableClass maps hk b := by
    obtain ⟨dA⟩ := hEA
    obtain ⟨dB⟩ := hFB
    exact hbord maps hm hm' hk (hasBordism_changeEnds h dA dB) ha hb
  have hc (A B : Representative d) (h : bordantValue A B) : c A = c B :=
    hcompare A B h hn hn (hE A) (hE B)
      (gaussCollapse_isEmbeddedCollapse (hf A)) (gaussCollapse_isEmbeddedCollapse (hf B))
  let pt : NValue d → stablePi (thomSpectrum maps) (d : ℤ) := Quot.lift c hc
  refine ⟨pt, ?_, ?_, ?_⟩
  · let A := emptyValue d
    obtain ⟨e⟩ := hE A
    have hEmpty : IsEmpty (E A).carrier :=
      ⟨fun x => (JointGeometry.Bordism.emptyManifold d).false (e.toEquiv.symm ⟨(0 : Fin 1), x⟩)⟩
    have h := collapse_empty hEmpty (gaussCollapse_isEmbeddedCollapse (hf A))
    change stableClass maps hn (f A) = 0
    have he : f A = GenLoop.const := GenLoop.ext _ _ h
    rw [he]
    exact stableClass_const maps hn
  · intro A B
    change c (sumValue A B) = c A + c B
    obtain ⟨eA⟩ := hE A
    obtain ⟨eB⟩ := hE B
    obtain ⟨eAB⟩ := hE (sumValue A B)
    have hsum : IsRealization (E (sumValue A B))
        (disjointUnion (onePiece (E A).manifold) (onePiece (E B).manifold)) := by
      refine ⟨finiteDiffeomorph_trans
        (disjointUnionDiffeomorph (finiteDiffeomorph_symm eA) (finiteDiffeomorph_symm eB)) ?_⟩
      have he : (sumValue A B).manifold = JointGeometry.Bordism.disjointUnion A.manifold B.manifold :=
        JointGeometry.Bordism.sumManifold A B
      exact he ▸ eAB
    exact hadd maps hm hn hn hn hsum
      (gaussCollapse_isEmbeddedCollapse (hf A)) (gaussCollapse_isEmbeddedCollapse (hf B))
      (gaussCollapse_isEmbeddedCollapse (hf (sumValue A B)))
  · intro A
    refine ⟨⟨n, hn, E A, f A, hE A, hf A, rfl⟩, ?_⟩
    intro m hm' E' a hEA ha
    exact hcompare A A (JointGeometry.Bordism.bordantRefl A) hn hm'
      (hE A) hEA (gaussCollapse_isEmbeddedCollapse (hf A)) ha

/-- A diffeomorphism supplies the ends of a cylinder bordism, so geometric
bordism invariance also compares embeddings of the same manifold. -/
theorem embeddingIndependence_of_bordismInvariance (hbord : bordismInvarianceType) :
    embeddingIndependenceType := by
  intro d n m maps hm hn hk E F hD f g hf hg
  obtain ⟨D⟩ := hD
  have hE : IsClosedManifold E.manifold :=
    ⟨isCompact_iff_compactSpace.mp E.compact, SmoothManifolds.intrinsicBoundary_euclidean E.manifold⟩
  have hF : IsClosedManifold F.manifold :=
    ⟨isCompact_iff_compactSpace.mp F.compact, SmoothManifolds.intrinsicBoundary_euclidean F.manifold⟩
  obtain ⟨A, ⟨e⟩⟩ := JointGeometry.Bordism.represents E.manifold hE
  let e' := finiteDiffeomorph_trans (finiteDiffeomorph_symm (onePieceDiffeomorph D)) e
  have hEq := (JointGeometry.Bordism.closedClass_eq_classOf hE e).trans
    (JointGeometry.Bordism.closedClass_eq_classOf hF e').symm
  exact hbord maps hm hn hk ((JointGeometry.Bordism.closedClass_eq_iff hE hF).mp hEq) hf hg

end Representatives

section StabilizationGeometry

open SmoothManifolds.EmbeddedData (euclideanChart)
open SmoothManifolds.MapData (ChartContDiffAt)
open SmoothManifolds.FiniteRegularityData (chartDerivative)
open SmoothManifolds.FiniteRegularity (coordinateDerivative_eq chartDerivative_comp)
open SmoothManifolds.EuclideanTubular (ambientTangent_eq_chart ambientTangent_finrank)
open SmoothManifolds.EuclideanTubularData (tangentChart)
open scoped ContDiff

private def appendZero (q : ℕ) : Euclidean q →L[ℝ] Euclidean (q + 1) :=
  ContinuousLinearMap.pi (Fin.lastCases 0 (ContinuousLinearMap.proj ·))

@[simp] private theorem appendZero_apply {q : ℕ} (v : Euclidean q) :
    appendZero q v = Fin.snoc v 0 := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [appendZero]
  · simp [appendZero]

private theorem appendZero_injective (q : ℕ) : Function.Injective (appendZero q) := by
  intro v w he
  exact funext fun i => by
    have h := congrFun he i.castSucc
    simpa only [appendZero_apply, Fin.snoc_castSucc] using h

private theorem ambientTangent_appendZero {F : Embedded d (n + 1)}
    (e : JointGeometry.Smooth.Diffeomorph E.manifold F.manifold)
    (he : ∀ p : E.carrier, (e.toEquiv p).val = appendZero (d + n) p.val) (p : E.carrier) :
    JointGeometry.Smooth.ambientTangent F.manifold Subtype.val (e.toEquiv p) =
      (JointGeometry.Smooth.ambientTangent E.manifold Subtype.val p).map
        (appendZero (d + n)).toLinearMap := by
  let c := tangentChart E.manifold p
  let c' := tangentChart F.manifold (e.toEquiv p)
  let D := chartDerivative c (euclideanChart (d + n)) (Subtype.val : E.carrier → _) p
  let D' := chartDerivative c' (euclideanChart (d + n + 1)) (Subtype.val : F.carrier → _) (e.toEquiv p)
  let De := chartDerivative c c' e.toEquiv p
  let J := appendZero (d + n)
  have hc := SmoothManifolds.EuclideanTubular.tangentChart_mem E.manifold p
  have hc' := SmoothManifolds.EuclideanTubular.tangentChart_mem F.manifold (e.toEquiv p)
  have hp := SmoothManifolds.EuclideanTubular.mem_tangentChart_source E.manifold p
  have hp' := SmoothManifolds.EuclideanTubular.mem_tangentChart_source F.manifold (e.toEquiv p)
  have hcomp₁ : chartDerivative c (euclideanChart (d + n + 1))
      (Subtype.val ∘ e.toEquiv : E.carrier → _) p = D'.comp De :=
    chartDerivative_comp ⊤ le_top c c' (euclideanChart _) e.toEquiv Subtype.val p hp
      (e.contDiff_toFun p).1 ((e.contDiff_toFun p).2 _ hc _ hc' hp hp')
      ((F.embedding.1 (e.toEquiv p)).2 _ hc' _ F.standard hp' (mem_univ _))
  have hJc (x : Euclidean (d + n)) : ChartContDiffAt ⊤ (euclideanChart (d + n))
      (euclideanChart (d + n + 1)) J x :=
    ⟨univ, isOpen_univ, mem_univ _, J, J.contDiff.contDiffOn, Filter.EventuallyEq.rfl⟩
  have hJd (x : Euclidean (d + n)) :
      chartDerivative (euclideanChart (d + n)) (euclideanChart (d + n + 1)) J x = J :=
    coordinateDerivative_eq _ _ _ (mem_univ _) _ ⟨J, J.hasFDerivAt, Filter.EventuallyEq.rfl⟩
  have hcomp₂ : chartDerivative c (euclideanChart (d + n + 1))
      (J ∘ (Subtype.val : E.carrier → _)) p = J.comp D := by
    rw [chartDerivative_comp ⊤ le_top c (euclideanChart (d + n)) (euclideanChart (d + n + 1))
      Subtype.val J p hp continuous_subtype_val.continuousAt
      ((E.embedding.1 p).2 _ hc _ E.standard hp (mem_univ _)) (hJc p.val), hJd]
  have hcomp : D'.comp De = J.comp D := by
    rw [← hcomp₁, ← hcomp₂]
    exact congrArg (fun f => chartDerivative c (euclideanChart (d + n + 1)) f p) (funext he)
  have hE :
      JointGeometry.Smooth.ambientTangent E.manifold Subtype.val p = LinearMap.range D.toLinearMap :=
    ambientTangent_eq_chart E.manifold Subtype.val E.ambient E.standard E.embedding.1 p c hc hp
  have hF :
      JointGeometry.Smooth.ambientTangent F.manifold Subtype.val (e.toEquiv p) = LinearMap.range D'.toLinearMap :=
    ambientTangent_eq_chart F.manifold Subtype.val F.ambient F.standard F.embedding.1 _ c' hc' hp'
  have hle : (LinearMap.range D.toLinearMap).map J.toLinearMap ≤ LinearMap.range D'.toLinearMap := by
    rw [← LinearMap.range_comp]
    change LinearMap.range (J.comp D).toLinearMap ≤ _
    rw [← hcomp]
    exact LinearMap.range_comp_le_range _ _
  have hdimE : Module.finrank ℝ (LinearMap.range D.toLinearMap) = d := hE ▸
    ambientTangent_finrank E.manifold Subtype.val E.ambient E.standard E.embedding p
  have hdimF : Module.finrank ℝ (LinearMap.range D'.toLinearMap) = d := hF ▸
    ambientTangent_finrank F.manifold Subtype.val F.ambient F.standard F.embedding (e.toEquiv p)
  rw [hF, hE]
  symm
  apply Submodule.eq_of_le_of_finrank_le hle
  have hdim := ((LinearMap.range D.toLinearMap).equivMapOfInjective
    J.toLinearMap (appendZero_injective _)).finrank_eq
  omega

/-- The orthogonal normal space gains precisely the last coordinate line. -/
theorem normalFiber_appendZero {F : Embedded d (n + 1)}
    (e : JointGeometry.Smooth.Diffeomorph E.manifold F.manifold)
    (he : ∀ p : E.carrier, (e.toEquiv p).val = Fin.snoc p.val 0)
    (p : E.carrier) (w : Euclidean (d + (n + 1))) :
    w ∈ JointGeometry.Smooth.normalFiber F.manifold Subtype.val (e.toEquiv p) ↔
      Fin.init w ∈ JointGeometry.Smooth.normalFiber E.manifold Subtype.val p := by
  have hT := ambientTangent_appendZero e (by simpa only [appendZero_apply] using he) p
  change (∀ u ∈ JointGeometry.Smooth.ambientTangent F.manifold Subtype.val (e.toEquiv p),
      w ⬝ᵥ u = 0) ↔
    (∀ u ∈ JointGeometry.Smooth.ambientTangent E.manifold Subtype.val p, Fin.init w ⬝ᵥ u = 0)
  rw [hT]
  have hdot (u : Euclidean (d + n)) : w ⬝ᵥ (appendZero (d + n) u) = Fin.init w ⬝ᵥ u := by
    rw [appendZero_apply]
    change (∑ i : Fin (d + n + 1), w i * (Fin.snoc u (0 : ℝ) : Euclidean (d + n + 1)) i) =
      ∑ i : Fin (d + n), w i.castSucc * u i
    rw [Fin.sum_univ_castSucc]
    simp
  constructor
  · intro h u hu
    exact (hdot u).symm.trans (h _ ⟨u, hu, rfl⟩)
  · rintro h _ ⟨u, hu, rfl⟩
    exact (hdot u).trans (h u hu)

private def appendLinePlane {n q : ℕ} (P : Grassmannian n q) : Grassmannian (n + 1) (q + 1) :=
  JointGeometry.UniversalBundle.reindex finSumFinEquiv (blockSum P line)

private theorem appendLinePlane_mem {n q : ℕ} (P : Grassmannian n q)
    (w : Euclidean (q + 1)) :
    w ∈ plane (appendLinePlane P) ↔ Fin.init w ∈ plane P := by
  rw [JointGeometry.UniversalBundle.memPlane, JointGeometry.UniversalBundle.memPlane]
  change Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks P.val 0 0 line.val) *ᵥ w = w ↔ _
  have he (a b : Euclidean (q + 1)) : a = b ↔ a ∘ finSumFinEquiv = b ∘ finSumFinEquiv :=
    ⟨fun h => congrArg (fun v => v ∘ finSumFinEquiv) h, fun h => by
      funext i
      simpa only [Function.comp_apply, Equiv.apply_symm_apply]
        using congrFun h (finSumFinEquiv.symm i)⟩
  rw [he]
  simp only [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Function.comp_assoc,
    Equiv.symm_comp_self, Function.comp_id, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec,
    add_zero, zero_add]
  change Sum.elim _ _ = w ∘ finSumFinEquiv ↔ _
  constructor
  · intro h
    funext i
    exact congrFun h (Sum.inl i)
  · intro h
    funext i
    cases i with
    | inl i => exact congrFun h i
    | inr j => simp [line]

private def appendLineMatrix {N q : ℕ} (A : Matrix (Fin N) (Fin q) ℝ) :
    Matrix (Fin (1 + N)) (Fin (q + 1)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) A 0)

private theorem appendLineMatrix_gram {N q : ℕ} (A : Matrix (Fin N) (Fin q) ℝ) :
    (appendLineMatrix A)ᵀ * appendLineMatrix A =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (Aᵀ * A) 0 0 1) := by
  unfold appendLineMatrix
  change Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 1 A 0)ᵀ *
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 1 A 0) = _
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.transpose_zero, Matrix.transpose_one,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, add_zero, zero_add]

private theorem appendLineMatrix_frame {N q : ℕ} (A : Matrix (Fin N) (Fin q) ℝ) :
    appendLineMatrix A * (appendLineMatrix A)ᵀ =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 1 0 0 (A * Aᵀ)) := by
  unfold appendLineMatrix
  change Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 1 A 0) *
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 1 A 0)ᵀ = _
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.transpose_zero, Matrix.transpose_one,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, add_zero, zero_add]

private theorem appendLineMatrix_mulVec {N q : ℕ} (A : Matrix (Fin N) (Fin q) ℝ)
    (w : Euclidean (q + 1)) :
    appendLineMatrix A *ᵥ w =
      Sum.elim (fun _ : Fin 1 => w (Fin.last q)) (A *ᵥ Fin.init w) ∘ finSumFinEquiv.symm := by
  rw [appendLineMatrix, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Matrix.fromBlocks_mulVec]
  funext i
  cases h : (finSumFinEquiv (m := 1) (n := N)).symm i with
  | inl i =>
    fin_cases i
    simp [h]
    congr 1
  | inr i =>
    simp only [h, Matrix.zero_mulVec, zero_add, add_zero, Sum.elim_inr, Function.comp_apply]
    rfl

private theorem stabilizedNormalMap {F : Embedded d (n + 1)} {N : ℕ} {G : GaussMap E}
    (A : NormalMap G N) (e : JointGeometry.Smooth.Diffeomorph E.manifold F.manifold)
    (he : ∀ p : E.carrier, (e.toEquiv p).val = Fin.snoc p.val 0) :
    ∃ (G' : GaussMap F) (A' : NormalMap G' (1 + N)),
      ∀ p : E.carrier, A'.classifying (e.toEquiv p) = stabilize n N (A.classifying p) ∧
        ∀ w : Euclidean (d + (n + 1)),
          A'.matrix (e.toEquiv p) *ᵥ w =
            Sum.elim (fun _ : Fin 1 => w (Fin.last (d + n))) (A.matrix p *ᵥ Fin.init w)
              ∘ finSumFinEquiv.symm := by
  let G' := gauss F
  have hcont : Continuous (e.toEquiv.symm : F.carrier → E.carrier) :=
    continuous_iff_continuousAt.mpr fun p => (e.contDiff_invFun p).1
  let A' : NormalMap G' (1 + N) := {
    classifying := ⟨fun x => stabilize n N (A.classifying (e.toEquiv.symm x)), by
      apply Continuous.subtype_mk
      exact (Continuous.matrix_fromBlocks continuous_const continuous_const continuous_const
        (continuous_subtype_val.comp (A.classifying.continuous.comp hcont))).matrix_reindex _ _⟩
    matrix := ⟨fun x => appendLineMatrix (A.matrix (e.toEquiv.symm x)),
      (Continuous.matrix_fromBlocks continuous_const continuous_const
        (A.matrix.continuous.comp hcont) continuous_const).matrix_reindex _ _⟩
    initial := by
      intro x
      obtain ⟨p, rfl⟩ := e.toEquiv.surjective x
      change (appendLineMatrix (A.matrix (e.toEquiv.symm (e.toEquiv p))))ᵀ *
        appendLineMatrix (A.matrix (e.toEquiv.symm (e.toEquiv p))) = _
      rw [Equiv.symm_apply_apply, appendLineMatrix_gram, A.initial]
      have hproj : appendLinePlane (G.toContinuousMap p) = G'.toContinuousMap (e.toEquiv p) := by
        let G'' : GaussMap F := {
          toContinuousMap := ⟨fun x => appendLinePlane (G.toContinuousMap (e.toEquiv.symm x)), by
            apply Continuous.subtype_mk
            exact (Continuous.matrix_fromBlocks
              (continuous_subtype_val.comp (G.toContinuousMap.continuous.comp hcont))
              continuous_const continuous_const continuous_const).matrix_reindex _ _⟩
          plane_eq := by
            intro x
            obtain ⟨p, rfl⟩ := e.toEquiv.surjective x
            ext w
            change w ∈ plane (appendLinePlane (G.toContinuousMap (e.toEquiv.symm (e.toEquiv p)))) ↔ _
            rw [Equiv.symm_apply_apply, appendLinePlane_mem, G.plane_eq, normalFiber_appendZero e he] }
        have hz := gauss_unique (G := G'') (G' := G') (e.toEquiv p)
        change appendLinePlane (G.toContinuousMap (e.toEquiv.symm (e.toEquiv p))) = _ at hz
        rwa [Equiv.symm_apply_apply] at hz
      exact congrArg Subtype.val hproj
    final := by
      intro x
      change appendLineMatrix (A.matrix (e.toEquiv.symm x)) *
        (appendLineMatrix (A.matrix (e.toEquiv.symm x)))ᵀ = _
      rw [appendLineMatrix_frame, A.final]
      rfl }
  refine ⟨G', A', fun p => ⟨?_, ?_⟩⟩
  · exact congrArg (fun x => stabilize n N (A.classifying x)) (e.toEquiv.symm_apply_apply p)
  · intro w
    change appendLineMatrix (A.matrix (e.toEquiv.symm (e.toEquiv p))) *ᵥ w = _
    rw [Equiv.symm_apply_apply, appendLineMatrix_mulVec]

private theorem appendZero_embedding {q : ℕ}
    (S : Manifold q .euclidean (Euclidean q)) (T : Manifold (q+1) .euclidean (Euclidean (q+1)))
    (hS : euclideanChart q ∈ S.smoothStructure.val)
    (hT : euclideanChart (q+1) ∈ T.smoothStructure.val) :
    IsSmoothEmbedding S T (appendZero q) := by
  let j := appendZero q
  have hchart (p : Euclidean q) : ChartContDiffAt ⊤ (euclideanChart q) (euclideanChart (q+1)) j p :=
    ⟨univ, isOpen_univ, mem_univ _, j, j.contDiff.contDiffOn, Filter.EventuallyEq.rfl⟩
  have hs : IsSmoothMap S T j := by
    intro p
    exact (SmoothManifolds.manifoldContDiffAt_iff_oneChart ⊤ _ _
      S.smoothStructure.property.1 T.smoothStructure.property.1 j p).mpr
      ⟨j.continuous.continuousAt, euclideanChart q, hS, euclideanChart (q+1), hT,
        mem_univ _, mem_univ _, hchart p⟩
  refine ⟨hs, appendZero_injective q, ?_, ?_⟩
  · intro p
    have hJ : chartDerivative (euclideanChart q) (euclideanChart (q+1)) j p = j :=
      coordinateDerivative_eq _ _ _ (mem_univ _) _ ⟨j, j.hasFDerivAt, Filter.EventuallyEq.rfl⟩
    have hreg := SmoothManifolds.manifoldContDiff_of_le ⊤ 1 _ _ j le_top hs
    apply (SmoothManifolds.MapClasses.chart_invariants S T j hreg p
      (euclideanChart q) (euclideanChart (q+1)) hS hT (mem_univ _) (mem_univ _)).2.1.mpr
    rw [hJ]
    exact appendZero_injective q
  · have hleft : Function.LeftInverse (fun x : Euclidean (q+1) => Fin.init x) j := by
      intro x
      change Fin.init (appendZero q x) = x
      rw [appendZero_apply]
      exact Fin.init_snoc (α := fun _ => ℝ) 0 x
    have hInit : Continuous (fun x : Euclidean (q+1) => Fin.init x) :=
      continuous_pi fun i => continuous_apply i.castSucc
    let hj : IsEmbedding j := IsEmbedding.of_leftInverse hleft hInit j.continuous
    exact ⟨hj.toHomeomorph, fun _ => rfl⟩

theorem zeroStabilization_exists (E : Embedded d n) :
    ∃ F : Embedded d (n + 1), IsZeroStabilization E F := by
  obtain ⟨T, hT⟩ := JointGeometry.Smooth.euclideanAtlasExists (d + (n + 1))
  let : CompactSpace E.carrier := isCompact_iff_compactSpace.mp E.compact
  have hj := SmoothManifolds.TransversePreimage.smoothEmbedding_comp E.manifold E.ambient T
    Subtype.val (appendZero (d + n)) E.embedding (appendZero_embedding E.ambient T E.standard hT)
  obtain ⟨F, e, hF, he⟩ := embeddedImage E.manifold T hT
    (appendZero (d + n) ∘ Subtype.val) hj
  refine ⟨F, ?_, e, ?_⟩
  · rw [hF]
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p.val, p.property, appendZero_apply p.val |>.symm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, hp⟩, appendZero_apply p⟩
  · intro p
    exact (he p).trans (appendZero_apply p.val)

end StabilizationGeometry

/-- Compare disk coordinates through maps in the same plane. Nonnegative
inner product keeps the interpolation away from zero on the sphere. -/
private theorem diskCoordinateHomotopy {D : Type} [TopologicalSpace D] {k N : ℕ}
    (f g : C(D, Disk k (Fin N)))
    (hP : ∀ x, (f x).val.val.1 = (g x).val.val.1)
    (hpair : ∀ x, 0 ≤ (f x).val.val.2 ⬝ᵥ (g x).val.val.2)
    (faces : D → Prop)
    (hf : ∀ x, faces x → onSphere (f x)) (hg : ∀ x, faces x → onSphere (g x)) :
    ∃ H : C(I × D, Disk k (Fin N)),
      (∀ x, H (0, x) = f x) ∧ (∀ x, H (1, x) = g x) ∧
      ∀ (t : I) x, faces x → onSphere (H (t, x)) := by
  let v (x : D) := (f x).val.val.2
  let w (x : D) := (g x).val.val.2
  let b (p : I × D) := (1 - (p.1 : ℝ)) • v p.2 + (p.1 : ℝ) • w p.2
  let δ (p : I × D) :=
    (1 - (p.1 : ℝ)) * (1 - squaredLength (v p.2)) + (p.1 : ℝ) * (1 - squaredLength (w p.2))
  let L (p : I × D) := squaredLength (b p) + δ p
  have hδ (p : I × D) : 0 ≤ δ p := add_nonneg
    (mul_nonneg (sub_nonneg.mpr p.1.property.2) (sub_nonneg.mpr (f p.2).property))
    (mul_nonneg p.1.property.1 (sub_nonneg.mpr (g p.2).property))
  have hL (p : I × D) : 0 < L p := by
    have hlength : squaredLength (b p) =
        (1 - (p.1 : ℝ))^2 * squaredLength (v p.2) +
          (p.1 : ℝ)^2 * squaredLength (w p.2) +
          (2 * (1 - (p.1 : ℝ)) * (p.1 : ℝ)) * (v p.2 ⬝ᵥ w p.2) := by
      simp only [b, squaredLength, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct]
      simp_rw [show ∀ a b x y : ℝ, (a * x + b * y)^2 =
        a^2 * x^2 + b^2 * y^2 + (2 * a * b) * (x * y) by intros; ring]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum]
    have hv₀ := squaredLength_nonneg (v p.2)
    have hw₀ := squaredLength_nonneg (w p.2)
    have hv₁ : squaredLength (v p.2) ≤ 1 := (f p.2).property
    have hw₁ : squaredLength (w p.2) ≤ 1 := (g p.2).property
    have hcross := mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ))
        (sub_nonneg.mpr p.1.property.2)) p.1.property.1) (hpair p.2)
    by_contra! h
    have hlen : squaredLength (b p) = 0 :=
      le_antisymm (by simpa [L] using le_trans (le_add_of_nonneg_right (hδ p)) h)
        (squaredLength_nonneg _)
    have hd : δ p = 0 := by
      apply le_antisymm _ (hδ p)
      simpa [L, hlen] using h
    have hv : (1 - (p.1 : ℝ))^2 * squaredLength (v p.2) = 0 := by
      nlinarith [mul_nonneg (sq_nonneg (p.1 : ℝ)) hw₀]
    have hw : (p.1 : ℝ)^2 * squaredLength (w p.2) = 0 := by
      nlinarith [mul_nonneg (sq_nonneg (1 - (p.1 : ℝ))) hv₀]
    rcases mul_eq_zero.mp hv with h₀ | h₀
    · have ht : (p.1 : ℝ) = 1 := by nlinarith
      have hz : squaredLength (w p.2) = 0 := by simpa [ht] using hw
      norm_num [δ, ht, hz] at hd
    · rcases mul_eq_zero.mp hw with h₁ | h₁
      · have ht : (p.1 : ℝ) = 0 := by nlinarith
        norm_num [δ, ht, h₀] at hd
      · simp only [δ, h₀, h₁, sub_zero, mul_one, sub_add_cancel] at hd
        exact one_ne_zero hd
  let z (p : I × D) := (Real.sqrt (L p))⁻¹ • b p
  have hzLength (p : I × D) :
      squaredLength (z p) = squaredLength (b p) / L p := by
    rw [show z p = (Real.sqrt (L p))⁻¹ • b p from rfl, squaredLength_smul,
      inv_pow, Real.sq_sqrt (hL p).le, div_eq_mul_inv, mul_comm]
  have hzFix (p : I × D) : (f p.2).val.val.1.val *ᵥ z p = z p := by
    have hfv := (f p.2).val.property
    have hgw := (g p.2).val.property
    change (f p.2).val.val.1.val *ᵥ v p.2 = v p.2 at hfv
    change (g p.2).val.val.1.val *ᵥ w p.2 = w p.2 at hgw
    rw [← hP] at hgw
    change (f p.2).val.val.1.val *ᵥ ((Real.sqrt (L p))⁻¹ •
      ((1 - (p.1 : ℝ)) • v p.2 + (p.1 : ℝ) • w p.2)) = _
    rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hfv, hgw]
  have hvc : Continuous v := continuous_snd.comp
    (continuous_subtype_val.comp (continuous_subtype_val.comp f.continuous))
  have hwc : Continuous w := continuous_snd.comp
    (continuous_subtype_val.comp (continuous_subtype_val.comp g.continuous))
  have ht : Continuous (fun p : I × D => (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
  have hb : Continuous b :=
    ((continuous_const.sub ht).smul (hvc.comp continuous_snd)).add (ht.smul (hwc.comp continuous_snd))
  have hδc : Continuous δ :=
    (((continuous_const.sub ht).mul (continuous_const.sub
      (continuous_squaredLength.comp (hvc.comp continuous_snd))))).add
        (ht.mul (continuous_const.sub (continuous_squaredLength.comp (hwc.comp continuous_snd))))
  have hLc : Continuous L := (continuous_squaredLength.comp hb).add hδc
  let H : C(I × D, Disk k (Fin N)) :=
    ⟨fun p => ⟨⟨((f p.2).val.val.1, z p), hzFix p⟩, by
      change squaredLength (z p) ≤ 1
      rw [hzLength, div_le_one (hL p)]
      exact le_add_of_nonneg_right (hδ p)⟩, by
        have hc := (Real.continuous_sqrt.comp hLc).inv₀ (fun p => (Real.sqrt_pos.2 (hL p)).ne')
        exact ((continuous_fst.comp (continuous_subtype_val.comp (continuous_subtype_val.comp
          (f.continuous.comp continuous_snd)))).prodMk (hc.smul hb)).subtype_mk _ |>.subtype_mk _⟩
  refine ⟨H, ?_, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext rfl ?_
    have hb₀ : b (0, x) = v x := by change (1 - (0 : ℝ)) • v x + (0 : ℝ) • w x = _; simp
    have hδ₀ : δ (0, x) = 1 - squaredLength (v x) := by
      change (1 - (0 : ℝ)) * (1 - squaredLength (v x)) + 0 * _ = _
      ring
    have hL₀ : L (0, x) = 1 := by dsimp only [L]; rw [hb₀, hδ₀]; ring
    change (Real.sqrt (L (0, x)))⁻¹ • b (0, x) = v x
    rw [hL₀, hb₀, Real.sqrt_one, inv_one, one_smul]
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext (hP x) ?_
    have hb₁ : b (1, x) = w x := by change (1 - (1 : ℝ)) • v x + (1 : ℝ) • w x = _; simp
    have hδ₁ : δ (1, x) = 1 - squaredLength (w x) := by
      change (1 - (1 : ℝ)) * (1 - squaredLength (v x)) + 1 * _ = _
      ring
    have hL₁ : L (1, x) = 1 := by dsimp only [L]; rw [hb₁, hδ₁]; ring
    change (Real.sqrt (L (1, x)))⁻¹ • b (1, x) = w x
    rw [hL₁, hb₁, Real.sqrt_one, inv_one, one_smul]
  · intro t x hx
    change squaredLength (z (t, x)) = 1
    have hδ₀ : δ (t, x) = 0 := by
      change (1 - (t : ℝ)) * (1 - squaredLength (v x)) + (t : ℝ) * (1 - squaredLength (w x)) = 0
      rw [show squaredLength (v x) = 1 from hf x hx, show squaredLength (w x) = 1 from hg x hx]
      ring
    rw [hzLength, show L (t, x) = squaredLength (b (t, x)) by simp [L, hδ₀], div_self]
    exact (show 0 < squaredLength (b (t, x)) by simpa [L, hδ₀] using hL (t, x)).ne'


section StableColimit

private def castLoop {a b : ℕ} {X Y : BasedSpace.{0}} (h : a = b) (h' : X = Y) :
    CubicalLoop a X → CubicalLoop b Y :=
  cast (by rw [h, h'])

private theorem castLoop_quotient {a b : ℕ} {X Y : BasedSpace.{0}}
    (h : a = b) (h' : X = Y) (f : CubicalLoop a X) :
    cast (by rw [h, h'] : Additive (HomotopyGroup.Pi a X X.point) =
      Additive (HomotopyGroup.Pi b Y Y.point)) (Additive.ofMul (Quotient.mk'' f)) =
      Additive.ofMul (Quotient.mk'' (castLoop h h' f)) := by
  cases h
  cases h'
  rfl

private theorem castLoop_mapSuspend {a b : ℕ} {X X' Y Y' : BasedSpace.{0}}
    (h : a = b) (hX : X = X') (hY : Y = Y')
    (m : BasedMap (suspension X) Y) (m' : BasedMap (suspension X') Y')
    (hm : HEq m m') (f : CubicalLoop a X) :
    castLoop (congrArg (· + 1) h) hY (mapLoop m (suspendLoop f)) =
      mapLoop m' (suspendLoop (castLoop h hX f)) := by
  cases h
  cases hX
  cases hY
  cases eq_of_heq hm
  rfl

private theorem stableClass_formula {d n k : ℕ} (maps : StructureMaps)
    (hn : tailStart (d : ℤ) ≤ n) (hk : k = n - tailStart (d : ℤ))
    (hs : n = tailStart (d : ℤ) + k) (hd : d + n = excessDegree (d : ℤ) + k + 2)
    (f : CubicalLoop (d + n) (thomStage n)) :
    stableClass maps hn f =
      (colimit.ι (stablePiDiagram (thomSpectrum maps) (d : ℤ)) k).hom
        (Additive.ofMul (Quotient.mk'' (castLoop hd (congrArg thomStage hs) f))) := by
  subst k
  unfold stableClass
  simp only [eq_mpr_eq_cast, cast_cast]
  rw [castLoop_quotient hd (congrArg thomStage hs)]
  rfl

/-- Suspension along the actual structure map gives the same sequential
colimit element. -/
theorem stableClass_suspension (maps : StructureMaps) (hn : tailStart (d : ℤ) ≤ n)
    (f : CubicalLoop (d + n) (thomStage n)) :
    stableClass maps (n := n + 1) (by omega : tailStart (d : ℤ) ≤ n + 1)
      (mapLoop (maps n) (suspendLoop f)) = stableClass maps hn f := by
  let k := n - tailStart (d : ℤ)
  have hs : n = tailStart (d : ℤ) + k := by dsimp [k]; omega
  have hd : d + n = excessDegree (d : ℤ) + k + 2 := by
    have h := tail_degree (d : ℤ) k
    rw [← hs] at h
    omega
  have hk' : k + 1 = n + 1 - tailStart (d : ℤ) := by dsimp [k]; omega
  have hs' : n + 1 = tailStart (d : ℤ) + (k + 1) := by omega
  have hd' : d + (n + 1) = excessDegree (d : ℤ) + (k + 1) + 2 := by omega
  rw [stableClass_formula maps _ hk' hs' hd',
      stableClass_formula maps hn rfl hs hd]
  have hmap : HEq (maps n) (maps (tailStart (d : ℤ) + k)) := by
    generalize tailStart (d : ℤ) + k = a at hs
    cases hs
    rfl
  have h := castLoop_mapSuspend hd (congrArg thomStage hs)
    (congrArg thomStage hs') (maps n) (maps (tailStart (d : ℤ) + k)) hmap f
  have he :
      castLoop hd' (congrArg thomStage hs') (mapLoop (maps n) (suspendLoop f)) =
        mapLoop (maps (tailStart (d : ℤ) + k))
          (suspendLoop (castLoop hd (congrArg thomStage hs) f)) := h
  erw [he]
  let D := stablePiDiagram (thomSpectrum maps) (d : ℤ)
  let a : D.obj k := Additive.ofMul (Quotient.mk'' (castLoop hd (congrArg thomStage hs) f))
  let hi := D.map (homOfLE (Nat.le_succ k))
  have hι : (colimit.ι D (k + 1)).hom (hi.hom a) = (colimit.ι D k).hom a := by
    simpa only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply, hi] using
      DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
      (colimit.w D (homOfLE (Nat.le_succ k)))) a
  have hia : hi.hom a = Additive.ofMul (Quotient.mk''
      (mapLoop (maps (tailStart (d : ℤ) + k))
        (suspendLoop (castLoop hd (congrArg thomStage hs) f)))) := by
    change (D.map (homOfLE (Nat.le_succ k))).hom a = _
    dsimp only [D, stablePiDiagram]
    rw [Functor.ofSequence_map_homOfLE_succ]
    rfl
  rw [hia] at hι
  exact hι

end StableColimit

section StabilizedCollapse

open private continuous_lineParameter from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MO
open private continuous_orderedDisk continuous_lineDisk stabilizeDisk_boundary_iff
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MO
open private continuousBlockDisk from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalBundle

private theorem commonPlacements (E : Embedded d n) (F : Embedded d (n + 1)) :
    ∃ (U : Placement E) (V : Placement F), U.radius = V.radius ∧ U.extent = V.extent ∧ U.radius < U.extent := by
  obtain ⟨U⟩ := placementExists E
  obtain ⟨V⟩ := placementExists F
  let r := min U.radius V.radius
  have hr := lt_min U.radius_pos V.radius_pos
  let L := max (max U.extent V.extent) (r + 1)
  have hL : r < L := (lt_add_one r).trans_le (le_max_right _ _)
  have shrink {m : ℕ} {E' : Embedded d m} (U' : Placement E')
      (hle : r ≤ U'.radius) (hLe : U'.extent ≤ L) :
      ∃ U'' : Placement E', U''.radius = r ∧ U''.extent = L := by
    refine ⟨⟨U'.tube, r, hr, hle.trans_lt U'.radius_lt, L, hr.trans hL, ?_⟩, rfl, rfl⟩
    exact fun z hz i => (U'.inside z (hz.trans ((sq_le_sq₀ hr.le U'.radius_pos.le).mpr hle)) i).trans_le hLe
  obtain ⟨U', hU', hLU⟩ := shrink U (min_le_left _ _) ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨V', hV', hLV⟩ := shrink V (min_le_right _ _) ((le_max_right _ _).trans (le_max_left _ _))
  exact ⟨U', V', hU'.trans hV'.symm, hLU.trans hLV.symm, by simpa [hU', hLU] using hL⟩

private theorem compactLineDisk : CompactSpace LineDisk := by
  have h : {x : ℝ | x^2 ≤ 1} = Metric.closedBall 0 1 := by
    ext x
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    change x^2 ≤ 1 ↔ |x| ≤ 1
    simpa only [sq_abs, one_pow] using (sq_le_sq₀ (abs_nonneg x) zero_le_one)
  have hc : IsCompact {x : ℝ | x^2 ≤ 1} := h.symm ▸ isCompact_closedBall (0 : ℝ) 1
  exact isCompact_iff_compactSpace.mp hc

private def capDisk {k N : ℕ} (p : Tautological k (Fin N)) : Disk k (Fin N) :=
  ⟨scaleTotal (Real.sqrt (max 1 (squaredLength p.val.2)))⁻¹ p, by
    change squaredLength ((Real.sqrt (max 1 (squaredLength p.val.2)))⁻¹ • p.val.2) ≤ 1
    have h : 0 < max 1 (squaredLength p.val.2) := zero_lt_one.trans_le (le_max_left _ _)
    rw [squaredLength_smul, inv_pow, Real.sq_sqrt h.le, ← div_eq_inv_mul, div_le_one h]
    exact le_max_right _ _⟩

private theorem capDisk_onSphere {k N : ℕ} {p : Tautological k (Fin N)}
    (h : 1 ≤ squaredLength p.val.2) : onSphere (capDisk p) := by
  change squaredLength ((Real.sqrt (max 1 (squaredLength p.val.2)))⁻¹ • p.val.2) = 1
  rw [squaredLength_smul, inv_pow, max_eq_right h, Real.sq_sqrt (zero_le_one.trans h),
    inv_mul_cancel₀ (zero_lt_one.trans_le h).ne']

private theorem capDisk_eq {k N : ℕ} (p : Tautological k (Fin N)) (h : squaredLength p.val.2 ≤ 1) :
    capDisk p = ⟨p, h⟩ := by
  apply Subtype.ext
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change (Real.sqrt (max 1 (squaredLength p.val.2)))⁻¹ • p.val.2 = p.val.2
  rw [max_eq_left h, Real.sqrt_one, inv_one, one_smul]

private theorem continuous_capDisk {k N : ℕ} : Continuous (capDisk (k := k) (N := N)) := by
  have hv : Continuous (fun p : Tautological k (Fin N) => p.val.2) :=
    continuous_snd.comp continuous_subtype_val
  have hL : Continuous (fun p : Tautological k (Fin N) => max 1 (squaredLength p.val.2)) :=
    continuous_const.max (continuous_squaredLength.comp hv)
  have h := (Real.continuous_sqrt.comp hL).inv₀ (fun p =>
    (Real.sqrt_pos.2 (zero_lt_one.trans_le (le_max_left _ (squaredLength p.val.2)))).ne')
  exact ((continuous_fst.comp continuous_subtype_val).prodMk (h.smul hv)).subtype_mk _ |>.subtype_mk _

private def productVector {n N : ℕ} (a : ℝ) (p : Disk n (Fin N)) :
    Tautological (n + 1) (Fin (1 + N)) :=
  changeTotalRank (Nat.add_comm 1 n) (reindexTotal finSumFinEquiv
    (blockTotal (⟨(line, fun _ => a), by simp [line]⟩ : Tautological 1 (Fin 1)) p.val))

private theorem continuous_productVector {n N : ℕ} :
    Continuous (fun p : ℝ × Disk n (Fin N) => productVector p.1 p.2) := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    exact (Continuous.matrix_fromBlocks continuous_const continuous_const continuous_const
      (continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_snd))))).matrix_reindex _ _
  · apply continuous_pi
    intro i
    change Continuous (fun p : ℝ × Disk n (Fin N) =>
      Sum.elim (fun _ : Fin 1 => p.1) p.2.val.val.2 (finSumFinEquiv.symm i))
    cases finSumFinEquiv.symm i
    · exact continuous_fst
    · exact (continuous_apply _).comp (continuous_snd.comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_snd)))

private theorem productVector_length {n N : ℕ} {a : ℝ} {p : Disk n (Fin N)} :
    squaredLength (productVector a p).val.2 = a^2 + squaredLength p.val.val.2 := by
  change squaredLength ((Sum.elim (fun _ : Fin 1 => a) p.val.val.2) ∘ finSumFinEquiv.symm) = _
  rw [squaredLength_reindex, squaredLength_block]
  simp [squaredLength]

private theorem length_snoc {q : ℕ} (v : Euclidean q) (y : ℝ) :
    squaredLength (Fin.snoc v y : Euclidean (q + 1)) = squaredLength v + y^2 := by
  unfold squaredLength
  rw [Fin.sum_univ_castSucc]
  simp

set_option maxHeartbeats 800000 in
private theorem continuous_stabilizeDisk {n N : ℕ} :
    Continuous (fun p : LineDisk × Disk n (Fin N) => stabilizeDisk n N p.1 p.2) := by
  have h := (@continuousBlockDisk 1 n (Fin 1) (Fin N) _ _).comp
    ((continuous_lineDisk.comp (continuous_fst : Continuous (Prod.fst : LineDisk × Disk n (Fin N) → _))).prodMk
      continuous_snd)
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    apply continuous_matrix
    intro i j
    exact ((continuous_subtype_val.comp (continuous_fst.comp
      (continuous_subtype_val.comp (continuous_subtype_val.comp h))))).matrix_elem
        (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
  · exact continuous_pi fun i => (continuous_apply (finSumFinEquiv.symm i)).comp
      (continuous_snd.comp (continuous_subtype_val.comp (continuous_subtype_val.comp h)))

set_option maxHeartbeats 800000 in
private theorem stabilization_disk_homotopy {n N : ℕ} {R : ℝ} (hR : 1 ≤ R) :
    ∃ H : C(I × (LineDisk × Disk n (Fin N)), Disk (n + 1) (Fin (1 + N))),
      (∀ p, H (0, p) = stabilizeDisk n N p.1 p.2) ∧
      (∀ p, H (1, p) = capDisk (productVector (R * p.1.val) p.2)) ∧
      ∀ (t : I) (p : LineDisk × Disk n (Fin N)),
        p.1.val ^ 2 = 1 ∨ onSphere p.2 → onSphere (H (t, p)) := by
  let f : C(LineDisk × Disk n (Fin N), Disk (n + 1) (Fin (1 + N))) :=
    ⟨_, continuous_stabilizeDisk⟩
  let g : C(LineDisk × Disk n (Fin N), Disk (n + 1) (Fin (1 + N))) :=
    ⟨fun p => capDisk (productVector (R * p.1.val) p.2),
      continuous_capDisk.comp (continuous_productVector.comp
        ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd))⟩
  refine diskCoordinateHomotopy f g (fun _ => rfl) ?_ _ ?_ ?_
  · rintro ⟨a, p⟩
    let S := (Real.sqrt (max 1 (squaredLength (productVector (R * a.val) p).val.2)))⁻¹
    have hS : 0 ≤ S := inv_nonneg.mpr (Real.sqrt_nonneg _)
    unfold dotProduct
    rw [← finSumFinEquiv.sum_comp]
    apply Finset.sum_nonneg
    rintro (i | j) _
    · simp only [f, g, ContinuousMap.coe_mk, stabilizeDisk, reindexDisk, reindexTotal, blockDisk,
        roundBlock, blockTotal, scaleTotal, changeTotalRank, productVector, capDisk, Pi.smul_apply,
        Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
      change 0 ≤ (Real.sqrt (1 - squaredLength p.val.val.2 / 2) * a.val) * (S * (R * a.val))
      calc
        _ = (Real.sqrt (1 - squaredLength p.val.val.2 / 2) * S * R) * a.val^2 := by ring
        _ ≥ 0 := mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hS)
          (zero_le_one.trans hR)) (sq_nonneg _)
    · simp only [f, g, ContinuousMap.coe_mk, stabilizeDisk, reindexDisk, reindexTotal, blockDisk,
        roundBlock, blockTotal, scaleTotal, changeTotalRank, productVector, capDisk, Pi.smul_apply,
        Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
      change 0 ≤ (Real.sqrt (1 - squaredLength (lineDisk a).val.val.2 / 2) * p.val.val.2 j) *
          (S * p.val.val.2 j)
      calc
        _ = (Real.sqrt (1 - squaredLength (lineDisk a).val.val.2 / 2) * S) * (p.val.val.2 j)^2 := by ring
        _ ≥ 0 := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hS) (sq_nonneg _)
  · exact fun p hp => (stabilizeDisk_boundary_iff n N p.1 p.2).mpr hp
  · intro p hp
    apply capDisk_onSphere
    rw [productVector_length]
    rcases hp with ha | hb
    · rw [mul_pow, ha, mul_one]
      have hh : 1 ≤ R^2 := by
        simpa only [one_pow] using ((sq_le_sq₀ zero_le_one (zero_le_one.trans hR)).mpr hR)
      exact hh.trans (le_add_of_nonneg_right (squaredLength_nonneg _))
    · change squaredLength p.2.val.val.2 = 1 at hb
      rw [hb]
      linarith [sq_nonneg (R * p.1.val)]

private def productTube (U : Placement E) :
    C(LineDisk × ClosedDisk E U.radius, Euclidean (d + n) × ℝ) :=
  ⟨fun p => (diskAddition U p.2, U.extent * p.1.val),
    ((diskAddition U).continuous.comp continuous_snd).prodMk
      (continuous_const.mul (continuous_subtype_val.comp continuous_fst))⟩

private def productInterior (U : Placement E) : Set (Euclidean (d + n) × ℝ) :=
  innerImage U ×ˢ Ioo (-U.extent) U.extent

private theorem productTube_injective (U : Placement E) :
    Function.Injective (productTube U) := by
  intro a b he
  refine Prod.ext (Subtype.ext ?_) (diskAddition_injective U (congrArg Prod.fst he))
  exact mul_left_cancel₀ U.extent_pos.ne' (congrArg Prod.snd he)

private theorem productInterior_subset_range (U : Placement E) :
    productInterior U ⊆ range (productTube U) := by
  rintro ⟨x, y⟩ ⟨⟨z, hz, rfl⟩, hy⟩
  have ha : |y / U.extent| < 1 := by
    rw [abs_div, abs_of_pos U.extent_pos, div_lt_one U.extent_pos]
    exact abs_lt.mpr hy
  have hsq : (y / U.extent)^2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr ha.le
  let p : LineDisk × ClosedDisk E U.radius := (⟨y / U.extent, hsq⟩, ⟨z, hz.le⟩)
  refine ⟨p, Prod.ext rfl ?_⟩
  change U.extent * (y / U.extent) = y
  exact mul_div_cancel₀ _ U.extent_pos.ne'

private theorem productTube_face (U : Placement E) (p : LineDisk × ClosedDisk E U.radius)
    (hp : productTube U p ∉ productInterior U) :
    p.1.val^2 = 1 ∨ squaredLength p.2.val.val.2 = U.radius^2 := by
  by_contra! h
  apply hp
  have hlen : squaredLength p.2.val.val.2 < U.radius^2 := lt_of_le_of_ne p.2.property h.2
  refine ⟨⟨p.2.val, hlen, rfl⟩, ?_⟩
  change -(U.extent) < U.extent * p.1.val ∧ U.extent * p.1.val < U.extent
  have hs : |p.1.val| < 1 := (sq_lt_sq₀ (abs_nonneg _) zero_le_one).mp
    (by simpa only [sq_abs, one_pow] using lt_of_le_of_ne p.1.property h.1)
  have hh : |U.extent * p.1.val| < U.extent := by
    rw [abs_mul, abs_of_pos U.extent_pos]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hs U.extent_pos
  exact abs_lt.mp hh

private theorem productCollapse {Y : Type} [TopologicalSpace Y] (y : Y) (U : Placement E)
    (G : GaussMap E) (B : C(I × (LineDisk × ClosedDisk E U.radius), Y))
    (hB : ∀ t p, p.1.val^2 = 1 ∨ squaredLength p.2.val.val.2 = U.radius^2 → B (t, p) = y) :
    ∃ H : C(I × (Euclidean (d + n) × ℝ), Y),
      (∀ t p, H (t, productTube U p) = B (t, p)) ∧
      ∀ t p, p ∉ productInterior U → H (t, p) = y := by
  let : CompactSpace LineDisk := compactLineDisk
  let : CompactSpace (ClosedDisk E U.radius) := closedDisk_compact G U.radius_pos.le
  let j : C(I × (LineDisk × ClosedDisk E U.radius), I × (Euclidean (d + n) × ℝ)) :=
    ⟨fun p => (p.1, productTube U p.2), continuous_fst.prodMk ((productTube U).continuous.comp continuous_snd)⟩
  have hj : Function.Injective j :=
    fun _ _ h => Prod.ext
      (congrArg (fun p : I × (Euclidean (d + n) × ℝ) => p.1) h)
      (productTube_injective U (congrArg (fun p : I × (Euclidean (d + n) × ℝ) => p.2) h))
  let s : Set (I × (Euclidean (d + n) × ℝ)) := Prod.snd ⁻¹' productInterior U
  have hs : IsOpen s :=
    ((innerImage_open U).prod isOpen_Ioo).preimage continuous_snd
  have hsr : s ⊆ range j := by
    rintro ⟨t, z⟩ hz
    obtain ⟨p, hp⟩ := productInterior_subset_range U hz
    exact ⟨(t, p), Prod.ext rfl hp⟩
  obtain ⟨H, hH, hp⟩ := extend_from_closed_disk j hj s hs hsr B y
    (fun p hp => hB p.1 p.2 (productTube_face U p.2 hp))
  exact ⟨H, fun t p => hH (t, p), fun t p h => hp (t, p) h⟩

private def snocNormal {F : Embedded d (n + 1)}
    (e : JointGeometry.Smooth.Diffeomorph E.manifold F.manifold)
    (he : ∀ p : E.carrier, (e.toEquiv p).val = Fin.snoc p.val 0)
    (z : NormalTotal E.manifold Subtype.val) (y : ℝ) :
    NormalTotal F.manifold Subtype.val :=
  ⟨(e.toEquiv z.val.1, Fin.snoc z.val.2 y), by
    have h : Fin.init (Fin.snoc z.val.2 y : Euclidean (d + n + 1)) = z.val.2 := Fin.init_snoc _ _
    exact (normalFiber_appendZero e he z.val.1 _).mpr (h.symm ▸ z.property)⟩

private theorem snocNormal_addition {F : Embedded d (n + 1)}
    (e : JointGeometry.Smooth.Diffeomorph E.manifold F.manifold)
    (he : ∀ p : E.carrier, (e.toEquiv p).val = Fin.snoc p.val 0)
    (z : NormalTotal E.manifold Subtype.val) (y : ℝ) :
    normalAddition F.manifold Subtype.val (snocNormal e he z y) =
      Fin.snoc (normalAddition E.manifold Subtype.val z) y := by
  change (e.toEquiv z.val.1).val + Fin.snoc z.val.2 y = _
  rw [he]
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · simp [normalAddition]

private theorem snocNormal_surjective {F : Embedded d (n + 1)}
    (e : JointGeometry.Smooth.Diffeomorph E.manifold F.manifold)
    (he : ∀ p : E.carrier, (e.toEquiv p).val = Fin.snoc p.val 0)
    (w : NormalTotal F.manifold Subtype.val) :
    ∃ (z : NormalTotal E.manifold Subtype.val) (y : ℝ), snocNormal e he z y = w := by
  obtain ⟨p, hp⟩ := e.toEquiv.surjective w.val.1
  have hw := hp.symm ▸ w.property
  let z : NormalTotal E.manifold Subtype.val :=
    ⟨(p, Fin.init w.val.2), (normalFiber_appendZero e he p _).mp hw⟩
  exact ⟨z, w.val.2 (Fin.last _), Subtype.ext (Prod.ext hp (Fin.snoc_init_self _))⟩

private theorem collapse_value {N : ℕ} {G : GaussMap E} {A : NormalMap G N} {U : Placement E}
    {f : CubicalLoop (d + n) (thomStage n)} (hf : IsCollapse U A f)
    (x : Fin (d + n) → I) (z : ClosedDisk E U.radius)
    (he : cubePoint U.extent x = diskAddition U z) :
    f x = finiteToUniversalThom n N (diskClass onSphere (normalizedDisk A U.radius_pos z)) := by
  obtain ⟨p, hp, hv, hx⟩ := hf.1 x z.val z.property he
  have h : p = normalizedDisk A U.radius_pos z := Subtype.ext (Subtype.ext (Prod.ext hp hv))
  rwa [h] at hx

private theorem cubePoint_snoc (L : ℝ) (x : Fin (d + n + 1) → I) :
    cubePoint L x =
      Fin.snoc (cubePoint L (Fin.init x)) (L * (lineParameter (x (Fin.last (d + n)))).val) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [cubePoint, lineParameter]
  · simp [cubePoint, Fin.init]

set_option maxHeartbeats 1200000 in
theorem stabilization : Specs.stabilizationType := by
  intro d n maps hm E F hEF f g hf hg
  obtain ⟨_, e, he⟩ := hEF
  obtain ⟨G, U₀, N, A, hf₀⟩ := hf
  obtain ⟨G', A', hA'⟩ := stabilizedNormalMap A e he
  obtain ⟨U, V, hr, hL, hrL⟩ := commonPlacements E F
  obtain ⟨a, ha⟩ := collapseExists U A
  obtain ⟨b, hb⟩ := collapseExists V A'
  have hfa := tubeAndNormalIndependence ⟨G, U₀, N, A, hf₀⟩ ⟨G, U, N, A, ha⟩
  have hbg := tubeAndNormalIndependence ⟨G', V, 1 + N, A', hb⟩ hg
  refine (mapLoop_homotopic (maps n) (suspendLoop_homotopic hfa)).trans (?_ : GenLoop.Homotopic
    (mapLoop (maps n) (suspendLoop a)) b) |>.trans hbg
  let R := U.extent / U.radius
  have hR : 1 ≤ R := (le_div_iff₀ U.radius_pos).mpr (by simpa using hrL.le)
  obtain ⟨B, hB₀, hB₁, hBf⟩ := stabilization_disk_homotopy (n := n) (N := N) hR
  let P : C(I × (LineDisk × ClosedDisk E U.radius), thomStage (n + 1)) :=
    ⟨fun p => finiteToUniversalThom (n + 1) (1 + N)
        (diskClass onSphere (B (p.1, (p.2.1, normalizedDisk A U.radius_pos p.2.2)))),
      ((JointGeometry.UniversalBundle.continuousThomInclusion (n + 1) (1 + N)).2.comp
        (continuous_finiteDiskClass (n + 1) (1 + N))).comp
        (B.continuous.comp (continuous_fst.prodMk
          ((continuous_fst.comp continuous_snd).prodMk
            ((continuous_normalizedDisk A U.radius_pos).comp (continuous_snd.comp continuous_snd)))))⟩
  obtain ⟨H, hH, hbase⟩ := productCollapse (thomStage (n + 1)).point U G P (by
    intro t p hp
    apply universalDiskClass_boundary
    exact hBf t _ (hp.imp_right (normalizedDisk_onSphere A U.radius_pos p.2)))
  let C : C((Fin (d + n + 1) → I), Euclidean (d + n) × ℝ) :=
    ⟨fun x => (cubePoint U.extent (Fin.init x),
      U.extent * (lineParameter (x (Fin.last (d + n)))).val),
      ((continuous_cubePoint _).comp (continuous_init _)).prodMk
        (continuous_const.mul (continuous_subtype_val.comp
          (continuous_lineParameter.comp (continuous_apply _))))⟩
  have cF (x : Fin (d + n + 1) → I) :
      cubePoint V.extent x = Fin.snoc (C x).1 (C x).2 := by
    rw [← hL]
    exact cubePoint_snoc _ x
  have hy (x : Fin (d + n + 1) → I) (p : LineDisk × ClosedDisk E U.radius)
      (hp : productTube U p = C x) :
      cubePoint V.extent x =
        normalAddition F.manifold Subtype.val (snocNormal e he p.2.val (U.extent * p.1.val)) := by
    rw [cF, snocNormal_addition, ← hp]
    rfl
  have hend₀ (x : Fin (d + n + 1) → I) :
      H (0, C x) = mapLoop (maps n) (suspendLoop a) x := by
    by_cases hx : C x ∈ range (productTube U)
    · obtain ⟨p, hp⟩ := hx
      have he₁ : cubePoint U.extent (Fin.init x) = diskAddition U p.2 :=
        (congrArg Prod.fst hp).symm
      have he₂ : lineParameter (x (Fin.last (d + n))) = p.1 := by
        apply Subtype.ext
        exact (mul_left_cancel₀ U.extent_pos.ne' (congrArg Prod.snd hp)).symm
      rw [← hp, hH]
      change finiteToUniversalThom (n + 1) (1 + N)
        (diskClass onSphere (B (0, (p.1, normalizedDisk A U.radius_pos p.2)))) =
        maps n (suspMk _ (x (Fin.last (d + n))) (a (Fin.init x)))
      rw [hB₀, collapse_value ha _ _ he₁, hm, he₂]
      rfl
    · rw [hbase _ _ (fun h => hx (productInterior_subset_range U h))]
      have hnx : ∀ z : NormalTotal E.manifold Subtype.val,
          squaredLength z.val.2 < U.radius^2 →
          cubePoint U.extent (Fin.init x) ≠ normalAddition E.manifold Subtype.val z := by
        intro z hz h
        apply hx
        exact ⟨(lineParameter (x (Fin.last (d + n))), ⟨z, hz.le⟩), Prod.ext h.symm rfl⟩
      change (thomStage (n + 1)).point =
        maps n (suspMk _ (x (Fin.last (d + n))) (a (Fin.init x)))
      rw [ha.2 _ (fun ⟨z, hz, h⟩ => hnx z hz h),
        suspMk_eq_point (Or.inr (Or.inr rfl)), (maps n).point_eq]
  have hend₁ (x : Fin (d + n + 1) → I) : H (1, C x) = b x := by
    by_cases hx : C x ∈ range (productTube U)
    · obtain ⟨p, hp⟩ := hx
      let w := snocNormal e he p.2.val (U.extent * p.1.val)
      let v := productVector (R * p.1.val) (normalizedDisk A U.radius_pos p.2)
      have hv : squaredLength v.val.2 = U.radius⁻¹ ^ 2 * squaredLength w.val.2 := by
        rw [productVector_length]
        change (R * p.1.val)^2 +
            squaredLength (U.radius⁻¹ • (A.matrix p.2.val.val.1 *ᵥ p.2.val.val.2)) =
          U.radius⁻¹ ^ 2 * squaredLength (Fin.snoc p.2.val.val.2 (U.extent * p.1.val) :
            Euclidean (d + n + 1))
        rw [squaredLength_smul, normalMap_length A p.2.val, length_snoc]
        dsimp [R]
        ring
      have hew : cubePoint V.extent x = normalAddition F.manifold Subtype.val w := hy x p hp
      rw [← hp, hH]
      change finiteToUniversalThom (n + 1) (1 + N)
        (diskClass onSphere (B (1, (p.1, normalizedDisk A U.radius_pos p.2)))) = b x
      rw [hB₁]
      by_cases hw : squaredLength w.val.2 ≤ V.radius^2
      · let w' : ClosedDisk F V.radius := ⟨w, hw⟩
        have hv' : squaredLength v.val.2 ≤ 1 := by
          rw [hv]
          rw [← hr] at hw
          calc
            _ ≤ U.radius⁻¹ ^ 2 * U.radius^2 := mul_le_mul_of_nonneg_left hw (sq_nonneg _)
            _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ U.radius_pos.ne', one_pow]
        have hEq : (⟨v, hv'⟩ : Disk (n + 1) (Fin (1 + N))) =
            normalizedDisk A' V.radius_pos w' := by
          apply Subtype.ext
          apply Subtype.ext
          refine Prod.ext ((hA' p.2.val.val.1).1.symm) ?_
          change (Sum.elim (fun _ : Fin 1 => R * p.1.val)
            (U.radius⁻¹ • (A.matrix p.2.val.val.1 *ᵥ p.2.val.val.2)) ∘ finSumFinEquiv.symm) =
            V.radius⁻¹ • (A'.matrix (e.toEquiv p.2.val.val.1) *ᵥ (Fin.snoc p.2.val.val.2 (U.extent * p.1.val)))
          rw [(hA' p.2.val.val.1).2, Fin.init_snoc, ← hr]
          funext i
          cases hi : (finSumFinEquiv (m := 1) (n := N)).symm i with
          | inl j => simp [hi, R, div_eq_mul_inv]; ring
          | inr j => simp [hi]
        rw [capDisk_eq v hv', hEq]
        exact (collapse_value hb x w' hew).symm
      · have hbig : V.radius^2 < squaredLength w.val.2 := lt_of_not_ge hw
        have hv' : 1 ≤ squaredLength v.val.2 := by
          rw [← hr] at hbig
          rw [hv]
          have hmul := mul_le_mul_of_nonneg_left hbig.le (sq_nonneg U.radius⁻¹)
          rwa [← mul_pow, inv_mul_cancel₀ U.radius_pos.ne', one_pow] at hmul
        rw [universalDiskClass_boundary (capDisk_onSphere hv')]
        symm
        apply hb.2
        rintro ⟨w₀, hw₀, he₀⟩
        obtain ⟨z₀, y₀, rfl⟩ := snocNormal_surjective e he w₀
        have hsum : squaredLength z₀.val.2 + y₀^2 < V.radius^2 := by
          change squaredLength (Fin.snoc z₀.val.2 y₀ : Euclidean (d + n + 1)) < V.radius^2 at hw₀
          rwa [length_snoc] at hw₀
        let z₀' : ClosedDisk E U.radius := ⟨z₀, by rw [hr]; linarith [sq_nonneg y₀]⟩
        have he' := hew.symm.trans he₀
        change normalAddition F.manifold Subtype.val (snocNormal e he p.2.val (U.extent * p.1.val)) = _ at he'
        rw [snocNormal_addition, snocNormal_addition] at he'
        have hez := congrArg Fin.init he'
        have hey := congrArg (fun w : Euclidean (d + n + 1) => w (Fin.last (d + n))) he'
        change (Fin.snoc (normalAddition E.manifold Subtype.val p.2.val) (U.extent * p.1.val) :
          Euclidean (d + n + 1)) (Fin.last (d + n)) =
          (Fin.snoc (normalAddition E.manifold Subtype.val z₀) y₀ :
            Euclidean (d + n + 1)) (Fin.last (d + n)) at hey
        simp only [Fin.init_snoc] at hez
        have heY : U.extent * p.1.val = y₀ := by simpa only [Fin.snoc_last] using hey
        have hzz : p.2 = z₀' := diskAddition_injective U hez
        have hww : w = snocNormal e he z₀ y₀ := by
          change snocNormal e he p.2.val (U.extent * p.1.val) = _
          rw [hzz, heY]
        exact (lt_asymm hbig) (hww.symm ▸ hw₀)
    · rw [hbase _ _ (fun h => hx (productInterior_subset_range U h))]
      symm
      apply hb.2
      rintro ⟨w, hw, hwe⟩
      obtain ⟨z, y, rfl⟩ := snocNormal_surjective e he w
      rw [cF, snocNormal_addition] at hwe
      have hx' := congrArg Fin.init hwe
      have hy' := congrArg (fun w : Euclidean (d + n + 1) => w (Fin.last (d + n))) hwe
      change (Fin.snoc (C x).1 (C x).2 : Euclidean (d + n + 1)) (Fin.last (d + n)) =
        (Fin.snoc (normalAddition E.manifold Subtype.val z) y :
          Euclidean (d + n + 1)) (Fin.last (d + n)) at hy'
      simp only [Fin.init_snoc] at hx'
      have hY : (C x).2 = y := by simpa only [Fin.snoc_last] using hy'
      change squaredLength (Fin.snoc z.val.2 y : Euclidean (d + n + 1)) < V.radius^2 at hw
      rw [length_snoc, ← hr] at hw
      have hl : |y| < U.extent := ((sq_lt_sq₀ (abs_nonneg _) U.radius_pos.le).mp
        (by rw [sq_abs]; linarith [squaredLength_nonneg z.val.2])).trans hrL
      exact hx (productInterior_subset_range U
        ⟨⟨z, by linarith [sq_nonneg y], hx'⟩, hY ▸ abs_lt.mp hl⟩)
  refine ⟨{ toFun := fun p => H (p.1, C p.2)
            continuous_toFun := H.continuous.comp (continuous_fst.prodMk (C.continuous.comp continuous_snd))
            map_zero_left := hend₀
            map_one_left := hend₁
            prop' := ?_ }⟩
  intro t x hx
  let a' := mapLoop (maps n) (suspendLoop a)
  change H (t, C x) = a' x
  rw [GenLoop.boundary a' x hx]
  apply hbase
  rintro ⟨⟨z, hz, hez⟩, hy⟩
  obtain ⟨i, hi⟩ := cubePoint_boundary U.extent_pos hx
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · have he' := congrFun (cubePoint_snoc U.extent x) j.castSucc
    rw [Fin.snoc_castSucc] at he'
    change cubePoint U.extent x j.castSucc = (C x).1 j at he'
    rw [he', hez] at hi
    exact ((U.inside z hz.le j).ne hi)
  · have he' := congrFun (cubePoint_snoc U.extent x) (Fin.last (d + n))
    rw [Fin.snoc_last] at he'
    change cubePoint U.extent x (Fin.last (d + n)) = (C x).2 at he'
    rw [he'] at hi
    exact ((abs_lt.mpr hy).ne hi)

/-- A finite succession of zero-coordinate extensions produces no change to
the element represented in the colimit. The coordinate condition records the
placement in the larger ambient space. -/
theorem stabilizeTo {m : ℕ} (maps : StructureMaps) (hm : UsesLineStabilization maps)
    (hn : tailStart (d : ℤ) ≤ n) (h : n ≤ m)
    (E : Embedded d n) (f : CubicalLoop (d + n) (thomStage n))
    (hf : IsEmbeddedCollapse E f) :
    ∃ (F : Embedded d m) (e : JointGeometry.Smooth.Diffeomorph E.manifold F.manifold)
      (g : CubicalLoop (d + m) (thomStage m)),
      IsEmbeddedCollapse F g ∧ stableClass maps (hn.trans h) g = stableClass maps hn f ∧
      ∀ p : E.carrier, ∀ i : Fin (d + m),
        (e.toEquiv p).val i = if hi : i.val < d + n then p.val ⟨i.val, hi⟩ else 0 := by
  induction m, h using Nat.le_induction with
  | base =>
    have hDiff := SmoothManifolds.manifoldContDiff_id ⊤ E.manifold.smoothStructure.val
      E.manifold.smoothStructure.property.1
    refine ⟨E, ⟨Equiv.refl _, hDiff, hDiff⟩, f, hf, rfl, ?_⟩
    intro p i
    change p.val i = (if hi : i.val < d + n then p.val ⟨i.val, hi⟩ else 0)
    rw [dite_eq_left i.isLt]
  | succ m hm' ih =>
    obtain ⟨F, e, g, hg, hfg, he⟩ := ih
    obtain ⟨F', hF'⟩ := zeroStabilization_exists F
    obtain ⟨g', hg'⟩ := gaussCollapseExists F'
    have hg'' := gaussCollapse_isEmbeddedCollapse hg'
    have heq := stabilization maps hm hF' hg hg''
    obtain ⟨_, e', he'⟩ := hF'
    let D : JointGeometry.Smooth.Diffeomorph E.manifold F'.manifold :=
      ⟨e.toEquiv.trans e'.toEquiv,
        SmoothManifolds.manifoldContDiff_comp ⊤ _ _ _ F.manifold.smoothStructure.property.1.1
          _ _ e.contDiff_toFun e'.contDiff_toFun,
        SmoothManifolds.manifoldContDiff_comp ⊤ _ _ _ F.manifold.smoothStructure.property.1.1
          _ _ e'.contDiff_invFun e.contDiff_invFun⟩
    refine ⟨F', D, g', hg'', ?_, ?_⟩
    · exact (stableClass_of_homotopic maps _ heq).symm.trans
        ((stableClass_suspension maps (hn.trans hm') g).trans hfg)
    · intro p i
      change (e'.toEquiv (e.toEquiv p)).val i = _
      rw [he']
      change (Fin.snoc (e.toEquiv p).val (0 : ℝ) : Euclidean (d + m + 1)) i = _
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · rw [Fin.snoc_castSucc]
        exact he p j
      · have hlast : ¬ (Fin.last (d + m)).val < d + n := by
          simp only [Fin.val_last]
          omega
        split
        · exact False.elim (hlast ‹_›)
        · exact Fin.snoc_last (α := fun _ => ℝ) _ _

end StabilizedCollapse

/-- A collared disk bundle in a slab produces a based homotopy of its end
collapses. The endpoint conditions describe the disk maps on the closed
support and their value off the open support. -/
theorem homotopic_of_slab_disk {D : Type} [TopologicalSpace D] [CompactSpace D]
    {q : ℕ} {Y : BasedSpace.{0}} {f g : CubicalLoop q Y}
    (L : ℝ) (j : C(D, I × Euclidean q)) (hj : Function.Injective j)
    (U : Set (I × Euclidean q)) (hU : IsOpen U) (hUrange : U ⊆ range j)
    (b : C(D, Y)) (hb : ∀ z, j z ∉ U → b z = Y.point)
    (hside : ∀ (t : I) (x : Fin q → I), x ∈ Cube.boundary (Fin q) → (t, cubePoint L x) ∉ U)
    (hf : ∀ x z, j z = (0, cubePoint L x) → b z = f x)
    (hg : ∀ x z, j z = (1, cubePoint L x) → b z = g x)
    (hf' : ∀ x, (0, cubePoint L x) ∉ U → f x = Y.point)
    (hg' : ∀ x, (1, cubePoint L x) ∉ U → g x = Y.point) : GenLoop.Homotopic f g := by
  obtain ⟨F, hF, hbase⟩ := extend_from_closed_disk j hj U hU hUrange b Y.point hb
  let H : C(I × (Fin q → I), Y) :=
    F.comp ⟨fun p => (p.1, cubePoint L p.2), continuous_fst.prodMk
      ((continuous_cubePoint L).comp continuous_snd)⟩
  have hend (t : I) (a : CubicalLoop q Y)
      (ha : ∀ x z, j z = (t, cubePoint L x) → b z = a x)
      (ha' : ∀ x, (t, cubePoint L x) ∉ U → a x = Y.point) (x : Fin q → I) :
      H (t, x) = a x := by
    change F (t, cubePoint L x) = a x
    by_cases h : (t, cubePoint L x) ∈ U
    · obtain ⟨z, hz⟩ := hUrange h
      exact (congrArg F hz.symm).trans ((hF z).trans (ha x z hz))
    · exact (hbase _ h).trans (ha' x h).symm
  refine ⟨{ toFun := H
            continuous_toFun := H.continuous
            map_zero_left := hend 0 f hf hf'
            map_one_left := hend 1 g hg hg'
            prop' := ?_ }⟩
  intro t x hx
  change F (t, cubePoint L x) = f x
  rw [GenLoop.boundary f x hx]
  exact hbase _ (hside t x hx)

/-- Uniform shrinking around the zero section. This applies to a slab target
as soon as interior and product-collar charts supply the local open embeddings. -/
theorem uniform_normal_disk_of_local {X Z : Type} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Z] [T2Space Z] [RegularSpace Z] [ParacompactSpace Z] {q : ℕ}
    (N : X → Submodule ℝ (Euclidean q))
    (F : {p : X × Euclidean q // p.2 ∈ N p.1} → Z) (hF : Continuous F)
    (hzero : IsEmbedding (fun x : X => F ⟨(x, 0), (N x).zero_mem⟩))
    (hloc : ∀ x : X, ∃ U : Set {p : X × Euclidean q // p.2 ∈ N p.1},
      IsOpen U ∧ ⟨(x, 0), (N x).zero_mem⟩ ∈ U ∧
      IsOpenEmbedding (U.domRestrict F)) :
    ∃ r > 0, IsOpenEmbedding
      ({p : {p : X × Euclidean q // p.2 ∈ N p.1} | squaredLength p.val.2 < r^2}.domRestrict F) := by
  let D := {p : X × Euclidean q // p.2 ∈ N p.1}
  let z : X → D := fun x => ⟨(x, 0), (N x).zero_mem⟩
  let zIso : X ≃ₜ range z :=
    (IsEmbedding.of_leftInverse (f := fun p : D => p.val.1) (g := z) (fun _ => rfl)
      ((continuous_fst.comp continuous_subtype_val) : Continuous (fun p : D => p.val.1))
      ((continuous_id.prodMk continuous_const).subtype_mk _)).toHomeomorph
  have hz : IsEmbedding ((range z).domRestrict F) := by
    convert hzero.comp zIso.symm.isEmbedding using 1
    funext p
    exact congrArg (fun u : range z => F u.val) (zIso.apply_symm_apply p).symm
  have hZ : IsClosed (F '' range z) := by
    rw [← range_comp]
    exact (isCompact_range hzero.continuous).isClosed
  obtain ⟨V, hV, hzV, hinj⟩ := SmoothManifolds.injective_shrinking_of_isClosed_image
    F (range z) hF hz hZ (by
      rintro p ⟨x, rfl⟩
      obtain ⟨U, hU, hx, he⟩ := hloc x
      exact ⟨U, hU, hx, fun a ha b hb hab =>
        congrArg (fun v : U => v.val) (he.injective (show U.domRestrict F ⟨a, ha⟩ =
          U.domRestrict F ⟨b, hb⟩ from hab))⟩)
  let OpenSets := {U : Set D // IsOpen U ∧ IsOpenEmbedding (U.domRestrict F)}
  let W : Set D := ⋃ U : OpenSets, U.val
  have hW : IsOpen W := isOpen_iUnion fun U => U.property.1
  have hzW (x : X) : z x ∈ W := by
    obtain ⟨U, hU, hx, he⟩ := hloc x
    exact mem_iUnion.mpr ⟨⟨U, hU, he⟩, hx⟩
  obtain ⟨O, hO, heO⟩ := isOpen_induced_iff.mp (hV.inter hW)
  have hOzero : (univ : Set X) ×ˢ ({0} : Set (Euclidean q)) ⊆ O := by
    rintro ⟨x, v⟩ ⟨_, hv⟩
    have : v = 0 := hv
    subst v
    have hi : z x ∈ V ∩ W := ⟨hzV (mem_range_self x), hzW x⟩
    rw [← heO] at hi
    exact hi
  obtain ⟨A, B, _, hB, hA, hB₀, hAB⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hO hOzero
  obtain ⟨r, hr, hrB⟩ := Metric.isOpen_iff.mp hB 0 (hB₀ (mem_singleton _))
  let U : Set D := {p | squaredLength p.val.2 < r^2}
  have hU : IsOpen U := isOpen_lt (continuous_squaredLength.comp
    (continuous_snd.comp continuous_subtype_val)) continuous_const
  have hsub : U ⊆ V ∩ W := by
    intro p hp
    rw [← heO]
    apply hAB
    refine ⟨hA (mem_univ _), hrB ?_⟩
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr]
    intro i
    rw [Real.norm_eq_abs]
    exact (sq_lt_sq₀ (abs_nonneg _) hr.le).mp
      (by rw [sq_abs]; exact (coordinate_sq_le p.val.2 i).trans_lt hp)
  refine ⟨r, hr, IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hF.comp continuous_subtype_val) ?_ ?_⟩
  · intro a b he
    exact Subtype.ext (hinj (hsub a.property).1 (hsub b.property).1 he)
  · intro s hs
    have hsD : IsOpen (Subtype.val '' s) := hU.isOpenMap_subtype_val s hs
    let S : Set Z := ⋃ V' : OpenSets, F '' (Subtype.val '' s ∩ V'.val)
    have ho (V' : OpenSets) : IsOpen (F '' (Subtype.val '' s ∩ V'.val)) := by
      convert V'.property.2.isOpenMap _ (hsD.preimage continuous_subtype_val) using 1
      ext y
      constructor
      · rintro ⟨p, ⟨hp, hpV⟩, rfl⟩
        exact ⟨⟨p, hpV⟩, hp, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p.val, ⟨hp, p.property⟩, rfl⟩
    have he : U.domRestrict F '' s = S := by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨V', hpV⟩ := mem_iUnion.mp (hsub p.property).2
        exact mem_iUnion.mpr ⟨V', p.val, ⟨mem_image_of_mem _ hp, hpV⟩, rfl⟩
      · intro hy
        obtain ⟨V', p, ⟨⟨u, hu, rfl⟩, _⟩, rfl⟩ := mem_iUnion.mp hy
        exact ⟨u, hu, rfl⟩
    rw [he]
    exact isOpen_iUnion ho

end

end JointGeometry.PTCollapse.Closed
