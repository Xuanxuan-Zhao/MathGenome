import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_UniversalBundle
import Mathlib.Tactic.FunProp
import Mathlib.LinearAlgebra.Matrix.Rank

namespace JointGeometry.UniversalBundle

open scoped Matrix
open Matrix
open Specs.JointGeometry.GEO13_UniversalBundle
noncomputable section

abbrev grassmannian : grassmannianType := Grassmannian
abbrev tautological : tautologicalType := @Tautological
abbrev grassmannianChart : grassmannianChartType := @graphProjector
abbrev inverseChart : inverseChartType := @graphCoordinate
abbrev classifyingSpace : classifyingSpaceType := BO
abbrev universalBundle : universalBundleType := UniversalTotal
abbrev thomSpace : thomSpaceType := UniversalThom
abbrev finiteThomSpace : finiteThomSpaceType := @FiniteThom
abbrev lineStabilization : lineStabilizationType := stabilize
abbrev orthogonalSum : orthogonalSumType := @blockSum
abbrev thomStabilization : thomStabilizationType := stabilizeThom
abbrev thomBlockSum : thomBlockSumType := @blockThom

private theorem projector_idempotent {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : Projectors n ι) : IsIdempotentElem P.val.toLin' := by
  change P.val.toLin' ∘ₗ P.val.toLin' = P.val.toLin'
  rw [← Matrix.toLin'_mul, P.property.2.1]

private theorem projector_trace {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : Projectors n ι) : LinearMap.trace ℝ (ι → ℝ) P.val.toLin' = (n : ℝ) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ ι), LinearMap.toMatrix_eq_toMatrix',
    LinearMap.toMatrix'_toLin']
  exact P.property.2.2

theorem planeRank : planeRankType := by
  intro n ι _ _ P
  have h := ((LinearMap.isProj_range_iff_isIdempotentElem P.val.toLin').2
    (projector_idempotent P)).trace
  rw [projector_trace P] at h
  exact (Nat.cast_injective (R := ℝ) h).symm

theorem memPlane : memPlaneType := by
  intro n ι _ _ P v
  change (∃ w, P.val *ᵥ w = v) ↔ _
  constructor
  · rintro ⟨w, rfl⟩
    rw [Matrix.mulVec_mulVec, P.property.2.1]
  · exact fun h => ⟨v, h⟩

theorem orthogonalProjection : orthogonalProjectionType := by
  intro n ι _ _ P u v hu
  have hu' := memPlane P u |>.mp hu
  rw [dotProduct_sub, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    P.property.1, hu', sub_self]

private theorem continuous_matrixBlock {n m : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] :
    Continuous (fun p : Projectors n ι × Projectors m κ => (blockSum p.1 p.2).val) := by
  apply continuous_matrix
  rintro (i | i) (j | j)
  exacts [((continuous_subtype_val.comp continuous_fst).matrix_elem i j),
    continuous_const, continuous_const,
    ((continuous_subtype_val.comp continuous_snd).matrix_elem i j)]

theorem continuousCoordinateInclusion : continuousCoordinateInclusionType := by
  intro n N
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  exact (continuous_matrixBlock.comp (continuous_id.prodMk continuous_const)).matrix_elem
    (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)

private theorem continuousOfStage {X : ℕ → Type} [(N : ℕ) → TopologicalSpace (X N)]
    {f : (N : ℕ) → X N → X (N + 1)} (N : ℕ) : Continuous (ofStage f N) :=
  continuous_quot_mk.comp continuous_sigmaMk

private theorem continuousLimit_iff {X : ℕ → Type} {Y : Type}
    [(N : ℕ) → TopologicalSpace (X N)] [TopologicalSpace Y]
    {f : (N : ℕ) → X N → X (N + 1)} (g : CWLimit f → Y) :
    Continuous g ↔ ∀ N, Continuous (g ∘ ofStage f N) := by
  rw [isQuotientMap_quot_mk.continuous_iff, continuous_sigma_iff]
  rfl

theorem continuousFromBO : continuousFromBOType := fun f => continuousLimit_iff f

theorem continuousUniversalProjection : continuousUniversalProjectionType := by
  intro n
  apply (continuousLimit_iff _).2
  intro N
  exact (continuousOfStage N).comp (continuous_fst.comp continuous_subtype_val)

private theorem continuousCollapseMap {D E : Type} [TopologicalSpace D] [TopologicalSpace E]
    {S : D → Prop} {T : E → Prop} {f : D → E} {hf} (h : Continuous f) :
    Continuous (collapseMap (S := S) (T := T) f hf) := by
  apply isQuotientMap_quot_mk.continuous_iff.2
  exact continuous_quot_mk.comp (continuous_sumMap.2 ⟨continuous_id, h⟩)

private theorem continuousIncludeDisk (n N : ℕ) : Continuous (includeDisk n N) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · exact (continuousCoordinateInclusion n N).comp (by fun_prop)
  · apply continuous_pi
    intro i
    change Continuous (fun p : Disk n (Fin N) =>
      Sum.elim p.val.val.2 (0 : Fin 1 → ℝ) (finSumFinEquiv.symm i))
    cases finSumFinEquiv.symm i with
    | inl j => exact (continuous_apply j).comp (by fun_prop)
    | inr j => exact continuous_const

theorem continuousThomInclusion : continuousThomInclusionType := by
  intro n N
  exact ⟨continuousCollapseMap (continuousIncludeDisk n N),
    continuousCollapseMap (continuousOfStage N)⟩

private theorem continuousSquaredLength {ι : Type} [Fintype ι] :
    Continuous (@squaredLength ι _) := by
  unfold squaredLength
  fun_prop

private theorem continuousBlockDisk {n m : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] :
    Continuous (fun p : Disk n ι × Disk m κ => blockDisk p.1 p.2) := by
  have h₁ : Continuous (fun p : Disk n ι × Disk m κ => p.1.val.val.2) := by fun_prop
  have h₂ : Continuous (fun p : Disk n ι × Disk m κ => p.2.val.val.2) := by fun_prop
  have h₃ := continuousSquaredLength.comp h₁
  have h₄ := continuousSquaredLength.comp h₂
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    exact continuous_matrixBlock.comp
      ((continuous_fst.comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_fst))).prodMk
      (continuous_fst.comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_snd))))
  · apply continuous_pi
    rintro (i | i)
    · change Continuous (fun p : Disk n ι × Disk m κ =>
        Real.sqrt (1 - squaredLength p.2.val.val.2 / 2) * p.1.val.val.2 i)
      fun_prop
    · change Continuous (fun p : Disk n ι × Disk m κ =>
        Real.sqrt (1 - squaredLength p.1.val.val.2 / 2) * p.2.val.val.2 i)
      fun_prop

theorem continuousThomBlockSum : continuousThomBlockSumType := by
  intro n m ι κ _ _
  exact continuousCollapseMap continuousBlockDisk

theorem continuousThomStabilization : continuousThomStabilizationType := by
  intro n N
  apply continuousCollapseMap
  have h_line : Continuous lineDisk := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_const.prodMk (continuous_pi fun _ => continuous_subtype_val)
  have h := (@continuousBlockDisk 1 n (Fin 1) (Fin N) _ _).comp
    ((h_line.comp (continuous_fst : Continuous (Prod.fst : LineDisk × Disk n (Fin N) → _))).prodMk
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

private theorem zero_projector_eq_zero {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : Projectors 0 ι) : P.val = 0 := by
  have h : LinearMap.trace ℝ (ι → ℝ) P.val.toLin' = 0 := by
    simpa only [Nat.cast_zero] using projector_trace P
  have hz := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero (projector_idempotent P) h
  simpa using congrArg LinearMap.toMatrix' hz

private theorem zero_disk_vector (N : ℕ) (p : Disk 0 (Fin N)) : p.val.val.2 = 0 := by
  have h := p.val.property
  rw [zero_projector_eq_zero p.val.val.1, Matrix.zero_mulVec] at h
  exact h.symm

private theorem not_onSphere_zero (N : ℕ) (p : Disk 0 (Fin N)) : ¬ onSphere p := by
  simp [onSphere, zero_disk_vector N p, squaredLength]

private def zeroDiskPoint (N : ℕ) : Disk 0 (Fin N) :=
  ⟨zeroVector (zeroPlane _), by simp [zeroVector, squaredLength]⟩

private theorem zero_disk_eq (N : ℕ) (p : Disk 0 (Fin N)) : p = zeroDiskPoint N := by
  apply Subtype.ext
  apply Subtype.ext
  exact Prod.ext (Subtype.ext (zero_projector_eq_zero p.val.val.1)) (zero_disk_vector N p)

private def collapseEmptySphere {D : Type} [TopologicalSpace D] [Subsingleton D]
    (d : D) (S : D → Prop) (hS : ∀ x, ¬ S x) : BasedCollapse S ≃ₜ Bool where
  toFun := Quot.lift (Sum.elim (fun _ => false) (fun _ => true)) (by
    rintro (a | a) (b | b) ⟨ha, hb⟩
    · rfl
    · exact (hS b hb).elim
    · exact (hS a ha).elim
    · rfl)
  invFun b := if b then diskClass S d else basepoint S
  left_inv x := by
    induction x using Quot.ind with
    | mk x =>
      rcases x with (a | a)
      · cases a
        rfl
      · rw [Subsingleton.elim a d]
        rfl
  right_inv b := by cases b <;> rfl
  continuous_toFun := by
    apply isQuotientMap_quot_mk.continuous_iff.2
    exact continuous_sumElim.2 ⟨continuous_const, continuous_const⟩
  continuous_invFun := continuous_of_discreteTopology

theorem rankZeroThom : rankZeroThomType := by
  intro N
  let : Subsingleton (Disk 0 (Fin N)) := ⟨fun p q =>
    (zero_disk_eq N p).trans (zero_disk_eq N q).symm⟩
  exact ⟨collapseEmptySphere (zeroDiskPoint N) onSphere (not_onSphere_zero N), rfl⟩

private theorem universal_zero_disk_eq (p : UniversalDisk 0) :
    p = ofStage (includeDisk 0) 0 (zeroDiskPoint 0) := by
  induction p using Quot.ind with
  | mk p =>
    obtain ⟨N, p⟩ := p
    change ofStage (includeDisk 0) N p = _
    rw [zero_disk_eq N p]
    induction N with
    | zero => rfl
    | succ N ih =>
      have h := Quot.sound (Next.step (f := includeDisk 0) N (zeroDiskPoint N))
      change ofStage (includeDisk 0) N _ = ofStage (includeDisk 0) (N + 1) _ at h
      rw [zero_disk_eq (N + 1) (includeDisk 0 N (zeroDiskPoint N))] at h
      exact h.symm.trans (ih (zeroDiskPoint N))

theorem universalRankZeroThom : universalRankZeroThomType := by
  let d : UniversalDisk 0 := ofStage (includeDisk 0) 0 (zeroDiskPoint 0)
  let : Subsingleton (UniversalDisk 0) := ⟨fun p q =>
    (universal_zero_disk_eq p).trans (universal_zero_disk_eq q).symm⟩
  refine ⟨collapseEmptySphere d (universalOnSphere 0) ?_, rfl⟩
  intro p
  induction p using Quot.ind with
  | mk p => exact not_onSphere_zero p.1 p.2

private theorem graphFrame_injective {ι κ : Type} [Fintype ι] [DecidableEq ι]
    (T : Matrix κ ι ℝ) : Function.Injective (graphFrame T).mulVec := by
  intro x y h
  have he (i : ι) := congrFun h (Sum.inl i)
  ext i
  simpa [graphFrame, Matrix.fromRows_mulVec] using he i

private theorem gram_isUnit {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (G : Matrix κ ι ℝ) (hG : Function.Injective G.mulVec) : IsUnit (Gᵀ * G).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  change Function.Injective (Gᵀ * G).mulVecLin
  rw [← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_transpose_mul_self, LinearMap.ker_eq_bot]
  exact hG

private theorem graphGram_isUnit {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (T : Matrix κ ι ℝ) : IsUnit ((graphFrame T)ᵀ * graphFrame T).det :=
  gram_isUnit _ (graphFrame_injective T)

private theorem frameProjector_condition {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (G : Matrix κ ι ℝ) (hG : Function.Injective G.mulVec) :
    ProjectorCondition (Fintype.card ι) (G * (Gᵀ * G)⁻¹ * Gᵀ) := by
  classical
  let A := Gᵀ * G
  have hA : IsUnit A.det := gram_isUnit G hG
  have hs : Aᵀ = A := by simp [A, Matrix.transpose_mul]
  have hL : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul _ hA
  have hR : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ hA
  change (G * A⁻¹ * Gᵀ)ᵀ = G * A⁻¹ * Gᵀ ∧
    (G * A⁻¹ * Gᵀ) * (G * A⁻¹ * Gᵀ) = G * A⁻¹ * Gᵀ ∧
    (G * A⁻¹ * Gᵀ).trace = _
  refine ⟨?_, ?_, ?_⟩
  · simp [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hs, Matrix.mul_assoc]
  · calc
      (G * A⁻¹ * Gᵀ) * (G * A⁻¹ * Gᵀ) = G * (A⁻¹ * A) * A⁻¹ * Gᵀ := by
        simp [A, Matrix.mul_assoc]
      _ = G * A⁻¹ * Gᵀ := by rw [hL, Matrix.mul_one]
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    change (A * A⁻¹).trace = _
    rw [hR, Matrix.trace_one]

theorem graphProjector_condition {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (T : Matrix κ ι ℝ) : ProjectorCondition (Fintype.card ι) (graphProjector T) :=
  frameProjector_condition _ (graphFrame_injective T)

theorem graphProjector_mulFrame {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (T : Matrix κ ι ℝ) : graphProjector T * graphFrame T = graphFrame T := by
  classical
  have h := Matrix.nonsing_inv_mul _ (graphGram_isUnit T)
  unfold graphProjector
  rw [Matrix.mul_assoc (graphFrame T * _) (graphFrame T)ᵀ, Matrix.mul_assoc, h, Matrix.mul_one]

theorem graphProjector_fixed_iff {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (T : Matrix κ ι ℝ) (v : ι ⊕ κ → ℝ) :
    graphProjector T *ᵥ v = v ↔ ∃ w, graphFrame T *ᵥ w = v := by
  constructor
  · intro h
    refine ⟨((graphFrame T)ᵀ * graphFrame T)⁻¹ *ᵥ ((graphFrame T)ᵀ *ᵥ v), ?_⟩
    simpa only [graphProjector, Matrix.mulVec_mulVec, Matrix.mul_assoc] using h
  · rintro ⟨w, rfl⟩
    rw [Matrix.mulVec_mulVec, graphProjector_mulFrame]

theorem graphCoordinate_projector {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (T : Matrix κ ι ℝ) : graphCoordinate (graphProjector T) = T := by
  classical
  let A := (graphFrame T)ᵀ * graphFrame T
  have he : graphProjector T = Matrix.fromBlocks A⁻¹ (A⁻¹ * Tᵀ)
      (T * A⁻¹) (T * A⁻¹ * Tᵀ) := by
    simp [graphProjector, graphFrame, A, Matrix.transpose_fromRows, Matrix.fromRows_mul]
  unfold graphCoordinate
  rw [he, Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₁₁]
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (Matrix.isUnit_nonsing_inv_det A (graphGram_isUnit T)),
    Matrix.mul_one]

theorem projector_ext_of_plane {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {P Q : Projectors n ι} (h : plane P = plane Q) : P = Q := by
  apply Subtype.ext
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  change P.val *ᵥ v = Q.val *ᵥ v
  let w := P.val *ᵥ v - Q.val *ᵥ v
  have hP : P.val *ᵥ v ∈ plane P := ⟨v, rfl⟩
  have hQ : Q.val *ᵥ v ∈ plane Q := ⟨v, rfl⟩
  have hw : w ∈ plane P := (plane P).sub_mem hP (h ▸ hQ)
  have h₁ := orthogonalProjection P w v hw
  have h₂ := orthogonalProjection Q w v (h ▸ hw)
  apply sub_eq_zero.mp
  change w = 0
  apply dotProduct_self_eq_zero.mp
  calc
    w ⬝ᵥ w = w ⬝ᵥ (v - Q.val *ᵥ v) - w ⬝ᵥ (v - P.val *ᵥ v) := by
      rw [← dotProduct_sub]
      congr 1
      dsimp [w]
      abel
    _ = 0 := by rw [h₁, h₂, sub_self]

theorem plane_exists {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (V : Submodule ℝ (ι → ℝ)) (hV : Module.finrank ℝ V = n) :
    ∃ P : Projectors n ι, plane P = V := by
  classical
  let F : (Fin (Module.finrank ℝ V) → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    V.subtype.comp (Module.finBasis ℝ V).equivFun.symm.toLinearMap
  let G := LinearMap.toMatrix' F
  have hF : G.toLin' = F := Matrix.toLin'_toMatrix' F
  have hG : Function.Injective G.mulVec := by
    change Function.Injective G.toLin'
    rw [hF]
    exact Subtype.val_injective.comp (Module.finBasis ℝ V).equivFun.symm.injective
  let A := Gᵀ * G
  let P : Projectors n ι := changeRank (by simpa using hV)
    ⟨G * A⁻¹ * Gᵀ, frameProjector_condition G hG⟩
  refine ⟨P, Submodule.eq_of_le_of_finrank_eq ?_ ((planeRank P).trans hV.symm)⟩
  rintro w ⟨v, rfl⟩
  change ((G * A⁻¹ * Gᵀ) *ᵥ v) ∈ V
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.toLin'_apply, hF]
  exact Subtype.property _

theorem projector_graphCoordinate {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (P : Projectors (Fintype.card ι) (ι ⊕ κ)) (h : IsUnit P.val.toBlocks₁₁.det) :
    graphProjector (graphCoordinate P.val) = P.val := by
  classical
  let T := graphCoordinate P.val
  let Q : Projectors (Fintype.card ι) (ι ⊕ κ) :=
    ⟨graphProjector T, graphProjector_condition T⟩
  have hC : Matrix.fromRows P.val.toBlocks₁₁ P.val.toBlocks₂₁ = P.val.toCols₁ := by
    ext (i | i) j <;> rfl
  have hFrame : graphFrame T = P.val.toCols₁ * P.val.toBlocks₁₁⁻¹ := by
    rw [← hC, Matrix.fromRows_mul, Matrix.mul_nonsing_inv _ h]
    rfl
  have hCols : P.val * P.val.toCols₁ = P.val.toCols₁ := by
    have he (i : ι ⊕ κ) (j : ι) := congrFun (congrFun P.property.2.1 i) (Sum.inl j)
    ext i j
    simpa only [Matrix.mul_apply, Matrix.toCols₁_apply] using he i j
  have hQP : plane Q ≤ plane P := by
    intro v hv
    obtain ⟨w, rfl⟩ := (graphProjector_fixed_iff T v).mp ((memPlane Q v).mp hv)
    apply (memPlane P _).mpr
    rw [Matrix.mulVec_mulVec, hFrame, ← Matrix.mul_assoc, hCols]
  exact congrArg Subtype.val (projector_ext_of_plane
    (Submodule.eq_of_le_of_finrank_eq hQP ((planeRank Q).trans (planeRank P).symm)))

theorem projectorPlaneBijection : projectorPlaneBijectionType := by
  intro n ι _ _ V h
  obtain ⟨P, hP⟩ := plane_exists V h
  exact ⟨P, hP, fun Q hQ => projector_ext_of_plane (hQ.trans hP.symm)⟩

private theorem graphProjector_upperLeft {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (T : Matrix κ ι ℝ) :
    (graphProjector T).toBlocks₁₁ = ((graphFrame T)ᵀ * graphFrame T)⁻¹ := by
  simp [graphProjector, graphFrame, Matrix.transpose_fromRows, Matrix.fromRows_mul]

private theorem continuousInverseOn {X ι : Type} [TopologicalSpace X]
    [Fintype ι] [DecidableEq ι] {A : X → Matrix ι ι ℝ}
    (hA : Continuous A) (h : ∀ x, (A x).det ≠ 0) :
    Continuous (fun x => (A x)⁻¹) := by
  apply continuous_iff_continuousAt.2
  intro x
  have hd : ContinuousAt Ring.inverse (A x).det := by
    simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ (h x)
  exact (continuousAt_matrix_inv (A x) hd).comp hA.continuousAt

theorem graphChartHomeomorph : graphChartHomeomorphType := by
  intro ι κ _ _ _
  classical
  let toChart : Matrix κ ι ℝ → GraphChartDomain ι κ := fun T =>
    ⟨⟨graphProjector T, graphProjector_condition T⟩, by
      change (graphProjector T).toBlocks₁₁.det ≠ 0
      rw [graphProjector_upperLeft]
      exact isUnit_iff_ne_zero.mp
        (Matrix.isUnit_nonsing_inv_det _ (graphGram_isUnit T))⟩
  let e : Matrix κ ι ℝ ≃ₜ GraphChartDomain ι κ :=
    { toFun := toChart
      invFun := fun P => graphCoordinate P.val.val
      left_inv := graphCoordinate_projector
      right_inv := fun P => Subtype.ext (Subtype.ext
        (projector_graphCoordinate P.val (isUnit_iff_ne_zero.mpr P.property)))
      continuous_toFun := by
        apply Continuous.subtype_mk
        apply Continuous.subtype_mk
        have hG : Continuous (graphFrame : Matrix κ ι ℝ → _) := by
          apply continuous_matrix
          rintro (i | i) j
          · exact continuous_const
          · exact continuous_id.matrix_elem i j
        exact (hG.matrix_mul (continuousInverseOn (hG.matrix_transpose.matrix_mul hG)
          (fun T => isUnit_iff_ne_zero.mp (graphGram_isUnit T)))).matrix_mul hG.matrix_transpose
      continuous_invFun := by
        have hP : Continuous (fun P : GraphChartDomain ι κ => P.val.val) :=
          continuous_subtype_val.comp continuous_subtype_val
        exact (continuous_matrix fun i j => hP.matrix_elem (Sum.inr i) (Sum.inl j)).matrix_mul
          (continuousInverseOn (continuous_matrix fun i j =>
            hP.matrix_elem (Sum.inl i) (Sum.inl j)) (fun P => P.property)) }
  exact ⟨e, fun _ => rfl, fun _ => rfl⟩

theorem tautologicalGraphTrivialization : tautologicalGraphTrivializationType := by
  intro ι κ _ _ _
  classical
  let F := fun P : GraphChartDomain ι κ => graphFrame (graphCoordinate P.val.val)
  have hF (P : GraphChartDomain ι κ) : P.val.val = graphProjector (graphCoordinate P.val.val) :=
    (projector_graphCoordinate P.val (isUnit_iff_ne_zero.mpr P.property)).symm
  have hleft (P : GraphChartDomain ι κ) (x : ι → ℝ) :
      (F P *ᵥ x) ∘ Sum.inl = x := by
    simp [F, graphFrame, Matrix.fromRows_mulVec, Function.comp_def]
  have hRight (p : TautologicalChartDomain ι κ) :
      F ⟨p.val.val.1, p.property⟩ *ᵥ (p.val.val.2 ∘ Sum.inl) = p.val.val.2 := by
    let P : GraphChartDomain ι κ := ⟨p.val.val.1, p.property⟩
    have h := p.val.property
    change P.val.val *ᵥ p.val.val.2 = p.val.val.2 at h
    rw [hF P] at h
    obtain ⟨w, hw⟩ := (graphProjector_fixed_iff _ _).1 h
    change F P *ᵥ w = p.val.val.2 at hw
    rw [← hw, hleft]
  obtain ⟨c, hc, hc'⟩ := graphChartHomeomorph ι κ
  have hCoord : Continuous fun P : GraphChartDomain ι κ => graphCoordinate P.val.val := by
    simpa only [← hc'] using c.symm.continuous
  have hFrame : Continuous F := by
    apply continuous_matrix
    rintro (i | i) j
    · exact continuous_const
    · exact hCoord.matrix_elem i j
  let e : (GraphChartDomain ι κ × (ι → ℝ)) ≃ₜ TautologicalChartDomain ι κ :=
    { toFun := fun p => ⟨⟨(p.1.val, F p.1 *ᵥ p.2), by
        rw [hF p.1, Matrix.mulVec_mulVec, graphProjector_mulFrame]⟩, p.1.property⟩
      invFun := fun p => (⟨p.val.val.1, p.property⟩, p.val.val.2 ∘ Sum.inl)
      left_inv := fun p => Prod.ext (Subtype.ext rfl) (hleft p.1 p.2)
      right_inv := fun p => Subtype.ext (Subtype.ext (Prod.ext rfl (hRight p)))
      continuous_toFun := by
        apply Continuous.subtype_mk
        apply Continuous.subtype_mk
        exact (continuous_subtype_val.comp continuous_fst).prodMk
          ((hFrame.comp continuous_fst).matrix_mulVec continuous_snd)
      continuous_invFun := by
        have hp : Continuous (fun p : TautologicalChartDomain ι κ => p.val.val) := by fun_prop
        exact (Continuous.subtype_mk (continuous_fst.comp hp) _).prodMk
          (continuous_pi fun i => (continuous_apply (Sum.inl i)).comp (continuous_snd.comp hp)) }
  exact ⟨e, fun _ _ => rfl⟩

theorem continuousFromUniversalThom : continuousFromUniversalThomType := by
  intro n Y _ f
  constructor
  · intro hf N
    exact hf.comp (continuousThomInclusion n N).2
  · intro h
    apply isQuotientMap_quot_mk.continuous_iff.2
    apply continuous_sum_dom.2
    constructor
    · exact continuous_of_discreteTopology
    · apply (continuousLimit_iff (f ∘ diskClass _)).2
      intro N
      exact (h N).comp (continuous_quot_mk.comp continuous_inr)

set_option linter.unusedSimpArgs false in
@[simp] theorem stabilize_coordinateInclusion (n N : ℕ) (P : Grassmannian n N) :
    stabilize n (N + 1) (coordinateInclusion n N P) =
      coordinateInclusion (n + 1) (1 + N) (stabilize n N P) := by
  have hfirst (i : Fin 1) :
      (finSumFinEquiv : Fin 1 ⊕ Fin (N + 1) ≃ _).symm
        (Fin.castSucc (Fin.castAdd N i)) = Sum.inl i :=
    finSumFinEquiv_symm_apply_castAdd i
  have hmiddle (i : Fin N) :
      (finSumFinEquiv : Fin 1 ⊕ Fin (N + 1) ≃ _).symm
        (Fin.castSucc (Fin.natAdd 1 i)) = Sum.inr (Fin.castSucc i) :=
    finSumFinEquiv_symm_apply_natAdd (Fin.castSucc i)
  have hlast :
      (finSumFinEquiv : Fin 1 ⊕ Fin (N + 1) ≃ _).symm
        (Fin.last (1 + N)) = Sum.inr (Fin.last N) :=
    finSumFinEquiv_symm_apply_natAdd (Fin.last N)
  apply Subtype.ext
  ext i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  rotate_left
  refine Fin.lastCases ?_ (fun j => ?_) j
  rotate_left 2
  refine Fin.lastCases ?_ (fun i => ?_) i
  rotate_left 2
  refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
  all_goals
    simp only [stabilize, coordinateInclusion, changeRank, reindex, blockSum, Matrix.reindex_apply,
      Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_castSucc,
      finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_last, hfirst, hmiddle, hlast,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, zeroPlane]
    simp only [← Fin.castSucc_castAdd, Fin.natAdd_castSucc, Fin.natAdd_last,
      finSumFinEquiv_symm_apply_castSucc, finSumFinEquiv_symm_last,
      finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Matrix.submatrix_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]

def stabilizeBO (n : ℕ) : BO n → BO (n + 1) :=
  colimitDesc (fun N P => ofStage (coordinateInclusion (n + 1)) (1 + N) (stabilize n N P))
    (fun N P => by
      rw [stabilize_coordinateInclusion]
      exact (Quot.sound (Next.step (f := coordinateInclusion (n + 1)) (1 + N) (stabilize n N P))).symm)

theorem continuousStabilizeBO (n : ℕ) : Continuous (stabilizeBO n) := by
  apply (continuousLimit_iff _).2
  intro N
  apply (continuousOfStage (1 + N)).comp
  change Continuous (stabilize n N)
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  exact (continuous_matrixBlock.comp (continuous_const.prodMk continuous_id)).matrix_elem
    (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)

theorem universalStabilization : universalStabilizationType := by
  intro n
  exact ⟨stabilizeBO n, continuousStabilizeBO n, fun _ _ => rfl⟩

theorem isEmbeddingCoordinateInclusion (n N : ℕ) :
    Topology.IsEmbedding (coordinateInclusion n N) := by
  let f : Grassmannian n (N + 1) → Matrix (Fin N) (Fin N) ℝ :=
    fun P => P.val.submatrix Fin.castSucc Fin.castSucc
  have hc : Continuous f := continuous_matrix fun _ _ => continuous_subtype_val.matrix_elem _ _
  have hf : f ∘ coordinateInclusion n N = Subtype.val := by
    funext P
    ext i j
    simp [f, coordinateInclusion, changeRank, reindex, blockSum, Matrix.reindex_apply]
  have he : Topology.IsEmbedding (f ∘ coordinateInclusion n N) :=
    hf.symm ▸ Topology.IsEmbedding.subtypeVal
  exact he.of_comp (continuousCoordinateInclusion n N) hc

end

end JointGeometry.UniversalBundle
