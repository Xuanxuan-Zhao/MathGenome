import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Trace
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Constructions
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Instances.Matrix

namespace JointGeometry.UniversalBundle

open Matrix
open scoped Matrix
noncomputable section

/-- The orthogonal projector model, with the subspace topology in the real
matrix entries. The trace condition specifies the rank of the image. -/
def ProjectorCondition {ι : Type} [Fintype ι] (n : ℕ) (P : Matrix ι ι ℝ) : Prop :=
  Pᵀ = P ∧ P * P = P ∧ P.trace = (n : ℝ)

abbrev Projectors (n : ℕ) (ι : Type) [Fintype ι] :=
  {P : Matrix ι ι ℝ // ProjectorCondition n P}

abbrev Grassmannian (n N : ℕ) := Projectors n (Fin N)

/-- The fiber is the image of the projector, equivalently its fixed space. -/
def plane {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (P : Projectors n ι) :
    Submodule ℝ (ι → ℝ) :=
  LinearMap.range P.val.toLin'

/-- Total space with the subspace topology in projector and vector coordinates. -/
abbrev Tautological (n : ℕ) (ι : Type) [Fintype ι] :=
  {p : Projectors n ι × (ι → ℝ) // p.1.val *ᵥ p.2 = p.2}

def squaredLength {ι : Type} [Fintype ι] (v : ι → ℝ) : ℝ :=
  ∑ i, (v i)^2

abbrev Disk (n : ℕ) (ι : Type) [Fintype ι] :=
  {p : Tautological n ι // squaredLength p.val.2 ≤ 1}

def onSphere {n : ℕ} {ι : Type} [Fintype ι] (p : Disk n ι) : Prop :=
  squaredLength p.val.val.2 = 1

abbrev Sphere (n : ℕ) (ι : Type) [Fintype ι] :=
  {p : Disk n ι // onSphere p}

/-- A coordinate graph frame and the matrix of its orthogonal projector. -/
def graphFrame {ι κ : Type} [DecidableEq ι] (T : Matrix κ ι ℝ) :
    Matrix (ι ⊕ κ) ι ℝ :=
  .fromRows 1 T

def graphProjector {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (T : Matrix κ ι ℝ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  let G := graphFrame T
  G * (Gᵀ * G)⁻¹ * Gᵀ

/-- The inverse graph formula on the chart where the upper-left block is invertible. -/
def graphCoordinate {ι κ : Type} [Fintype ι] [DecidableEq ι]
    (P : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) : Matrix κ ι ℝ :=
  P.toBlocks₂₁ * P.toBlocks₁₁⁻¹

abbrev GraphChartDomain (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] :=
  {P : Projectors (Fintype.card ι) (ι ⊕ κ) // P.val.toBlocks₁₁.det ≠ 0}

abbrev TautologicalChartDomain (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] :=
  {p : Tautological (Fintype.card ι) (ι ⊕ κ) // p.val.1.val.toBlocks₁₁.det ≠ 0}

def blockSum {n m : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    (P : Projectors n ι) (Q : Projectors m κ) : Projectors (n + m) (ι ⊕ κ) :=
  ⟨Matrix.fromBlocks P.val 0 0 Q.val, by
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.fromBlocks_transpose, P.property.1, Q.property.1]
      simp
    · rw [Matrix.fromBlocks_multiply]
      simp [P.property.2.1, Q.property.2.1]
    · unfold Matrix.trace
      rw [Fintype.sum_sum_type, Nat.cast_add]
      exact congrArg₂ (· + ·) P.property.2.2 Q.property.2.2⟩

def reindex {n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (P : Projectors n ι) : Projectors n κ := by
  classical
  refine ⟨Matrix.reindex e e P.val, ?_, ?_, ?_⟩
  · change Matrix.reindex e e P.valᵀ = _
    rw [P.property.1]
  · change Matrix.reindexRingEquiv ℝ e P.val * Matrix.reindexRingEquiv ℝ e P.val =
        Matrix.reindexRingEquiv ℝ e P.val
    rw [← map_mul, P.property.2.1]
  · exact (e.symm.sum_comp (fun i => P.val i i)).trans P.property.2.2

def zeroPlane (ι : Type) [Fintype ι] : Projectors 0 ι :=
  ⟨0, by simp [ProjectorCondition]⟩

def line : Grassmannian 1 1 :=
  ⟨1, by simp [ProjectorCondition]⟩

def changeRank {n m : ℕ} {ι : Type} [Fintype ι] (h : n = m)
    (P : Projectors n ι) : Projectors m ι :=
  ⟨P.val, by simpa only [← h] using P.property⟩

/-- Append a zero ambient coordinate without changing the fiber. -/
def coordinateInclusion (n N : ℕ) (P : Grassmannian n N) : Grassmannian n (N + 1) :=
  changeRank (Nat.add_zero n) (reindex finSumFinEquiv (blockSum P (zeroPlane (Fin 1))))

/-- Prepend a fixed line. This choice retains its position under stage inclusions. -/
def stabilize (n N : ℕ) (P : Grassmannian n N) : Grassmannian (n + 1) (1 + N) :=
  changeRank (Nat.add_comm 1 n) (reindex finSumFinEquiv (blockSum line P))

def zeroVector {n : ℕ} {ι : Type} [Fintype ι] (P : Projectors n ι) :
    Tautological n ι :=
  ⟨(P, 0), Matrix.mulVec_zero _⟩

def blockTotal {n m : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    (p : Tautological n ι) (q : Tautological m κ) : Tautological (n + m) (ι ⊕ κ) :=
  ⟨(blockSum p.val.1 q.val.1, Sum.elim p.val.2 q.val.2), by
    change Matrix.fromBlocks p.val.1.val 0 0 q.val.1.val *ᵥ _ = _
    rw [Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add,
      p.property, q.property]⟩

def reindexTotal {n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (p : Tautological n ι) : Tautological n κ :=
  ⟨(reindex e p.val.1, p.val.2 ∘ e.symm), by
    change Matrix.reindex e e p.val.1.val *ᵥ _ = _
    rw [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
    simp [Function.comp_assoc, p.property]⟩

def changeTotalRank {n m : ℕ} {ι : Type} [Fintype ι] (h : n = m)
    (p : Tautological n ι) : Tautological m ι :=
  ⟨(changeRank h p.val.1, p.val.2), p.property⟩

def includeTotal (n N : ℕ) (p : Tautological n (Fin N)) :
    Tautological n (Fin (N + 1)) :=
  changeTotalRank (Nat.add_zero n)
    (reindexTotal finSumFinEquiv (blockTotal p (zeroVector (zeroPlane (Fin 1)))))

theorem squaredLength_block {ι κ : Type} [Fintype ι] [Fintype κ]
    (v : ι → ℝ) (w : κ → ℝ) :
    squaredLength (Sum.elim v w) = squaredLength v + squaredLength w :=
  Fintype.sum_sum_type _

theorem squaredLength_reindex {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (v : ι → ℝ) :
    squaredLength (v ∘ e.symm) = squaredLength v :=
  e.symm.sum_comp fun i => (v i)^2

@[simp] theorem squaredLength_includeTotal (n N : ℕ) (p : Tautological n (Fin N)) :
    squaredLength (includeTotal n N p).val.2 = squaredLength p.val.2 := by
  change squaredLength ((Sum.elim p.val.2 (0 : Fin 1 → ℝ)) ∘ finSumFinEquiv.symm) = _
  rw [squaredLength_reindex, squaredLength_block]
  simp [squaredLength]

def includeDisk (n N : ℕ) (p : Disk n (Fin N)) : Disk n (Fin (N + 1)) :=
  ⟨includeTotal n N p.val, by simpa only [squaredLength_includeTotal] using p.property⟩

def scaleTotal {n : ℕ} {ι : Type} [Fintype ι] (c : ℝ) (p : Tautological n ι) :
    Tautological n ι :=
  ⟨(p.val.1, c • p.val.2), by
    rw [Matrix.mulVec_smul, p.property]⟩

theorem squaredLength_smul {ι : Type} [Fintype ι] (c : ℝ) (v : ι → ℝ) :
    squaredLength (c • v) = c^2 * squaredLength v := by
  simp only [squaredLength, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

theorem squaredLength_nonneg {ι : Type} [Fintype ι] (v : ι → ℝ) :
    0 ≤ squaredLength v :=
  Finset.sum_nonneg fun i _ => sq_nonneg (v i)

/-- Replace the product of round disks by a round disk in the direct sum.
The two boundary faces map to the sphere. The two scalar factors are
`sqrt (1 - ‖w‖² / 2)` and `sqrt (1 - ‖v‖² / 2)`. -/
def roundBlock {n m : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    (p : Disk n ι) (q : Disk m κ) : Tautological (n + m) (ι ⊕ κ) :=
  blockTotal
    (scaleTotal (Real.sqrt (1 - squaredLength q.val.val.2 / 2)) p.val)
    (scaleTotal (Real.sqrt (1 - squaredLength p.val.val.2 / 2)) q.val)

theorem roundBlock_length {n m : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    (p : Disk n ι) (q : Disk m κ) :
    squaredLength (roundBlock p q).val.2 =
      1 - (1 - squaredLength p.val.val.2) * (1 - squaredLength q.val.val.2) := by
  have hp := p.property
  have hq := q.property
  change squaredLength (Sum.elim (_ • p.val.val.2) (_ • q.val.val.2)) = _
  rw [squaredLength_block, squaredLength_smul, squaredLength_smul,
    Real.sq_sqrt (by linarith : 0 ≤ 1 - squaredLength q.val.val.2 / 2),
    Real.sq_sqrt (by linarith : 0 ≤ 1 - squaredLength p.val.val.2 / 2)]
  ring

def blockDisk {n m : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    (p : Disk n ι) (q : Disk m κ) : Disk (n + m) (ι ⊕ κ) :=
  ⟨roundBlock p q, by
    rw [roundBlock_length]
    exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr p.property) (sub_nonneg.mpr q.property))⟩

def reindexDisk {n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (p : Disk n ι) : Disk n κ :=
  ⟨reindexTotal e p.val, (squaredLength_reindex e p.val.val.2).trans_le p.property⟩

abbrev LineDisk := {t : ℝ // t^2 ≤ 1}

def lineDisk (t : LineDisk) : Disk 1 (Fin 1) :=
  ⟨⟨(line, fun _ => t.val), by simp [line]⟩, by simpa [squaredLength] using t.property⟩

def stabilizeDisk (n N : ℕ) (t : LineDisk) (p : Disk n (Fin N)) :
    Disk (n + 1) (Fin (1 + N)) :=
  let q := reindexDisk finSumFinEquiv (blockDisk (lineDisk t) p)
  ⟨changeTotalRank (Nat.add_comm 1 n) q.val, q.property⟩

/-- The final topology on the union is the quotient of the topological sum of
the stages with each point identified with its image in the next stage. -/
inductive Next {X : ℕ → Type} (f : (N : ℕ) → X N → X (N + 1)) :
    (Σ N, X N) → (Σ N, X N) → Prop
  | step (N : ℕ) (x : X N) : Next f ⟨N, x⟩ ⟨N + 1, f N x⟩

abbrev CWLimit {X : ℕ → Type} (f : (N : ℕ) → X N → X (N + 1)) :=
  Quot (Next f)

def ofStage {X : ℕ → Type} (f : (N : ℕ) → X N → X (N + 1))
    (N : ℕ) (x : X N) : CWLimit f := Quot.mk _ ⟨N, x⟩

def colimitDesc {X : ℕ → Type} {Y : Type} {f : (N : ℕ) → X N → X (N + 1)}
    (g : (N : ℕ) → X N → Y) (h : ∀ N x, g (N + 1) (f N x) = g N x) :
    CWLimit f → Y :=
  Quot.lift (fun p => g p.1 p.2) (by
    intro a b hab
    cases hab with
    | step N x => exact (h N x).symm)

abbrev BO (n : ℕ) := CWLimit (coordinateInclusion n)

def basedCollapseRel {D : Type} (S : D → Prop) (x y : Unit ⊕ D) : Prop :=
  (Sum.elim (fun _ => True) S x) ∧ (Sum.elim (fun _ => True) S y)

abbrev BasedCollapse {D : Type} (S : D → Prop) := Quot (basedCollapseRel S)
abbrev FiniteThom (n : ℕ) (ι : Type) [Fintype ι] :=
  BasedCollapse (@onSphere n ι _)

def basepoint {D : Type} (S : D → Prop) : BasedCollapse S :=
  Quot.mk _ (Sum.inl ())

def diskClass {D : Type} (S : D → Prop) (d : D) : BasedCollapse S :=
  Quot.mk _ (Sum.inr d)


abbrev UniversalTotal (n : ℕ) := CWLimit (includeTotal n)

def universalProjection (n : ℕ) : UniversalTotal n → BO n :=
  colimitDesc (fun N p => ofStage (coordinateInclusion n) N p.val.1) (fun N p =>
    (Quot.sound (Next.step (f := coordinateInclusion n) N p.val.1)).symm)

abbrev UniversalDisk (n : ℕ) := CWLimit (includeDisk n)

def universalSquaredLength (n : ℕ) : UniversalDisk n → ℝ :=
  colimitDesc (fun _ p => squaredLength p.val.val.2)
    (fun N p => squaredLength_includeTotal n N p.val)

def universalOnSphere (n : ℕ) (p : UniversalDisk n) : Prop :=
  universalSquaredLength n p = 1

abbrev UniversalThom (n : ℕ) := BasedCollapse (universalOnSphere n)

def collapseMap {D E : Type} {S : D → Prop} {T : E → Prop} (f : D → E)
    (hf : ∀ d, S d → T (f d)) : BasedCollapse S → BasedCollapse T :=
  Quot.map (Sum.map id f) (by
    rintro (a | a) (b | b) ⟨ha, hb⟩
    · exact ⟨trivial, trivial⟩
    · exact ⟨trivial, hf b hb⟩
    · exact ⟨hf a ha, trivial⟩
    · exact ⟨hf a ha, hf b hb⟩)

def includeThom (n N : ℕ) : FiniteThom n (Fin N) → FiniteThom n (Fin (N + 1)) :=
  collapseMap (includeDisk n N) (fun p hp => (squaredLength_includeTotal n N p.val).trans hp)

def finiteToUniversalThom (n N : ℕ) : FiniteThom n (Fin N) → UniversalThom n :=
  collapseMap (ofStage (includeDisk n) N) (fun _ h => h)


/-- Representatives of a smash of two Thom quotients. The collapsed subset
is the union of the two sphere faces. This is the product disk model. -/
abbrev ThomProduct (n m : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] :=
  BasedCollapse (fun p : Disk n ι × Disk m κ => onSphere p.1 ∨ onSphere p.2)

def blockThom {n m : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] :
    ThomProduct n m ι κ → FiniteThom (n + m) (ι ⊕ κ) :=
  collapseMap (fun p => blockDisk p.1 p.2) (by
    rintro ⟨p, q⟩ (hp | hq)
    · change squaredLength p.val.val.2 = 1 at hp
      change squaredLength (roundBlock p q).val.2 = 1
      simp [roundBlock_length, hp]
    · change squaredLength q.val.val.2 = 1 at hq
      change squaredLength (roundBlock p q).val.2 = 1
      simp [roundBlock_length, hq])

abbrev ThomSuspension (n N : ℕ) :=
  BasedCollapse (fun p : LineDisk × Disk n (Fin N) => p.1.val^2 = 1 ∨ onSphere p.2)

def stabilizeThom (n N : ℕ) : ThomSuspension n N → FiniteThom (n + 1) (Fin (1 + N)) :=
  collapseMap (fun p => stabilizeDisk n N p.1 p.2) (by
    rintro ⟨t, p⟩ hp
    change squaredLength ((roundBlock (lineDisk t) p).val.2 ∘ finSumFinEquiv.symm) = 1
    rw [squaredLength_reindex, roundBlock_length]
    have ht : squaredLength (lineDisk t).val.val.2 = t.val^2 := by simp [squaredLength, lineDisk]
    rcases hp with ht' | hp
    · simp [ht, ht']
    · change squaredLength p.val.val.2 = 1 at hp
      simp [hp])

end

end JointGeometry.UniversalBundle

namespace Specs.JointGeometry.GEO13_UniversalBundle

open _root_.JointGeometry.UniversalBundle
open scoped Matrix
noncomputable section

def grassmannianType := ℕ → ℕ → Type
def grassmannianValue : grassmannianType := Grassmannian

def tautologicalType := (n : ℕ) → (ι : Type) → [Fintype ι] → Type
def tautologicalValue : tautologicalType := @Tautological

def grassmannianChartType := {ι κ : Type} → [Fintype ι] → [Fintype κ] → [DecidableEq ι] →
  Matrix κ ι ℝ → Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ
def grassmannianChartValue : grassmannianChartType := @graphProjector

def inverseChartType := {ι κ : Type} → [Fintype ι] → [DecidableEq ι] →
  Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ → Matrix κ ι ℝ
def inverseChartValue : inverseChartType := @graphCoordinate

def classifyingSpaceType := ℕ → Type
def classifyingSpaceValue : classifyingSpaceType := BO

def universalBundleType := ℕ → Type
def universalBundleValue : universalBundleType := UniversalTotal

def thomSpaceType := ℕ → Type
def thomSpaceValue : thomSpaceType := UniversalThom

def finiteThomSpaceType := (n : ℕ) → (ι : Type) → [Fintype ι] → Type
def finiteThomSpaceValue : finiteThomSpaceType := @FiniteThom

def lineStabilizationType := (n N : ℕ) → Grassmannian n N → Grassmannian (n + 1) (1 + N)
def lineStabilizationValue : lineStabilizationType := stabilize

def orthogonalSumType := {n m : ℕ} → {ι κ : Type} → [Fintype ι] → [Fintype κ] →
  Projectors n ι → Projectors m κ → Projectors (n + m) (ι ⊕ κ)
def orthogonalSumValue : orthogonalSumType := @blockSum

def thomStabilizationType := (n N : ℕ) → ThomSuspension n N → FiniteThom (n + 1) (Fin (1 + N))
def thomStabilizationValue : thomStabilizationType := stabilizeThom

def thomBlockSumType := {n m : ℕ} → {ι κ : Type} → [Fintype ι] → [Fintype κ] →
  ThomProduct n m ι κ → FiniteThom (n + m) (ι ⊕ κ)
def thomBlockSumValue : thomBlockSumType := @blockThom

def planeRankType : Prop :=
  ∀ {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (P : Projectors n ι),
    Module.finrank ℝ (plane P) = n

def memPlaneType : Prop :=
  ∀ {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (P : Projectors n ι) (v : ι → ℝ),
    v ∈ plane P ↔ P.val *ᵥ v = v

def orthogonalProjectionType : Prop :=
  ∀ {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (P : Projectors n ι) (u v : ι → ℝ),
    u ∈ plane P → u ⬝ᵥ (v - P.val *ᵥ v) = 0

def continuousCoordinateInclusionType : Prop :=
  ∀ n N, Continuous (coordinateInclusion n N)

def continuousUniversalProjectionType : Prop :=
  ∀ n, Continuous (universalProjection n)

def continuousThomInclusionType : Prop :=
  ∀ n N, Continuous (includeThom n N) ∧ Continuous (finiteToUniversalThom n N)

def continuousThomBlockSumType : Prop :=
  ∀ {n m : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ], Continuous (@blockThom n m ι κ _ _)

def continuousThomStabilizationType : Prop :=
  ∀ n N, Continuous (stabilizeThom n N)

def rankZeroThomType : Prop :=
  ∀ N, ∃ e : FiniteThom 0 (Fin N) ≃ₜ Bool, e (basepoint _) = false

def universalRankZeroThomType : Prop :=
  ∃ e : UniversalThom 0 ≃ₜ Bool, e (basepoint _) = false

def continuousFromBOType : Prop :=
  ∀ {n : ℕ} {Y : Type} [TopologicalSpace Y] (f : BO n → Y),
    Continuous f ↔ ∀ N, Continuous (f ∘ ofStage (coordinateInclusion n) N)

def projectorPlaneBijectionType : Prop :=
  ∀ (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (V : Submodule ℝ (ι → ℝ)), Module.finrank ℝ V = n →
      ∃! P : Projectors n ι, plane P = V

def graphChartHomeomorphType : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι],
    ∃ e : Matrix κ ι ℝ ≃ₜ GraphChartDomain ι κ,
      (∀ T, (e T).val.val = graphProjector T) ∧
      (∀ P, e.symm P = graphCoordinate P.val.val)

def tautologicalGraphTrivializationType : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι],
    ∃ e : (GraphChartDomain ι κ × (ι → ℝ)) ≃ₜ TautologicalChartDomain ι κ,
      ∀ P x, (e (P, x)).val.val =
        (P.val, graphFrame (graphCoordinate P.val.val) *ᵥ x)

def universalStabilizationType : Prop :=
  ∀ n, ∃ f : BO n → BO (n + 1), Continuous f ∧
    ∀ N (P : Grassmannian n N),
      f (ofStage (coordinateInclusion n) N P) =
        ofStage (coordinateInclusion (n + 1)) (1 + N) (stabilize n N P)

def continuousFromUniversalThomType : Prop :=
  ∀ {n : ℕ} {Y : Type} [TopologicalSpace Y] (f : UniversalThom n → Y),
    Continuous f ↔ ∀ N, Continuous (f ∘ finiteToUniversalThom n N)

end

end Specs.JointGeometry.GEO13_UniversalBundle
