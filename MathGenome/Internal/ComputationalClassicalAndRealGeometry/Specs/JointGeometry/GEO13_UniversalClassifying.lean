import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Grassmann
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.VectorBundle.Basic

namespace JointGeometry.UniversalClassifying

open Matrix Set Topology UniversalBundle
open scoped Matrix ContinuousMap

noncomputable section

/-- Orthonormal frames, with basis vectors as columns. -/
abbrev FiniteFrames (n N : ℕ) :=
  {A : Matrix (Fin N) (Fin n) ℝ // Aᵀ * A = 1}

def includeFrame (n N : ℕ) (A : FiniteFrames n N) : FiniteFrames n (N + 1) :=
  ⟨(Matrix.fromRows A.val 0).submatrix finSumFinEquiv.symm id, by
    rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv _ _ _ finSumFinEquiv.symm]
    simp [Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows, A.property]⟩

abbrev Frames (n : ℕ) := CWLimit (includeFrame n)

abbrev Orthogonal (n : ℕ) := Matrix.orthogonalGroup (Fin n) ℝ

/-- Span of a frame, represented by its orthogonal projector. -/
def finiteSpan {n N : ℕ} (A : FiniteFrames n N) : Grassmannian n N :=
  ⟨A.val * A.valᵀ, by
    refine ⟨by simp, ?_, ?_⟩
    · rw [Matrix.mul_assoc A.val, ← Matrix.mul_assoc A.valᵀ,
        A.property, Matrix.one_mul]
    · rw [Matrix.trace_mul_comm, A.property]
      simp⟩

def span (n : ℕ) : Frames n → BO n :=
  colimitDesc (fun N A => ofStage (coordinateInclusion n) N (finiteSpan A)) (by
    intro N A
    have h : finiteSpan (includeFrame n N A) = coordinateInclusion n N (finiteSpan A) := by
      apply Subtype.ext
      change (Matrix.fromRows A.val 0).submatrix finSumFinEquiv.symm id *
        ((Matrix.fromRows A.val 0).submatrix finSumFinEquiv.symm id)ᵀ = _
      rw [Matrix.transpose_submatrix, ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
      simp [coordinateInclusion, changeRank, UniversalBundle.reindex, blockSum, zeroPlane,
        finiteSpan, Matrix.reindex_apply, Matrix.transpose_fromRows,
        ← Matrix.fromRows_fromCols_eq_fromBlocks]
      congr 1
      ext (i | i) (j | j) <;> rfl
    rw [h]
    exact (Quot.sound (Next.step _ _)).symm)

def finiteAction {n N : ℕ} (A : FiniteFrames n N) (g : Orthogonal n) :
    FiniteFrames n N :=
  ⟨A.val * g.val, by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A.valᵀ,
      A.property, Matrix.one_mul]
    exact (Matrix.mem_orthogonalGroup_iff' _ _).1 g.property⟩

def act {n : ℕ} (A : Frames n) (g : Orthogonal n) : Frames n :=
  colimitDesc (fun N B => ofStage (includeFrame n) N (finiteAction B g)) (by
    intro N B
    have h : finiteAction (includeFrame n N B) g = includeFrame n N (finiteAction B g) := by
      apply Subtype.ext
      change (Matrix.fromRows B.val 0).submatrix finSumFinEquiv.symm id * g.val =
        (Matrix.fromRows (B.val * g.val) 0).submatrix finSumFinEquiv.symm id
      calc
        _ = (Matrix.fromRows B.val 0 * g.val).submatrix finSumFinEquiv.symm id :=
          (Matrix.submatrix_mul _ _ _ id _ Function.bijective_id).symm
        _ = _ := by rw [Matrix.fromRows_mul, Matrix.zero_mul]
    rw [h]
    exact (Quot.sound (Next.step _ _)).symm) A

/-- The associated vector-bundle quotient for the standard left action of O(n). -/
abbrev AssociatedTotal (n : ℕ) :=
  Quot (fun p q : Frames n × (Fin n → ℝ) =>
    ∃ g : Orthogonal n, p.1 = act q.1 g ∧ q.2 = g.val *ᵥ p.2)

/-- The subgroup of independent sign changes of the ordered frame. -/
def IsSignChange {n : ℕ} (g : Orthogonal n) : Prop :=
  ∀ i j, i ≠ j → g.val i j = 0

abbrev FrameSignQuotient (n : ℕ) :=
  Quot (fun A B : Frames n => ∃ g : Orthogonal n, IsSignChange g ∧ act A g = B)

/-- The rank-one frame determined by an individual column. -/
def columnFrame {n N : ℕ} (A : FiniteFrames n N) (i : Fin n) : FiniteFrames 1 N :=
  ⟨A.val.submatrix id (fun _ => i), by
    ext j k
    have h := congrFun (congrFun A.property i) i
    rw [Subsingleton.elim k j, Matrix.one_apply_eq]
    simpa [Matrix.mul_apply, Matrix.submatrix_apply] using h⟩

def orderedLines {n N : ℕ} (A : FiniteFrames n N) : Fin n → BO 1 :=
  fun i => ofStage (coordinateInclusion 1) N (finiteSpan (columnFrame A i))

/-- In the finite-stage model, a tuple of ordered orthogonal lines is represented
simultaneously by the columns of an orthonormal frame. -/
abbrev OrderedFlags (n : ℕ) :=
  {L : Fin n → BO 1 // ∃ (N : ℕ) (A : FiniteFrames n N), orderedLines A = L}

/-- Zero extension of the vector coordinate of the accepted tautological total space. -/
def universalVector (n : ℕ) : UniversalTotal n → ℕ → ℝ :=
  colimitDesc (fun N p j => if h : j < N then p.val.2 ⟨j, h⟩ else 0) (by
    intro N p
    funext j
    by_cases hj : j < N
    · have hj' : j < N + 1 := by omega
      simp only [dite_eq_left hj, dite_eq_left hj']
      change Sum.elim p.val.2 (0 : Fin 1 → ℝ) (finSumFinEquiv.symm ⟨j, hj'⟩) = _
      have he : finSumFinEquiv.symm ⟨j, hj'⟩ = Sum.inl ⟨j, hj⟩ := by
        apply finSumFinEquiv.injective
        rw [Equiv.apply_symm_apply]
        rfl
      rw [he]
      rfl
    · rw [dite_eq_right hj]
      by_cases hj' : j < N + 1
      · rw [dite_eq_left hj']
        change Sum.elim p.val.2 (0 : Fin 1 → ℝ) (finSumFinEquiv.symm ⟨j, hj'⟩) = _
        have he : finSumFinEquiv.symm ⟨j, hj'⟩ = Sum.inr 0 := by
          apply finSumFinEquiv.injective
          rw [Equiv.apply_symm_apply]
          change (⟨j, hj'⟩ : Fin (N + 1)) = Fin.natAdd N (0 : Fin 1)
          ext
          simp
          omega
        rw [he]
        rfl
      · rw [dite_eq_right hj'])

abbrev UniversalPullback {B : Type} [TopologicalSpace B] {n : ℕ} (f : C(B, BO n)) :=
  {p : B × UniversalTotal n // universalProjection n p.2 = f p.1}

/-- An isomorphism to the actual tautological pullback, expressed by its homeomorphism
of total spaces and its linear vector coordinates on each fiber. -/
def IsClassifiedBy {B : Type} [TopologicalSpace B] {n : ℕ} (E : B → Type)
    [TopologicalSpace (Bundle.TotalSpace (Fin n → ℝ) E)]
    [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] (f : C(B, BO n)) : Prop :=
  ∃ e : Bundle.TotalSpace (Fin n → ℝ) E ≃ₜ UniversalPullback f,
    (∀ p, (e p).val.1 = p.proj) ∧
    ∀ b, IsLinearMap ℝ (fun v : E b => universalVector n (e ⟨b, v⟩).val.2)

/-- Preservation of the fiberwise linear operations, using the ambient coordinates. -/
def IsomorphicPullbacks {B : Type} [TopologicalSpace B] {n : ℕ}
    (f g : C(B, BO n)) : Prop :=
  ∃ e : UniversalPullback f ≃ₜ UniversalPullback g,
    (∀ p, (e p).val.1 = p.val.1) ∧
    ∀ (p q r : UniversalPullback f) (a : ℝ), p.val.1 = q.val.1 → p.val.1 = r.val.1 →
      universalVector n r.val.2 = a • universalVector n p.val.2 + universalVector n q.val.2 →
      universalVector n (e r).val.2 =
        a • universalVector n (e p).val.2 + universalVector n (e q).val.2

end
end JointGeometry.UniversalClassifying

namespace Specs.JointGeometry.GEO13_UniversalClassifying

open _root_.JointGeometry.UniversalClassifying _root_.JointGeometry.UniversalBundle
open Set Topology
open scoped Matrix

def framesType := ℕ → Type
def framesValue : framesType := Frames
def spanType := (n : ℕ) → Frames n → BO n
noncomputable def spanValue : spanType := span

def compactFramesFactorType : Prop :=
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] (f : C(X, Frames n)),
    ∃ (N : ℕ) (g : C(X, FiniteFrames n N)), ∀ x, ofStage (includeFrame n) N (g x) = f x

/-- The compact-domain formulation in particular null-homotopes every sphere map,
including maps from the zero-sphere. -/
def weaklyContractibleFramesType : Prop :=
  ∀ n, Nonempty (Frames n) ∧
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] (f : C(X, Frames n)),
      ∃ p : Frames n, f.Homotopic (ContinuousMap.const X p)

def principalFrameBundleType : Prop :=
  ∀ n, IsQuotientMap (span n) ∧
    Continuous (fun p : Frames n × Orthogonal n => act p.1 p.2) ∧
    (∀ A : Frames n, act A 1 = A) ∧
    (∀ (A : Frames n) (g h : Orthogonal n), act (act A g) h = act A (g * h)) ∧
    (∀ (A : Frames n) (g : Orthogonal n), span n (act A g) = span n A) ∧
    ∃ (ι : Type) (U : ι → Set (BO n)) (ρ : PartitionOfUnity ι (BO n)),
      ρ.IsSubordinate U ∧ (∀ i, IsOpen (U i)) ∧
      ∀ i, ∃ e : (U i × Orthogonal n) ≃ₜ {A : Frames n // span n A ∈ U i},
        (∀ p, span n (e p).val = p.1.val) ∧
        ∀ u g, (e (u, g)).val = act (e (u, 1)).val g

def associatedTautologicalType : Prop :=
  ∀ n, ∃ e : AssociatedTotal n ≃ₜ UniversalTotal n,
    ∀ (N : ℕ) (A : FiniteFrames n N) (v : Fin n → ℝ),
      e (Quot.mk _ (ofStage (includeFrame n) N A, v)) =
        ofStage (includeTotal n) N ⟨(finiteSpan A, A.val *ᵥ v), by
          change (A.val * A.valᵀ) *ᵥ (A.val *ᵥ v) = _
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, A.property, Matrix.mul_one]⟩

def frameFlagQuotientType : Prop :=
  ∀ n, ∃ e : FrameSignQuotient n ≃ₜ OrderedFlags n,
    ∀ (N : ℕ) (A : FiniteFrames n N),
      (e (Quot.mk _ (ofStage (includeFrame n) N A))).val = orderedLines A

def flagComparisonType : Prop :=
  ∀ n, ∃ e : ContinuousMap.HomotopyEquiv (OrderedFlags n) (Fin n → BO 1),
    ∀ L, e.toFun L = L.val

def homotopicPullbacksType : Prop :=
  ∀ (n : ℕ) (B : Type) [TopologicalSpace B] [T2Space B]
    [Topology.CWComplex (univ : Set B)] (f g : C(B, BO n)),
    f.Homotopic g → IsomorphicPullbacks f g

def bundleClassificationType : Prop :=
  ∀ (n : ℕ) (B : Type) [TopologicalSpace B] [T2Space B]
    [Topology.CWComplex (univ : Set B)] (E : B → Type)
    [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
    [TopologicalSpace (Bundle.TotalSpace (Fin n → ℝ) E)]
    [FiberBundle (Fin n → ℝ) E] [VectorBundle ℝ (Fin n → ℝ) E],
    ∃ f : C(B, BO n), ∀ g : C(B, BO n), IsClassifiedBy E g ↔ f.Homotopic g

end Specs.JointGeometry.GEO13_UniversalClassifying
