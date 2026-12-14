import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvSize
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

namespace LocalUniformity.InvLatticeSpec

open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

abbrev CoordinateSpace (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev JointSpace (r d : ℕ) := WithLp 2 (CoordinateSpace r × CoordinateSpace d)

def integerCast {d : ℕ} : (Fin d → ℤ) →ₗ[ℤ] (Fin d → ℝ) where
  toFun z i := z i
  map_add' x y := by ext i; exact Int.cast_add _ _
  map_smul' a z := by
    ext i
    simp only [Pi.smul_apply, RingHom.id_apply, zsmul_eq_mul]
    exact Int.cast_mul _ _

def integerGrid (d : ℕ) : Submodule ℤ (Fin d → ℝ) :=
  LinearMap.range (integerCast (d := d))

/-- Coordinates before the triangular lattice transformation. -/
def latticeCoordinates {r d : ℕ} (N : ℕ) (B : CoordinateSpace r →ₗ[ℝ] CoordinateSpace d) :
    JointSpace r d →ₗ[ℝ] ((Fin r → ℝ) × (Fin d → ℝ)) where
  toFun z := (WithLp.ofLp ((N : ℝ) • z.fst), WithLp.ofLp (B ((N : ℝ) • z.fst) - z.snd))
  map_add' x y := by ext <;> simp [smul_add, add_sub_add_comm]
  map_smul' a z := by
    have h : (N : ℝ) • (a • z.fst) = a • ((N : ℝ) • z.fst) := smul_comm _ _ _
    change (WithLp.ofLp ((N : ℝ) • (a • z.fst)),
      WithLp.ofLp (B ((N : ℝ) • (a • z.fst)) - a • z.snd)) = _
    rw [h, map_smul, ← smul_sub]
    rfl

/-- For positive N these are precisely the pairs (h/N, Bh-m). -/
def jointLattice {r d : ℕ} (N : ℕ) (B : CoordinateSpace r →ₗ[ℝ] CoordinateSpace d) :
    Submodule ℤ (JointSpace r d) :=
  ZLattice.comap ℝ ((integerGrid r).prod (integerGrid d)) (latticeCoordinates N B)

def slice {r d : ℕ} (S : Finset (JointSpace r d)) : Submodule ℝ (JointSpace r d) :=
  Submodule.span ℝ (S : Set (JointSpace r d))

def sliceLattice {r d : ℕ} (N : ℕ) (B : CoordinateSpace r →ₗ[ℝ] CoordinateSpace d)
    (E : Submodule ℝ (JointSpace r d)) : Submodule ℤ E :=
  ZLattice.comap ℝ (jointLattice N B) E.subtype

def verticalInclusion (r d : ℕ) : CoordinateSpace d →ₗ[ℝ] JointSpace r d where
  toFun x := WithLp.toLp 2 (0, x)
  map_add' x y := by
    apply WithLp.ofLp_injective
    change (0, x + y) = (0 + 0, x + y)
    rw [zero_add]
  map_smul' a x := by
    apply WithLp.ofLp_injective
    change (0, a • x) = (a • 0, a • x)
    rw [smul_zero]

def verticalSpace {r d : ℕ} (E : Submodule ℝ (JointSpace r d)) :
    Submodule ℝ (CoordinateSpace d) :=
  E.comap (verticalInclusion r d)

def verticalLattice {d : ℕ} (W : Submodule ℝ (CoordinateSpace d)) : Submodule ℤ W :=
  ZLattice.comap ℝ (integerGrid d) ((EuclideanSpace.equiv (Fin d) ℝ).toLinearMap.comp W.subtype)

/-- The image in the original integer coordinates, before division by N. -/
def projectedLattice {r d : ℕ} (N : ℕ) (B : CoordinateSpace r →ₗ[ℝ] CoordinateSpace d)
    (E : Submodule ℝ (JointSpace r d)) : Submodule ℤ (Fin r → ℤ) :=
  (((sliceLattice N B E).map (E.subtype.restrictScalars ℤ)).map
    (((LinearMap.fst ℝ _ _).comp (latticeCoordinates N B)).restrictScalars ℤ)).comap integerCast

def ballSlab {r d : ℕ} (E : Submodule ℝ (JointSpace r d)) (b : CoordinateSpace d)
    (R η : ℝ) : Set E :=
  {z | ‖z‖ ≤ R ∧ |⟪b, z.val.snd⟫_ℝ| ≤ η}

def firstProjectionStatement : Prop :=
  ∀ (r : ℕ) (C : ℕ), ∃ Cₙ : ℕ, ∀ (A : ℝ) (N d : ℕ), 2 ≤ A →
    InvSizeSpec.LongEnough A Cₙ N →
    ∀ (B : CoordinateSpace r →ₗ[ℝ] CoordinateSpace d)
      (S : Finset (JointSpace r d)) (R : ℝ),
      0 ≤ R → R ≤ InvSizeSpec.Q A C →
      (N : ℝ) ^ r / InvSizeSpec.Q A C ≤ (S.card : ℝ) →
      (∀ z ∈ S, z ∈ jointLattice N B ∧ ‖z‖ ≤ R) →
      Set.InjOn WithLp.fst (S : Set (JointSpace r d)) →
      Function.Surjective ((WithLp.fstₗ 2 ℝ (CoordinateSpace r) (CoordinateSpace d)).comp (slice S).subtype)

def fullSliceLatticeStatement : Prop :=
  ∀ {r d : ℕ} (N : ℕ) (B : CoordinateSpace r →ₗ[ℝ] CoordinateSpace d)
    (S : Finset (JointSpace r d)), 0 < N →
    (∀ z ∈ S, z ∈ jointLattice N B) →
    ∃ h : DiscreteTopology (sliceLattice N B (slice S)),
      @IsZLattice ℝ _ _ _ _ (sliceLattice N B (slice S)) h

def graphStatement : Prop :=
  ∀ {r d : ℕ} (E : Submodule ℝ (JointSpace r d)),
    Function.Surjective ((WithLp.fstₗ 2 ℝ (CoordinateSpace r) (CoordinateSpace d)).comp E.subtype) →
    ∃ T : CoordinateSpace r →L[ℝ] CoordinateSpace d,
      LinearMap.range T.toLinearMap ≤ (verticalSpace E)ᗮ ∧
      ∀ (u : CoordinateSpace r) (x : CoordinateSpace d),
        WithLp.toLp 2 (u, x) ∈ E ↔ x - T u ∈ verticalSpace E

def determinantStatement : Prop :=
  ∀ {r d : ℕ} (N : ℕ) (B : CoordinateSpace r →ₗ[ℝ] CoordinateSpace d)
    (E : Submodule ℝ (JointSpace r d)) (T : CoordinateSpace r →L[ℝ] CoordinateSpace d),
    0 < N → Function.Surjective ((WithLp.fstₗ 2 ℝ (CoordinateSpace r) (CoordinateSpace d)).comp E.subtype) →
    (∃ h : DiscreteTopology (sliceLattice N B E), @IsZLattice ℝ _ _ _ _ (sliceLattice N B E) h) →
    LinearMap.range T.toLinearMap ≤ (verticalSpace E)ᗮ →
    (∀ u x, WithLp.toLp 2 (u, x) ∈ E ↔ x - T u ∈ verticalSpace E) →
    let W := verticalSpace E
    let q := (projectedLattice N B E).toAddSubgroup.index
    let V := ZLattice.covolume (verticalLattice W) (volume : Measure W)
    let J := Real.sqrt (LinearMap.det (LinearMap.id + (T.adjoint.comp T).toLinearMap))
    0 < q ∧ 1 ≤ V ∧ 1 ≤ J ∧ ‖T‖ ≤ J ∧
    ZLattice.covolume (sliceLattice N B E) (@volume E (by infer_instance)) = ((N : ℝ) ^ r)⁻¹ * q * V * J

def packingStatement : Prop :=
  ∀ {r d : ℕ} (N : ℕ) (B : CoordinateSpace r →ₗ[ℝ] CoordinateSpace d)
    (S : Finset (JointSpace r d)), 0 < N → (∀ z ∈ S, z ∈ jointLattice N B) →
    ∀ (b : CoordinateSpace d) (R η : ℝ), 0 < R → 0 ≤ η →
    (∀ z ∈ S, ‖z‖ ≤ R ∧ |⟪b, z.snd⟫_ℝ| ≤ η) →
    let E := slice S
    let p := Module.finrank ℝ E
    let a := ‖E.orthogonalProjectionOnto (verticalInclusion r d b)‖
    ∃ F : Set E, IsAddFundamentalDomain (sliceLattice N B E) F (@volume E (by infer_instance)) ∧
      MeasurableSet F ∧ F ⊆ ballSlab E b (p * R) (p * η) ∧
      (S.card : ℝ) * ZLattice.covolume (sliceLattice N B E) (@volume E (by infer_instance)) ≤
        (@volume E (by infer_instance)).real (ballSlab E b ((p + 1) * R) ((p + 1) * η)) ∧
      (@volume E (by infer_instance)).real (ballSlab E b ((p + 1) * R) ((p + 1) * η)) ≤
        (2 * (p + 1) * R) ^ p * (if a = 0 then 1 else min 1 (η / (R * a)))

def quantitativeStatement : Prop :=
  ∀ (r : ℕ) (C : ℕ), ∃ C' Cₙ : ℕ, ∀ (A : ℝ) (N d : ℕ), 2 ≤ A →
    InvSizeSpec.LongEnough A Cₙ N → InvSizeSpec.ControlledCount A C d →
    ∀ (B : CoordinateSpace r →ₗ[ℝ] CoordinateSpace d)
      (S : Finset (JointSpace r d)) (b : CoordinateSpace d) (R : ℝ),
      0 < R → R ≤ InvSizeSpec.Q A C →
      (N : ℝ) ^ r / InvSizeSpec.Q A C ≤ (S.card : ℝ) →
      (∀ z ∈ S, z ∈ jointLattice N B ∧ ‖z‖ ≤ R ∧
        |⟪b, z.snd⟫_ℝ| ≤ InvSizeSpec.Q A C / (N : ℝ)) →
      Set.InjOn WithLp.fst (S : Set (JointSpace r d)) →
      let E := slice S
      let W := verticalSpace E
      let q := (projectedLattice N B E).toAddSubgroup.index
      0 < q ∧ (q : ℝ) ≤ InvSizeSpec.Q A C' ∧
      ZLattice.covolume (verticalLattice W) (volume : Measure W) ≤ InvSizeSpec.Q A C' ∧
      ‖E.orthogonalProjectionOnto (verticalInclusion r d b)‖ ≤ InvSizeSpec.Q A C' / (N : ℝ) ∧
      InvSizeSpec.ControlledSubspace A C' (W.map (EuclideanSpace.equiv (Fin d) ℝ).toLinearMap) ∧
      ∃ T : CoordinateSpace r →L[ℝ] CoordinateSpace d,
        ‖T‖ ≤ InvSizeSpec.Q A C' ∧ LinearMap.range T.toLinearMap ≤ Wᗮ ∧
        ∀ u x, WithLp.toLp 2 (u, x) ∈ E ↔ x - T u ∈ W

end

end LocalUniformity.InvLatticeSpec
