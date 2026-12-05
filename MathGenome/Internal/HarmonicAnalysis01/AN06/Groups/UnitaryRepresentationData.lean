import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.UnitaryRepresentationData
import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace AN06.Groups

open scoped InnerProductSpace
open UnitaryRepresentationSpecs

universe u v
variable {G : Type u} {V : Type v}
  [Monoid G] [TopologicalSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def strongRepresentationEquiv : strongRepresentationEquivType :=
  strongRepresentationEquivValue

/-- Coordinates in the standard choice of orthonormal basis, also in dimension zero. -/
noncomputable def coordinates (V : Type v) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] : V ≃ₗᵢ[ℂ] RepresentationSpace (Module.finrank ℂ V) :=
  (stdOrthonormalBasis ℂ V).repr

theorem unitaryTopology : unitaryTopologyProp := fun _ => rfl

private noncomputable def endomorphismMatrix {d : ℕ}
    [FiniteDimensional ℂ V] [CompleteSpace V] (b : OrthonormalBasis (Fin d) ℂ V) :
    (V →L[ℂ] V) ≃⋆* Matrix (Fin d) (Fin d) ℂ where
  toFun T := LinearMap.toMatrixOrthonormal b T.toLinearMap
  invFun M := LinearMap.toContinuousLinearMap ((LinearMap.toMatrixOrthonormal b).symm M)
  left_inv T := by
    simp only [StarAlgEquiv.symm_apply_apply]
    rfl
  right_inv M := by
    change LinearMap.toMatrixOrthonormal b ((LinearMap.toMatrixOrthonormal b).symm M) = M
    exact (LinearMap.toMatrixOrthonormal b).apply_symm_apply M
  map_mul' T S := (LinearMap.toMatrixOrthonormal b).map_mul T.toLinearMap S.toLinearMap
  map_star' T := by
    change LinearMap.toMatrixOrthonormal b (star T.toLinearMap) =
      star (LinearMap.toMatrixOrthonormal b T.toLinearMap)
    exact map_star (LinearMap.toMatrixOrthonormal b) T.toLinearMap

/-- The multiplicative equivalence sends a unitary operator to its matrix in the basis. -/
noncomputable def unitaryCoordinates {d : ℕ} (b : OrthonormalBasis (Fin d) ℂ V) :
    (V ≃ₗᵢ[ℂ] V) ≃* Matrix.unitaryGroup (Fin d) ℂ := by
  letI : FiniteDimensional ℂ V := Module.Finite.of_basis b.toBasis
  letI : CompleteSpace V := FiniteDimensional.complete ℂ V
  exact Unitary.linearIsometryEquiv.symm.trans (Unitary.mapEquiv (endomorphismMatrix b)).toMulEquiv

private theorem unitaryCoordinates_val {d : ℕ} (b : OrthonormalBasis (Fin d) ℂ V)
    (A : V ≃ₗᵢ[ℂ] V) :
    (unitaryCoordinates b A).val = LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap :=
  rfl

theorem unitaryCoordinates_entry {d : ℕ} (b : OrthonormalBasis (Fin d) ℂ V)
    (A : V ≃ₗᵢ[ℂ] V) (i j : Fin d) :
    (unitaryCoordinates b A).val i j = ⟪b i, A (b j)⟫_ℂ := by
  rw [unitaryCoordinates_val, LinearMap.toMatrix_apply]
  exact b.repr_apply_apply (A (b j)) i

theorem unitaryCoordinates_symm_act {d : ℕ} (b : OrthonormalBasis (Fin d) ℂ V)
    (M : Matrix.unitaryGroup (Fin d) ℂ) (v : V) :
    b.repr ((unitaryCoordinates b).symm M v) = Matrix.toEuclideanLin M.val (b.repr v) := by
  let A := (unitaryCoordinates b).symm M
  have hM : LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap = M.val := by
    rw [← unitaryCoordinates_val]
    exact congrArg Subtype.val ((unitaryCoordinates b).apply_symm_apply M)
  ext i
  change b.repr (A v) i = (Matrix.toEuclideanLin M.val (b.repr v)) i
  rw [Matrix.toLpLin_apply]
  have h := congrFun (LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis A.toLinearMap v) i
  have hv : (⇑(b.toBasis.repr v) : Fin d → ℂ) = (b.repr v).ofLp :=
    funext (b.coe_toBasis_repr_apply v)
  simpa only [hM, hv, OrthonormalBasis.coe_toBasis_repr_apply, WithLp.ofLp_toLp,
    LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv] using h.symm

theorem existsUnitaryCoordinates : unitaryCoordinatesProp := by
  intro V _ _ d b
  exact ⟨unitaryCoordinates b, unitaryCoordinates_entry b, unitaryCoordinates_symm_act b⟩

private theorem matrixEntryContinuous {d : ℕ} (π : MatrixRepresentation G d) (i j : Fin d) :
    Continuous fun x => (π x).val i j := by
  have h : Continuous fun x => (π x).val := π.continuous.subtype_val
  exact (continuous_apply j).comp ((continuous_apply i).comp h)

theorem MatrixRepresentation.continuous_act {d : ℕ} (π : MatrixRepresentation G d)
    (v : RepresentationSpace d) : Continuous fun x => π.act x v := by
  simp only [MatrixRepresentation.act, Matrix.toLpLin_apply]
  apply (PiLp.continuous_toLp 2 (fun _ : Fin d => ℂ)).comp
  apply continuous_pi
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum _ fun j _ => (matrixEntryContinuous π i j).mul continuous_const

/-- Applying matrix coordinates to each operator of a strongly continuous action. -/
noncomputable def UnitaryRepresentation.toMatrix {d : ℕ} (ρ : UnitaryRepresentation G V)
    (b : OrthonormalBasis (Fin d) ℂ V) : MatrixRepresentation G d where
  toMonoidHom := (unitaryCoordinates b).toMonoidHom.comp ρ.toMonoidHom
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous fun x => (unitaryCoordinates b (ρ x)).val i j
    simp only [unitaryCoordinates_entry]
    exact (continuous_const.inner (ρ.continuous_orbit (b j)))

theorem UnitaryRepresentation.toMatrix_act {d : ℕ} (ρ : UnitaryRepresentation G V)
    (b : OrthonormalBasis (Fin d) ℂ V) (x : G) (v : V) :
    (ρ.toMatrix b).act x (b.repr v) = b.repr (ρ x v) := by
  have h := unitaryCoordinates_symm_act b (unitaryCoordinates b (ρ x)) v
  rw [MulEquiv.symm_apply_apply] at h
  exact h.symm

/-- A continuous unitary matrix action gives a strongly continuous action in any such basis. -/
noncomputable def MatrixRepresentation.toUnitary {d : ℕ} (π : MatrixRepresentation G d)
    (b : OrthonormalBasis (Fin d) ℂ V) : UnitaryRepresentation G V where
  toMonoidHom := (unitaryCoordinates b).symm.toMonoidHom.comp π.toMonoidHom
  continuous_orbit v := by
    have h := b.repr.symm.continuous.comp (π.continuous_act (b.repr v))
    convert h using 1
    funext x
    change (unitaryCoordinates b).symm (π x) v = b.repr.symm (π.act x (b.repr v))
    apply b.repr.injective
    rw [b.repr.apply_symm_apply]
    exact unitaryCoordinates_symm_act b (π x) v

/-- The inverse transports the matrix multiplication action through the basis coordinates. -/
noncomputable def representationCoordinates {d : ℕ} (b : OrthonormalBasis (Fin d) ℂ V) :
    UnitaryRepresentation G V ≃ MatrixRepresentation G d where
  toFun ρ := ρ.toMatrix b
  invFun π := π.toUnitary b
  left_inv ρ := by
    apply strongRepresentationEquiv G V |>.injective
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    exact (unitaryCoordinates b).symm_apply_apply (ρ x)
  right_inv π := by
    apply ContinuousMonoidHom.ext
    intro x
    exact (unitaryCoordinates b).apply_symm_apply (π x)

theorem existsRepresentationCoordinates : representationCoordinatesProp := by
  intro G V _ _ _ _ d b
  exact ⟨representationCoordinates b, fun ρ x => unitaryCoordinates_entry b (ρ x),
    fun π x v => unitaryCoordinates_symm_act b (π x) v⟩

theorem representativeClass : representativeClassProp := by
  intro G _ _ π
  exact Quotient.out_eq π

theorem representativeDimension : representativeDimensionProp :=
  fun _ _ _ π => π.representative.2.2.1

theorem UnitaryDual.representation_irreducible (π : UnitaryDual G) :
    IsIrreducible π.representation.act :=
  π.representative.2.2.2

omit [Monoid G] [TopologicalSpace G] in
theorem UnitarilyEquivalent.isIrreducible {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] {action : G → V → V} {action' : G → W → W}
    (h : UnitarilyEquivalent action action') (hρ : IsIrreducible action) :
    IsIrreducible action' := by
  obtain ⟨U, hU⟩ := h
  obtain ⟨hV, hρ⟩ := hρ
  refine ⟨U.toEquiv.symm.nontrivial, ?_⟩
  intro S hclosed hS
  let f := U.toLinearMap
  have hpre : IsClosed ((S.comap f : Submodule ℂ V) : Set V) :=
    hclosed.preimage U.continuous
  have hinv : IsInvariant action (S.comap f) := by
    intro x v hv
    change U v ∈ S at hv
    change U (action x v) ∈ S
    rw [hU]
    exact hS x (U v) hv
  rcases hρ (S.comap f) hpre hinv with hbot | htop
  · left
    apply Submodule.comap_injective_of_surjective (f := f) U.surjective
    rwa [Submodule.comap_bot, LinearMap.ker_eq_bot.mpr U.injective]
  · right
    apply Submodule.comap_injective_of_surjective (f := f) U.surjective
    rwa [Submodule.comap_top]

theorem representativesExhaust : representativesExhaustProp := by
  intro G V _ _ _ _ _ ρ hρ
  let d := Module.finrank ℂ V
  let b := stdOrthonormalBasis ℂ V
  let M : MatrixRepresentation G d := ρ.toMatrix b
  have hM : ∀ x v, b.repr (ρ x v) = M.act x (b.repr v) :=
    fun x v => (ρ.toMatrix_act b x v).symm
  have : Nontrivial V := hρ.1
  let m : IrreducibleMatrixModel G :=
    ⟨d, M, Module.finrank_pos, (show UnitarilyEquivalent (fun x v => ρ x v) M.act from
      ⟨b.repr, hM⟩).isIrreducible hρ⟩
  let π : UnitaryDual G := Quotient.mk (IrreducibleMatrixModel.setoid G) m
  have hclass : (IrreducibleMatrixModel.setoid G).r m π.representative :=
    Quotient.exact (representativeClass G π).symm
  obtain ⟨U, hU⟩ := hclass
  exact ⟨π, b.repr.trans U, fun x v =>
    (congrArg U (hM x v)).trans (hU x (b.repr v))⟩

theorem representativesInequivalent : representativesInequivalentProp := by
  intro G _ _ π σ hne h
  exact hne ((representativeClass G π).symm.trans ((Quotient.sound h).trans (representativeClass G σ)))

theorem coefficientInner : coefficientInnerProp := by
  intro G _ _ k x
  let b := EuclideanSpace.basisFun (Fin k.1.dim) ℂ
  let M := k.1.representation x
  have h := unitaryCoordinates_entry b ((unitaryCoordinates b).symm M) k.2.1 k.2.2
  rw [(unitaryCoordinates b).apply_symm_apply] at h
  change M.val k.2.1 k.2.2 = ⟪b k.2.1, Matrix.toEuclideanLin M.val (b k.2.2)⟫_ℂ
  convert h using 2
  exact (unitaryCoordinates_symm_act b M (b k.2.2)).symm

theorem coefficientContinuous : coefficientContinuousProp :=
  fun _ _ _ k => matrixEntryContinuous k.1.representation k.2.1 k.2.2

end AN06.Groups
