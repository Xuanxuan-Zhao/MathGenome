import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Instances.Matrix

namespace AN06.Groups

universe u v w
variable {G : Type u} {V : Type v} {W : Type w}
  [Monoid G] [TopologicalSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- A unitary action with norm-continuous orbits. -/
structure UnitaryRepresentation (G : Type u) (V : Type v)
    [Monoid G] [TopologicalSpace G] [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  toMonoidHom : G →* (V ≃ₗᵢ[ℂ] V)
  continuous_orbit : ∀ v : V, Continuous fun x => toMonoidHom x v

instance : CoeFun (UnitaryRepresentation G V) (fun _ => G → V ≃ₗᵢ[ℂ] V) :=
  ⟨fun ρ => ρ.toMonoidHom⟩

/-- The action preserves the subspace. -/
def IsInvariant (action : G → V → V) (S : Submodule ℂ V) : Prop :=
  ∀ x v, v ∈ S → action x v ∈ S

/-- Irreducibility for a unitary action uses closed invariant subspaces. -/
def IsIrreducible (action : G → V → V) : Prop :=
  Nontrivial V ∧ ∀ S : Submodule ℂ V, IsClosed (S : Set V) →
    IsInvariant action S → S = ⊥ ∨ S = ⊤

/-- Existence of a surjective complex linear isometry intertwining the actions. -/
def UnitarilyEquivalent (action : G → V → V) (action' : G → W → W) : Prop :=
  ∃ U : V ≃ₗᵢ[ℂ] W, ∀ x v, U (action x v) = action' x (U v)

abbrev UnitaryRepresentation.IsInvariant (ρ : UnitaryRepresentation G V) (S : Submodule ℂ V) :=
  AN06.Groups.IsInvariant (fun x v => ρ x v) S

abbrev UnitaryRepresentation.IsIrreducible (ρ : UnitaryRepresentation G V) :=
  AN06.Groups.IsIrreducible (fun x v => ρ x v)

abbrev UnitaryRepresentation.Equivalent (ρ : UnitaryRepresentation G V)
    (σ : UnitaryRepresentation G W) :=
  UnitarilyEquivalent (fun x v => ρ x v) (fun x v => σ x v)

abbrev RepresentationSpace (d : ℕ) := EuclideanSpace ℂ (Fin d)

abbrev MatrixRepresentation (G : Type u) [Monoid G] [TopologicalSpace G] (d : ℕ) :=
  G →ₜ* Matrix.unitaryGroup (Fin d) ℂ

/-- Matrix multiplication on the Euclidean model. -/
noncomputable def MatrixRepresentation.act {d : ℕ} (π : MatrixRepresentation G d)
    (x : G) (v : RepresentationSpace d) : RepresentationSpace d :=
  Matrix.toEuclideanLin (π x).val v

/-- Finite-dimensional irreducible unitary coordinate models. -/
abbrev IrreducibleMatrixModel (G : Type u) [Monoid G] [TopologicalSpace G] :=
  Σ d : ℕ, { π : MatrixRepresentation G d // 0 < d ∧ IsIrreducible π.act }

namespace IrreducibleMatrixModel

abbrev dim (π : IrreducibleMatrixModel G) : ℕ := π.1
abbrev representation (π : IrreducibleMatrixModel G) : MatrixRepresentation G π.dim := π.2.1

/-- The quotient identifies models exactly when they are unitarily intertwined. -/
noncomputable def setoid (G : Type u) [Monoid G] [TopologicalSpace G] :
    Setoid (IrreducibleMatrixModel G) where
  r π σ := UnitarilyEquivalent π.representation.act σ.representation.act
  iseqv := by
    refine ⟨fun π => ⟨LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl⟩, ?_, ?_⟩
    · rintro π σ ⟨U, hU⟩
      refine ⟨U.symm, fun x v => U.injective ?_⟩
      simp only [LinearIsometryEquiv.apply_symm_apply, hU]
    · rintro π σ τ ⟨U, hU⟩ ⟨T, hT⟩
      exact ⟨U.trans T, fun x v => by simp only [LinearIsometryEquiv.trans_apply, hU, hT]⟩

end IrreducibleMatrixModel

abbrev UnitaryDual (G : Type u) [Monoid G] [TopologicalSpace G] :=
  Quotient (IrreducibleMatrixModel.setoid G)

noncomputable def UnitaryDual.representative (π : UnitaryDual G) : IrreducibleMatrixModel G :=
  Quotient.out π

noncomputable def UnitaryDual.dim (π : UnitaryDual G) : ℕ := π.representative.dim

noncomputable def UnitaryDual.representation (π : UnitaryDual G) :
    MatrixRepresentation G π.dim :=
  π.representative.representation

/-- The row and column of a coefficient are indexed in the representative's dimension. -/
abbrev CoefficientIndex (G : Type u) [Monoid G] [TopologicalSpace G] :=
  Σ π : UnitaryDual G, Fin π.dim × Fin π.dim

noncomputable def matrixCoefficient (k : CoefficientIndex G) (x : G) : ℂ :=
  (k.1.representation x).val k.2.1 k.2.2

namespace UnitaryRepresentationSpecs

open scoped InnerProductSpace

abbrev Unbundled (G : Type u) (V : Type v)
    [Monoid G] [TopologicalSpace G] [NormedAddCommGroup V] [InnerProductSpace ℂ V] :=
  {ρ : G →* (V ≃ₗᵢ[ℂ] V) // ∀ v : V, Continuous fun x => ρ x v}

def strongRepresentationEquivType :=
  ∀ (G : Type u) (V : Type v) [Monoid G] [TopologicalSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V],
    UnitaryRepresentation G V ≃ Unbundled G V

def strongRepresentationEquivValue : strongRepresentationEquivType :=
  fun _ _ _ _ _ _ =>
    { toFun := fun ρ => ⟨ρ.toMonoidHom, ρ.continuous_orbit⟩
      invFun := fun ρ => ⟨ρ.val, ρ.property⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

def coordinatesType :=
  ∀ (V : Type v) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V],
    V ≃ₗᵢ[ℂ] RepresentationSpace (Module.finrank ℂ V)

noncomputable def coordinatesValue : coordinatesType :=
  fun V _ _ _ => (stdOrthonormalBasis ℂ V).repr

/-- The matrix coordinates use the topology induced by the entries. -/
def unitaryTopologyProp : Prop :=
  ∀ d : ℕ, (inferInstance : TopologicalSpace (Matrix.unitaryGroup (Fin d) ℂ)) =
    TopologicalSpace.induced (fun A : Matrix.unitaryGroup (Fin d) ℂ => A.val)
      (inferInstance : TopologicalSpace (Fin d → Fin d → ℂ))

/-- Algebraic transport in a chosen orthonormal basis is a multiplicative equivalence.
Its forward map gives the entries, and its inverse acts by matrix multiplication
on the coordinates. -/
def unitaryCoordinatesProp : Prop :=
  ∀ (V : Type v) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (d : ℕ)
    (b : OrthonormalBasis (Fin d) ℂ V),
    ∃ F : (V ≃ₗᵢ[ℂ] V) ≃* Matrix.unitaryGroup (Fin d) ℂ,
      (∀ A i j, (F A).val i j = ⟪b i, A (b j)⟫_ℂ) ∧
      (∀ M v, b.repr (F.symm M v) = Matrix.toEuclideanLin M.val (b.repr v))

/-- Strong continuity corresponds to continuity into the matrix subgroup.
The coordinate equation identifies the equivalence with the chosen basis. -/
def representationCoordinatesProp : Prop :=
  ∀ (G : Type u) (V : Type v) [Monoid G] [TopologicalSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (d : ℕ)
    (b : OrthonormalBasis (Fin d) ℂ V),
    ∃ F : UnitaryRepresentation G V ≃ MatrixRepresentation G d,
      (∀ ρ x i j, (F ρ x).val i j = ⟪b i, ρ x (b j)⟫_ℂ) ∧
      (∀ π x v, b.repr (F.symm π x v) = π.act x (b.repr v))

def representativeClassProp : Prop :=
  ∀ (G : Type u) [Monoid G] [TopologicalSpace G] (π : UnitaryDual G),
    (Quotient.mk (IrreducibleMatrixModel.setoid G) π.representative : UnitaryDual G) = π

def representativeDimensionProp : Prop :=
  ∀ (G : Type u) [Monoid G] [TopologicalSpace G] (π : UnitaryDual G), 0 < π.dim

def representativesExhaustProp : Prop :=
  ∀ (G : Type u) (V : Type v) [Monoid G] [TopologicalSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (ρ : UnitaryRepresentation G V), ρ.IsIrreducible →
    ∃ π : UnitaryDual G, UnitarilyEquivalent (fun x v => ρ x v) π.representation.act

def representativesInequivalentProp : Prop :=
  ∀ (G : Type u) [Monoid G] [TopologicalSpace G] (π σ : UnitaryDual G), π ≠ σ →
    ¬ UnitarilyEquivalent π.representation.act σ.representation.act

def coefficientInnerProp : Prop :=
  ∀ (G : Type u) [Monoid G] [TopologicalSpace G] (k : CoefficientIndex G) (x : G),
    matrixCoefficient k x =
      ⟪EuclideanSpace.basisFun (Fin k.1.dim) ℂ k.2.1,
        k.1.representation.act x (EuclideanSpace.basisFun (Fin k.1.dim) ℂ k.2.2)⟫_ℂ

def coefficientContinuousProp : Prop :=
  ∀ (G : Type u) [Monoid G] [TopologicalSpace G] (k : CoefficientIndex G),
    Continuous (matrixCoefficient k)

end UnitaryRepresentationSpecs
end AN06.Groups
