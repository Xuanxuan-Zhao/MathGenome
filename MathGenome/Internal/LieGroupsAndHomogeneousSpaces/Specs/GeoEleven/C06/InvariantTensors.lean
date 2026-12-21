import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.TensorFields
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.Isotropy

open Function Set
open scoped ContDiff Manifold

namespace Specs.GeoEleven.InvariantTensors

open TensorFields

section Quotient

variable {E G F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Group G]
  [TopologicalSpace G] [ChartedSpace E G] [NormedAddCommGroup F] [NormedSpace ℝ F]
  (H : Subgroup G) [ChartedSpace F (G ⧸ H)]

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, F)
local notation "Q" => (G ⧸ H)
local notation "π" => (QuotientGroup.mk : G → Q)
local notation "o" => (π 1)

/-- Left multiplication on the coset manifold, with inverse left multiplication by (g^{-1}). -/
def cosetLeftValue (hs : ContMDiffSMul I J ∞ G Q) (g : G) :
    Q ≃ₘ^∞⟮J, J⟯ Q where
  toEquiv := MulAction.toPerm g
  contMDiff_toFun := hs.contMDiff_smul.comp (contMDiff_const.prodMk contMDiff_id)
  contMDiff_invFun := hs.contMDiff_smul.comp (contMDiff_const.prodMk contMDiff_id)

/-- The tangent differential of the given left action. -/
noncomputable def cosetLeftDerivativeValue (hs : ContMDiffSMul I J ∞ G Q) (g : G) (x : Q) :
    TangentSpace J x ≃ₗ[ℝ] TangentSpace J (cosetLeftValue H hs g x) :=
  ((cosetLeftValue H hs g).mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv

variable [IsManifold 𝓘(ℝ, F) ∞ (G ⧸ H)]

/-- The spaces of invariant smooth fields and fixed tensors are subspaces
of the full spaces. The displayed equivalence is evaluation in the tangent
quotient coordinates, with inverse given at every representative by translation. -/
def Correspondence (r s : ℕ) (hs : ContMDiffSMul I J ∞ G Q) (A : Submodule ℝ E)
    (e : (E ⧸ A) ≃ₗ[ℝ] TangentSpace J o)
    (ρ : H →* ((E ⧸ A) ≃ₗ[ℝ] (E ⧸ A))) : Prop :=
  ∃ (fields : Submodule ℝ (TensorFieldValue r s F Q))
    (fixed : Submodule ℝ (TensorValue r s (E ⧸ A)))
    (eval : fields ≃ₗ[ℝ] fixed),
    (∀ T, T ∈ fields ↔ TensorFieldSmoothValue T ∧
      ∀ g, TensorFieldInvariantUnderValue (cosetLeftValue H hs g) T) ∧
    (∀ t, t ∈ fixed ↔ ∀ h, tensorTransportValue (ρ h) t = t) ∧
    (∀ T : fields, (eval T).val = tensorTransportValue e.symm (T.val o)) ∧
    ∀ (t : fixed) (g : G), (eval.symm t).val (π g) =
      tensorTransportValue (cosetLeftDerivativeValue H hs g o) (tensorTransportValue e t.val)

end Quotient

/-- The smooth quotient, its canonical tangent quotient and its adjoint isotropy
are available for every closed subgroup, with the invariant tensor correspondence
in those same coordinates for all tensor types. -/
def exists_invariantTensorCorrespondenceType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) ∞ G] (H : Subgroup G), IsClosed (H : Set G) →
    ∃ (t : T2Space (G ⧸ H)) (s : SecondCountableTopology (G ⧸ H))
      (A B : Submodule ℝ E),
      letI := t
      letI := s
      (A : Set E) = ClosedDirections.directionsValue H ∧ IsCompl A B ∧
      ∃ (c : ChartedSpace B (G ⧸ H)),
        letI := c
        ∃ (m : IsManifold 𝓘(ℝ, B) ∞ (G ⧸ H)),
          letI := m
          GeoEleven.SmoothSubmersion 𝓘(ℝ, E) 𝓘(ℝ, B) (QuotientGroup.mk : G → G ⧸ H) ∧
          ∃ (hs : ContMDiffSMul 𝓘(ℝ, E) 𝓘(ℝ, B) ∞ G (G ⧸ H))
            (e : (E ⧸ A) ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, B) (QuotientGroup.mk (1 : G) : G ⧸ H))
            (ρ : H →* ((E ⧸ A) ≃ₗ[ℝ] (E ⧸ A))),
            (∀ v : E, e (A.mkQ v) =
              mfderiv 𝓘(ℝ, E) 𝓘(ℝ, B) (QuotientGroup.mk : G → G ⧸ H) (1 : G) v) ∧
            (∀ (h : H) (v : E),
              ρ h (A.mkQ v) = A.mkQ (Adjoint.adjointLinearValue (h : G) v)) ∧
            ∀ r s, Correspondence H r s hs A e ρ

section Coordinates

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Changing the coordinates on the base tangent space of the homogeneous
space commutes with evaluation, and the change cancels in the extension. -/
def evaluationCoordinateChangeType : Prop :=
  ∀ {U V W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {r s : ℕ} (e : U ≃ₗ[ℝ] V) (c : U ≃ₗ[ℝ] W)
    (T : TensorValue r s V) (t : TensorValue r s U),
    tensorTransportValue c (tensorTransportValue e.symm T) =
      tensorTransportValue (c.symm.trans e).symm T ∧
    tensorTransportValue (c.symm.trans e) (tensorTransportValue c t) =
      tensorTransportValue e t

/-- The covectors and vectors used in the two kinds of slots. -/
def slotArguments {r s : ℕ} (α : Fin r → Module.Dual ℝ V) (v : Fin s → V) :
    ∀ i, TensorSlotValue r s V i
  | .inl i => α i
  | .inr j => v j

/-- Symmetry separately in the contravariant and covariant argument slots. -/
def SymmetricSlots {r s : ℕ} (T : TensorValue r s V) : Prop :=
  (∀ α v (σ : Equiv.Perm (Fin r)), T (slotArguments (α ∘ σ) v) = T (slotArguments α v)) ∧
  (∀ α v (σ : Equiv.Perm (Fin s)), T (slotArguments α (v ∘ σ)) = T (slotArguments α v))

/-- Alternation means vanishing on repeated arguments, within either kind of slot. -/
def AlternatingSlots {r s : ℕ} (T : TensorValue r s V) : Prop :=
  (∀ α v (i j : Fin r), i ≠ j → α i = α j → T (slotArguments α v) = 0) ∧
  (∀ α v (i j : Fin s), i ≠ j → v i = v j → T (slotArguments α v) = 0)

/-- Transport preserves each symmetry and alternation condition independently. -/
def tensorTransportSlotPropertiesType : Prop :=
  ∀ {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {r s : ℕ} (e : V ≃ₗ[ℝ] W) (T : TensorValue r s V),
    ((∀ α v (σ : Equiv.Perm (Fin r)),
        tensorTransportValue e T (slotArguments (α ∘ σ) v) =
          tensorTransportValue e T (slotArguments α v)) ↔
      ∀ α v (σ : Equiv.Perm (Fin r)), T (slotArguments (α ∘ σ) v) = T (slotArguments α v)) ∧
    ((∀ α v (σ : Equiv.Perm (Fin s)),
        tensorTransportValue e T (slotArguments α (v ∘ σ)) =
          tensorTransportValue e T (slotArguments α v)) ↔
      ∀ α v (σ : Equiv.Perm (Fin s)), T (slotArguments α (v ∘ σ)) = T (slotArguments α v)) ∧
    ((∀ α v (i j : Fin r), i ≠ j → α i = α j →
        tensorTransportValue e T (slotArguments α v) = 0) ↔
      ∀ α v (i j : Fin r), i ≠ j → α i = α j → T (slotArguments α v) = 0) ∧
    ((∀ α v (i j : Fin s), i ≠ j → v i = v j →
        tensorTransportValue e T (slotArguments α v) = 0) ↔
      ∀ α v (i j : Fin s), i ≠ j → v i = v j → T (slotArguments α v) = 0)

end Coordinates

end Specs.GeoEleven.InvariantTensors
