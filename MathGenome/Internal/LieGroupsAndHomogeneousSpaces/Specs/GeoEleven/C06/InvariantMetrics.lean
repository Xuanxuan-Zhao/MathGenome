import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.InvariantTensors
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.RiemannianDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.CompactInner

open Function
open scoped ContDiff Manifold

namespace Specs.GeoEleven.InvariantMetrics

open _root_.GeoEleven
open InvariantTensors TensorFields RiemannianDefs

/-- Forget continuity of a tangent bilinear form at a point. -/
def algebraicForm {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    (b : V →L[ℝ] V →L[ℝ] ℝ) : LinearMap.BilinForm ℝ V :=
  LinearMap.mk₂ ℝ (fun v w => b v w)
    (fun v w u => by rw [map_add, add_apply])
    (fun c v w => by rw [map_smul, smul_apply])
    (fun v w u => map_add (b v) w u) (fun c v w => map_smul (b v) c w)

def Fixed {K V : Type*} [Group K] [AddCommGroup V] [Module ℝ V]
    (ρ : K →* (V ≃ₗ[ℝ] V)) (b : LinearMap.BilinForm ℝ V) : Prop :=
  ∀ h v w, b (ρ h v) (ρ h w) = b v w

def Positive {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : LinearMap.BilinForm ℝ V) : Prop :=
  b.IsSymm ∧ ∀ v ≠ 0, 0 < b v v

def Signature {V : Type*} [AddCommGroup V] [Module ℝ V]
    (p q : ℕ) (b : LinearMap.BilinForm ℝ V) : Prop :=
  b.IsSymm ∧ b.Nondegenerate ∧ HasTensorInertiaValue b p q 0

section
variable {E G F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (H : Subgroup G) [ChartedSpace F (G ⧸ H)] [IsManifold 𝓘(ℝ, F) ∞ (G ⧸ H)]

local notation "Q" => (G ⧸ H)
local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, F)
local notation "o" => (QuotientGroup.mk (1 : G) : Q)
local notation "Form" => TangentBilinearForm (M := Q) J

def Invariant (hs : ContMDiffSMul I J ∞ G Q) (b : Form) : Prop :=
  ∀ g : G, pullbackTangentFormValue (cosetLeftValue H hs g) b = b

/-- Evaluation in quotient adjoint coordinates, with the transported inverse.
The two restrictions use the existing Riemannian metric data and smooth
symmetric nondegenerate tangent forms of prescribed signature. -/
def MetricCorrespondences (hs : ContMDiffSMul I J ∞ G Q) (A : Submodule ℝ E)
    (e : (E ⧸ A) ≃ₗ[ℝ] TangentSpace J o)
    (ρ : H →* ((E ⧸ A) ≃ₗ[ℝ] (E ⧸ A))) : Prop :=
  (∃ eval : {g : RiemannianMetricData (M := Q) J // Invariant H hs g.inner} ≃
      {b : LinearMap.BilinForm ℝ (E ⧸ A) // Fixed ρ b ∧ Positive b},
    ∀ g, (eval g).val = LinearMap.BilinForm.congr e.symm (algebraicForm (g.val.inner o))) ∧
  (∀ p q : ℕ,
    ∃ eval : {b : Form // b.Smooth ∧ Invariant H hs b ∧ ∀ x, Signature p q (algebraicForm (b x))} ≃
      {b : LinearMap.BilinForm ℝ (E ⧸ A) // Fixed ρ b ∧ Signature p q b},
    ∀ b, (eval b).val = LinearMap.BilinForm.congr e.symm (algebraicForm (b.val o))) ∧
  (∀ (b : Form), Invariant H hs b → ∀ (g : G) (p q z : ℕ),
    HasTensorInertiaValue (algebraicForm (b (QuotientGroup.mk g : Q))) p q z ↔
      HasTensorInertiaValue (LinearMap.BilinForm.congr e.symm (algebraicForm (b o))) p q z) ∧
  (IsCompact (H : Set G) →
    Nonempty {g : RiemannianMetricData (M := Q) J // Invariant H hs g.inner})
end

/-- The metric correspondences and compact-isotropy existence on the canonical smooth
homogeneous quotient of any finite-dimensional real Lie group by a closed subgroup. -/
def exists_invariantMetricCorrespondencesType : Prop :=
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
            MetricCorrespondences H hs A e ρ

end Specs.GeoEleven.InvariantMetrics
