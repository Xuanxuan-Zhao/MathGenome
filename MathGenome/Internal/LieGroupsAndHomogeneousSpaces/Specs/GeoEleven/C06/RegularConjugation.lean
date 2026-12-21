import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.ConjugationJacobian
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.CompactRootSpaces
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.RegularConjugationFibers

open MeasureTheory Module
open scoped BigOperators ContDiff Manifold TensorProduct

namespace Specs.GeoEleven.RegularConjugation

open DensityDefs DensityMeasure DensityQuotient CharacterDefs
open RegularConjugationFibers WeylDefs
open C05.Complexification (space)
open Specs.D11.Ch21.HaarDefinition (leftHaarValue)
open _root_.GeoEleven (SmoothEmbedding SmoothSubmersion)

local instance (priority := 10000) {X : Type*} [TopologicalSpace X] : MeasurableSpace X :=
  borel X
local instance (priority := 10000) {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩

/-- Result C06.05. The conjugation map for a maximal torus, in its embedded and
quotient smooth structures, with the absolute Jacobian in the Haar probabilities
and their quotient probability. Regularity and the critical values refer to
the differential of this same map. -/
def regularConjugationType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G] [ConnectedSpace G] (T : Subgroup G)
    (hT : TorusDefs.IsMaximalTorusValue T),
    letI := topologicalGroup_of_lieGroup (G := G) 𝓘(ℝ, E) ∞
    letI : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace E G
    letI : LocallyCompactSpace T := (show IsClosed (T : Set G) from hT.1.1.isClosed).locallyCompactSpace
    T2Space (G ⧸ T) ∧ SecondCountableTopology (G ⧸ T) ∧
    ∃ A B : Submodule ℝ E, IsCompl A B ∧
      ∃ (cT : ChartedSpace A T) (cQ : ChartedSpace B (G ⧸ T)),
        letI := cT
        letI := cQ
        ∃ (mT : IsManifold 𝓘(ℝ, A) ∞ T) (lT : LieGroup 𝓘(ℝ, A) ∞ T)
          (mQ : IsManifold 𝓘(ℝ, B) ∞ (G ⧸ T)),
          letI := mT
          letI := lT
          letI := mQ
          let I := 𝓘(ℝ, E)
          let J := 𝓘(ℝ, A)
          let Q := 𝓘(ℝ, B)
          let π : G → G ⧸ T := QuotientGroup.mk
          let q := ConjugationDifferential.conjugationMapValue T hT
          SmoothEmbedding J I (T.subtype : T → G) ∧ SmoothSubmersion I Q π ∧
          ContMDiff (Q.prod J) I ∞ q ∧
          ∃ (hdim : finrank ℝ (B × A) = finrank ℝ E)
            (ρ : T →* ((E ⧸ A) ≃ₗ[ℝ] (E ⧸ A))),
            LinearMap.range (mfderiv J I (T.subtype : T → G) 1).toLinearMap = A ∧
            (∀ (t : T) (X : E), ρ t (A.mkQ X) =
              A.mkQ (Adjoint.adjointLinearValue (t : G) X)) ∧
            finrank ℝ B + finrank ℝ A = finrank ℝ E ∧
            (A : Set E) = ClosedDirections.directionsValue (E := E) T ∧
            (∀ z : (G ⧸ T) × T, IsLocalDiffeomorphAt (Q.prod J) I ∞ q z ↔
              z.2 ∈ regularTorus (E := E) T) ∧
            (∀ z : (G ⧸ T) × T, Function.Injective (mfderiv (Q.prod J) I q z) ↔
              q z ∈ regularValues (E := E) T) ∧
            (∀ x ∈ regularValues (E := E) T,
              Finite {z // q z = x} ∧ Nat.card {z // q z = x} = Nat.card (WeylGroupValue T)) ∧
            ∃ (F : Submodule ℝ E) (cR : ChartedSpace F T),
              letI := cR
              ∃ (_ : LieGroup 𝓘(ℝ, F) ∞ T),
              SmoothEmbedding 𝓘(ℝ, F) I (T.subtype : T → G) ∧
              ∃ σ : T →* (space E →ₗ[ℂ] space E),
                (∀ (t : T) (z : ℂ) (x : E),
                  σ t (z ⊗ₜ[ℝ] x) =
                    z ⊗ₜ[ℝ] Adjoint.adjointLinearValue (t : G) x) ∧
                ∃ R : Finset (SmoothCharacterValue F T),
                  (∀ χ, χ ∈ R ↔ χ ≠ 0 ∧ characterWeightSpaceValue σ χ ≠ ⊥) ∧
                  (∀ χ ∈ R, -χ ∈ R ∧ -χ ≠ χ) ∧
                  (∃ P : Finset (SmoothCharacterValue F T),
                    P ⊆ R ∧ ∀ χ ∈ R, χ ∈ P ↔ -χ ∉ P) ∧
                  ∀ P : Finset (SmoothCharacterValue F T), P ⊆ R →
                    (∀ χ ∈ R, χ ∈ P ↔ -χ ∉ P) →
                    let rootProduct (t : T) : ℝ :=
                      ∏ χ ∈ P, ‖1 - (characterHomValue χ t : ℂ)‖ ^ 2
                    (∀ t : T,
                      |((LinearMap.id : (E ⧸ A) →ₗ[ℝ] (E ⧸ A)) - (ρ t).toLinearMap).det|
                        = rootProduct t) ∧
                      ∀ (μG : Measure G) (μT : Measure T),
                        leftHaarValue μG → leftHaarValue μT → μG Set.univ = 1 → μT Set.univ = 1 →
                        ∃ (dG : DensityFieldValue (M := G) I)
                          (dT : DensityFieldValue (M := T) J)
                          (dQ : DensityFieldValue (M := G ⧸ T) Q)
                          (dP : DensityFieldValue (M := (G ⧸ T) × T) (Q.prod J)),
                          SmoothFieldValue I dG ∧ PositiveFieldValue I dG ∧ IsDensityMeasure dG μG ∧
                          SmoothFieldValue J dT ∧ PositiveFieldValue J dT ∧ IsDensityMeasure dT μT ∧
                          SmoothFieldValue Q dQ ∧ PositiveFieldValue Q dQ ∧
                          IsDensityMeasure dQ (μG.map π) ∧
                          (∀ z, (∀ {ι : Type} [Fintype ι] (b : Basis ι ℝ (TangentSpace (Q.prod J) z)), (dP z).val b = productValues (dQ z.1) (dT z.2) b)) ∧
                          (∀ z, absJacobianValue (Q.prod J) I hdim q dP dG z =
                            rootProduct z.2) ∧
                          μG (q '' {z | ¬ Function.Injective (mfderiv (Q.prod J) I q z)}) = 0


end Specs.GeoEleven.RegularConjugation
