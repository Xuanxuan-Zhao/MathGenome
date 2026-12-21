import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.SpinCover
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.HighestDescent
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.CompactHighestNecessity

open scoped ContDiff Manifold Matrix Matrix.Norms.Operator IsMulCommutative

namespace Specs.GeoEleven.D03.WeightParity

open QuaternionAction QuaternionMatrices MatrixModels
open CharacterDefs D03.HighestCharacters D03.ComplexActions AN06.Groups
open GeoElevenSpecs.D02

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The diagonal circle is the connected lift of its maximal-torus image under
quaternion conjugation. For either choice of positive roots, descent of an
irreducible unitary representation is governed by the parity of its highest
character in the diagonal circle coordinate. -/
def weightParityType.{u} : Prop :=
  ∃ c : ChartedSpace SU2Model SU₂, ∃ d : ChartedSpace SO3Model SO₃,
    letI := c
    letI := d
    ∃ _mSU : IsManifold 𝓘(ℝ, SU2Model) ∞ SU₂,
    ∃ gSU : LieGroup 𝓘(ℝ, SU2Model) ∞ SU₂,
    ∃ _mSO : IsManifold 𝓘(ℝ, SO3Model) ∞ SO₃,
    ∃ _gSO : LieGroup 𝓘(ℝ, SO3Model) ∞ SO₃,
      letI := gSU
      letI : IsTopologicalGroup SU₂ := topologicalGroup_of_lieGroup 𝓘(ℝ, SU2Model) ∞
      ∃ p : SU₂ →* SO₃,
        (∀ U, subgroupMatrixValValue SO₃ (p U) =
          conjugationMatrix (matrixQuaternionValue (subgroupMatrixValValue SU₂ U))) ∧
        IsLocalDiffeomorph 𝓘(ℝ, SU2Model) 𝓘(ℝ, SO3Model) ∞ (p : SU₂ → SO₃) ∧
        BasedUniversalCover p 1 1 ∧
        ∃ δ : Circle →* SU₂,
          (∀ z : Circle, subgroupMatrixValValue SU₂ (δ z) =
            !![(z : ℂ), 0; 0, ((z⁻¹ : Circle) : ℂ)]) ∧
          let D := δ.range
          let T := D.map p
          D = Subgroup.centralizer (D : Set SU₂) ∧
          TorusDefs.IsMaximalTorusValue D ∧ TorusDefs.IsMaximalTorusValue T ∧
          connectedTorusLift p T = D ∧
          (∀ U, p U = 1 ↔ U = 1 ∨ U = δ (-1)) ∧
          ∃ (A : Submodule ℝ SU2Model) (a : ChartedSpace A D),
            letI := a
            ∃ gD : LieGroup 𝓘(ℝ, A) ∞ D,
              letI := gD
              GeoEleven.SmoothEmbedding 𝓘(ℝ, A) 𝓘(ℝ, SU2Model) (D.subtype : D → SU₂) ∧
              (∃ x : TangentSpace 𝓘(ℝ, A) (1 : D), IsRegular (E := SU2Model) x) ∧
              ∀ x : TangentSpace 𝓘(ℝ, A) (1 : D), IsRegular (E := SU2Model) x →
              ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
                [FiniteDimensional ℂ V] (ρ : UnitaryRepresentation SU₂ V), ρ.IsIrreducible →
                ∃ χ : SmoothCharacterValue A D, ∃ n : ℤ,
                  IsHighestCharacter (E := SU2Model) x (unitaryToRepresentation ρ) χ ∧
                  (∀ ψ, IsHighestCharacter (E := SU2Model) x (unitaryToRepresentation ρ) ψ → ψ = χ) ∧
                  (∀ t : ℝ, characterHomValue χ (δ.rangeRestrict (Circle.exp t)) =
                    Circle.exp ((n : ℝ) * t)) ∧
                  (∀ v : V, ρ (δ (-1)) v = ((-1 : ℂ) ^ n) • v) ∧
                  ((∃ σ : UnitaryRepresentation SO₃ V, σ.IsIrreducible ∧
                    σ.toMonoidHom.comp p = ρ.toMonoidHom) ↔ Even n)

end Specs.GeoEleven.D03.WeightParity
