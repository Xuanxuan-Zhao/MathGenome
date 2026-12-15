import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.KernelDefs
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Flow

open Filter LocalUniformity FlowSpec SpRecordsSpec

namespace OrdinaryV89.SpectralFlowSpec

/-- The common flow on the whole split ball at the adopted prime width.
The height, vector and left-factor exponents precede the moving graphs. -/
def flowStatement.{a,u,v,w,z} : Prop :=
  ∀ (D d k Csplit Cmodel Cgrid : ℕ),
    1 ≤ D → d ≤ D →
    ∃ Cgroup Cvector Cleft : ℕ,
    ∀ (Cball : ℝ) (F : PositionBounds), 0 < Cball →
    ∀ {ι : Type a} (l : Filter ι) (L : ι → NilpotentLieGroup.{u,v})
      (X : (i : ι) → FilteredNilmanifold (L i) k)
      (V : ι → Type w) (E : ι → Type z) [∀ i, Fintype (V i)] [∀ i, Fintype (E i)]
      (G : (i : ι) → ComparisonGraph (X i) d (V i) (E i) F)
      (J : (i : ι) → Lift (G i))
      (retained : (i : ι) → Finset (E i)) (root : (i : ι) → V i) (r mstar : ι → ℕ)
      (T₁ ρ : (i : ι) → V i → ℝ → (L i).G) (edgeConstant : (i : ι) → E i → (G i).lattice),
      let N := fun i => TransportSpec.scale (G i)
      let S := fun i => Real.log (N i)
      let B := fun i => SpBallSpec.ball (G i).incidence (retained i) (root i) (r i)
      Tendsto N l atTop →
      SpScaleSpec.GramRequirement l D OrdinaryV89.delta0 S (fun i => (G i).T) →
      (∀ᶠ i in l,
        1 ≤ r i ∧ (r i : ℝ) ≤ Cball * S i ∧
        (∀ e ∈ retained i, (G i).incidence.reverse e ∈ retained i) ∧
        (S i)⁻¹ * ((B i).card : ℝ) * (SpRecordsSpec.primeCount (G i).T : ℝ)^2 ≤
          (SpBallSpec.distinctInternalCount (G i).incidence (retained i) (B i) : ℝ) ∧
        GridDSpec.ControlledModel (X i) (G i).lattice (G i).basis (S i ^ Cmodel) ∧
        (G i).diameter ≤ S i ^ Cmodel ∧
        (∀ x, HasRescaledHeightAtMost (X i).toFilteredLieGroup (G i).basis
          (liftLength (J i)) (N i ^ Csplit) (T₁ i x)) ∧
        (∀ e t, T₁ i ((G i).incidence.src e) (((G i).incidence.q e : ℕ) * t) =
          liftError (J i) e t * T₁ i ((G i).incidence.dst e) (((G i).incidence.p e : ℕ) * t) *
            (edgeConstant i e : (L i).G)) ∧
        0 < mstar i ∧ (mstar i : ℝ) ≤ S i ^ Cgrid ∧
        (∀ x ∈ B i, (X i).OnGrid (mstar i : ℝ) (G i).lattice (ρ i x) ∧
          ∀ t, (J i).trajectory x t = T₁ i x t * ρ i x t)) →
      ∀ᶠ i in l,
        OnTransportedBall (G i) (J i) (B i) (root i) (T₁ i) (ρ i) (mstar i)
          Cgrid Cgroup Cvector Cleft

end OrdinaryV89.SpectralFlowSpec
