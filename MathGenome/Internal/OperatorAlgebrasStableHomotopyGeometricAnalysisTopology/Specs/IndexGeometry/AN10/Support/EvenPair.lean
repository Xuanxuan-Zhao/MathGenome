import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D04.Sign
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D01.Basics
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Fredholm

noncomputable section
namespace IndexGeometry.AN10.EvenPair.Spec
open ExpandedFA.Unbounded ExpandedFA.SpectralMeasure ExpandedFA.Fredholm FourVolumeAnalysis.AN09
open StableData.Spec D01.Groups.Spec Algebra
universe u v
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : StarSubalgebra ℂ (H →L[ℂ] H)} {n : ℕ}

def act (a : Mat C n) : (Fin n → H) →L[ℂ] (Fin n → H) :=
  ContinuousLinearMap.pi fun i => ∑ j, (a i j).val.comp (ContinuousLinearMap.proj j)

def diag (n : ℕ) (T : H →L[ℂ] H) : (Fin n → H) →L[ℂ] (Fin n → H) :=
  ContinuousLinearMap.pi fun i => T.comp (ContinuousLinearMap.proj i)

/-- The fixed space of e in the amplified +1 eigenspace of g.
Use -g for the negative space. Finite products carry the equivalent sup norm. -/
def sector (g : H →L[ℂ] H) (e : Mat C n) : Submodule ℂ (Fin n → H) :=
  (act e - 1).ker ⊓ (diag n g - 1).ker

set_option maxHeartbeats 1200000
/-- Unital K₀ in the intrinsic group completion picture of D01.Basics. -/
def pairing : Prop :=
  ∀ {A : Type u} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (D : Operator ℂ H H),
    Triple.Spec.SpectralTriple π D → ∀ γ, Triple.Spec.Grading π D γ →
    ∃ E : ProjectionValuedMeasure ℝ H, PVMSpec.pvmIntegralValue E Complex.ofReal = D ∧
    let F := E (Set.Ioi 0) - E (Set.Iio 0)
    let B := Triple.Spec.B π
    letI : IsClosed (B : Set (H →L[ℂ] H)) := isClosed_closure
    ∃ p : StableOperations.Spec.projectionMonoid.{v}, ∃ r : StableOperations.Spec.scalarRank.{v},
    letI := vMonoidWith p B
    letI := vMonoidWith p (Star.Spec.ForcedUnitization B)
    ∃ (q : GVWith p (Star.Spec.ForcedUnitization B) →+ GVWith p B)
      (j : K0With p r B ≃+ GVWith p B) (I : K0With p r B →+ ℤ)
      (f : V B →+ ℤ) (k : GVWith p B →+ ℤ),
      (∀ (m : ℕ) (a : AugMat B m) (ha : Projection (Star.Spec.ForcedUnitization B) a),
        ∃ h : Projection B (amplify (fun b : Star.Spec.ForcedUnitization B =>
          b.snd + b.fst • (1 : B)) a), q (D01.Basics.Spec.gen p ha) = D01.Basics.Spec.gen p h) ∧
      (∀ z, j z = q z.val) ∧ (∀ z, I z = k (j z)) ∧
      (∀ x, k (GrothendieckAddGroup.of x) = f x) ∧
      ∀ (n : ℕ) (e : Mat B n) (he : Projection B e),
        ∃ T : sector γ e →L[ℂ] sector (-γ) e,
          (∀ x, (T x).val = act e (diag n F x.val)) ∧
          ∃ h : IsFredholm T, f (Quot.mk (StableEquivalent B) ⟨n,e,he⟩) = fredholmIndex T h

end IndexGeometry.AN10.EvenPair.Spec
