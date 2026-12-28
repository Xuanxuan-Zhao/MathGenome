import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.GeometricStokes
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.CornerStokes

namespace Specs.FourVolumeAnalysis.AN02
open Specs.D04.C13.NormalizedFormsAndWedge.Model
open Specs.D04.C13.ExteriorDerivative.Model
open Specs.D04.C15.CellsChainsAndIntegrals.Model
open Specs.D04.C15.FiniteGeometricUnionIntegral.Model
open PieceFaces.Model WeightedStokes GeometricStokes
universe u

/-- The finite identities use both the unpaired occurrences of the induced
display and the prescribed outer display. In the geometric case the deleted
sets have dimension strictly below the dimension of integration. -/
def finitePiecewiseStokesType : Prop :=
  weightedType ∧ unweightedType ∧ geometricType ∧ patch_deletionType ∧ endpointsType

/-- Additional identification with the D04 geometric union integral when
the cells themselves are regular embeddings. -/
def regularUnionStokesType : Prop :=
  ∀ {d n : ℕ} {A : Family d n} {B : Outer d A.domain} (D : Assembly A B)
    (s : AmbientSeams (d+1) n), (∀ j, A.weight j = 1) →
    (∀ j, Sum.elim (fun c => Set.InjOn (cellExtension c) (cube (d+1)) ∧
      ∀ x ∈ cube (d+1), Function.Injective (fderiv ℝ (cellExtension c) x))
      (fun _ => True) (A.piece j).body) →
    (∀ i j, i ≠ j → carrier (A.piece i) ∩ carrier (A.piece j) ⊆ s.carrier) →
    ∃ G : GeometricDecomposition (d+1) n A.domain,
      G.carrier = (⋃ j, carrier (A.piece j)) ∧
      ∀ ω : FormField n d, IsCrForm (some 1) A.domain ω →
        geometricUnionIntegral G (exteriorDerivative ω) =
          (∑ t : Fin B.count, faceIntegral (faceAt A (D.index (.inl t))) ω) ∧
        geometricUnionIntegral G (exteriorDerivative ω) =
          ∑ t, faceIntegral (B.face t) ω

/-- The resolved integral uses the face restriction along the projection.
Depth two contributes two points in its fiber. -/
def cornerFacesStokesType : Prop := resolvedStokesType.{u} ∧ depthTwoFiberType.{u}

end Specs.FourVolumeAnalysis.AN02
