import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.CircleDirac
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.OddPair
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.Toeplitz.ScalarIndex

noncomputable section
open MeasureTheory ExpandedFA.Unbounded ExpandedFA.SpectralMeasure FourVolumeAnalysis.AN09
open ExpandedFA.Fredholm ExpandedFA.Toeplitz.Definitions.Spec
namespace IndexGeometry.AN10.D04.Circle.Spec
open CircleDirac OddPair.Spec StableData.Spec StableOperations.Spec D01.Groups.Spec InvertiblePicture.Spec
set_option maxHeartbeats 2000000

/-- The scalar odd pairing is the index on the fixed space of the spectral
projection. Boundary synthesis identifies this compression with Toeplitz. -/
def circleIndex : Prop :=
  ∃ (A : StarSubalgebra ℂ Symbol) (M : Symbol →⋆ₐ[ℂ] (H →L[ℂ] H))
    (D : Operator ℂ H H) (E : ProjectionValuedMeasure ℝ H),
    (∀ f, f ∈ A ↔ smooth f) ∧
    (∀ f x, ⇑(M f x) =ᵐ[μ] fun t => f t * x t) ∧
    (∀ x y, (x,y) ∈ D.graph ↔ weakGraph x y) ∧
    Triple.Spec.Odd (M.comp A.subtype) D ∧
    PVMSpec.pvmIntegralValue E Complex.ofReal = D ∧
    (∀ f, M f ∈ Triple.Spec.B (M.comp A.subtype)) ∧
    let P := E (Set.Ici 0)
    let B := Triple.Spec.B (M.comp A.subtype)
    letI : IsClosed (B : Set (H →L[ℂ] H)) := isClosed_closure
    P = positiveProjection ∧
    ∃ L : UnitaryLaws B,
    letI := L.group
    ∃ (F : Picture B B L (fun x => x ∈ unitary _)) (φ : K1 B →+ ℤ),
      (∀ {n} {x : AugMat B n} (h : RelativeUnitary B x),
        let y := amplify (fun a : Star.Spec.ForcedUnitization B => a.snd + a.fst • (1 : B)) x
        ∃ b : y ∈ unitary _, F.cls y b = Quot.mk (StableUnitaryPath B) ⟨n,x,h⟩) ∧
      (∀ {n} (x : Mat B n) (h : x ∈ unitary _),
        ∃ (T : (Fin n → fixed P) →L[ℂ] (Fin n → fixed P)) (ht : IsFredholm T),
          (∀ ξ i, (T ξ i : H) = P (∑ j, (x i j).val (ξ j))) ∧
          φ (F.cls x h) = fredholmIndex T ht) ∧
    ∃ U : H2 ≃ₗᵢ[ℂ] fixed P, (∀ v, (U v).val = boundary v) ∧
      ∀ u : Symbol, u ∈ unitary Symbol →
        ∃ (hn : ∀ t, u t ≠ 0) (T : fixed P →L[ℂ] fixed P) (h : IsFredholm T),
          (∀ x, (T x).val = P (M u x.val)) ∧
          (∀ v, T (U v) = U (toeplitz (continuousSymbol u) v)) ∧
          fredholmIndex T h = -winding ⟨u, hn⟩ ∧
          ∃ (x : Mat B 1) (hx : x ∈ unitary _),
            (x 0 0).val = M u ∧ φ (F.cls x hx) = -winding ⟨u, hn⟩
end IndexGeometry.AN10.D04.Circle.Spec
