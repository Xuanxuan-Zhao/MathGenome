import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LiftBundleGeometry

noncomputable section
open Set MeasureTheory JointExpansions.AN19
namespace IndexGeometry.GEO12.LiftMeanDiagonal
open Psi LiftBundleGeometry

def Spec.principalMean : Prop :=
  ∀ {K : CompactGroup} {M : Manifold}, Closed M →
    ∀ {z : BaseAction K M} {D T : SmoothBundle M ℂ}
      (U : LinearAction z D) (V : LinearAction z T)
      (S : K.G → Action D D) (Y : K.G → Action T T),
    (∀ g f, Translates U g f (S g f)) →
    (∀ g t, Translates V g t (Y g t)) →
    ∀ (Q : Action D T) (a : Symbol D T), PrincipalSymbol 1 Q a →
    ∀ [MeasurableSpace K.G] [BorelSpace K.G] (μ : Measure K.G)
      [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ] (R : Action D T),
    (∀ f x, T.coord x x ((R f).val x) =
      ∫ g, T.coord x x ((Y g (Q (S g⁻¹ f))).val x) ∂μ) →
    (∀ f b i, ContinuousOn (fun p : K.G × M =>
      T.coord b p.2 ((Y p.1 (Q (S p.1⁻¹ f))).val p.2) i) (univ ×ˢ T.patch b)) →
    ∀ b : Symbol D T,
    (∀ x (ξ : Cotangent M x), ξ ≠ 0 → ∀ w, T.coord x x (b x ξ w) =
      ∫ g, T.coord x x ((V.map g⁻¹ x).symm
        (a _ (pushCov (z := z) g⁻¹ x ξ) (U.map g⁻¹ x w))) ∂μ) →
    PrincipalSymbol 1 R b

end IndexGeometry.GEO12.LiftMeanDiagonal
