import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC01_05
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Realization

noncomputable section
namespace IndexGeometry.GEO12.C02_01
open Psi Sobolev.Scale Realization ExpandedFA.Unbounded FourVolumeAnalysis.AN09

def result : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ {n : ℕ} (C : FirstOrderComplex M ℂ n), C.Elliptic →
  ∀ (A : C.Adjoints) (ν : Sobolev.DensityMeasure A.density) (i : Fin n)
    {B : Sobolev.Partition (C.B i) Set.univ}
    (X : Sobolev.Scale.Model A.density B 2) (Y : Sobolev.Scale.Model A.density B 0)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : Y.V ≃L[ℂ] H) (j : (C.B i).sections →ₗ[ℂ] H),
    L2Coordinates ν (A.metric i) Y e j →
  ∃ (I L : X.V →L[ℂ] H) (T : Operator ℂ H H),
    Function.Injective I ∧ IsCompactOperator I ∧
    (∀ x, (Y.e.symm (e.symm (I x))).val = (X.e.symm x).val) ∧
    ExtendsAction ν X Y (C.laplacian A i) (e.symm.toContinuousLinearMap.comp L) ∧
    T.domain = I.range ∧
    (∀ u v, (u,v) ∈ T.graph ↔ ∃ x, I x = u ∧ L x = v) ∧
    SymmetricSpec.selfAdjoint T ∧
    (∀ x, 0 ≤ (inner ℂ (I x) (L x)).re) ∧
    (∃ R : H →L[ℂ] X.V, IsCompactOperator (I.comp R) ∧
      (∀ y, L (R y) + I (R y) = y) ∧ ∀ x, R (L x + I x) = x) ∧
    ∃ (π : H →L[ℂ] H) (G : H →L[ℂ] X.V),
      (∀ y, π y ∈ (C.harmonic A i).map j) ∧
      (∀ y, ∀ v ∈ (C.harmonic A i).map j, inner ℂ (y - π y) v = 0) ∧
      (∀ y z, inner ℂ (I (G y)) z = inner ℂ y (I (G z))) ∧
      (∀ y ∈ (C.harmonic A i).map j, G y = 0) ∧
      (∀ y, L (G y) = y - π y) ∧
      (∀ x, I (G (L x)) = I x - π (I x)) ∧
      ∀ f, ∃ g, I (G (j f)) = j g

end IndexGeometry.GEO12.C02_01
