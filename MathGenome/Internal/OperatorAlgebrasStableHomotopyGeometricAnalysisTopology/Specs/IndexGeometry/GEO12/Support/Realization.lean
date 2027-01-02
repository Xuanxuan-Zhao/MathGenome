import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC01_04
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.UnboundedSpectral

noncomputable section
namespace IndexGeometry.GEO12.Realization
open Psi Sobolev.Scale C01_04 ExpandedFA.Unbounded FourVolumeAnalysis.AN09
variable {M : Manifold} {D : SmoothBundle M ℂ} {d : PositiveDensity M}
  {A : Sobolev.Partition D Set.univ} {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]

/-- The order zero norm need only be equivalent to the geometric norm. -/
def L2Coordinates (ν : Sobolev.DensityMeasure d) (g : D.Metric)
    (Y : Sobolev.Scale.Model d A 0) (e : Y.V ≃L[ℂ] H) (j : D.sections →ₗ[ℂ] H) :=
  SmoothCoordinates ν Y (e.symm.toLinearEquiv.toLinearMap.comp j) ∧
  ∀ f v, inner ℂ (j v) (j f) = Sobolev.l2Pair ν g Set.univ f.val v.val

namespace Spec
def coordinates : Prop := ∀ {M : Manifold}, Closed M → ∀ {D : SmoothBundle M ℂ}
    {d : PositiveDensity M} (ν : Sobolev.DensityMeasure d) (g : D.Metric)
    {A : Sobolev.Partition D Set.univ} (Y : Sobolev.Scale.Model d A 0),
    ∃ (e : Y.V ≃L[ℂ] Y.V) (j : D.sections →ₗ[ℂ] Y.V), L2Coordinates ν g Y e j

def realization : Prop := ∀ {M : Manifold}, Closed M → ∀ {D : SmoothBundle M ℂ}
    {m : ℝ} {P : Action D D}, 0 < m → Elliptic m P →
    ∀ {d : PositiveDensity M} (ν : Sobolev.DensityMeasure d) (g : D.Metric),
    (∀ f v, Sobolev.l2Pair ν g Set.univ (P f).val v.val =
      Sobolev.l2Pair ν g Set.univ f.val (P v).val) →
    ∀ {A : Sobolev.Partition D Set.univ} (X : Sobolev.Scale.Model d A m)
      (Y : Sobolev.Scale.Model d A 0)
      {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (e : Y.V ≃L[ℂ] H) (j : D.sections →ₗ[ℂ] H), L2Coordinates ν g Y e j →
    ∃ (I L : X.V →L[ℂ] H) (T : Operator ℂ H H),
      Function.Injective I ∧ IsCompactOperator I ∧
      (∀ x, (Y.e.symm (e.symm (I x))).val = (X.e.symm x).val) ∧
      ExtendsAction ν X Y P (e.symm.toContinuousLinearMap.comp L) ∧
      T.domain = I.range ∧
      (∀ u v, (u,v) ∈ T.graph ↔ ∃ x, I x = u ∧ L x = v) ∧
      (∀ u v, (u,v) ∈ T.graph ↔ ∀ f, inner ℂ v (j f) = inner ℂ u (j (P f))) ∧
      closure (Set.range (fun f => (j f,j (P f)))) = (T.graph : Set (H × H)) ∧
      SymmetricSpec.selfAdjoint T ∧ T.IsClosed ∧
      (∃ C : ℝ, 0 < C ∧ ∀ x, ‖x‖ ≤ C * (‖I x‖ + ‖L x‖)) ∧
      ∀ a : ℝ, (∀ x, x ≠ 0 → 0 < (inner ℂ (I x) (L x + (a : ℂ) • I x)).re) →
        ∃ G : H →L[ℂ] X.V, IsCompactOperator (I.comp G) ∧
          (∀ y, L (G y) + (a : ℂ) • I (G y) = y) ∧
          ∀ x, G (L x + (a : ℂ) • I x) = x
end Spec
end IndexGeometry.GEO12.Realization
