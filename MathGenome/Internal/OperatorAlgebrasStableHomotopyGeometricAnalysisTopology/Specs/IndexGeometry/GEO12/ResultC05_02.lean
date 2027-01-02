import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.CompatibleDirac
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Realization

noncomputable section
namespace IndexGeometry.GEO12.C05_02
open Spin Geometry Realization ExpandedFA.Fredholm ExpandedFA.Unbounded FourVolumeAnalysis.AN09
open MeasureTheory
open scoped CompactlySupported
local instance meas (M : Manifold) : MeasurableSpace M := borel M
variable {M : Manifold} {g : RiemannianMetric M} {E : SmoothBundle M ℂ}
  {C : CliffordModule g E} {d : PositiveDensity M}

/-- The measure represents Riemannian volume on compactly supported continuous tests. -/
def Volume (g : RiemannianMetric M) (ν : Sobolev.DensityMeasure d) : Prop :=
  IsFiniteMeasure ν.μ ∧ ∀ G, Transport.Matches g G → ∀ f : C_c(M, ℝ),
    (∫ x, f x ∂ν.μ) = P202.VolumeData.integral G f

variable {H X : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup X] [NormedSpace ℂ X]

def part (R : H →L[ℂ] H) (z : ℂ) := (R - z • ContinuousLinearMap.id ℂ H).ker
def domain (I : X →L[ℂ] H) (R : H →L[ℂ] H) (z : ℂ) :=
  (part R z).comap I.toLinearMap

def Graded (G : Grading C) (j : E.sections →ₗ[ℂ] H) (I L : X →L[ℂ] H) : Prop :=
  ∃ R : H →L[ℂ] H, (∀ f : E.sections,
    R (j f) = j ⟨fun x => G.gamma x (f.val x), G.smooth _ isOpen_univ _ f.property⟩) ∧
    ∃ (P : domain I R 1 →L[ℂ] part R (-1)) (N : domain I R (-1) →L[ℂ] part R 1),
      (∀ x, (P x).val = L x.val) ∧ (∀ x, (N x).val = L x.val) ∧
      (∀ x : P.ker, ∃ f : E.sections, ChiralSection G true f.val ∧ j f = I x.val.val) ∧
      (∀ x : N.ker, ∃ f : E.sections, ChiralSection G false f.val ∧ j f = I x.val.val) ∧
      FiniteDimensional ℂ N.ker ∧ ∃ hf : IsFredholm P,
        fredholmIndex P hf = (Module.finrank ℂ P.ker : ℤ) - Module.finrank ℂ N.ker

def result : Prop :=
  ∀ {M : Manifold} {g : RiemannianMetric M} {E : SmoothBundle M ℂ}
    (C : CliffordModule g E), ∃ D : DifferentialOperator E E 1,
    (∀ f, (D.act f).val = dirac C f.val) ∧
    (∀ x ξ, D.symbol x ξ = Complex.I • C.c x (sharp g x ξ)) ∧
    D.Elliptic ∧
    (∀ (G : Grading C) x ξ, ξ ≠ 0 → ∀ (z : ℂ) (v : E.fiber x), G.gamma x v = z • v →
      G.gamma x (D.symbol x ξ v) = (-z) • D.symbol x ξ v ∧
      (ξ (sharp g x ξ) : ℂ)⁻¹ • D.symbol x ξ (D.symbol x ξ v) = v) ∧
    ∀ {d : PositiveDensity M} (ν : Sobolev.DensityMeasure d), Volume g ν →
    ∀ {A : Sobolev.Partition E Set.univ} (X : Sobolev.Scale.Model d A 1)
      (Y : Sobolev.Scale.Model d A 0)
      {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (e : Y.V ≃L[ℂ] H) (j : E.sections →ₗ[ℂ] H), L2Coordinates ν C.h Y e j →
    ∃ (I L : X.V →L[ℂ] H) (T : Operator ℂ H H),
      Function.Injective I ∧
      (∀ x, (Y.e.symm (e.symm (I x))).val = (X.e.symm x).val) ∧
      Psi.ExtendsAction ν X Y D.act (e.symm.toContinuousLinearMap.comp L) ∧
      T.domain = I.range ∧
      (∀ u v, (u,v) ∈ T.graph ↔ ∃ x, I x = u ∧ L x = v) ∧
      (∀ u v, (u,v) ∈ T.graph ↔ ∀ f, inner ℂ v (j f) = inner ℂ u (j (D.act f))) ∧
      closure (Set.range (fun f => (j f,j (D.act f)))) = (T.graph : Set (H × H)) ∧
      SymmetricSpec.selfAdjoint T ∧ ∀ G : Grading C, Graded G j I L
end IndexGeometry.GEO12.C05_02
