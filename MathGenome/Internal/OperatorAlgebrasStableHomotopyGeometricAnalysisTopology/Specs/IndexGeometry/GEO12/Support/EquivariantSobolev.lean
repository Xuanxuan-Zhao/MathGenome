import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.EquivariantSmoothTransfer
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC01_04

noncomputable section
namespace IndexGeometry.GEO12.Equivariant
open ExpandedFA.Fredholm
open scoped _root_.Manifold ContDiff
variable {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
    {M : Manifold} [MulAction G M] {I : ModelWithCorners ℝ L H}
    {D T : Psi.Summand M} {d : PositiveDensity M} {ν : Sobolev.DensityMeasure d}

structure SummandAction (I : ModelWithCorners ℝ L H) (D : Psi.Summand M) where
  act : ∀ g : G, ∀ x : M, D.fiber (g⁻¹ • x) →ₗ[ℂ] D.fiber x
  unit : ∀ (s : ∀ x, D.fiber x) x, act 1 x (s _) = s x
  mul : ∀ (s : ∀ x, D.fiber x) (g h : G) x,
    act g x (act h _ (s _)) = act (g*h) x (s _)
  regular : ∀ a b v (g : G) x, x ∈ D.B.patch a → g⁻¹ • x ∈ D.B.patch b →
    ContMDiffAt (I.prod M.model) 𝓘(ℝ,Fin D.B.rank → ℂ) ∞
      (fun p : G × M => D.B.coord a p.2
        (act p.1 p.2 (D.project _ ((D.B.coord b _).symm v))).val) (g,x)

/-- The original norm is the subspace norm of the ambient Sobolev model. -/
structure ZeroSpace (ν : Sobolev.DensityMeasure d) (D : Psi.Summand M) where
  partition : Sobolev.Partition D.B Set.univ
  model : Sobolev.Scale.Model d partition 0
  coord : D.B.sections →ₗ[ℂ] model.V
  smooth : C01_04.SmoothCoordinates ν model coord
  V : Type
  [group : NormedAddCommGroup V]
  [ip : InnerProductSpace ℂ V]
  [complete : CompleteSpace V]
  incl : V →ₗᵢ[ℂ] model.V
  ret : model.V →L[ℂ] V
  left : ∀ x, ret (incl x) = x
  right : ∀ s, incl (ret (coord s)) = coord (D.e.act s)
  inc : D.sections →ₗ[ℂ] V
  agrees : ∀ s, incl (inc s) = coord s.val
  dense : DenseRange inc

attribute [instance] ZeroSpace.group ZeroSpace.ip ZeroSpace.complete

variable {a : SummandAction (G := G) I D} {b : SummandAction (G := G) I T}
def Translates (a : SummandAction (G := G) I D) (r : Representation ℂ G D.sections) :=
  ∀ g s x, (r g s).val.val x = (a.act g x (D.project _ (s.val.val _))).val

structure InvariantSpace (ν : Sobolev.DensityMeasure d) (a : SummandAction (G := G) I D)
    extends ZeroSpace ν D where
  rep : Representation ℂ G D.sections
  translates : Translates a rep
  R : G →* (V →L[ℂ] V)
  continuous : Continuous (fun p : G × V => R p.1 p.2)
  carries : ∀ g s, R g (inc s) = inc (rep g s)
  unitary : UnitaryModel R

namespace InvariantSpace
variable (X : InvariantSpace ν a) (Y : InvariantSpace ν b)
def embed := X.unitary.e.toLinearEquiv.toLinearMap.comp X.inc
def transport (P : X.V →L[ℂ] Y.V) : X.unitary.V →L[ℂ] Y.unitary.V :=
  Y.unitary.e.toContinuousLinearMap.comp (P.comp X.unitary.e.symm.toContinuousLinearMap)
end InvariantSpace

namespace Spec
def fullAction : Prop :=
  ∀ {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
    {M : Manifold} [MulAction G M] {I : ModelWithCorners ℝ L H}
    {E : SmoothBundle M ℂ} (a : BundleAction (G := G) I E),
    ∃ (e : DifferentialOperator E E 0) (hp : ∀ s x, (e.act s).val x = e.symbol x 0 (s.val x))
      (hi : ∀ x v, e.symbol x 0 (e.symbol x 0 v) = e.symbol x 0 v),
    e.act = LinearMap.id ∧ (∀ x, e.symbol x 0 = LinearMap.id) ∧
    ∃ b : SummandAction (G := G) I ⟨E,e,hp,hi⟩, ∀ g x v,
      (b.act g x v).val = a.act g x v.val

def invariantSpace : Prop := unitarizeSpec →
  ∀ {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L] [TopologicalSpace H]
    (I : ModelWithCorners ℝ L H) [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G] [SecondCountableTopology G]
    {M : Manifold}, Closed M → ∀ [MulAction G M] [ContMDiffSMul I M.model ∞ G M]
    {D : Psi.Summand M} (a : SummandAction (G := G) I D)
    {d : PositiveDensity M} (ν : Sobolev.DensityMeasure d)
    (U : Sobolev.Partition D.B Set.univ) (Z : Sobolev.Scale.Model d U 0),
    ∃ X : InvariantSpace ν a, X.partition = U ∧ HEq X.model Z

def transportOperators : Prop :=
  ∀ {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
    {M : Manifold} [MulAction G M] {I : ModelWithCorners ℝ L H}
    {D T : Psi.Summand M} {d : PositiveDensity M} {ν : Sobolev.DensityMeasure d}
    {a : SummandAction (G := G) I D} {b : SummandAction (G := G) I T}
    (X : InvariantSpace ν a) (Y : InvariantSpace ν b),
    Continuous (X.transport Y) ∧ ∀ P Q : X.V →L[ℂ] Y.V,
      (IsCompactOperator (P - Q) → IsCompactOperator (X.transport Y P - X.transport Y Q)) ∧
      (IsFredholm P → IsFredholm (X.transport Y P)) ∧
      ∀ A : D.Op T, (∀ s, P (X.inc s) = Y.inc (A s)) →
        ∀ s, X.transport Y P (X.embed s) = Y.embed (A s)

def regularRealization : Prop :=
  ∀ {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
    {M : Manifold}, Closed M → ∀ [MulAction G M] {I : ModelWithCorners ℝ L H}
    {D T : Psi.Summand M} {d : PositiveDensity M} {ν : Sobolev.DensityMeasure d}
    {a : SummandAction (G := G) I D} {b : SummandAction (G := G) I T}
    (X : InvariantSpace ν a) (Y : InvariantSpace ν b)
    {P : D.Op T} {σ : D.Symb T}, Psi.Summand.Principal 0 P σ →
    (∀ x ξ, ξ ≠ 0 → Function.Bijective (σ x ξ)) →
    (∀ g s, P (X.rep g s) = Y.rep g (P s)) →
    ∃ (A : X.V →L[ℂ] Y.V) (R : RegularModel (X := D.sections) (Y := T.sections) G P (X.transport Y A)),
      (∀ s, A (X.inc s) = Y.inc (P s)) ∧ R.src = X.rep ∧ R.dst = Y.rep ∧
      R.A = X.unitary.u ∧ R.B = Y.unitary.u ∧ R.i = X.embed ∧ R.j = Y.embed
end Spec
end IndexGeometry.GEO12.Equivariant
