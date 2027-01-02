import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.EquivariantQuantization
noncomputable section
namespace IndexGeometry.GEO12.Equivariant
open ExpandedFA.Fredholm MeasureTheory Psi.Summand
open scoped _root_.Manifold ContDiff
set_option maxHeartbeats 1200000
variable {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
    {M : Manifold} [MulAction G M] {I : ModelWithCorners ℝ L H}
    {D T : Psi.Summand M} {d : PositiveDensity M} {ν : Sobolev.DensityMeasure d}
    {a : SummandAction (G := G) I D} {b : SummandAction (G := G) I T}
variable [ContMDiffSMul I M.model ∞ G M]
namespace Conjugation
def source (a : SummandAction (G := G) I D) (g : G) (x : M) :=
  (D.fiber _).subtype.comp ((inverseAct a g x).comp (D.project x))
def target (b : SummandAction (G := G) I T) (g : G) (x : M) :=
  (T.fiber x).subtype.comp ((b.act g x).comp (T.project _))

end Conjugation
open JointExpansions.AN19 Set TopologicalSpace
namespace LocalAverage
variable {n : ℕ}
def off (A : SmoothAtlas n) (i j : A.Index) :=
  {z : E n × E n | z ∈ rectangle (patch A i) (patch A j) ∧
    (A.chart i).symm z.1 ≠ (A.chart j).symm z.2}
end LocalAverage
namespace OrbitGeometry
open Conjugation
variable [IsTopologicalGroup G] [LieGroup I ∞ G]
    (C : Psi.Presentation D.B T.B) (i k : C.atlas.Index)


def domain (g : G) : Set (E M.dim) :=
  {x | x ∈ patch C.atlas i ∧ g⁻¹ • (C.base.symm ((C.atlas.chart i).symm x)) ∈ (C.base ⁻¹' (C.atlas.chart k).source)}

def shiftBack (g : G) (x : (E M.dim)) : (E M.dim) := (C.atlas.chart k) (C.base (g⁻¹ • (C.base.symm ((C.atlas.chart i).symm x))))

def outCoeff (r u : Fin T.B.rank) (g : G) (x : (E M.dim)) :=
  let z := (C.base.symm ((C.atlas.chart i).symm x))
  T.B.coord (C.center i) z (target b g z
    ((T.B.coord (C.center k) _).symm (Pi.single u 1))) r

def inCoeff (v s : Fin D.B.rank) (g : G) (x : (E M.dim)) :=
  let z := (C.base.symm ((C.atlas.chart i).symm x))
  D.B.coord (C.center k) _ (source a g z
    ((D.B.coord (C.center i) z).symm (Pi.single s 1))) v

namespace Spec
def transport : Prop :=
  ∀ {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L] [TopologicalSpace H]
    (I : ModelWithCorners ℝ L H) [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] {M : Manifold}, Closed M →
    ∀ [MulAction G M] [ContMDiffSMul I M.model ∞ G M]
    {D T : Psi.Summand M} {d : IndexGeometry.GEO12.PositiveDensity M} {ν : Sobolev.DensityMeasure d}
    {a : SummandAction (G := G) I D} {b : SummandAction (G := G) I T}
    (X : InvariantSpace ν a) (Y : InvariantSpace ν b) (σ : D.Symb T),
    InvariantSymbol a b σ → Psi.HomogeneousSymbol 0 (extendSym σ) →
    ∀ (P : D.Op T) (C : Psi.Presentation D.B T.B) (J : BundleKernel C.src C.dst),
      Psi.Acts C J (extendOp P) → Psi.ClassicalKernel 0 J →
      ∀ K : G → BundleKernel C.src C.dst,
      (∀ g, Psi.Acts C (K g) (extendOp ((Y.rep g).comp (P.comp (X.rep g⁻¹))))) →
      (∀ g, Psi.ClassicalKernel 0 (K g)) →
      ∀ (g : G) (i k : C.atlas.Index) (V : Opens (E M.dim))
        (h : (V : Set _) ⊆ domain C i k g) (φ : KernelTest V)
        (r : Fin T.B.rank) (s : Fin D.B.rank),
        let F := shiftBack C i k g
        let H' := shiftBack C k i g⁻¹
        let W := F '' (V : Set _)
        ∃ ψ : Fin T.B.rank → Fin D.B.rank → RectangleTest (patch C.atlas k) (patch C.atlas k),
          (∀ u v z, z ∈ W ×ˢ W →
            ψ u v z = φ (H' z.1,H' z.2) * outCoeff (b := b) C i k r u g (H' z.1) *
              inCoeff (a := a) C i k v s g (H' z.2) * (absJacobian H' z.1 : ℂ)) ∧
          (∀ u v z, z ∉ W ×ˢ W → ψ u v z = 0) ∧
          (K g).val i i r s (extendKernelTest (U := patch C.atlas i) (fun _ hx => (h hx).1) φ) =
            ∑ u, ∑ v, J.val k k u v (ψ u v)

def regularOff : Prop :=
  ∀ {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L] [TopologicalSpace H]
    (I : ModelWithCorners ℝ L H) [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] {M : Manifold}, Closed M →
    ∀ [MulAction G M] [ContMDiffSMul I M.model ∞ G M]
    {D T : Psi.Summand M} {d : IndexGeometry.GEO12.PositiveDensity M} {ν : Sobolev.DensityMeasure d}
    {a : SummandAction (G := G) I D} {b : SummandAction (G := G) I T}
    (X : InvariantSpace ν a) (Y : InvariantSpace ν b) (σ : D.Symb T),
    InvariantSymbol a b σ → Psi.HomogeneousSymbol 0 (extendSym σ) →
    ∀ (P : D.Op T) (C : Psi.Presentation D.B T.B) (J : BundleKernel C.src C.dst),
      Psi.Acts C J (extendOp P) → Psi.ClassicalKernel 0 J →
      ∀ K : G → BundleKernel C.src C.dst,
      (∀ g, Psi.Acts C (K g) (extendOp ((Y.rep g).comp (P.comp (X.rep g⁻¹))))) →
      (∀ g, Psi.ClassicalKernel 0 (K g)) →
      ∀ i j r s, ∃ q : G → E M.dim × E M.dim → ℂ,
        (∀ g x, x ∈ LocalAverage.off C.atlas i j →
          ContMDiffAt (I.prod 𝓘(ℝ,E M.dim × E M.dim)) 𝓘(ℝ,ℂ) ∞
            (fun z : G × E M.dim × E M.dim => q z.1 z.2) (g,x)) ∧
        ∀ g (φ : RectangleTest (patch C.atlas i) (patch C.atlas j)),
          tsupport φ ⊆ LocalAverage.off C.atlas i j →
          (K g).val i j r s φ = ∫ z, q g z * φ z
end Spec
end OrbitGeometry
end IndexGeometry.GEO12.Equivariant
