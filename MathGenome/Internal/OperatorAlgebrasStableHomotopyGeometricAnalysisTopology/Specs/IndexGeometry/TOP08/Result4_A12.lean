import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.OddFrame
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FramedSum
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SmoothPD
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Subdivision

noncomputable section
namespace IndexGeometry.TOP08.OddMiddleSpec
open Geometry Quadratic IntersectionSpec FramedSumSpec P202.Cellular P202Specs.Topology
open JointTopology.Homotopy HCover.Spec HRel.Spec C1_2.Spec P202.Topology.MappingCylinder
open scoped Manifold Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {X : TopCat.{0}} {A : NormalSpec.Oriented X} {m : ℕ}
  (R : NormalMapSpec.Representative m A) (b : R.M)

abbrev Chain (k : ℕ) := Cn (Total b) k
abbrev RingAt := Lambda (Pi1 R.M b)

/-- A cycle in the kernel of the lifted arrow. -/
def Kernel (F : C(Total b,Total (R.f b))) {k : ℕ} (x : Chain R b k) : Prop :=
  cycle x ∧ homologous (imageChain F x) 0

def Fundamental (P : Space) (S : Sphere P) (c : Cn P P.dim) : Prop :=
  cycle c ∧ ∀ x : P, ∃ e : OpenPartialHomeomorph P (E P.dim),
    (∀ᶠ y in 𝓝 x, e y = extChartAt P.model x y) ∧ Weight c x e (chartSign S.u x)

/-- The whole graph, allowing arbitrary parametrizations, lifts, disk
extensions, frames and orderings. The dimension index avoids a chain cast. -/
inductive Counted : ∀ {k : ℕ}, Chain R b k → RingAt R b → Prop where
  | sheet {P : Space} {S : Sphere P} {h : P.dim + P.dim = R.M.dim}
      (a : Sheet S R b h) (c : Cn P P.dim) (hc : Fundamental P S c)
      {x : Chain R b P.dim} (hx : homologous x (imageChain a.lift c))
      {d : RingAt R b} (hd : DoubleCount a d) : Counted x d

/-- Functions on cycles constant modulo boundaries present functions on
homology. The action is translation by the inverse deck transformation.
We use the source group via the displayed induced isomorphism. -/
def Result (k : ℕ) : Prop :=
  Function.Bijective (DeckSpec.inducedAt R.f b) ∧
  ∃ (F : C(Total b,Total (R.f b))) (D : Pi1 R.M b → C(Total b,Total b))
    (h : k+k = R.M.dim) (B : Chain R b k → Chain R b k → RingAt R b)
    (μ : Chain R b k → Q (Pi1 R.M b) k),
    (∀ z, (F z).1 = R.f z.1) ∧
    (∀ g z, F (prepend g z) = prepend (DeckSpec.inducedAt R.f b g) (F z)) ∧
    (∀ g z, D g z = prepend g z) ∧ Laws D B ∧ Counts h R.o B ∧
    ∀ x, Kernel R b F x →
      (∃ d, Counted R b x d) ∧
      (∀ d, Counted R b x d → μ x = project k d) ∧
      (∀ y, Kernel R b F y → homologous x y → μ x = μ y) ∧
      (∀ d, μ x = project k d → B x x = d - bar d) ∧
      (∀ y, Kernel R b F y → Kernel R b F (x+y) ∧
        μ (x+y) = μ x + μ y + project k (B x y)) ∧
      ∀ a, Kernel R b F (right D x a) ∧
        ∀ d, μ x = project k d → μ (right D x a) = project k (bar a * d * a)

def statement : Prop :=
  ∀ (k : ℕ), 3 ≤ k → Odd k → ∀ {X : TopCat.{0}} [CWStructure X] [ConnectedSpace X]
    (T : Subcomplex X) (w : PDSpec.H (X := X) T.carrier (2*k)),
    SmoothPDSpec.simplePair T (2*k) w →
    ∀ (f : NormalMapSpec.PairMap (X := X) T.carrier (2*k) w) [ConnectedSpace f.rep.M],
    (∃ P : SimpleSpec.SmoothPair f.rep.M (f.rep.M.model.boundary f.rep.M),
      letI := P.cw
      Subdivision.SimpleOn P.sub T f.rep.f) →
    relativeConnected k (Set.range (bottom f.rep.f)) →
    ∀ b : f.rep.M, Result f.rep b k

end IndexGeometry.TOP08.OddMiddleSpec
