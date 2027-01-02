import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Tubes
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.PreferredBasis

noncomputable section
namespace IndexGeometry.TOP08.ConeSwitch
open SimpleMaps KernelSpec Preferred KernelGeneratorsSpec
open scoped MonoidAlgebra
variable {G : Type} [Group G]

/-- The split based cone of the zero map from the vertices to D.
The vertex map is null homotopic by exactness in degree zero.
Projection onto F gives the last arrow after inverting t. -/
def Triangle (B D : Chains G) (k : ℤ) (m : ℕ) : Prop :=
  ∃ (F W E : Chains G) (s : Seq D W F) (_ : Dual (2*k+1) B E) (t : Map W E),
    Stalk F 1 ∧ F.r 1 = m ∧
    (∀ i x y, W.d i (s.e (i+1) (x,y)) = s.e i (D.d i x,0)) ∧ torsion t 0

def ConjugateDual (G : Type) [Group G] (P H : Type) [AddCommGroup P] [Module ℤ[G] P]
    [AddCommGroup H] [Module ℤ[G] H] : Prop :=
  ∃ e : H ≃+ (P →ₗ[ℤ[G]] ℤ[G]), ∀ r : ℤ[G], ∀ x y,
    e (r • x) y = e x y * Quadratic.bar r

def Groups (B D : Chains G) (k : ℤ) (m : ℕ) : Prop :=
  Concentrated D (k+1) ∧ Stable G (homology D (k+1)) ∧
  (∀ i, i ≠ k → i ≠ 2*k → Subsingleton (homology B i)) ∧
  ConjugateDual G (homology D (k+1)) (homology B k) ∧
  Nonempty (homology B (2*k) ≃ₗ[ℤ[G]] (Fin m → ℤ[G]))

def truncation : Prop :=
  ∀ {G : Type} [Group G] {B D : Chains G} {k : ℤ} {m : ℕ}, 2 ≤ k →
    (∀ i, i < k → Subsingleton (homology B i)) →
    (∀ i, i ≤ k → Subsingleton (homology D i)) →
    Triangle B D k m → Groups B D k m

open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open NormalSpec NormalMapSpec CoreSpec TubeSpec TubeSpec.Conclusion
open P202.Cellular DeckSpec JointTopology.Homotopy P202Specs.Topology
open KTheoryFoundations.EquivariantPrismChainsSpec HRel.Spec C1_2.Spec
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

/-- Apply to the expanded target and the cellular approximation in CellularCut. -/
def comparison : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [CWStructure Y] [ConnectedSpace Y]
    [Finite (Σ n, Cell Y n)] {X : TopCat.{0}} {ξ : Oriented X} {k m : ℕ},
    2 ≤ k → 0 < m →
    ∀ (A Q : Subcomplex Y) (z : FundamentalClass A.carrier (2*k+1)),
    SmoothPDSpec.simplePair A _ z → Disjoint Q.carrier A.carrier →
    Q.carrier ⊆ skeleton Y 0 →
    ∀ (P : Representative (2*k+1) ξ) (a : Fin m → Tube P.M (k+1) (k+1))
      (v : Fin m → Y), Function.Injective v → Q.carrier = Set.range v →
    Function.Injective (fun u : Fin m × Face (k+1) (k+1) => attach (a u.1) u.2) →
    ∀ (g h : C(P.M,Y)), (∀ i x, g (attach (a i) x) = v i) →
    PDSpec.pairDegreeOne (X := space P.M) (Y := TopCat.of Y) (TopCat.ofHom g) P.z z →
    ∀ J : g.Homotopy h, (∀ t i x, J (t,attach (a i) x) = g (attach (a i) x)) →
    (∀ t x, x ∈ bd P.M → J (t,x) ∈ A.carrier) →
    ∀ T : SimpleSpec.SmoothPair P.M (bd P.M), letI := T.cw
    Finite (Σ n, Cell P.M n) →
    ∀ (U S V : Subcomplex P.M), U.carrier = unionTubes a → S.carrier = seam a →
    V.carrier = exterior a → ∀ (b : Y) (ω : Orientations) (B D : Arrow (Pi1 Y b))
      (δ : Bases P.M b B) (σ : Bases P.M b D),
    ExteriorMap ω h V ∅ ∅ δ →
    ExteriorMap ω h V (S.carrier ∪ T.sub.carrier) (Q.carrier ∪ A.carrier) σ →
    (∀ i : ℤ, i ≤ k → Subsingleton (homology D.ker i)) →
    (∀ i : ℤ, i < k → Subsingleton (homology B.ker i)) →
    Triangle B.ker D.ker k m ∧ Groups B.ker D.ker k m
end IndexGeometry.TOP08.ConeSwitch
