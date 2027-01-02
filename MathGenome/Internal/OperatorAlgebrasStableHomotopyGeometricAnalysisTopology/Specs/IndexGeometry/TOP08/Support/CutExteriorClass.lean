import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Tubes

noncomputable section
namespace IndexGeometry.TOP08.CutExteriorClassSpec
open KTheoryFoundations.RelativeObstructionStages
open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open NormalSpec NormalMapSpec CoreSpec TubeSpec TubeSpec.Conclusion
open P202.Cellular DeckSpec JointTopology.Homotopy P202Specs.Topology
open KTheoryFoundations.EquivariantPrismChainsSpec HRel.Spec C1_2.Spec
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false


def Restricts {X : TopCat.{0}} {ξ : Oriented X} {n : ℕ}
    (P : Representative n ξ) [CWStructure P.M] (U V : Subcomplex P.M)
    (L : @Subcomplex V _ (subcomplexCWStructure V))
    (x : letI := subcomplexCWStructure V; PDSpec.cycles (X := TopCat.of V) L.carrier n) : Prop :=
  ∃ (c : PDSpec.cycles (X := space P.M) (bd P.M) n)
    (cU xU : PDSpec.cycles (X := space P.M) (U.carrier ∪ bd P.M) n),
    PDSpec.cls c = P.z ∧ cU.val = c.val ∧
    xU.val = SmoothPDSpec.push (inclusion V) n x.val ∧ PDSpec.cls cU = PDSpec.cls xU

def projected : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [CWStructure Y] [ConnectedSpace Y]
    [Finite (Σ n, Cell Y n)] {X : TopCat.{0}} {ξ : Oriented X} {k m : ℕ},
    2 ≤ k → 0 < m →
    ∀ (A Q : Subcomplex Y) (z : FundamentalClass A.carrier (2*k+1)),
    Disjoint Q.carrier A.carrier →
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
    V.carrier = exterior a →
    letI := subcomplexCWStructure V
    ∀ (L : Subcomplex V) (N : Subcomplex Y),
    L.carrier = (inclusion V) ⁻¹' (S.carrier ∪ T.sub.carrier) →
    N.carrier = Q.carrier ∪ A.carrier →
    let n := 2*k+1
    ∃ (x : PDSpec.cycles (X := TopCat.of V) L.carrier n)
      (y : PDSpec.cycles (X := TopCat.of Y) A.carrier n),
      PDSpec.cls y = z ∧ Restricts P U V L x ∧
      ∃ xN yN : PDSpec.cycles (X := TopCat.of Y) N.carrier n,
        xN.val = SmoothPDSpec.push (h.comp (inclusion V)) n x.val ∧
        yN.val = y.val ∧ PDSpec.cls xN = PDSpec.cls yN
end IndexGeometry.TOP08.CutExteriorClassSpec
