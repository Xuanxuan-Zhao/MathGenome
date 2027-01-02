import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CutExteriorClass
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.KernelDuality

noncomputable section
namespace IndexGeometry.TOP08.CutExteriorCapSpec
open SimpleMaps SmoothPDSpec DualCells KernelDualitySpec
open KTheoryFoundations.RelativeObstructionStages
open scoped Classical
open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open NormalSpec NormalMapSpec CoreSpec TubeSpec TubeSpec.Conclusion
open P202.Cellular DeckSpec JointTopology.Homotopy P202Specs.Topology
open KTheoryFoundations.EquivariantPrismChainsSpec HRel.Spec C1_2.Spec
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

def simple : Prop :=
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
    V.carrier = exterior a →
    letI := subcomplexCWStructure V
    ∀ L : Subcomplex V, L.carrier = (inclusion V) ⁻¹' (S.carrier ∪ T.sub.carrier) →
    let n := 2*k+1
    let F := h.comp (inclusion V)
    ∀ x : PDSpec.cycles (X := TopCat.of V) L.carrier n,
    CutExteriorClassSpec.Restricts P U V L x →
    ∀ (b : Y) (w : ZChain (DeckSpec.Space F b) n),
    push (⟨projection F b, continuous_fst.comp continuous_subtype_val⟩ :
      C(DeckSpec.Space F b,V)) n w = x.val →
    ∀ R : Subcomplex V, R.carrier = ∅ →
    ∀ (ω : ∀ j, DiskOrientation.{0} j) (c : Choices F b R) (d : Choices F b L)
      [CWStructure (DeckSpec.Space F b)]
      (H : Frame F b R ω c) (K : Frame F b L ω d)
      {M C D : Chains (Pi1 Y b)} (r : Enumeration H M) (s : Enumeration K C)
      (E : Dual n M D),
    ∃ u : SimpleMaps.Map D C, torsion u 0 ∧ ∀ p q (e : p+q=n) j l,
      u.app q (Pi.single (E.index p q (by omega) j) 1) l =
        w.sum fun t a => a •
          (bar (readFace (X := TopCat.of V) (Y := TopCat.of Y) r p (front e t) j) *
            readFace (X := TopCat.of V) (Y := TopCat.of Y) s q (back e t) l)

end IndexGeometry.TOP08.CutExteriorCapSpec
