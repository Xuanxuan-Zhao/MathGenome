import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SeamTop

namespace IndexGeometry.TOP08.SeamBoundaryClassesSpec
open SeamTopSpec SimpleMaps KernelSpec Preferred KernelGeneratorsSpec TubeSpec
open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open NormalSpec NormalMapSpec CoreSpec TubeSpec.Conclusion
open P202.Cellular DeckSpec JointTopology.Homotopy P202Specs.Topology
open KTheoryFoundations.EquivariantPrismChainsSpec HRel.Spec C1_2.Spec
open KTheoryFoundations.RelativeObstructionStages
open P202Specs.RelativeSingularChains P202Specs.SingularChains CategoryTheory
open DualCells KernelDualitySpec
open scoped Classical
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

def Generates {Z : Type} [TopologicalSpace Z] {n : ℕ} (z : ZChain Z n) : Prop :=
  let F : Pair := ⟨TopCat.of Z, ∅⟩
  let L := (relativeFunctor (chainFunctor ℤ ℤ)).obj F
  relCycle ∅ z ∧ ∃ (u : L.cycles n) (o : ℤ ≃ₗ[ℤ] L.homology n),
    L.iCycles n u = (P202Specs.RelativeSingularChains.projection (chainFunctor ℤ ℤ) F).f n z ∧
    L.homologyπ n u = o 1

abbrev ProductSphere (k : ℕ) := CoreSpec.Sphere (k+1) × CoreSpec.Sphere (k+1)

def Decomposition {k m : ℕ} {M : IndexGeometry.GEO12.Manifold} [CWStructure M]
    (a : Fin m → Tube M (k+1) (k+1)) (V : Subcomplex M) (x : ZChain V (2*k+1)) : Prop :=
  ∃ (f : Fin m → C(ProductSphere k,V)) (z : Fin m → ZChain (ProductSphere k) (2*k))
    (old : ZChain V (2*k)),
    (∀ i t, (f i t).val = attach (a i) (t.1,rim t.2)) ∧
    (∀ i, Generates (z i)) ∧ supported ((TubeSpec.Conclusion.inclusion V) ⁻¹' (bd M)) old ∧
    boundary ℤ ℤ (TopCat.of V) (2*k) x = old + ∑ i, (show ZChain V (2*k) from SmoothPDSpec.push (f i) (2*k) (z i))

def statement : Prop :=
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
    ∀ K : Subcomplex V,
    K.carrier = (TubeSpec.Conclusion.inclusion V) ⁻¹' (S.carrier ∪ T.sub.carrier) →
    ∀ x : PDSpec.cycles (X := TopCat.of V) K.carrier (2*k+1),
    CutExteriorClassSpec.Restricts P U V K x → Decomposition a V x.val

end IndexGeometry.TOP08.SeamBoundaryClassesSpec
