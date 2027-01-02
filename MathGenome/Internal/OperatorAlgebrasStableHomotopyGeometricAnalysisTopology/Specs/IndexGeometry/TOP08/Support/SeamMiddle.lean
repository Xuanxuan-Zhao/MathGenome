import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SeamTop

noncomputable section
namespace IndexGeometry.TOP08.SeamMiddleSpec
open SeamTopSpec SimpleMaps KernelSpec Preferred KernelGeneratorsSpec TubeSpec
open scoped MonoidAlgebra
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open NormalSpec NormalMapSpec CoreSpec TubeSpec.Conclusion
open P202.Cellular DeckSpec JointTopology.Homotopy P202Specs.Topology
open KTheoryFoundations.EquivariantPrismChainsSpec HRel.Spec C1_2.Spec
open KTheoryFoundations.RelativeObstructionStages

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
    ∀ (b : Y) (ω : Orientations) (s B R L D : Arrow (Pi1 Y b))
      (γ : Bases P.M b s) (δ : Bases P.M b B) (ρ : Bases P.M b R)
      (ε : Bases P.M b L) (σ : Bases P.M b D)
      (q : Diagram s B R) (l : Diagram L R D),
    Restriction ω h S Q γ → ExteriorMap ω h V ∅ ∅ δ →
    ExteriorMap ω h V S.carrier Q.carrier ρ → Restriction ω h T.sub A ε →
    ExteriorMap ω h V (S.carrier ∪ T.sub.carrier) (Q.carrier ∪ A.carrier) σ →
    TubeSpec.Conclusion.Compatible q γ δ ρ → TubeSpec.Conclusion.Compatible l ε ρ σ →
    ∀ (r : Seq s.ker B.ker R.ker) (j : Seq L.ker R.ker D.ker),
    Induced q r → Induced l j → torsion j.quot 0 →
    (∀ i : ℤ, i ≤ k → Subsingleton (homology D.ker i)) →
    (∀ i : ℤ, i < k → Subsingleton (homology B.ker i)) →
    ∀ (c : SeamTopSpec.Product s.ker k m) (idx : Fin m ≃ Fin (s.dst.r 0))
      (a' : Switch c.T B.ker D.ker k),
      Geometric a S ω h γ c v idx →
      CapData P U S V T.sub ω h δ σ q l c idx a' →
      a'.adjoint (SimpleMaps.comp (inc r) c.inTop) →
    ∃ (c : SeamTopSpec.Product s.ker k m) (idx : Fin m ≃ Fin (s.dst.r 0))
      (a' : Switch c.T B.ker D.ker k),
      Geometric a S ω h γ c v idx ∧
      CapData P U S V T.sub ω h δ σ q l c idx a' ∧
      a'.adjoint (SimpleMaps.comp (inc r) c.inTop) ∧
      Middle r j.quot c a'

end IndexGeometry.TOP08.SeamMiddleSpec
