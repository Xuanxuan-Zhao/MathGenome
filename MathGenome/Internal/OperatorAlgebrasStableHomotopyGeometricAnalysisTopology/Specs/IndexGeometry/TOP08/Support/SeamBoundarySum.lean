import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SeamBoundaryTests
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SeamSphereCup

noncomputable section
namespace IndexGeometry.TOP08.SeamBoundarySumSpec
open SeamTopSpec SimpleMaps KernelSpec Preferred KernelGeneratorsSpec TubeSpec
open scoped MonoidAlgebra
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open NormalSpec NormalMapSpec CoreSpec TubeSpec.Conclusion
open P202.Cellular DeckSpec JointTopology.Homotopy P202Specs.Topology
open KTheoryFoundations.EquivariantPrismChainsSpec HRel.Spec C1_2.Spec
open KTheoryFoundations.RelativeObstructionStages
open P202Specs.RelativeSingularChains P202Specs.SingularChains CategoryTheory
open DualCells SimpleMaps.Transport
open KernelDualitySpec (readFace)
open scoped Classical
open SeamBoundarySpec
def boundaryValue {Z G : Type} [TopologicalSpace Z] [Group G] {k : ℕ}
    (w : ZChain Z (2*k+1)) (A B : Test Z G k) : ℤ[G] :=
  let h : k+k=2*k := by omega
  (P202Specs.SingularChains.boundary ℤ ℤ (TopCat.of Z) (2*k) w).sum
    fun s j => j • (DeckSpec.bar (A (front h s)) * B (back h s))

def statement : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [CWStructure Y] [ConnectedSpace Y]
    {X : TopCat.{0}} {ξ : Oriented X} {k m : ℕ}, 2 ≤ k → 0 < m →
    ∀ (P : Representative (2*k+1) ξ) (a : Fin m → Tube P.M (k+1) (k+1)),
    Function.Injective (fun u : Fin m × Face (k+1) (k+1) => attach (a u.1) u.2) →
    ∀ T : SimpleSpec.SmoothPair P.M (bd P.M), letI := T.cw
    Finite (Σ n, Cell P.M n) →
    ∀ (U S V : Subcomplex P.M), U.carrier = unionTubes a → S.carrier = seam a →
    V.carrier = exterior a →
    letI := subcomplexCWStructure V
    ∀ K : Subcomplex V, K.carrier = (inclusion V) ⁻¹' (S.carrier ∪ T.sub.carrier) →
    ∀ x : PDSpec.cycles (X := TopCat.of V) K.carrier (2*k+1),
    CutExteriorClassSpec.Restricts P U V K x →
    ∀ (b : Y) (F : C(V,Y)),
    let W := DeckSpec.Space F b
    let H := CoreSpec.Sphere (k+1)
    ∀ w : ZChain W (2*k+1), SmoothPDSpec.push
      (⟨projection F b, continuous_fst.comp continuous_subtype_val⟩ : C(W,V)) (2*k+1) w = x.val →
    ∀ (L : Fin m → C(H × H,W)) (o : Fin m → H) (gm gl : Fin m → ZChain H k),
    (∀ i z, (L i z).val.1.val = attach (a i) (z.1,rim z.2)) →
    (∀ i, generates (gm i) ∧ generates (gl i)) →
    ∀ t : Fin (m+m) → Test W (Pi1 Y b) k,
    (∀ j, equivariant (t j) ∧ equivariant (cob (t j)) ∧
      (∀ z, (∀ r, (DualCells.eval z r).val.1 ∈ K.carrier) → cob (t j) z = 0) ∧
      (∃ (n : ℕ) (hn : n+1=k) (p : Test W (Pi1 Y b) n), equivariant p ∧
        ∀ z, (∀ r, (DualCells.eval z r).val.1.val ∈ T.sub.carrier) →
          t j z = (Eq.mp (congrArg (Test W (Pi1 Y b)) hn) (cob p)) z) ∧
      ∀ i, axes (o i) (gm i) (gl i) (pull (L i) (t j))
        (if j = Fin.castAdd m i then 1 else 0) (if j = Fin.natAdd m i then 1 else 0)) →
    ∃ d : Fin m → ℤ, ∀ A : Test W (Pi1 Y b) k, equivariant A → cob A = 0 →
      ∀ r : Fin (m+m) → ℤ[Pi1 Y b],
      (∀ i, axes (o i) (gm i) (gl i) (pull (L i) A) (r (Fin.castAdd m i)) (r (Fin.natAdd m i))) →
      ∀ i, boundaryValue w A (t (Fin.natAdd m i)) =
        SeamTopSpec.sign (d i) • DeckSpec.bar (r (Fin.castAdd m i)) ∧
        boundaryValue w A (t (Fin.castAdd m i)) =
        (-1 : ℤ)^k • (SeamTopSpec.sign (d i) • DeckSpec.bar (r (Fin.natAdd m i)))
end IndexGeometry.TOP08.SeamBoundarySumSpec
