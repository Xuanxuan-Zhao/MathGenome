import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.TubeLocalKernels
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.TubeTarget

noncomputable section
namespace IndexGeometry.TOP08.TubeCenterImagesSpec
open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open NormalSpec NormalMapSpec CoreSpec SimpleMaps KernelSpec KernelGeneratorsSpec
open JointTopology.Homotopy HRel.Spec C1_2.Spec P202.Topology.MappingCylinder
open DeckSpec P202.Cellular P202Specs.Topology TubeSpec TubeAdaptedSpec TubeModelsSpec TubeLocalKernelsSpec
open scoped MonoidAlgebra
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

/-- Connectivity on the source and the loop isomorphism are the two consequences
of cylinder connectivity supplied by the parent's lowConnectivity. -/
def centerImages : Prop :=
  ∀ {X : TopCat.{0}} [CWStructure X] [ConnectedSpace X] [Finite (Σ i, Cell X i)]
    {ξ : Oriented X} (n : ℕ), let k := n+1; 2 ≤ k →
    ∀ (P : Representative (2*k+1) ξ) [PathConnectedSpace P.M] (x : P.M),
    relativeConnected k (Set.range (bottom P.f)) → Function.Bijective (inducedAt P.f x) →
    ∀ {V : Type} [TopologicalSpace V] (v : ContinuousMap.HomotopyEquiv X V),
    Function.Bijective (inducedAt v.toFun (P.f x)) →
    let y := v.toFun (P.f x)
    ∀ (K : Chains (Pi1 V y)) (e : relativePi k _ (base P.f x) ≃ homology K k)
      (L : Group (relativePi k _ (base P.f x))), letI := L
    laws L → (∀ a b, e (a*b) = e a + e b) →
    (∀ (p : Path x x) (a b : relativeCube k _ (base P.f x)), along p a b →
      e (cls a) = MonoidAlgebra.single
        (inducedAt v.toFun (P.f x) (inducedAt P.f x (loopClass p))) (1 : ℤ) • e (cls b)) →
    ∀ {m : ℕ} (d : HMarkedDisk.Spec.Chart k)
      (a : Fin m → relativeCube k _ (base P.f x))
      (c : Fin m → ClassData P (k+1)) (t : Fin m → Tube P.M (k+1) (k+1)),
    HMarkedDisk.Spec.good d →
    Submodule.span ℤ[Pi1 V y] (Set.range fun i => e (cls (a i))) = ⊤ →
    (∀ i, Represents d (a i) (c i)) →
    ∀ (l : Fin m → ℕ) (D : ∀ i, Triv (target P) (c i).g (l i))
      (E : ∀ i, Extension (c i) (D i) (t i)) (A : Adapted t)
      {Y : Type} [TopologicalSpace Y] [CWStructure Y] [ConnectedSpace Y] [Finite (Σ n, Cell Y n)]
      (R : Subcomplex X) (B Q : Subcomplex Y) (j : C(X,Y)) (r : C(Y,X))
      (z : TubeTargetSpec.Hrel R.carrier (2*k+1)),
    TubeTargetSpec.Transport R B j r m k z →
    ∀ (q : Fin m → Y) (p : ∀ i, Path (j ((c i).g (center (k+1)))) (q i))
      (g : C(P.M,Y)) (H : (j.comp P.f).Homotopy g),
    Q.carrier = Set.range q → Q.carrier ⊆ skeleton Y 0 →
    (∀ i w, g (attach (t i) w) = q i) →
    (∀ i, Follows (Y := TopCat.of Y) (E i) j (p i) (fun w => H (w.1,attach (t i) w.2))) →
    ∀ (b : Y) (T : Models A Q B b g),
    letI := A.pair.cw
    Centers A T.data.ω T.h T.data.u →
    (∀ i : ℤ, i < k → Subsingleton (homology T.data.k.ker i)) ∧
    CenterImages T.data.first.toDiagram ((k : ℤ)-1)

end IndexGeometry.TOP08.TubeCenterImagesSpec
