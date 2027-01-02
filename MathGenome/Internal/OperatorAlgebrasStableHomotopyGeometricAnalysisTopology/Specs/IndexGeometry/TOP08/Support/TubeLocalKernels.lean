import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.TubeModels

noncomputable section
namespace IndexGeometry.TOP08.TubeLocalKernelsSpec
open IndexGeometry.GEO12 NormalMapSpec CoreSpec TubeSpec TubeAdaptedSpec TubeModelsSpec
open SimpleMaps KernelSpec KernelGeneratorsSpec DeckSpec P202.Cellular P202Specs.Topology
open JointTopology.Homotopy JointTopology.CellComparison JointTopology.CellChains
open KTheoryFoundations.RelativeObstructionStages
open P202Specs.RelativeSingularChains P202Specs.SingularChains CategoryTheory
open scoped MonoidAlgebra
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {G : Type} [Group G]

/-- The reduction includes the specified cycles, in the given order. -/
def Reduction (U : Arrow G) {m : ℕ} (k : ℕ) (c : Fin m → U.src.V k) : Prop :=
  ∃ (D : Chains G) (f : Map D U.ker) (e : Fin m ≃ Fin (D.r k)),
    (∀ n, n ≠ (k : ℤ) → D.r n = 0) ∧ (∀ n, D.d n = 0) ∧
    (∀ i, f.app k (Pi.single (e i) 1) = U.model.e k (0,c i)) ∧ torsion f 0

variable {N : Manifold} {m k : ℕ} {a : Fin m → Tube N (k+1) (k+1)}
    {Y : Type} [TopologicalSpace Y] [CWStructure Y] {b : Y}

def spherePair (k : ℕ) : Pair := ⟨TopCat.of (CoreSpec.Sphere (k+1)),∅⟩

/-- Push a generator along the zero section with constant cover coordinate,
then read its singular representative in the marked cellular basis. -/
def Geometric (A : Adapted a) (ω : Orient) (h : C(N,Y)) (U : Marked N b)
    (c : Fin m → U.src.V k) : Prop :=
  letI := A.pair.cw
  letI := subcomplexCWStructure A.U
  let p := h.comp (inc A.U)
  let B := P202.Topology.emptySubcomplex A.U
  let L := (relativeFunctor (chainFunctor ℤ ℤ)).obj (spherePair k)
  ∃ (l : Choices p b B) (_ : CWStructure (DeckSpec.Space p b))
    (P : Frame p b B ω l) (e : Enumeration P U.src),
    (∀ n j z, U.source n j z = (inc A.U (characteristic A.U n (e.index n j).val z),
      ((l n (e.index n j)).val z).val.2)) ∧
    ∀ i, ∃ (w : HCover.Spec.Total b) (v : C(CoreSpec.Sphere (k+1),DeckSpec.Space p b))
      (hv : Set.MapsTo v (∅ : Set (CoreSpec.Sphere (k+1))) P.B.carrier)
      (z : L.cycles k) (o : ℤ ≃ₗ[ℤ] L.homology k),
      (∀ x, ((v x).val.1.val,(v x).val.2) = (attach (a i) (x,center (k+1)),w)) ∧
      L.homologyπ k z = o 1 ∧
      let F : spherePair k ⟶ total P.B := ⟨TopCat.ofHom v,hv⟩
      let t := ((relativeFunctor (chainFunctor ℤ ℤ)).map F).f k (L.iCycles k z)
      ∀ j, c i j = P.coord k (P.cmp.e.inv.f k t) (e.index k j)

structure Centers (A : Adapted a) (ω : Orient) (h : C(N,Y)) (U : Marked N b) where
  cycle : Fin m → U.src.V k
  closed : ∀ i, out U.src k (cycle i) = 0
  killed : ∀ i, U.chain.app k (cycle i) = 0
  geometric : Geometric A ω h U cycle
  simple : Reduction U.toArrow k cycle

def localKernels : Prop :=
  ∀ {N : Manifold} {m k : ℕ} {a : Fin m → Tube N (k+1) (k+1)}
    (A : Adapted a) {Y : Type} [TopologicalSpace Y] [CWStructure Y] [ConnectedSpace Y]
    [Finite (Σ n, Cell Y n)] {Q B : Subcomplex Y} {b : Y} {g : C(N,Y)}
    (T : Models A Q B b g), 2 ≤ k →
    Function.Injective (fun z : Fin m × Face (k+1) (k+1) => attach (a z.1) z.2) →
    ∀ y : Fin m → Y, Function.Injective y → Q.carrier = Set.range y →
    Q.carrier ⊆ skeleton Y 0 → (∀ i z, g (attach (a i) z) = y i) →
    letI := A.pair.cw
    (∀ i : ℤ, i < k → Subsingleton (homology T.data.u.ker i)) ∧
    (∀ i : ℤ, i < k → Subsingleton (homology T.data.s.ker i)) ∧
    Nonempty (Centers A T.data.ω T.h T.data.u)

end IndexGeometry.TOP08.TubeLocalKernelsSpec
