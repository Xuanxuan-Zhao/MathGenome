import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.KernelModelRead
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.LiftRealization

noncomputable section
namespace IndexGeometry.TOP08.KernelInducedReadSpec
open KernelModelReadSpec P202.Cellular P202Specs.Topology DeckSpec SimpleMaps DualCells SmoothPDSpec
open KTheoryFoundations.EquivariantPrismChainsSpec SimpleMaps.Transport
open scoped Simplicial Classical MonoidAlgebra

variable {G H : Type} [Group G] [Group H] (φ : G →* H) {m n : ℕ}
def vec (x : Fin m → ℤ[G]) : Fin m → ℤ[H] :=
  fun j => MonoidAlgebra.mapDomainRingHom ℤ φ (x j)

def extend (a : (Fin m → ℤ[G]) →ₗ[ℤ[G]] (Fin n → ℤ[G])) :=
  (Pi.basisFun ℤ[H] (Fin m)).constr ℤ fun j => vec φ (a (Pi.single j 1))

def Comparison : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CWStructure X]
    [CWStructure Y] [ConnectedSpace Y] (f : C(X,Y)) (b : Y) (x : X),
    ∃ (φ : Pi1 X x →* Pi1 Y b) (F : Over (ContinuousMap.id X) f x b φ),
    ∀ {R A : Subcomplex X}, A.carrier = R.carrier ∪ (connectedComponent x)ᶜ →
    ∀ {C : Chains (Pi1 X x)} (P : Model A x C)
      [CWStructure (DeckSpec.Space f b)] {η : ∀ n, DiskOrientation.{0} n}
      {k : Choices f b R} {Q : Frame f b R η k} {M : Chains (Pi1 Y b)}
      (d : Enumeration Q M),
    letI := P.cw
    ∃ (I : ∀ i, (Fin (C.r i) → ℤ[Pi1 Y b]) →ₗ[ℤ[Pi1 Y b]] M.V i)
      (σ : ∀ i, Fin (C.r i) → Fin (M.r i)),
      (∀ (n : ℕ) j, (d.index n (σ n j)).val = (P.enum.index n j).val) ∧
      (∀ i j, ∃ w : Weight (Pi1 Y b), I i (Pi.single j 1) = unit w • (Pi.single (σ i j) 1 : M.V i)) ∧
      (∀ i z, M.d i (I (i+1) z) = I i (extend φ (C.d i) z)) ∧
      ReadHomotopy (C := M) A x φ
        (fun p s => I p (vec φ (P.read p (Finsupp.single s 1))))
        (fun p s => inverseRead d p ((TopCat.toSSet.map (TopCat.ofHom F.map)).app
          (Opposite.op ⦋p⦌) s))

def Partition : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CWStructure X] {T : Type} [Finite T]
    (x : T → X), (∀ y : X, ∃! t, y ∈ connectedComponent (x t)) →
    ∀ (R : Subcomplex X) (A : T → Subcomplex X),
    (∀ t, (A t).carrier = R.carrier ∪ (connectedComponent (x t))ᶜ) →
    ∀ (n : ℕ) {r : T → ℕ} {m : ℕ} (e : ∀ t, Fin (r t) ≃ RelCell (A t) n)
      (d : Fin m ≃ RelCell R n) (σ : ∀ t, Fin (r t) → Fin m),
    (∀ t j, (d (σ t j)).val = (e t j).val) →
    Function.Bijective (fun z : Σ t, Fin (r t) => σ z.1 z.2)

end IndexGeometry.TOP08.KernelInducedReadSpec
