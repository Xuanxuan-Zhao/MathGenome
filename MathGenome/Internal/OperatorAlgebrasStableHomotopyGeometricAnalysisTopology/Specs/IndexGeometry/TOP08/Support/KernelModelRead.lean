import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SmoothPD

noncomputable section
namespace IndexGeometry.TOP08.KernelModelReadSpec
open P202.Cellular P202Specs.Topology DeckSpec SimpleMaps DualCells SmoothPDSpec
open KTheoryFoundations.EquivariantPrismChainsSpec
open P202Specs.SingularChains (face)
open scoped Classical MonoidAlgebra

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CWStructure X]
  {f : C(X,Y)} {b : Y} {R : Subcomplex X}

def inverseRead [CWStructure (DeckSpec.Space f b)] {ω : ∀ n, DiskOrientation.{0} n}
    {l : Choices f b R} {F : Frame f b R ω l} {C : Chains (Pi1 Y b)}
    (e : Enumeration F C) (p : ℕ) (s : S (DeckSpec.Space f b) p) : C.V p :=
  fun j => LocalSpec.Framed.down F p (LocalSpec.Singular.π (TopCat.of (DeckSpec.Space f b))
    F.B.carrier p (Finsupp.single s 1)) (e.index p j)

def ReadHomotopy {G : Type} [Group G] {C : Chains G}
    (R : Subcomplex X) (x : X) (φ : Pi1 X x →* G)
    (u v : ∀ p : ℕ, S (IdSpace x) p → C.V p) : Prop :=
  ∃ H : ∀ p : ℕ, S (IdSpace x) p → C.V (p+1),
    (∀ p s, inside (projection (ContinuousMap.id X) x ⁻¹' R.carrier) s → H p s = 0) ∧
    (∀ p (g : Pi1 X x) s t, (∀ y, eval t y = DeckSpec.move g (eval s y)) →
      H p t = (MonoidAlgebra.single (φ g) (1 : ℤ)) • H p s) ∧
    (∀ s, u 0 s - v 0 s = C.d 0 (H 0 s)) ∧
    ∀ (p : ℕ) s, u (p+1) s - v (p+1) s = C.d (p+1) (H (p+1) s) +
      ∑ i : Fin (p+2), (-1 : ℤ)^i.val • H p (face i s)

def Normalization : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CWStructure X] {R : Subcomplex X} {x : X}
    {C : Chains (Pi1 X x)} (P : Model R x C),
    letI := P.cw
    ∃ a : Map C C, (∀ i j, ∃ ε : ℤˣ, a.app i (Pi.single j 1) = (ε : ℤ) • Pi.single j 1) ∧
      (∀ i z, a.app i (a.app i z) = z) ∧
      ReadHomotopy (C := C) R x (MonoidHom.id _)
        (fun p s => a.app p (P.read p (Finsupp.single s 1))) (inverseRead P.enum)
end IndexGeometry.TOP08.KernelModelReadSpec
