import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.PD
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.DualCells
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SimpleMaps

noncomputable section
namespace IndexGeometry.TOP08.SmoothPDSpec
open P202.Cellular P202Specs.Topology DeckSpec SimpleMaps
open KTheoryFoundations.EquivariantPrismChainsSpec
open DualCells
open scoped MonoidAlgebra Classical

variable {X : Type} [TopologicalSpace X] {n : ℕ}

abbrev push {Y : Type} [TopologicalSpace Y] (f : C(X,Y)) (n : ℕ) :=
  ((P202Specs.SingularChains.chainMap ℤ ℤ (TopCat.ofHom f)).f n).hom

def diskGenerator (n : ℕ) (c : ZChain (Disk n) n) : Prop :=
  let B : Set (Disk n) := {x | ‖x.val‖ = 1}
  relCycle B c ∧ ∀ y : ZChain (Disk n) n, relCycle B y → ∃! m : ℤ, relZero B (y - m • c)

variable [CWStructure X] {b : X}

/-- Equivariant skeletal comparison to the enumerated lifted cellular chains.
The top relative disk class of each chosen lift goes to its basis vector.
We allow a choice of orientation of each disk. -/
structure Model (A : Subcomplex X) (b : X) (C : Chains (Pi1 X b)) where
  ω : ∀ n, DiskOrientation.{0} n
  lifts : Choices (ContinuousMap.id X) b A
  cw : CWStructure (IdSpace b)
  frame : letI := cw
          Frame (ContinuousMap.id X) b A ω lifts
  enum : letI := cw
         Enumeration frame C
  read : ∀ n : ℕ, ZChain (IdSpace b) n →ₗ[ℤ] C.V n
  lower : ∀ n s, inside (projection (ContinuousMap.id X) b ⁻¹'
    (A.carrier ∪ skeletonLT X n)) s → read n (Finsupp.single s 1) = 0
  comm : ∀ (n : ℕ) z, C.d n (read (n+1) z) =
    read n (P202Specs.SingularChains.boundary ℤ ℤ (TopCat.of (IdSpace b)) n z)
  deck : ∀ n (g : Pi1 X b) (s t : S (IdSpace b) n),
    (∀ x, eval t x = DeckSpec.move g (eval s x)) →
    read n (Finsupp.single t 1) = LocalSpec.unitG b g • read n (Finsupp.single s 1)
  degree : ∀ (n : ℕ) i, ∃ c : ZChain (Disk n) n, diskGenerator n c ∧
    read n (push (lifts n (enum.index n i)).val n c) = Pi.single i 1

/-- Left row coordinates. The dual boundary from cochains of degree p
has the sign (-1)^(p+1) of the front cap convention. -/
structure Dual {G : Type} [Group G] (n : ℕ) (C U : Chains G) where
  index : ∀ (p i : ℤ), p+i=n → Fin (C.r p) ≃ Fin (U.r i)
  diff : ∀ (p i : ℤ) (e : p+(i+1)=n) j k,
    U.d i (Pi.single (index p (i+1) e j) 1) (index (p+1) i (by omega) k) =
      ((-1 : ℤ)^((p+1)%2).toNat) • bar (C.d p (Pi.single k 1) j)

variable {A B : Subcomplex X} {C D U : Chains (Pi1 X b)}

/-- Sum the lifted Alexander–Whitney diagonal. Simultaneous translation
of the two faces cancels in the product of coefficients. -/
def entry (P : Model A b C) (Q : Model B b D) (w : ZChain (IdSpace b) n)
    (p q : ℕ) (e : p+q=n) (j : Fin (C.r p)) (k : Fin (D.r q)) : RingOf (Pi1 X b) :=
  w.sum fun s m => m •
    (bar (P.read p (Finsupp.single (front e s) 1) j) *
      Q.read q (Finsupp.single (back e s) 1) k)

/-- The flipped diagonal carries the Koszul sign. -/
def capMatrix (flip : Bool) (P : Model A b C) (Q : Model B b D)
    (w : ZChain (IdSpace b) n) (E : Dual n C U) (f : SimpleMaps.Map U D) : Prop :=
  ∀ (p q : ℕ) (e : p+q=n) j k,
    f.app q (Pi.single (E.index p q (by omega) j) 1) k =
    if flip then ((-1 : ℤ)^(p*q)) • bar (entry Q P w q p (by omega) k j)
    else entry P Q w p q e j k

/-- Omit cells in other components by including them in both subcomplexes.
The lifted sum need only project to the fundamental cycle on this component. -/
def zeroAt (A : Subcomplex X) (z : PDSpec.H (X := TopCat.of X) A.carrier n)
    (b : X) (relativeFirst flip : Bool) : Prop :=
  ∃ (R T : Subcomplex X), R.carrier = A.carrier ∪ (connectedComponent b)ᶜ ∧
    T.carrier = (connectedComponent b)ᶜ ∧
    ∃ (c : PDSpec.cycles (X := TopCat.of X) A.carrier n) (w : ZChain (IdSpace b) n),
    PDSpec.cls c = z ∧
    supported (connectedComponent b)ᶜ
      (c.val - (show ZChain X n from push (⟨projection (ContinuousMap.id X) b,
        continuous_fst.comp continuous_subtype_val⟩ : C(IdSpace b,X)) n w)) ∧
    ∃ (C D U : Chains (Pi1 X b))
      (P : Model (if relativeFirst then R else T) b C)
      (Q : Model (if relativeFirst then T else R) b D)
      (E : Dual n C U) (f : SimpleMaps.Map U D),
      capMatrix flip P Q w E f ∧ SimpleMaps.torsion f 0

def zeroCap (A : Subcomplex X) (z : PDSpec.H (X := TopCat.of X) A.carrier n)
    (r : Bool) : Prop := ∀ b : X, zeroAt A z b r false

abbrev PairType := ∀ {X : Type} [TopologicalSpace X] [CWStructure X]
  (A : Subcomplex X) (n : ℕ), PDSpec.H (X := TopCat.of X) A.carrier n → Prop

def simplePair : PairType := fun A n z =>
  PDSpec.finitePair.{0,0} (X := TopCat.of _) A n z ∧ zeroCap A z true ∧ zeroCap A z false

def equivalent : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CWStructure X] (A : Subcomplex X) (n : ℕ)
    (z : PDSpec.H (X := TopCat.of X) A.carrier n),
    PDSpec.finitePair.{0,0} (X := TopCat.of X) A n z →
    ∀ b : X, zeroAt A z b true false ↔ zeroAt A z b false false

def smooth : Prop :=
  ∀ (M : Geometry.Space) [CompactSpace M] (P : SimpleSpec.SmoothPair M (M.model.boundary M)),
    letI := P.cw
    ∀ z : PDSpec.cycles (X := TopCat.of M) P.sub.carrier M.dim,
      fundamental (M.model.boundary M) z.val → simplePair P.sub M.dim (PDSpec.cls z)

end IndexGeometry.TOP08.SmoothPDSpec
