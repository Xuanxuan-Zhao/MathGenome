import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.CoverHomology
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellularApproximation
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Duality.RelativeFundamentalClass

noncomputable section

open CategoryTheory HomologicalComplex Set
open P202.Cellular P202Specs.Topology
open P202Specs.CellularChains P202Specs.RelativeSingularChains P202Specs.SingularChains
open P202Specs.RelativeFundamentalClass
open P202.Topology.CellularApproximation.Cylinder
open scoped unitInterval MonoidAlgebra

universe u v w

namespace KTheoryFoundations.EquivariantPrismChainsSpec

open CoverHomologySpec

abbrev Cylinder (X : TopCat.{u}) : TopCat.{u} := TopCat.of (I × X)

instance (X : TopCat.{u}) [CWStructure X] : CWStructure (Cylinder X) :=
  cylinderCWStructure X

variable {Y : TopCat.{u}} {E : TopCat.{v}}

def cylinderCover (p : C(E, Y)) : C(Cylinder E, Cylinder Y) :=
  ⟨fun z => (z.1, p z.2), continuous_fst.prodMk (p.continuous.comp continuous_snd)⟩

def cylinderDeck (p : C(E, Y)) : deck p →* deck (cylinderCover p) where
  toFun d := ⟨(Homeomorph.refl I).prodCongr d.val, by
    funext z
    exact Prod.ext rfl (congrFun d.property z.2)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

variable {G : Type w} [Group G]

abbrev cylinderAction (p : C(E, Y)) (a : G →* deck p) :=
  (cylinderDeck p).comp a

def CylinderRegular : Prop :=
  ∀ {Y : TopCat.{u}} {E : TopCat.{v}} (p : C(E, Y))
    {G : Type w} [Group G] (a : G →* deck p), IsRegular p a →
      IsRegular (cylinderCover p) (cylinderAction p a)

variable [CWStructure Y]

abbrev RelativeCell (A : Subcomplex Y) (n : ℕ) := {c : Cell Y n // c ∉ A.cells n}

def IsProductSubcomplex (A : Subcomplex Y) (B : Subcomplex (Cylinder Y)) : Prop :=
  B.carrier = {z | z.2 ∈ A.carrier} ∧
  (∀ n b c, CylinderCell.horizontal n b c ∈ B.cells n ↔ c ∈ A.cells n) ∧
  (∀ n c, CylinderCell.prism n c ∈ B.cells (n+1) ↔ c ∈ A.cells n)

def IsEndSubcomplex (A : Subcomplex Y) (B : Subcomplex (Cylinder Y)) : Prop :=
  B.carrier = cylinderRelativeSet A ∧
  (∀ n b c, CylinderCell.horizontal n b c ∈ B.cells n) ∧
  (∀ n c, CylinderCell.prism n c ∈ B.cells (n+1) ↔ c ∈ A.cells n)

def CylinderSubcomplexes : Prop :=
  ∀ {Y : TopCat.{u}} [CWStructure Y] (A : Subcomplex Y),
    (∃ B, IsProductSubcomplex A B) ∧ (∃ B, IsEndSubcomplex A B)

def endpointLift {n : ℕ} (b : Bool) (L : C(Disk n, E)) : C(Disk n, Cylinder E) :=
  ⟨fun z => (endpoint b, L z), continuous_const.prodMk L.continuous⟩

def prismLift {n : ℕ} (L : C(Disk n, E)) : C(Disk (n+1), Cylinder E) :=
  ⟨fun z => ((prismHomeomorph n z).1, L (prismHomeomorph n z).2),
    (prismHomeomorph n).continuous.fst.prodMk
      (L.continuous.comp (prismHomeomorph n).continuous.snd)⟩

theorem endpointLift_projects (p : C(E, Y)) {n : ℕ} (b : Bool) (c : Cell Y n)
    (L : C(Disk n, E)) (h : p.comp L = characteristic Y n c) :
    (cylinderCover p).comp (endpointLift b L) =
      characteristic (Cylinder Y) n (CylinderCell.horizontal n b c) := by
  apply ContinuousMap.ext
  intro z
  exact Prod.ext rfl (congrArg (fun f : C(Disk n, Y) => f z) h)

theorem prismLift_projects (p : C(E, Y)) {n : ℕ} (c : Cell Y n)
    (L : C(Disk n, E)) (h : p.comp L = characteristic Y n c) :
    (cylinderCover p).comp (prismLift L) =
      characteristic (Cylinder Y) (n+1) (CylinderCell.prism n c) := by
  apply ContinuousMap.ext
  intro z
  exact Prod.ext rfl (congrArg (fun f : C(Disk n, Y) => f (prismHomeomorph n z).2) h)

abbrev DiskOrientation (n : ℕ) :=
  ℤ ≃ₗ[ℤ] relativeHomology ℤ ℤ (referenceDiskPair.{v} n) (n : ℤ)

/-- The time-first reference prism, with its whole boundary. -/
abbrev referencePrismPair (n : ℕ) : Pair.{v} :=
  boundaryPair (I × (referenceDiskPair.{v} n).space)
    (Box.fullBoundary (referenceDiskPair.{v} n).subspace)

/-- The actual characteristic parameter takes the disk pair to the reference prism pair. -/
def referencePrismMap (n : ℕ) :
    referenceDiskPair.{v} (n+1) ⟶ referencePrismPair.{v} n where
  map := TopCat.ofHom ⟨fun z => ((prismHomeomorph n z.down).1, ⟨(prismHomeomorph n z.down).2⟩),
    ((prismHomeomorph n).continuous.fst.comp continuous_uliftDown).prodMk
      (continuous_uliftUp.comp ((prismHomeomorph n).continuous.snd.comp continuous_uliftDown))⟩
  mapsTo z hz := by
    change ‖z.down.val‖ = 1 at hz
    change (prismHomeomorph n z.down).1 = 0 ∨ (prismHomeomorph n z.down).1 = 1 ∨
      ‖(prismHomeomorph n z.down).2.val‖ = 1
    let t := (prismHomeomorph n z.down).1
    let y := (prismHomeomorph n z.down).2
    by_contra! hn
    have h0 : (0 : ℝ) < t := lt_of_le_of_ne t.property.1
      (fun e => hn.1 (Subtype.ext e.symm))
    have h1 : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2
      (fun e => hn.2.1 (Subtype.ext e))
    have hy₀ := y.property
    change dist y.val 0 ≤ 1 at hy₀
    rw [dist_zero_right] at hy₀
    have hy : ‖y.val‖ < 1 := lt_of_le_of_ne hy₀ hn.2.2
    have hi := (prismHomeomorph_interior n z.down).mpr ⟨h0, h1, hy⟩
    rw [hz] at hi
    exact (lt_irrefl _ hi)

/-- Crossing a relative disk cycle with the positive interval gives the
prism orientation after pulling it back by the actual disk chart. -/
def IsPositivePrismOrientation (n : ℕ) (g : DiskOrientation.{v} n)
    (h : DiskOrientation.{v} (n+1)) : Prop :=
  ∃ c : Chains ℤ (referenceDiskPair.{v} n).space n,
    ∃ hc : (ordinary ℤ ℤ (referenceDiskPair.{v} n)).d
        (n : ℤ) ((ComplexShape.down ℤ).next (n : ℤ))
        (PrismLift.quotientChain ℤ (referenceDiskPair.{v} n) n c) = 0,
      P202Specs.ChainLES.cycleClass (ordinary ℤ ℤ (referenceDiskPair.{v} n))
        ((ComplexShape.down ℤ).next (n : ℤ)) rfl
        (PrismLift.quotientChain ℤ (referenceDiskPair.{v} n) n c) hc = g 1 ∧
      ∃ hp : (ordinary ℤ ℤ (referencePrismPair.{v} n)).d (n+1 : ℕ) n
          (PrismLift.quotientChain ℤ (referencePrismPair.{v} n) (n+1)
            (PrismLiftGeneric.prismChain ℤ n c)) = 0,
        P202Specs.ChainLES.cycleClass (ordinary ℤ ℤ (referencePrismPair.{v} n))
          (n : ℤ) (by simp)
          (PrismLift.quotientChain ℤ (referencePrismPair.{v} n) (n+1)
            (PrismLiftGeneric.prismChain ℤ n c)) hp =
        (relativeHomologyFunctor ℤ ℤ ((n+1 : ℕ) : ℤ)).map (referencePrismMap.{v} n) (h 1)

def PrismOrientation : Prop :=
  ∀ n (g : DiskOrientation.{v} n),
    ∃ h : DiskOrientation.{v} (n+1), IsPositivePrismOrientation n g h

variable (p : C(E, Y)) (a : G →* deck p) (A : Subcomplex Y)

abbrev ChainsAt (n : ℕ) := (cellularChains p a A).X n

abbrev boundaryAt (n : ℕ) : ChainsAt p a A (n+1) ⟶ ChainsAt p a A n :=
  cellularBoundary p a A n

abbrev CylinderChainsAt (B : Subcomplex (Cylinder Y)) (n : ℕ) :=
  ChainsAt (cylinderCover p) (cylinderAction p a) B n

/-- A family of actual chart lifts and the corresponding oriented group-ring bases. -/
structure ChartBases where
  orientation : ∀ n, DiskOrientation.{v} n
  lift : ∀ n, RelativeCell A n → C(Disk n, E)
  projects : ∀ n c, p.comp (lift n c) = characteristic Y n c.val
  basis : ∀ n, Module.Basis (RelativeCell A n) ℤ[G] (ChainsAt p a A n)
  represents : ∀ n c, IsCharacteristicClass p a A n c.val (lift n c) (projects n c)
    (orientation n 1) (basis n c)

def EquivariantPrismDifferential : Prop :=
  ∀ {Y : TopCat.{u}} {E : TopCat.{v}} (p : C(E,Y)) {G : Type w} [Group G]
    (a : G →* deck p), IsRegular p a →
    ∀ [CWStructure Y] (A : Subcomplex Y) (B : Subcomplex (Cylinder Y)),
      IsProductSubcomplex A B → ∀ (K : ChartBases p a A)
      (g : ∀ n, DiskOrientation.{v} (n+1)),
      (∀ n, IsPositivePrismOrientation n (K.orientation n) (g n)) →
    ∃ (e₀ : (ChainsAt p a A 0 × ChainsAt p a A 0) ≃ₗ[ℤ[G]] CylinderChainsAt p a B 0)
      (e : ∀ n, (ChainsAt p a A (n+1) × ChainsAt p a A (n+1) × ChainsAt p a A n)
                  ≃ₗ[ℤ[G]] CylinderChainsAt p a B (n+1)),
      let endClass := fun n (b : Bool) (c : RelativeCell A n) (x : CylinderChainsAt p a B n) =>
        IsCharacteristicClass (cylinderCover p) (cylinderAction p a) B n
          (CylinderCell.horizontal n b c.val) (endpointLift b (K.lift n c))
          (endpointLift_projects p b c.val _ (K.projects n c)) (K.orientation n 1) x
      (∀ c, endClass 0 false c (e₀ (K.basis 0 c, 0)) ∧
            endClass 0 true c (e₀ (0, K.basis 0 c))) ∧
      (∀ n c, endClass (n+1) false c (e n (K.basis (n+1) c, 0, 0)) ∧
              endClass (n+1) true c (e n (0, K.basis (n+1) c, 0))) ∧
      (∀ n c, IsCharacteristicClass (cylinderCover p) (cylinderAction p a) B (n+1)
        (CylinderCell.prism n c.val) (prismLift (K.lift n c))
        (prismLift_projects p c.val _ (K.projects n c)) (g n 1) (e n (0, 0, K.basis n c))) ∧
      (∀ b t c, boundaryAt (cylinderCover p) (cylinderAction p a) B 0 (e 0 (b,t,c)) =
        e₀ (boundaryAt p a A 0 b - c, boundaryAt p a A 0 t + c)) ∧
      (∀ n b t c, boundaryAt (cylinderCover p) (cylinderAction p a) B (n+1)
        (e (n+1) (b,t,c)) =
        e n (boundaryAt p a A (n+1) b - c, boundaryAt p a A (n+1) t + c,
          -boundaryAt p a A n c))

def EquivariantRelativePrismChains : Prop :=
  ∀ {Y : TopCat.{u}} {E : TopCat.{v}} (p : C(E,Y)) {G : Type w} [Group G]
    (a : G →* deck p), IsRegular p a →
    ∀ [CWStructure Y] (A : Subcomplex Y) (B : Subcomplex (Cylinder Y)),
      IsEndSubcomplex A B → ∀ (K : ChartBases p a A)
      (g : ∀ n, DiskOrientation.{v} (n+1)),
      (∀ n, IsPositivePrismOrientation n (K.orientation n) (g n)) →
    ∃ e : ∀ n, ChainsAt p a A n ≃ₗ[ℤ[G]] CylinderChainsAt p a B (n+1),
      Subsingleton (CylinderChainsAt p a B 0) ∧
      (∀ n c, IsCharacteristicClass (cylinderCover p) (cylinderAction p a) B (n+1)
        (CylinderCell.prism n c.val) (prismLift (K.lift n c))
        (prismLift_projects p c.val _ (K.projects n c)) (g n 1) (e n (K.basis n c))) ∧
      (∀ n c, boundaryAt (cylinderCover p) (cylinderAction p a) B (n+1) (e (n+1) c) =
        e n (-boundaryAt p a A n c))

end KTheoryFoundations.EquivariantPrismChainsSpec
