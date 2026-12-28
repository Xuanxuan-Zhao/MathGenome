import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Homology
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCover
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Homology.CellularChains

noncomputable section
open Set CategoryTheory P202.Cellular P202Specs.RelativeSingularChains
open P202Specs.CellularChains (referenceDiskPair)
namespace JointTopology.Incidence
universe u v

def spherePair (m : ℕ) : Pair.{0} := ⟨TopCat.of (Sphere (m+1)), ∅⟩

def upPair (P : Pair.{0}) : Pair.{u} :=
  ⟨TopCat.of (ULift.{u} P.space), ULift.down ⁻¹' P.subspace⟩

abbrev H (m : ℕ) := relativeHomologyFunctor.{0,0,u} ℤ ℤ (m : ℤ)

variable {m n : ℕ} {P : Pair.{0}}

/-- Parametrizations run from the characteristic disk back into the source,
so their inverses are the homeomorphisms preceding the characteristic maps. -/
structure Family (P : Pair.{0}) (m n : ℕ) where
  param : Fin n → C(Disk m, P.space)
  embed : ∀ i, Topology.IsEmbedding (param i)
  disjoint : Pairwise (fun i j => Disjoint (range (param i)) (range (param j)))
  inside : ∀ i, Disjoint (range (param i)) P.subspace
  opened : ∀ i, IsOpen (range (param i ∘ interiorInclusion m))

def Family.rest (D : Family P m n) : Set P.space :=
  (⋃ i, range (D.param i ∘ interiorInclusion m))ᶜ

def fromSmall {Q : Pair.{u}} (f : C(P.space,Q.space))
    (hf : MapsTo f P.subspace Q.subspace) : upPair.{u} P ⟶ Q :=
  ⟨TopCat.ofHom ⟨fun x => f x.down, f.continuous.comp continuous_uliftDown⟩,
    fun _ h => hf h⟩

def fromDisk {Q : Pair.{u}} (f : C(Disk m,Q.space))
    (hf : ∀ x : Disk m, ‖x.val‖ = 1 → f x ∈ Q.subspace) :
    referenceDiskPair.{u} m ⟶ Q :=
  ⟨TopCat.ofHom ⟨fun x => f x.down, f.continuous.comp continuous_uliftDown⟩,
    fun _ h => hf _ h⟩

/-- Evaluate the original map on the oriented source class. Each summand
uses the actual relative class of the corresponding characteristic disk. -/
def Formula (P : Pair.{0}) {Q : Pair.{u}} (f : C(P.space,Q.space))
    (a : Fin n → C(Disk m,Q.space)) (s : Fin n → ℤ)
    (o : (H.{u} m).obj (upPair P) ≃ₗ[ℤ] (H.{u} m).obj (referenceDiskPair m)) : Prop :=
  ∃ (hf : MapsTo f P.subspace Q.subspace)
    (ha : ∀ i (x : Disk m), ‖x.val‖ = 1 → a i x ∈ Q.subspace),
    ∀ z : (H.{u} m).obj (upPair P),
      (H m).map (fromSmall (P := P) (Q := Q) f hf) z =
        ∑ i, s i • (H m).map (fromDisk (Q := Q) (a i) (ha i)) (o z)

/-- In the source relative to the complement of the open disks the
fundamental class is the sum of the parametrized disk classes with these
signs. Restriction to one disk gives the degree in its ambient orientation. -/
def Oriented (D : Family P m n) (s : Fin n → ℤ)
    (o : (H.{u} m).obj (upPair P) ≃ₗ[ℤ] (H.{u} m).obj (referenceDiskPair m)) : Prop :=
  Formula P (Q := upPair.{u} ⟨P.space,D.rest⟩)
    ⟨ULift.up,continuous_uliftUp⟩
    (fun i => ⟨fun x => ULift.up (D.param i x), continuous_uliftUp.comp (D.param i).continuous⟩)
    s o

def Signed (D : Family P m n) (s : Fin n → ℤ) {Q : Pair.{u}}
    (f : C(P.space,Q.space)) (a : Fin n → C(Disk m,Q.space)) : Prop :=
  ∃ o, Oriented.{u} D s o ∧ Formula P (Q := Q) f a s o

def result : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ (Y : Type u) [TopologicalSpace Y] [CWStructure Y]
    (L : Subcomplex Y), (∀ k, ∀ c : Cell Y k, c ∉ L.cells k → k = m) →
  ∀ P : Pair.{0}, P = spherePair m ∨ P = P202Specs.SpheresDisks.diskPair m →
  ∀ f : C(P.space,Y), MapsTo f P.subspace L.carrier →
  ∃ (G : C(P.space × unitInterval,Y)) (n : ℕ) (D : Family P m n)
    (c : Fin n → Cell Y m) (s : Fin n → ℤ),
    (∀ x, G (x,0) = f x) ∧ (∀ x ∈ P.subspace, ∀ t, G (x,t) = f x) ∧
    (∀ x ∈ D.rest, G (x,1) ∈ L.carrier) ∧
    (∀ i, c i ∉ L.cells m ∧ (s i = 1 ∨ s i = -1) ∧
      ∀ z, G (D.param i z,1) = characteristic Y m (c i) z) ∧
    Signed D s (Q := ⟨TopCat.of Y,L.carrier⟩) f (fun i => characteristic Y m (c i)) ∧
    ∀ (E : Type v) [TopologicalSpace E] (p : E → Y), P202Specs.Topology.Covering p →
    ∀ g : C(P.space,E), (∀ x, p (g x) = f x) →
    ∃ (K : C(P.space × unitInterval,E)) (a : Fin n → C(Disk m,E)),
      (∀ q, p (K q) = G q) ∧ (∀ x, K (x,0) = g x) ∧
      (∀ x ∈ P.subspace, ∀ t, K (x,t) = g x) ∧
      (∀ x ∈ D.rest, K (x,1) ∈ p ⁻¹' L.carrier) ∧
      (∀ i z, K (D.param i z,1) = a i z ∧ p (a i z) = characteristic Y m (c i) z) ∧
      Signed D s (Q := ⟨TopCat.of E,p ⁻¹' L.carrier⟩) g a

end JointTopology.Incidence
