import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCells
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HReplacements

noncomputable section
open Set Topology P202.Cellular
universe u
namespace JointTopology.Homotopy.HCWQuotient
open HCG HReplacements.Spec
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def rel (A : Set X) : Setoid X where
  r x y := x = y ∨ x ∈ A ∧ y ∈ A
  iseqv := ⟨fun _ => .inl rfl, fun h => h.imp Eq.symm And.symm, by
    rintro x y z (rfl|h) k
    · exact k
    rcases k with rfl|k
    · exact .inr h
    exact .inr ⟨h.1,k.2⟩⟩

abbrev Collapse (A : Set X) := Quotient (rel A)
abbrev proj (A : Set X) : X → Collapse A := Quotient.mk _

def Presents (A : Set X) (q : X → Y) : Prop :=
  IsQuotientMap q ∧ ∀ x y, q x = q y ↔ x = y ∨ x ∈ A ∧ y ∈ A

variable [CWStructure X]
abbrev Index (A : Subcomplex X) (n : ℕ) :=
  PLift (n = 0) ⊕ {c : Cell X n // c ∉ A.cells n}

def Model (A : Subcomplex X) (a : A) (q : X → Y) : Prop :=
  ∃ (_ : CWStructure Y) (e : ∀ n, Index A n ≃ Cell Y n),
    (∀ z, characteristic Y 0 (e 0 (.inl ⟨rfl⟩)) z = q a.val) ∧
    ∀ n c z, characteristic Y n (e n (.inr c)) z = q (characteristic X n c.val z)

def Spec.quotient : Prop :=
  ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [CWStructure X]
    (A : Subcomplex X) (a : A) (q : X → Y), Presents A.carrier q → Model A a q

def Spec.canonical : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CWStructure X] (A : Subcomplex X) (a : A),
    Presents A.carrier (proj A.carrier) ∧ Model A a (proj A.carrier)

def Spec.suspend : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CWStructure X] (x : X), x ∈ skeleton X 0 →
    let q : Interval × X → suspension x := fun p => suspensionPoint x (forgetK.symm p.swap)
    ∃ (_ : CWStructure (Interval × X)) (A : Subcomplex (Interval × X)) (a : A),
      (∀ k : ℤ, skeleton (Interval × X) k =
        ({0,1} ×ˢ skeleton X k) ∪ (univ ×ˢ skeleton X (k-1))) ∧
      A.carrier = {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2 = x} ∧
      a.val = (1,x) ∧ Presents A.carrier q ∧ Model A a q

/-- Pointed coproduct of disks modulo their entire boundaries. The extra point
also gives the empty wedge its correct topology. -/
def Wedge {J : Type u} {n : ℕ} (b : Y) (f : J → Disk n → Y) : Prop :=
  IsQuotientMap (Sum.elim (fun _ : Unit => b) (fun p : Σ _ : J, Disk n => f p.1 p.2)) ∧
  (∀ i z, f i (boundaryInclusion n z) = b) ∧
  (∀ i z, f i (interiorInclusion n z) ≠ b) ∧
  Function.Injective (fun p : J × OpenDisk n => f p.1 (interiorInclusion n p.2))

def Spec.layer : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CWStructure X] (A : Subcomplex X) (a : A)
    (n : ℕ), (∀ m (c : Cell X m), c ∉ A.cells m → m = n) →
    Wedge (proj A.carrier a.val) (fun c : {c : Cell X n // c ∉ A.cells n} =>
      proj A.carrier ∘ characteristic X n c.val)

def Spec.skeleta : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CWStructure X] (n : ℕ) (a : skeletonLT X n),
    let A := {x : skeletonLT X (n+1) | x.val ∈ skeletonLT X n}
    Wedge (proj A (oldSkeletonInclusion X n a)) (fun c : Cell X n =>
      proj A ∘ diskToSkeleton X CWStructure.boundary_lands n c)

end JointTopology.Homotopy.HCWQuotient
