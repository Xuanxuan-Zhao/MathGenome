import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Generators
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Products
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.RegularLevels
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Data.Multiset.Sort

namespace JointGeometry.Triangular.Specs

open JointGeometry.Smooth (Manifold IsClosedManifold)
open JointGeometry.Characteristic.Specs (characteristicNumber)
open _root_.Specs.JointGeometry.GEO13 (RestrictedPartition bordismParts)
open _root_.Specs.JointGeometry.GEO13_BordismGroup (NValue classOfValue)
open _root_.Specs.JointGeometry.GEO13_Bordism (Representative onePiece emptyValue sumValue)
open SmoothManifolds.ProductData SmoothManifolds.AtlasData
open SmoothManifolds (exists_euclidean_productCoordinates exists_product_smoothManifold intrinsicBoundary_euclidean)
open SmoothManifolds.ModelData (Euclidean)
open scoped ContDiff

noncomputable section

abbrev AllowedPartition (d : ℕ) := RestrictedPartition bordismParts d

structure ClosedManifold (d : ℕ) where
  Carrier : Type
  topology : TopologicalSpace Carrier
  atlas : @Manifold d .euclidean Carrier topology
  closed : IsClosedManifold atlas

attribute [instance] ClosedManifold.topology

def ClosedManifold.number {d : ℕ} (P : ClosedManifold d) (lam : Nat.Partition d) : ZMod 2 :=
  characteristicNumber P.atlas P.closed lam

abbrev GeneratorFamily := ∀ e : ℕ, e ∈ bordismParts → ClosedManifold e

def HasTopNumbers (P : GeneratorFamily) : Prop :=
  ∀ e h, (P e h).number (Nat.Partition.indiscrete e) = 1

def point : ClosedManifold 0 where
  Carrier := Euclidean 0
  topology := inferInstance
  atlas := SmoothManifolds.RegularLevels.standardEuclideanManifold 0
  closed := ⟨by
    letI : Subsingleton (Euclidean 0) := ⟨fun x y => by ext i; exact Fin.elim0 i⟩
    infer_instance, intrinsicBoundary_euclidean _⟩

def productCoordinates (a b : ℕ) : ProductCoordinates a .euclidean b .euclidean .euclidean :=
  Classical.choice (exists_euclidean_productCoordinates a b)

def binaryProduct {a b : ℕ} (P : ClosedManifold a) (Q : ClosedManifold b) :
    ClosedManifold (a + b) := by
  let h := exists_product_smoothManifold P.atlas Q.atlas (productCoordinates a b)
  letI := P.closed.1
  letI := Q.closed.1
  exact ⟨P.Carrier × Q.Carrier, inferInstance, h.choose,
    ⟨inferInstance, intrinsicBoundary_euclidean _⟩⟩

theorem binaryProduct_atlas {a b : ℕ} (P : ClosedManifold a) (Q : ClosedManifold b) :
    (binaryProduct P Q).atlas.smoothStructure.val =
      maximalExtension (⊤ : ℕ∞) (productAtlas (productCoordinates a b)
        P.atlas.smoothStructure.val Q.atlas.smoothStructure.val) :=
  (exists_product_smoothManifold P.atlas Q.atlas (productCoordinates a b)).choose_spec.2

/-- The iterated ordinary smooth product, with the empty product a point. -/
def listProduct (P : GeneratorFamily) :
    (l : List ℕ) → (∀ e ∈ l, e ∈ bordismParts) → ClosedManifold l.sum
  | [], _ => point
  | [a], ha => by
    simpa only [List.sum_cons, List.sum_nil, Nat.add_zero] using P a (ha a (by simp))
  | a :: b :: l, h => by
    rw [List.sum_cons]
    exact binaryProduct (P a (h a (by simp)))
      (listProduct P (b :: l) (fun e he => h e (List.mem_cons_of_mem _ he)))

/-- The ordering is used only to specify an iterated binary product. -/
def partitionProduct (P : GeneratorFamily) {d : ℕ} (mu : AllowedPartition d) :
    ClosedManifold d := by
  let l := mu.val.parts.sort
  have hs : l.sum = d := by
    change (↑l : Multiset ℕ).sum = d
    rw [Multiset.sort_eq]
    exact mu.val.parts_sum
  exact hs ▸ listProduct P l (fun e he => mu.property e ((Multiset.mem_sort (· ≤ ·)).mp he))

def existsFamily_type : Prop := ∃ P : GeneratorFamily, HasTopNumbers P

/-- The characteristic-number pairing has identity blocks on equal lengths
and vanishes for shorter row partitions. -/
def pairing_type : Prop :=
  ∀ (P : GeneratorFamily), HasTopNumbers P →
    ∀ {d : ℕ} (mu : AllowedPartition d) (lam : Nat.Partition d),
      lam.parts.card ≤ mu.val.parts.card →
        (partitionProduct P mu).number lam = if lam = mu.val then 1 else 0

/-- The product classes are linearly independent in the geometric bordism
quotient with its disjoint-union vector-space structure. -/
def independentForCompatibleStructure : Prop :=
  ∀ (P : GeneratorFamily), HasTopNumbers P →
    ∀ (d : ℕ) (G : AddCommGroup (NValue d)),
      letI := G
      ∀ [Module (ZMod 2) (NValue d)],
        classOfValue (emptyValue d) = 0 →
        (∀ A B : Representative d,
          classOfValue (sumValue A B) = classOfValue A + classOfValue B) →
        ∃ A : AllowedPartition d → Representative d,
          (∀ mu, Nonempty ((onePiece (partitionProduct P mu).atlas).Diffeomorph (A mu).manifold)) ∧
          LinearIndependent (ZMod 2) (fun mu => classOfValue (A mu))


/-- The product classes are independent in the geometric quotient endowed
with its disjoint-union vector-space structure. -/
def independent_type : Prop :=
  ∀ (P : GeneratorFamily), HasTopNumbers P → ∀ d : ℕ,
    ∃ G : AddCommGroup (NValue d),
      letI := G
      ∃ V : Module (ZMod 2) (NValue d),
        letI := V
        classOfValue (emptyValue d) = 0 ∧
        (∀ A B : Representative d,
          classOfValue (sumValue A B) = classOfValue A + classOfValue B) ∧
        ∃ A : AllowedPartition d → Representative d,
          (∀ mu, Nonempty ((onePiece (partitionProduct P mu).atlas).Diffeomorph (A mu).manifold)) ∧
          LinearIndependent (ZMod 2) (fun mu => classOfValue (A mu))

end

end JointGeometry.Triangular.Specs
