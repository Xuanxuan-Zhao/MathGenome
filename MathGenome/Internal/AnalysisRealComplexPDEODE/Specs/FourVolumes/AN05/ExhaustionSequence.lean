import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.SoftCompact
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Resolution

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
universe u
namespace FourVolumes.AN05.Exhaustion
open Godement CompactSections
variable {X : TopCat.{u}}

abbrev S (A : AbSheaf X) (K : Set X) :=
  ↥((globalSections (TopCat.of K)).obj (inverseImage K A))

def value (A : AbSheaf X) (K : Set X) (x : X) (h : x ∈ K) :
    S A K →+ A.presheaf.stalk x :=
  (inverseImageStalk K A ⟨x,h⟩).inv.hom.comp
    ((inverseImage K A).presheaf.germ ⊤ ⟨x,h⟩ trivial).hom

abbrev P (A : AbSheaf X) (E : ℕ → Set X) := ∀ j, S A (E j)

def difference {A : AbSheaf X} {E : ℕ → Set X}
    (r : ∀ j : ℕ, S A (E (j+1)) →+ S A (E j)) : P A E →+ P A E where
  toFun b j := b j - r j (b (j+1))
  map_zero' := by ext j; simp
  map_add' := by intros; funext j; simp only [Pi.add_apply, map_add]; abel

/-- A presentation of H¹ by generators and relations. Equivariance for
every endomorphism includes all scalars of any sheaf action. -/
def Formula (A : AbSheaf X) (E : ℕ → Set X) : Prop :=
  (∃ r : ∀ j : ℕ, S A (E (j+1)) →+ S A (E j),
    (∀ j s x (h : x ∈ E j) (k : x ∈ E (j+1)),
      value A (E j) x h (r j s) = value A (E (j+1)) x k s) ∧
    ∃ d : P A E →+ (H X 1).obj A, Function.Surjective d ∧
      Function.Exact (difference r) d ∧
      ∀ (f : A ⟶ A) (a : P A E),
        d (fun j => (globalSections _).map (pullMap (E j) f) (a j)) =
          (H X 1).map f (d a)) ∧
  ∀ q : ℕ, 2 ≤ q → IsZero ((H X q).obj A)

def exhaustionType : Prop :=
  ∀ {X : TopCat.{u}} (A : AbSheaf X) (E : ℕ → Set X),
    ((∀ j, IsOpen (E j)) ∧ Monotone E ∧ (⋃ j, E j) = Set.univ ∨
     (∀ j, IsCompact (E j) ∧ MetrizableSpace (E j)) ∧
       (∀ j, E j ⊆ interior (E (j+1))) ∧ (⋃ j, interior (E j)) = Set.univ) →
    (∀ j, Acyclic (inverseImage (E j) A)) → Formula A E
end FourVolumes.AN05.Exhaustion
