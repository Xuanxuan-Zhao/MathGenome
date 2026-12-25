import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Homology
import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate

/-! Mod-two normalized chains and higher Alexander–Whitney diagonals. -/

noncomputable section

open CategoryTheory Opposite AlgebraicTopology AlgebraicTopology.DoldKan
open scoped Simplicial TensorProduct

universe w

namespace JointGeometry.HigherDiagonals.Specs

abbrev F₂ := ZMod 2
abbrev Split := P202Specs.AlexanderWhitney.Diagonal

abbrev freeChains (S : SSet.{w}) : SimplicialObject (ModuleCat.{w} F₂) :=
  S ⋙ P202Specs.SingularChains.finsuppFunctor F₂ F₂

abbrev raw (S : SSet.{w}) := (alternatingFaceMapComplex _).obj (freeChains S)
abbrev normalized (S : SSet.{w}) := (normalizedMooreComplex _).obj (freeChains S)
abbrev C (S : SSet.{w}) (n : ℕ) := (normalized S).X n

abbrev projection (S : SSet.{w}) : raw S ⟶ normalized S :=
  PInftyToNormalizedMooreComplex (freeChains S)

abbrev inclusion (S : SSet.{w}) : normalized S ⟶ raw S :=
  inclusionOfMooreComplexMap (freeChains S)

def chainClass (S : SSet.{w}) {n : ℕ} (s : S _⦋n⦌) : C S n :=
  (projection S).f n (Finsupp.single s 1)

abbrev normalizedMap {S T : SSet.{w}} (f : S ⟶ T) : normalized S ⟶ normalized T :=
  (normalizedMooreComplex _).map (Functor.whiskerRight f
    (P202Specs.SingularChains.finsuppFunctor F₂ F₂))

abbrev Total (S : SSet.{w}) (n : ℕ) :=
  (j : Split n) → C S j.val.1 ⊗[F₂] C S j.val.2

def totalMap {S T : SSet.{w}} (f : S ⟶ T) (n : ℕ) :
    Total S n →ₗ[F₂] Total T n where
  toFun x j := TensorProduct.map ((normalizedMap f).f j.val.1).hom
    ((normalizedMap f).f j.val.2).hom (x j)
  map_add' x y := by funext j; exact map_add _ _ _
  map_smul' r x := by funext j; simp only [Pi.smul_apply, map_smul, RingHom.id_apply]

/-- The unsigned tensor differential in characteristic two. -/
def totalBoundary (S : SSet.{w}) (n : ℕ) : Total S (n+1) →ₗ[F₂] Total S n where
  toFun x j :=
    (((normalized S).d (j.val.1+1) j.val.1).hom.rTensor (C S j.val.2))
      (x ⟨(j.val.1+1, j.val.2), by have := j.property; omega⟩) +
    (((normalized S).d (j.val.2+1) j.val.2).hom.lTensor (C S j.val.1))
      (x ⟨(j.val.1, j.val.2+1), by have := j.property; omega⟩)
  map_add' x y := by funext j; simp only [Pi.add_apply, map_add]; abel
  map_smul' r x := by funext j; simp only [Pi.smul_apply, map_smul, smul_add,
    RingHom.id_apply]

def swap (S : SSet.{w}) (n : ℕ) : Total S n →ₗ[F₂] Total S n where
  toFun x j := TensorProduct.comm F₂ (C S j.val.2) (C S j.val.1)
    (x ⟨(j.val.2,j.val.1), by have := j.property; omega⟩)
  map_add' x y := by funext j; exact map_add _ _ _
  map_smul' r x := by funext j; simp only [Pi.smul_apply, map_smul, RingHom.id_apply]

def norm (S : SSet.{w}) (n : ℕ) : Total S n →ₗ[F₂] Total S n :=
  LinearMap.id + swap S n

abbrev Operation (i : ℕ) := ∀ (S : SSet.{w}) (n : ℕ), C S n →ₗ[F₂] Total S (n+i)

def Natural {i : ℕ} (D : Operation.{w} i) : Prop :=
  ∀ {S T : SSet.{w}} (f : S ⟶ T) (n : ℕ) (x : C S n),
    totalMap f (n+i) (D S n x) = D T n ((normalizedMap f).f n x)

def differential {i : ℕ} (D : Operation.{w} (i+1)) : Operation.{w} i :=
  fun S n => match n with
  | 0 => (totalBoundary S (0+i)).comp (D S 0)
  | n+1 => (totalBoundary S (n+1+i)).comp (D S (n+1)) +
      (cast (by rw [show n+(i+1) = n+1+i by omega]) (D S n) :
        C S n →ₗ[F₂] Total S (n+1+i)).comp ((normalized S).d (n+1) n).hom

def normOperation {i : ℕ} (D : Operation.{w} i) : Operation.{w} i :=
  fun S n => (norm S (n+i)).comp (D S n)

def Coherent (D : ∀ i, Operation.{w} i) : Prop :=
  (∀ i, Natural (D i)) ∧
  (∀ S n, (totalBoundary S n).comp (D 0 S (n+1)) =
    (D 0 S n).comp ((normalized S).d (n+1) n).hom) ∧
  (∀ i S n, differential (D (i+1)) S n = normOperation (D i) S n)

/-- Generator equations of a natural equivariant chain homotopy over the
rank-one free resolution with differential one plus swap. The translated
generator in each resolution degree acts by swapping the outputs. -/
def Homotopic (D E : ∀ i, Operation.{w} i) : Prop :=
  ∃ H : ∀ i, Operation.{w} (i+1),
    (∀ i, Natural (H i)) ∧
    (∀ S n, differential (H 0) S n = D 0 S n + E 0 S n) ∧
    (∀ i S n, differential (H (i+1)) S n + normOperation (H i) S n =
      D (i+1) S n + E (i+1) S n)

def front (S : SSet.{w}) {n : ℕ} (s : S _⦋n⦌) (p : ℕ) (h : p ≤ n) : S _⦋p⦌ :=
  S.map (P202Specs.AlexanderWhitney.intervalInclusion 0 p n (by omega)).op s

def back (S : SSet.{w}) {n : ℕ} (s : S _⦋n⦌) (p q : ℕ) (h : p+q = n) : S _⦋q⦌ :=
  S.map (P202Specs.AlexanderWhitney.intervalInclusion p q n (by omega)).op s

def IsAlexanderWhitney (D : Operation.{w} 0) : Prop :=
  ∀ (S : SSet.{w}) (n : ℕ) (s : S _⦋n⦌) (j : Split n),
    D S n (chainClass S s) j =
      chainClass S (front S s j.val.1 (by have := j.property; omega)) ⊗ₜ[F₂]
      chainClass S (back S s j.val.1 j.val.2 j.property)

def diagonal (X : TopCat.{w}) : X ⟶ P202Specs.AlexanderWhitney.productSpace X X :=
  TopCat.ofHom ⟨fun x => (x,x), continuous_id.prodMk continuous_id⟩

abbrev singular (X : TopCat.{w}) := TopCat.toSSet.obj X

def totalProjection (X : TopCat.{w}) (n : ℕ) :
    P202Specs.AlexanderWhitney.Total F₂ X X n →ₗ[F₂] Total (singular X) n where
  toFun x j := TensorProduct.map ((projection (singular X)).f j.val.1).hom
    ((projection (singular X)).f j.val.2).hom (x j)
  map_add' x y := by funext j; exact map_add _ _ _
  map_smul' r x := by
    funext j
    exact map_smul (TensorProduct.map ((projection (singular X)).f j.val.1).hom
      ((projection (singular X)).f j.val.2).hom) r (x j)

namespace Expected

def comparison_type :=
  ∀ X : TopCat.{w}, HomotopyEquiv (normalized (singular X))
    (P202Specs.SingularChains.complex F₂ F₂ X)

def comparison : comparison_type.{w} :=
  fun _ => homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex

def comparison_maps : Prop :=
  ∀ X : TopCat.{w}, (comparison X).hom = inclusion (singular X) ∧
    (comparison X).inv = projection (singular X)

def singularAlexanderWhitney : Prop :=
  ∀ (D : Operation.{w} 0), IsAlexanderWhitney D →
    ∀ (X : TopCat.{w}) (n : ℕ),
      (D (singular X) n).comp ((projection (singular X)).f n).hom =
      (totalProjection X n).comp ((Homology.Specs.alexanderWhitney F₂ X X n).comp
        ((P202Specs.SingularChains.chainMap F₂ F₂ (diagonal X)).f n).hom)

def existence : Prop :=
  ∃ D : ∀ i, Operation.{w} i, Coherent D ∧ IsAlexanderWhitney (D 0) ∧
    (∀ (S : SSet.{w}) (n : ℕ) (s : S _⦋n⦌) (i : ℕ), n < i →
      D i S n (chainClass S s) = 0) ∧
    (∀ (S : SSet.{w}) (n : ℕ) (s : S _⦋n⦌),
      D n S n (chainClass S s) ⟨(n,n), rfl⟩ = chainClass S s ⊗ₜ[F₂] chainClass S s) ∧
    (∀ (S : SSet.{w}) (n : ℕ) (s : S _⦋n⦌) (j : Split (n+n)),
      j.val ≠ (n,n) → D n S n (chainClass S s) j = 0)

def uniqueness : Prop :=
  ∀ (D E : ∀ i, Operation.{w} i), Coherent D → Coherent E →
    (∀ S n, D 0 S n = E 0 S n) → Homotopic D E

end Expected
end JointGeometry.HigherDiagonals.Specs
