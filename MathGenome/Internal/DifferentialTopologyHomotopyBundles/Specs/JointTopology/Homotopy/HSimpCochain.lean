import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Products.CupProduct
import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.Algebra.Homology.Homotopy

noncomputable section
open CategoryTheory Opposite AlgebraicTopology
open scoped Simplicial
open P202Specs.AlexanderWhitney P202Specs.CupProduct
namespace JointTopology.SimpCochain
universe u
variable {X Y : SSet.{u}} (A : X.Subcomplex)

/-- Kernel of restriction, with no finiteness condition. Use bottom for absolute cochains. -/
def rel (i : SimplexCategoryᵒᵖ) : Submodule ℚ (X.obj i → ℚ) where
  carrier := {a | ∀ x ∈ A.obj i, a x = 0}
  zero_mem' := by intros x _; rfl
  add_mem' := by intro a b ha hb x hx; simp [ha x hx, hb x hx]
  smul_mem' := by intro r a ha x hx; simp [ha x hx]

abbrev C (n : ℕ) := ↥(rel A (op ⦋n⦌))

def reindex {i j : SimplexCategoryᵒᵖ} (f : i ⟶ j) : rel A j →ₗ[ℚ] rel A i where
  toFun a := ⟨fun x => a.val (X.map f x), fun x hx => a.property _ (A.map f hx)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def diagram : SimplicialObject (ModuleCat.{u} ℚ)ᵒᵖ where
  obj i := op (ModuleCat.of ℚ (rel A i))
  map f := (ModuleCat.ofHom (reindex A f)).op
  map_id i := by
    apply Quiver.Hom.unop_inj
    ext a x
    change a.val (X.map (𝟙 i) x) = a.val x
    rw [X.map_id]; rfl
  map_comp f g := by
    apply Quiver.Hom.unop_inj
    ext a x
    change a.val (X.map (f ≫ g) x) = a.val (X.map g (X.map f x))
    rw [X.map_comp]; rfl

abbrev complex : CochainComplex (ModuleCat.{u} ℚ) ℕ :=
  ((alternatingFaceMapComplex _).obj (diagram A)).unop

def Normal {n : ℕ} (a : C A n) : Prop := ∀ x ∈ X.degenerate n, a.val x = 0

def cup {p q : ℕ} (a : X _⦋p⦌ → ℚ) (b : X _⦋q⦌ → ℚ) (x : X _⦋p + q⦌) : ℚ :=
  a (X.map (intervalInclusion 0 p (p+q) (by omega)).op x) *
  b (X.map (intervalInclusion p q (p+q) (by omega)).op x)

def faces_type : Prop := ∀ {X : SSet.{u}} (A : X.Subcomplex) (n : ℕ) (a : C A n)
    (x : X _⦋n+1⦌), ((complex A).d n (n+1) a : C A (n+1)).val x =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • a.val (X.δ i x)

def normalization_type : Prop := ∀ {X : SSet.{u}} (A : X.Subcomplex),
  ∃ (N : CochainComplex (ModuleCat.{u} ℚ) ℕ) (e : HomotopyEquiv N (complex A)),
    (∀ n, Function.Injective (e.hom.f n)) ∧
    ∀ n (a : C A n), (∃ b : N.X n, e.hom.f n b = a) ↔ Normal A a

def natural_type : Prop := ∀ {X Y : SSet.{u}} (A : X.Subcomplex) (B : Y.Subcomplex)
    (f : X ⟶ Y) (_ : ∀ i x, x ∈ A.obj i → f.app i x ∈ B.obj i),
  ∃ g : complex B ⟶ complex A, ∀ n (a : C B n),
    (g.f n a : C A n).val = a.val ∘ f.app (op ⦋n⦌) ∧
    (Normal B a → Normal A (g.f n a))

def relativeCup_type : Prop := ∀ {X : SSet.{u}} (A : X.Subcomplex) (p q : ℕ)
    (a : X _⦋p⦌ → ℚ) (b : X _⦋q⦌ → ℚ),
    a ∈ rel A (op ⦋p⦌) ∨ b ∈ rel A (op ⦋q⦌) →
    cup (X := X) a b ∈ rel A (op ⦋p+q⦌)

abbrev absC (T : TopCat.{u}) := C (X := TopCat.toSSet.obj T) ⊥

def singular_type : Prop := ∀ (T : TopCat.{u}),
  ∃ E : ∀ n, Cochain ℚ T n ≃ₗ[ℚ] absC T n,
    (∀ n a x, (E n a).val x = a (Finsupp.single x 1)) ∧
    (∀ n a, E (n+1) (delta ℚ T n a) =
      (complex (X := TopCat.toSSet.obj T) ⊥).d n (n+1) (E n a)) ∧
    ∀ p q a b, (E (p+q) (P202Specs.CupProduct.cup ℚ T p q a b)).val =
      cup (X := TopCat.toSSet.obj T) (E p a).val (E q b).val
end JointTopology.SimpCochain
