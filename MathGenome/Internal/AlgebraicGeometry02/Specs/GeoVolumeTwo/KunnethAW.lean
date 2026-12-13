import MathGenome.Internal.LinearAlgebraicGroups.Specs.LinearAlgebraicGroups.Cohomology.OrderedCechComparison
import Mathlib.LinearAlgebra.DirectSum.TensorProduct

open CategoryTheory Opposite LinearAlgebraicGroups.Specs.OrderedCechComparison
open scoped TensorProduct DirectSum
noncomputable section
universe u
namespace GeoVolumeTwo.KunnethAW
set_option backward.isDefEq.respectTransparency false
variable {k D E I : Type u} [Field k] [CompleteLattice D] [CompleteLattice E] [LinearOrder I]
  (U : I → D) (V : I → E) (P : Dᵒᵖ ⥤ ModuleCat.{u} k) (Q : Eᵒᵖ ⥤ ModuleCat.{u} k)

abbrev pair := fun i => (U i,V i)

attribute [local instance 2000] Preorder.smallCategory
private theorem opLE {A : Type u} [CompleteLattice A] {a b : Aᵒᵖ} (f : a ⟶ b) : b.unop ≤ a.unop := leOfHom f.unop
def box : (D × E)ᵒᵖ ⥤ ModuleCat.{u} k where
  obj A := ModuleCat.of k (P.obj (op A.unop.1) ⊗[k] Q.obj (op A.unop.2))
  map {A B} f := ModuleCat.ofHom (TensorProduct.map
    (P.map (homOfLE (show B.unop ≤ A.unop from opLE f).1).op).hom
    (Q.map (homOfLE (show B.unop ≤ A.unop from opLE f).2).op).hom)
  map_id A := by
    apply ModuleCat.hom_ext
    ext x y
    simp
  map_comp f g := by
    apply ModuleCat.hom_ext
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ← TensorProduct.map_comp]
    simp only [← ModuleCat.hom_comp, ← Functor.map_comp]
    rfl

variable (K L : CochainComplex (ModuleCat.{u} k) ℕ)
abbrev total := ⨁ i, K.X i
abbrev inc (i : ℕ) : K.X i →ₗ[k] total K :=
  DirectSum.lof k ℕ (fun j => K.X j) i

def δ : total K →ₗ[k] total K :=
  DirectSum.toModule k ℕ _ fun i => (inc K (i+1)).comp (K.d i (i+1)).hom

def ε : total K →ₗ[k] total K :=
  DirectSum.lmap fun i => (-1 : k)^i • (LinearMap.id : K.X i →ₗ[k] K.X i)

def dTensor : total K ⊗[k] total L →ₗ[k] total K ⊗[k] total L :=
  TensorProduct.map (δ K) LinearMap.id + TensorProduct.map (ε K) (δ L)

def front (p q : ℕ) : Fin (p+1) ↪o Fin (p+q+1) := Fin.castLEOrderEmb (by omega)
def back (p q : ℕ) : Fin (q+1) ↪o Fin (p+q+1) := Fin.natAddOrderEmb p

theorem pair_le {n} (t : Fin (n+1) ↪o I) :
    tupleOpen (pair U V) t ≤ (tupleOpen U t, tupleOpen V t) :=
  ⟨le_iInf fun i => (show tupleOpen (pair U V) t ≤ pair U V (t i) from iInf_le _ i).1,
   le_iInf fun i => (show tupleOpen (pair U V) t ≤ pair U V (t i) from iInf_le _ i).2⟩

def ev {p n} (t : Fin (n+1) ↪o I) (a : Fin (p+1) ↪o Fin (n+1))
    {W : D} (h : W ≤ tupleOpen U t) : term U P p →ₗ[k] P.obj (op W) :=
  (P.map (homOfLE (h.trans (tupleOpen_le U t a))).op).hom ∘ₗ LinearMap.proj (a.trans t)

def block (p q : ℕ) : term U P p ⊗[k] term V Q q →ₗ[k] term (pair U V) (box P Q) (p+q) :=
  LinearMap.pi fun t => TensorProduct.map
    (ev U P t (front p q) (pair_le U V t).1)
    (ev V Q t (back p q) (pair_le U V t).2)

abbrev joint := cechComplex (pair U V) (box P Q)

def aw : total (cechComplex U P) ⊗[k] total (cechComplex V Q) →ₗ[k] total (joint U V P Q) :=
  TensorProduct.lift (DirectSum.toModule k ℕ _ fun p => LinearMap.flip
    (DirectSum.toModule k ℕ _ fun q => LinearMap.flip (TensorProduct.curry
      ((inc (joint U V P Q) (p+q)).comp (block U V P Q p q)))))

namespace Expected
def tuple_pair : Prop := ∀ {D E I : Type u} [CompleteLattice D] [CompleteLattice E] [LinearOrder I] (U : I → D) (V : I → E), ∀ (n : ℕ) (t : Fin (n+1) ↪o I),
  tupleOpen (pair U V) t = (tupleOpen U t, tupleOpen V t)

def aw_pure : Prop := ∀ {k D E I : Type u} [Field k] [CompleteLattice D] [CompleteLattice E] [LinearOrder I]
    (U : I → D) (V : I → E) (P : Dᵒᵖ ⥤ ModuleCat.{u} k) (Q : Eᵒᵖ ⥤ ModuleCat.{u} k), ∀ (p q : ℕ) (x : term U P p) (y : term V Q q),
  aw U V P Q (inc (cechComplex U P) p x ⊗ₜ[k] inc (cechComplex V Q) q y) =
    inc (joint U V P Q) (p+q) (fun t =>
      ev U P t (front p q) (pair_le U V t).1 x ⊗ₜ[k]
      ev V Q t (back p q) (pair_le U V t).2 y)

def aw_comm : Prop := ∀ {k D E I : Type u} [Field k] [CompleteLattice D] [CompleteLattice E] [LinearOrder I]
    (U : I → D) (V : I → E) (P : Dᵒᵖ ⥤ ModuleCat.{u} k) (Q : Eᵒᵖ ⥤ ModuleCat.{u} k),
  δ (joint U V P Q) ∘ₗ aw U V P Q =
    aw U V P Q ∘ₗ dTensor (cechComplex U P) (cechComplex V Q)
end Expected
end GeoVolumeTwo.KunnethAW
