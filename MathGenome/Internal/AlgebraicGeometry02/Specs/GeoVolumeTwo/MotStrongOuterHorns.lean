import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYonedaFreeReduction
open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u v
namespace GeoVolumeTwo.MotExtensionStrongRestriction
open Mot MotYonedaFree.Transport SSet.HomotopyCategory
namespace Equivalences
def core (D : SSet.{v}) : D.Subcomplex where
  obj m := {x | ∀ e : ⦋1⦌ ⟶ m.unop, IsIso (homMk (Edge.mk' (D.map e.op x)))}
  map := by
    intro m n a x hx e
    rw [← Functor.map_comp_apply]
    exact hx (e ≫ a.unop)

end Equivalences
open Equivalences
def Represents {A D : SSet.{v}} (z : CoherentSimplex SSet.Quasicategory true ⦋1⦌)
    (f : A ⟶ D) : Prop :=
  ∃ (a : (z.ob 0).val = A) (b : (z.ob 1).val = D),
    eqToHom a.symm ≫ edgeFunctor z ≫ eqToHom b = f

variable {A C D : SSet.{v}}

def CoreLiftUpTo (j : A ⟶ C) (D : SSet.{v}) (P : (C ⟶ D) → Prop) : Prop :=
  ∀ {U V : SSet.{v}} (i : U ⟶ V) [Mono i], Function.Surjective (i.app (op ⦋0⦌)) →
  ∀ (a : U ⟶ (core (Mapping C D) : SSet)) (b : V ⟶ (core (Mapping A D) : SSet)),
    (∀ x : Vertex U, P (unname (a.app _ x).val)) →
    a ≫ (core _).ι ≫ (MonoidalClosed.pre j).app D = i ≫ b ≫ (core _).ι →
    ∃ (d : V ⟶ (core (Mapping C D) : SSet)) (H : V ⊗ Δ[1] ⟶ (core (Mapping A D) : SSet)),
      i ≫ d = a ∧ SSet.ι₀ ≫ H ≫ (core _).ι = d ≫ (core _).ι ≫ (MonoidalClosed.pre j).app D ∧
      SSet.ι₁ ≫ H = b ∧ (i ▷ Δ[1]) ≫ H = fst _ _ ≫ i ≫ b

namespace CategoryHorn
variable {k : ℕ}
abbrev Outer (k : ℕ) := (Λ[k+3,0] : SSet) ⟶ Categories.{v}
abbrev Ix (k : ℕ) := Fin (k+3+1)
def side (H : Outer.{v} k) {a b : Ix k} (h : a < b) :
    CoherentSimplex Quasicategory.{v} true ⦋1⦌ :=
  H.app _ ⟨stdSimplex.edge _ a b h.le, by rw [horn_obj_eq_univ _ 1 (by omega)]; trivial⟩

inductive Path (H : Outer.{v} k) : Ix k → Ix k → {X Y : SSet.{v}} → (X ⟶ Y) → Prop
| single {a b} {X Y} {f : X ⟶ Y} (h : a < b) (w : Represents (side H h) f) :
    Path H a b f
| cons {a b c} {X Y Z} {f : X ⟶ Y} {g : Y ⟶ Z} (h : a < b)
    (w : Represents (side H h) f) (p : Path H b c g) : Path H a c (f ≫ g)

namespace Expected
def quasi : Prop := Quasicategory Categories.{v}

def triangle : Prop :=
  ∀ {A C D : SSet.{v}} (j : A ⟶ C) (q : A ⟶ D) (f : C ⟶ D)
    (H : (Λ[2,0] : SSet) ⟶ Categories.{v}),
    Represents (H.app _ ⟨stdSimplex.objEquiv.symm (SimplexCategory.δ 2),
      (objEquiv_symm_δ_mem_horn_iff 2 0).mpr (by decide)⟩) j →
    Represents (H.app _ ⟨stdSimplex.objEquiv.symm (SimplexCategory.δ 1),
      (objEquiv_symm_δ_mem_horn_iff 1 0).mpr (by decide)⟩) q →
    NaturallyEquivalent q (j ≫ f) →
    ∃ t : Δ[2] ⟶ Categories.{v}, H = Λ[2,0].ι ≫ t ∧
      Represents (Categories.δ 0 (SSet.yonedaEquiv t)) f

def higher : Prop :=
  ∀ {k : ℕ} {A C D : SSet.{v}} [D.Quasicategory] (j : A ⟶ C) (P : (C ⟶ D) → Prop)
    (H : Outer.{v} k),
    Represents (side H (show (0 : Ix k) < 1 by exact Fin.zero_lt_one)) j →
    ((side H (show (0 : Ix k) < Fin.last (k+3) by exact Fin.last_pos)).ob 1).val = D →
    CoreLiftUpTo j D P →
    (∀ f : C ⟶ D, Path H 1 (Fin.last (k+3)) f → P f) →
    ∃ t : Δ[k+3] ⟶ Categories.{v}, H = Λ[k+3,0].ι ≫ t
end Expected
end CategoryHorn
end GeoVolumeTwo.MotExtensionStrongRestriction
