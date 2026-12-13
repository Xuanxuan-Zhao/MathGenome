import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotMapping
import Mathlib.AlgebraicTopology.SimplicialSet.Op

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.Mot.KernelInterface
open Diagram
variable {A C : SSet.{v}}
def fullyFaithful (j : A ⟶ C) : Prop :=
  ∀ x y : Vertex A, ∃ e : mappingSpace x y ⟶ mappingSpace (j.app _ x) (j.app _ y),
    e ≫ forgetEndpoints _ _ = forgetEndpoints _ _ ≫ (ihom Δ[1]).map j ∧ WeakEquivalence e

abbrev presheaves (B : SSet.{u+1}) := Mapping B.op Spaces.{u}

variable {B : SSet.{u+1}}

def leftHalf (n : ℕ) : ⦋n⦌ ⟶ ⦋n+n+1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => ⟨i.val, by have hi : i.val < n+1 := i.isLt; change _ < n+n+1+1; omega⟩, fun _ _ h => h⟩

def rightHalf (n : ℕ) : ⦋n⦌ ⟶ ⦋n+n+1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => ⟨n+1+i.val, by have hi : i.val < n+1 := i.isLt; change _ < n+n+1+1; omega⟩,
    fun _ _ h => Nat.add_le_add_left h _⟩

/-- A section of (a,b) ↦ j(b)(a) over Tw(B), written on simplices
[ n ]ᵒᵖ ⋆ [ n ]. Its values at identities are the universal elements. -/
def represents (j : B ⟶ presheaves B) : Prop :=
  ∃ (pt : Vertex Spaces.{u}), objectSpace pt = 𝟙_ SSet ∧
  ∃ s : ∀ n : ℕ, B _⦋n+n+1⦌ → (Mapping Δ[1] Spaces.{u}) _⦋n⦌,
    (∀ (n m : ℕ) (a : ⦋n⦌ ⟶ ⦋m⦌) (d : ⦋n+n+1⦌ ⟶ ⦋m+m+1⦌),
      leftHalf n ≫ d = SimplexCategory.rev.map a ≫ leftHalf m →
      rightHalf n ≫ d = a ≫ rightHalf m →
      ∀ z, s n (B.map d.op z) = (Mapping Δ[1] Spaces.{u}).map a.op (s m z)) ∧
    (∀ n z, (evalAt _ 1 0).app _ (s n z) = (SSet.const (X := B) pt).app _ (B.map (rightHalf n).op z)) ∧
    (∀ n z, (evalAt _ 1 1).app _ (s n z) =
      (uncurry (𝟙 (presheaves B))).app _
        (SSet.opObjEquiv.symm (B.map (leftHalf n).op z), j.app _ (B.map (rightHalf n).op z))) ∧
    ∀ (b : Vertex B) (F : Vertex (presheaves B)),
      let ev := evaluate Spaces.{u} (SSet.opObjEquiv.symm b)
      let M := mappingSpace (j.app _ b) F
      ∃ (e : M ⟶ mappingSpace pt (ev.app _ F))
        (h : M ⟶ Mapping Δ[2] Spaces.{u})
        (r : mappingSpace pt (ev.app _ F) ⟶ SSet.uliftFunctor.{u+1,u}.obj (objectSpace (ev.app _ F))),
        WeakEquivalence e ∧ WeakEquivalence r ∧ WeakEquivalence (e ≫ r) ∧
        h ≫ edgeRestriction _ 2 = SSet.const (s 0 (B.σ 0 b)) ∧
        h ≫ edgeRestriction _ 0 = forgetEndpoints _ _ ≫ (ihom Δ[1]).map ev ∧
        h ≫ edgeRestriction _ 1 = e ≫ forgetEndpoints _ _



variable (j : B ⟶ presheaves B) (pt : Vertex Spaces.{u})
  (s : ∀ n : ℕ, B _⦋n+n+1⦌ → (Mapping Δ[1] Spaces.{u}) _⦋n⦌)

def SectionData : Prop :=
  objectSpace pt = 𝟙_ SSet ∧
    (∀ (n m : ℕ) (a : ⦋n⦌ ⟶ ⦋m⦌) (d : ⦋n+n+1⦌ ⟶ ⦋m+m+1⦌),
      leftHalf n ≫ d = SimplexCategory.rev.map a ≫ leftHalf m →
      rightHalf n ≫ d = a ≫ rightHalf m →
      ∀ z, s n (B.map d.op z) = (Mapping Δ[1] Spaces.{u}).map a.op (s m z)) ∧
    (∀ n z, (evalAt _ 1 0).app _ (s n z) = (SSet.const (X := B) pt).app _ (B.map (rightHalf n).op z)) ∧
    (∀ n z, (evalAt _ 1 1).app _ (s n z) =
      (uncurry (𝟙 (presheaves B))).app _
        (SSet.opObjEquiv.symm (B.map (leftHalf n).op z), j.app _ (B.map (rightHalf n).op z)))

def Under : Prop :=
  ∀ b : Vertex B,
    ∃ d : Vertex (paths (SSet.const pt) (j ≫ evaluate Spaces.{u} (SSet.opObjEquiv.symm b))),
      d.val.1 = b ∧ d.val.2 = s 0 (B.σ 0 b) ∧ ∀ z, Contractible (mappingSpace d z)

def Universal : Prop :=
  ∀ b : Vertex B,
    ∃ c : Vertex (paths (SSet.const pt) (evaluate Spaces.{u} (SSet.opObjEquiv.symm b))),
      c.val.1 = j.app _ b ∧ c.val.2 = s 0 (B.σ 0 b) ∧ ∀ z, Contractible (mappingSpace c z)

def Expected.bridge : Prop :=
  ∀ (B : SSet.{u+1}) [B.Quasicategory], Small.{u} B.N →
    ∀ (j : B ⟶ presheaves B) (pt : Vertex Spaces.{u})
      (s : ∀ n : ℕ, B _⦋n+n+1⦌ → (Mapping Δ[1] Spaces.{u}) _⦋n⦌),
      SectionData j pt s → Under j pt s → Universal j pt s → represents j ∧ fullyFaithful j

end GeoVolumeTwo.Mot.KernelInterface
