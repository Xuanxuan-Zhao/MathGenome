import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Models
import Mathlib.Topology.Homotopy.HomotopyGroup

/-! The relative singular homology formula for cutting a disk across one prism coordinate. -/
noncomputable section

open CategoryTheory
open scoped unitInterval Topology

universe u
namespace KTheoryFoundations.BisectedDiskHomologySpec

open TopologyModelSpec P202Specs.RelativeSingularChains

abbrev Prism (n : ℕ) := ULift.{u} ((I^Fin (n + 1)) × I)

def boundary (n : ℕ) : Set (Prism.{u} n) :=
  {z | z.down.1 ∈ Cube.boundary (Fin (n + 1)) ∨ z.down.2 = 0 ∨ z.down.2 = 1}

def seam {n : ℕ} (i : Fin (n + 1)) : Set (Prism.{u} n) :=
  {z | (z.down.1 i : ℝ) = 1 / 2}

def chartedDisk (n : ℕ) : SpacePair.{u} :=
  ⟨TopCat.of (Prism.{u} n), boundary n⟩

def halfCoordinate (right : Bool) (t : I) : I :=
  ⟨((t : ℝ) + if right then 1 else 0) / 2, by
    have h₀ := t.2.1
    have h₁ := t.2.2
    cases right <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      constructor <;> linarith⟩

theorem continuous_halfCoordinate (right : Bool) : Continuous (halfCoordinate right) :=
  ((continuous_subtype_val.add continuous_const).div_const 2).subtype_mk _

/-- Change just the indicated coordinate in the first factor of the prism. -/
def replace {n : ℕ} (i : Fin (n + 1)) (t : I) (z : Prism.{u} n) : Prism.{u} n :=
  ⟨Function.update z.down.1 i t, z.down.2⟩

theorem continuous_replace {n : ℕ} {X : Type*} [TopologicalSpace X]
    (i : Fin (n + 1)) {t : X → I} {z : X → Prism.{u} n}
    (ht : Continuous t) (hz : Continuous z) : Continuous fun x ↦ replace i (t x) (z x) := by
  have h := Homeomorph.ulift.continuous.comp hz
  exact Homeomorph.ulift.symm.continuous.comp ((h.fst.update i ht).prodMk h.snd)

def half {n : ℕ} (i : Fin (n + 1)) (right : Bool) : Prism.{u} n → Prism.{u} n :=
  fun z ↦ replace i (halfCoordinate right (z.down.1 i)) z

theorem continuous_half {n : ℕ} (i : Fin (n + 1)) (right : Bool) :
    Continuous (half.{u} i right) :=
  continuous_replace i ((continuous_halfCoordinate right).comp
    ((continuous_apply i).comp (continuous_fst.comp Homeomorph.ulift.continuous))) continuous_id

theorem half_mapsTo {n : ℕ} (i : Fin (n + 1)) (right : Bool) :
    Set.MapsTo (half.{u} i right) (boundary n) (boundary n ∪ seam i) := by
  intro z hz
  rcases hz with ⟨j, hj⟩ | h | h
  · by_cases hji : j = i
    · subst j
      rcases hj with hj | hj <;> cases right
      · exact Or.inl (Or.inl ⟨i, Or.inl (by
          apply Subtype.ext
          simp [half, replace, halfCoordinate, hj])⟩)
      · exact Or.inr (by simp [seam, half, replace, halfCoordinate, hj])
      · exact Or.inr (by simp [seam, half, replace, halfCoordinate, hj])
      · exact Or.inl (Or.inl ⟨i, Or.inr (by
          apply Subtype.ext
          norm_num [half, replace, halfCoordinate, hj])⟩)
    · exact Or.inl (Or.inl ⟨j, by simpa [half, replace, Function.update_of_ne hji] using hj⟩)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inr h))

/-- The full boundary is the inverse image of the standard prism boundary. -/
def Chart {n : ℕ} (D : SpacePair.{u}) :=
  {e : D.space ≃ₜ Prism.{u} n // ∀ z, z ∈ D.subspace ↔ e z ∈ boundary n}

/-- Precompose the given map with the affine parametrization of the indicated half. -/
def halfMap {n : ℕ} {D P : SpacePair.{u}} (e : Chart (n := n) D)
    (i : Fin (n + 1)) (f : D ⟶ P)
    (hf : ∀ z, e.val z ∈ seam i → f.map z ∈ P.subspace) (right : Bool) : D ⟶ P where
  map := TopCat.ofHom ⟨fun z ↦ f.map (e.val.symm (half i right (e.val z))),
    f.map.hom.continuous.comp (e.val.symm.continuous.comp
      ((continuous_half i right).comp e.val.continuous))⟩
  mapsTo := by
    intro z hz
    rcases half_mapsTo i right ((e.property z).mp hz) with h | h
    · exact f.mapsTo ((e.property _).mpr (by simpa only [Homeomorph.apply_symm_apply] using h))
    · exact hf _ (by simpa only [Homeomorph.apply_symm_apply] using h)

def map_eq_add_halves : Prop :=
  ∀ (n : ℕ) (D : SpacePair.{u}) (e : Chart (n := n) D)
    (i : Fin (n + 1)) (P : SpacePair.{u}) (f : D ⟶ P)
    (hf : ∀ z, e.val z ∈ seam i → f.map z ∈ P.subspace)
    (x : (relativeIntegralHomology (n + 2 : ℤ)).obj D),
    (relativeIntegralHomology (n + 2 : ℤ)).map f x =
      (relativeIntegralHomology (n + 2 : ℤ)).map (halfMap e i f hf false) x +
      (relativeIntegralHomology (n + 2 : ℤ)).map (halfMap e i f hf true) x

end KTheoryFoundations.BisectedDiskHomologySpec
