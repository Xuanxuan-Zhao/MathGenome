import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_11
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Homology.SpheresDisks

noncomputable section
open CategoryTheory Opposite P202.Cellular
namespace JointTopology.Homotopy.SphereModels
open PL
universe u

/-- Weakly increasing vertex lists, with repetitions allowed. -/
def orderedSet {V : Type u} [LinearOrder V] (K : AbstractSimplicialComplex V) : SSet.{u} where
  obj m := {f : Vert m.unop →o V // Finset.univ.image f ∈ K.simplices}
  map {m l} g := TypeCat.ofHom fun f => ⟨f.val.comp g.unop.toOrderHom, by
    apply K.face f.property
    · intro y hy
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_image.mpr ⟨g.unop.toOrderHom i, Finset.mem_univ _, rfl⟩
    · exact Finset.univ_nonempty.image _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def Active (n i : ℕ) := i = n ∨ Even n ∧ i = 2*n-1

def line (n i : ℕ) : Submodule ℚ ℚ where
  carrier := {x | x ≠ 0 → Active n i}
  zero_mem' h := (h rfl).elim
  add_mem' := by
    intro x y hx hy h
    by_cases e : x = 0
    · exact hy (by simpa [e] using h)
    · exact hx e
  smul_mem' := by
    intro r x hx h
    exact hx (by intro e; simp [e] at h)

abbrev W (n i : ℕ) := ↥(line n i)
def unitVec {n i : ℕ} (h : Active n i) : W n i := ⟨1, fun _ => h⟩
abbrev a (n : ℕ) := generator (W n) n (unitVec (.inl rfl))
abbrev b (n : ℕ) (h : Even n) :=
  generator (W n) (2*n-1) (unitVec (.inr ⟨h,rfl⟩))

def HasModel (n : ℕ) (A : CDGA.{u}) : Prop :=
  ∃ (M : CDGA.{0}) (e : Lambda (W n) ≃ₐ[ℚ] M),
    Nonempty (Minimal M) ∧
    (∀ i x, e x ∈ M.grade i ↔ x ∈ lambdaGrade (W n) i) ∧
    M.d (e (a n)) = 0 ∧
    (∀ h : Even n, M.d (e (b n h)) = e (a n) ^ 2) ∧
    ∃ f : CDGA.Hom M A, f.IsQuasiIso

def sphereModels : Prop :=
  ∀ {S : SimplexSystem} (P : PolynomialForms.{u} S)
    (n : ℕ), 2 ≤ n → ∀ {V : Type u} [LinearOrder V]
    (K : AbstractSimplicialComplex V), K.simplices.Finite →
    (K.Realization ≃ₜ P202.Cellular.Sphere (n+1)) →
    HasModel n (P.obj (orderedSet K)).A
end JointTopology.Homotopy.SphereModels
