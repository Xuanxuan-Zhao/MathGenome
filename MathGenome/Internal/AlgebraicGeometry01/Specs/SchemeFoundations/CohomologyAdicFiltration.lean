import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ReesCohomologyFiniteness
import Mathlib.CategoryTheory.Abelian.Exact

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Specs.SchemeFoundations.CohomologyAdicFiltration

open CoherentModules (IsCoherent)
open DerivedSchemeSections (baseCohomologyValue)
open ReesCohomologyFiniteness (baseMul powerAction power powerι)

variable {A : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec A) (I : Ideal A)
  (F : X.Modules)

/-- Inclusion of the larger ideal power into the smaller one, induced on the
images of their actions on the original sheaf. -/
def powerInclusion {m l : ℕ} (h : m ≤ l) : power f I F l ⟶ power f I F m := by
  let k : (∐ fun _ : (I ^ l : Ideal A) => F) ⟶ ∐ fun _ : (I ^ m : Ideal A) => F :=
    Sigma.desc fun a => Sigma.ι (fun _ : (I ^ m : Ideal A) => F) ⟨a.1, Ideal.pow_le_pow_right h a.2⟩
  have hk : k ≫ powerAction f I F m = powerAction f I F l ≫ 𝟙 F := by
    apply Sigma.hom_ext
    intro a
    simp [k, powerAction]
  exact image.map (Arrow.homMk' k (𝟙 F) hk)

@[reassoc]
theorem powerInclusion_ι {m l : ℕ} (h : m ≤ l) :
    powerInclusion f I F h ≫ powerι f I F m = powerι f I F l := by
  unfold powerInclusion
  rw [image.map_homMk'_ι, Category.comp_id]

/-- The quotient by the image of multiplication by the base ideal power. -/
abbrev quotient (m : ℕ) : X.Modules := cokernel (powerι f I F m)

abbrev quotientπ (m : ℕ) : F ⟶ quotient f I F m := cokernel.π (powerι f I F m)

/-- The canonical map between two quotients induced by the identity on F. -/
def quotientTransition {m l : ℕ} (h : m ≤ l) :
    quotient f I F l ⟶ quotient f I F m :=
  cokernel.desc _ (quotientπ f I F m) (by
    rw [← powerInclusion_ι f I F h, Category.assoc, cokernel.condition, comp_zero])

@[reassoc]
theorem quotientπ_transition {m l : ℕ} (h : m ≤ l) :
    quotientπ f I F l ≫ quotientTransition f I F h = quotientπ f I F m :=
  cokernel.π_desc _ _ _

/-- A single bound controls both the kernel filtration and the images of the
actual quotient transitions in cohomology. -/
def adicFiltrationType : Prop :=
  ∀ {A : CommRingCat.{u}} [IsNoetherianRing A] {X : Scheme.{u}}
    (f : X ⟶ Spec A) [IsProper f] (I : Ideal A) (F : X.Modules),
    IsCoherent F → ∀ j : ℕ,
    let H := baseCohomologyValue f ⊤ j
    let M := H.obj F
    ∃ c : ℕ,
      (∀ m : ℕ,
        (I ^ m : Ideal A) • (⊤ : Submodule A M) ≤ (H.map (quotientπ f I F m)).hom.ker) ∧
      (∀ m : ℕ, c ≤ m →
        (H.map (quotientπ f I F m)).hom.ker ≤ (I ^ (m - c) : Ideal A) • (⊤ : Submodule A M)) ∧
      ∀ (m l : ℕ) (h : m ≤ l), m + c ≤ l →
        (H.map (quotientTransition f I F h)).hom.range = (H.map (quotientπ f I F m)).hom.range

end Specs.SchemeFoundations.CohomologyAdicFiltration
