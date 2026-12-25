import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PathSerre_TensorRowComparison

/-! Closed scalar representatives on the first and second skeletal pages. -/

noncomputable section

open CategoryTheory
open AdvancedHomologicalAlgebra
open AdvancedHomologicalAlgebra.MultiplicativePages (reindex)
open AdvancedHomologicalAlgebra.FiniteFiltrationConvergence (closed closedToPage closedCycles)

universe u

namespace JointGeometry.PathSerre.TensorScalarSpecs

open SkeletalSpecs (baseFiltration firstPageLayerIso skeletalLayerComparison)
open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.FilteredPages.Specs (object)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- A single first-page cycle has both prescribed readings of a closed cochain
at equal natural filtration and total degrees. -/
def HasScalarCycle {K : CochainComplex (ModuleCat.{u} F₂) ℤ} {F : Filtration K}
    (A : F03Specs.PageData F) (C₀ : PageCohomology.Data F A) (p : ℕ)
    (c : (closed F p p : ModuleCat F₂)) : Prop :=
  let s := (p : ℤ) - 1
  let T := PageCohomology.shortComplex F A 1 (by omega) s s
  ∃ z₀ : T.cycles,
    reindex (object A 2) (by dsimp [s]; omega) (by dsimp [s]; omega)
      ((C₀.nextIso 1 (by omega) s s).inv (T.homologyπ z₀)) = closedToPage F A 2 p p c ∧
    reindex (object A 1) (by dsimp [s]; omega) (by dsimp [s]; omega)
      (T.iCycles z₀) = closedToPage F A 1 p p c

/-- The two cycle readings for the identity fibration of the base. -/
def ScalarCycle : Prop :=
  ∀ (B : BasedCW.{u}) (A : F03Specs.PageData (baseFiltration B))
    (C₀ : PageCohomology.Data (baseFiltration B) A) (p : ℕ)
    (c : (closed (baseFiltration B) p p : ModuleCat F₂)),
    HasScalarCycle A C₀ p c

/-- The first-page reading agrees with projection to the relative layer in cohomology. -/
def ClosedBaseLayer : Prop :=
  ∀ {B : BasedCW.{u}} (A : F03Specs.PageData (baseFiltration B))
    (C₀ : PageCohomology.Data (baseFiltration B) A) (p : ℕ)
    (c : (closed (baseFiltration B) p p : ModuleCat F₂)),
    (firstPageLayerIso (𝟙 B.space) C₀ p p).hom (closedToPage (baseFiltration B) A 1 p p c) =
      HomologicalComplex.homologyMap ((baseFiltration B).projection p ≫
        ((skeletalLayerComparison (𝟙 B.space)).iso p).hom) p
        (((baseFiltration B).step p).homologyπ p (closedCycles (baseFiltration B) p p c))

end JointGeometry.PathSerre.TensorScalarSpecs
