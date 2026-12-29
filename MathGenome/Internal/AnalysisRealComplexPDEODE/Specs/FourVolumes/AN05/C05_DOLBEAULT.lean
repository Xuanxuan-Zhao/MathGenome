import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.ManifoldForms
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Resolution

noncomputable section
open CategoryTheory TopologicalSpace Opposite
universe u
namespace FourVolumes.AN05.DolbeaultComparison
open ManifoldForms Godement ExactResolution
variable {X : TopCat.{u}} {A : ComplexAtlas X} {p : ℕ}

def forms (C : Dolbeault A p) : CochainComplex (AbSheaf X) ℕ :=
  CochainComplex.of (fun j => (C.smooth j).sheaf) C.D C.square

/-- The scalar maps on the augmentation and complex are pointwise
multiplication in every chart. -/
def Scalar (C : Dolbeault A p) (c : ℂ) (g : C.omega.sheaf ⟶ C.omega.sheaf)
    (f : forms C ⟶ forms C) : Prop :=
  (∀ (U : Opens X) s (x : U) n e,
    C.omega.ev U (g.hom.app (op U) s) x n e = c • C.omega.ev U s x n e) ∧
  ∀ j (U : Opens X) s (x : U) n e,
    (C.smooth j).ev U ((f.f j).hom.app (op U) s) x n e =
      c • (C.smooth j).ev U s x n e

/-- Homology of the global nonnegative cochain complex is the quotient
of closed forms by boundaries, with zero incoming differential at zero.
Linearity is expressed by intertwining the induced scalar maps. -/
def expected : Prop :=
  ∀ {X : TopCat.{u}} [SecondCountableTopology X] (A : ComplexAtlas X) (q : ℕ),
    ∃ e : ∀ {p : ℕ} (C : Dolbeault A p),
      (H X q).obj C.omega.sheaf ≅ ((Γ X).obj (forms C)).homology q,
    (∀ {p r : ℕ} (C : Dolbeault A p) (T : Dolbeault A r)
      (g : C.omega.sheaf ⟶ T.omega.sheaf) (f : forms C ⟶ forms T),
      C.inc ≫ f.f 0 = g ≫ T.inc →
      (H X q).map g ≫ (e T).hom =
        (e C).hom ≫ HomologicalComplex.homologyMap ((Γ X).map f) q) ∧
    ∀ {p : ℕ} (C : Dolbeault A p) (c : ℂ),
      ∃ g f, Scalar C c g f ∧
        (H X q).map g ≫ (e C).hom =
          (e C).hom ≫ HomologicalComplex.homologyMap ((Γ X).map f) q
end FourVolumes.AN05.DolbeaultComparison
