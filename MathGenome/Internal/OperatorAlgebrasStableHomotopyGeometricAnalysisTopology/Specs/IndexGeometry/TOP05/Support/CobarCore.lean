import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Cobar
noncomputable section
open CategoryTheory MonoidalCategory BraidedCategory
universe u
namespace IndexGeometry.TOP05.Cobar
open TheoriesSpec AdamsSpec TowerSpec CobarSpec
set_option maxHeartbeats 1800000
open Multiplication Products
namespace WordProduct
variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
  {F : Fiber P R} {D : Resolution F F.U} {V : Data D}
  (I : Identification V) (J : Degrees P)

def Formula (p q : ℕ) (n l : ℤ)
    (μ : V.cpl.E p n →+ V.cpl.E q l →+ V.cpl.E (p+q:ℕ) (n+l)) : Prop :=
  letI := P.derived
  ∀ x y (f : J.S (p-n) ⟶ power P E E p) (g : J.S (q-l) ⟶ power P E E q),
    (I.iso p n x).val = (homotopy _).map (f ≫ attach F p) (J.a _) →
    (I.iso q l y).val = (homotopy _).map (g ≫ attach F q) (J.a _) →
    (I.iso (p+q) (n+l) (μ x y)).val =
      sign ((p-n)*q) ((homotopy _).map
        ((J.split (p-n) (q-l) ((p+q:ℕ)-(n+l):ℤ) (by omega)).hom ≫
         (f ⊗ₘ g) ≫ concatenate P E R p q ≫ attach F (p+q)) (J.a _))

def Realizes (M : Layers V.cpl V.cpl V.cpl) : Prop :=
  ∀ (p q : ℕ) (n l : ℤ), Formula I J p q n l
    (M p q n l (p+q:ℕ) (n+l) (by omega) rfl)

end WordProduct
end IndexGeometry.TOP05.Cobar

namespace IndexGeometry.TOP05.CobarCoreSpec
open TheoriesSpec AdamsSpec TowerSpec CobarSpec Multiplication Products

def comparison : Prop :=
  ∀ {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
    {F : Fiber P R} {X : Ho.{u}} {D : Resolution F X} (V : Data D),
    Nonempty (Identification V)

def attachIso : Prop :=
  ∀ {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
    (F : Fiber P R) (p : ℕ), IsIso (attach F p)

def firstPage : Prop :=
  ∀ {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
    {F : Fiber P R} {D : Resolution F F.U} {V : Data D}
    (I : Identification V) (J : Degrees P),
    ∃ M : Layers V.cpl V.cpl V.cpl, Cobar.WordProduct.Realizes I J M ∧
      Nonempty (Product V.pages V.pages V.pages M 0)
end IndexGeometry.TOP05.CobarCoreSpec
