import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.CobarWindow

noncomputable section
open CategoryTheory MonoidalCategory
universe u
namespace IndexGeometry.TOP05.CobarChainPageSpec
open TheoriesSpec AdamsSpec TowerSpec CobarSpec Multiplication Products CobarWindowSpec

def derivationType : Prop :=
  ∀ {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
    {F : Fiber P R} {D : Resolution F F.U} {V : Data D},
    letI := P.derived
    ∀ [Preadditive Ho.{u}] [∀ j : ℤ, (homotopy.{u} j).Additive]
      (al : ∀ X : Ho.{u}, (tensorLeft X).Additive)
      (ar : ∀ X : Ho.{u}, (tensorRight X).Additive)
      (S : SphereSystem P) (a : Edges S F), Compatible S V a →
      ∀ q, ChainPair S a q →
      ∀ (M : Layers V.cpl V.cpl V.cpl) (page : Product V.pages V.pages V.pages M 0),
      (let J := grading S
       ∀ (p r : ℕ) (n l : ℤ) (f : J.S (-n) ⟶ layer F F.U p) (g : J.S (-l) ⟶ layer F F.U r),
         M p r n l (p+r : ℕ) (n+l) (by omega) rfl
           ((homotopy _).map f (J.a _)) ((homotopy _).map g (J.a _)) =
         (homotopy _).map ((f ⊗ₘ g) ≫ q p r) (J.test n l)) → Leibniz page

end IndexGeometry.TOP05.CobarChainPageSpec
