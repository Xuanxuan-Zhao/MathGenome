import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.CobarCore

noncomputable section
open CategoryTheory MonoidalCategory
universe u
namespace IndexGeometry.TOP05.CobarGeometricSpec
open TheoriesSpec AdamsSpec TowerSpec CobarSpec Multiplication Products
set_option maxHeartbeats 1800000

def geometric : Prop :=
  ∀ {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}, StableComm P E R →
    ∀ F : Fiber P R, letI := P.derived
      letI := F.idempotent
      ∃ (D : Resolution F F.U) (V : Data D) (I : Identification V)
        (J : Degrees P) (U : Symbols V)
        (B : Pairing V V V J (inv (right P F.loc F.U) ≫ (λ_ F.U).hom) U U U)
        (q : ∀ p r, smash P (layer F F.U p) (layer F F.U r) ⟶ layer F F.U (p+r)),
        q 0 0 = B.layerMap 0 0 ∧
        (∀ p r, (insert P R (stage F F.U p) ⊗ₘ insert P R (stage F F.U r)) ≫ q p r =
          B.w p r ≫ insert P R (stage F F.U (p+r))) ∧
        ∀ M : Layers V.cpl V.cpl V.cpl, Cobar.WordProduct.Realizes I J M →
          (∀ (p r : ℕ) (n l : ℤ) (f : J.S (-n) ⟶ layer F F.U p)
            (g : J.S (-l) ⟶ layer F F.U r),
            M p r n l (p+r : ℕ) (n+l) (by omega) rfl
              ((homotopy _).map f (J.a _)) ((homotopy _).map g (J.a _)) =
            (homotopy _).map ((f ⊗ₘ g) ≫ q p r) (J.test n l)) ∧
          ∀ p r n l a b ha hb x y, Couples.Z V.cpl 1 p n x → Couples.Z V.cpl 1 r l y →
            Couples.B V.cpl 1 a b (B.raw p r n l a b ha hb x y - M p r n l a b ha hb x y)
end IndexGeometry.TOP05.CobarGeometricSpec
