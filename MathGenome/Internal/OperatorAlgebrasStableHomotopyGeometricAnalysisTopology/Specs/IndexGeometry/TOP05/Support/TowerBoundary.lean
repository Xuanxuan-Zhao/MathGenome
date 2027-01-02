import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.TowerRealization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.TowerSpheres

noncomputable section
open CategoryTheory MonoidalCategory JointGeometry.StableExact.Specs JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.TowerBoundarySpec
open TheoriesSpec AdamsSpec TowerSpec TowerRealizationSpec Couples Products
universe u
set_option maxHeartbeats 1600000

variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
  {F : Fiber P R} {X Y W : Ho.{u}} {D : Resolution F X}
  {G : Resolution F Y} {H : Resolution F W}
  {m : smash P X Y ⟶ W} {M : Models D} {L : Models G} {K : Models H}

def generator (S : SphereSystem P) (n l : ℤ) :
    group (smash P (S.S (-n)) (S.S (-l))) (-(n+l)) :=
  (homotopy _).map (S.split (-n) (-l) (-(n+l)) (by omega)).hom (S.a _)

structure Represents (S : SphereSystem P) (T : RealizedPairing M L K m)
    (h : Laws M) (i : Laws L) (k : Laws K)
    (μ : Layers (couple M h) (couple L i) (couple K k)) : Prop where
  raw : letI := P.derived
        ∀ (p q : ℕ) (n l : ℤ) (f : S.S (-n) ⟶ layer F X p) (g : S.S (-l) ⟶ layer F Y q),
          μ p q n l (p+q : ℕ) (n+l) (by omega) rfl
            ((homotopy _).map f (S.a _)) ((homotopy _).map g (S.a _)) =
          (homotopy _).map ((f ⊗ₘ g) ≫ T.q p q) (generator S n l)
  stages : letI := P.derived
           ∀ (p q : ℕ) (n l : ℤ) (f : S.S (-n) ⟶ stage F X p) (g : S.S (-l) ⟶ stage F Y q),
             μ p q n l (p+q : ℕ) (n+l) (by omega) rfl
               (j (couple M h) p n ((homotopy _).map f (S.a _)))
               (j (couple L i) q l ((homotopy _).map g (S.a _))) =
             j (couple K k) (p+q : ℕ) (n+l)
               ((homotopy _).map ((f ⊗ₘ g) ≫ T.w p q) (generator S n l))

def boundary : Prop :=
  TowerSpec.construction.{u} → stageProduct.{u} → leadingPairing.{u} → preserves.{u} →
  sphereTests.{u} → smashPairings.{u} →
  ∀ {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E} (F : Fiber P R),
    ∃ (S : SphereSystem P) (A : ∀ X (D : Resolution F X), Models D)
      (h : ∀ X D, Laws (A X D)),
    ∀ {X Y W : Ho.{u}} (D : Resolution F X) (G : Resolution F Y)
      (H : Resolution F W) (m : smash P X Y ⟶ W),
      ∃ (T : RealizedPairing (A X D) (A Y G) (A W H) m)
        (μ : Layers (couple _ (h X D)) (couple _ (h Y G)) (couple _ (h W H))),
        Represents S T (h X D) (h Y G) (h W H) μ ∧ Lifts μ

end IndexGeometry.TOP05.TowerBoundarySpec
