import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result6_5

noncomputable section
open CategoryTheory MonoidalCategory JointGeometry.StableExact.Specs
universe u
namespace IndexGeometry.TOP05.FirstDetectionSpec
open TheoriesSpec AdamsSpec TowerSpec TowerSpec.Multiplication CobarSpec
open ModTwoAdamsSpec AdamsCompletionSpec Couples
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
  {F : Fiber P R} {D : Resolution F (sphere P)} (V : Data D)

/-- Right suspension, with the suspension convention of the exact couple. -/
def pinch {T A B C : Ho.{u}} {f : A ⟶ B} {g : B ⟶ C}
    (K : Calibration P T) (W : TowerSpec.Cone P f g) : C ⟶ smash P A T :=
  letI := P.derived
  letI := P.braiding
  W.c.hom ≫ (seq P).map (convenientBoundary W.w) ≫
    ((β_ A T) ≪≫ (tensorLeft T).mapIso W.a ≪≫ K.compare.app W.U).inv

def letter (P : Presentation.{u}) (E : Ho.{u}) :
    smash P E E ≅ cobarObject P E (sphere P) 1 :=
  letI := P.derived
  (tensorLeft E).mapIso (ρ_ E).symm

/-- n is the cohomological total degree. The sphere input makes stage one
I smashed with the sphere. The isomorphism reads a one-letter word in
the same resolution as all the higher cobar degrees. -/
def Test (U : Symbols V) (I : Identification V) (n q : ℤ) (h : q = 1-n) : Prop :=
  letI := P.derived
  letI := P.braiding
  letI : MonObj E := R
  ∃ e : Gamma P E q ≃+ group (layer F (sphere P) 1) (-n),
    (∀ z, (PrimeAdamsSpec.reindex I 1 n q (by omega) (e z)).val =
      (homotopy q).map (letter P E).hom z) ∧
    ∀ (A : Ho.{u}) (x : group A (-n)), Universal A (-n) x →
    ∀ f : A ⟶ sphere P, (homotopy (-n)).map (f ≫ unit P R) x = 0 →
    ∀ (C : Ho.{u}) (g : sphere P ⟶ C) (W : TowerSpec.Cone P f g),
    ∃ (T : Ho.{u}) (K : Calibration P T) (l : A ⟶ stage F (sphere P) 1)
      (v : C ⟶ E) (a : group (smash P E C) q) (z : Gamma P E q),
      l ≫ toInput D 1 = f ∧ g ≫ v = unit P R ∧
      (homotopy q).map (E ◁ pinch K W) a =
          (homotopy q).map (insert P R _)
            ((homotopy q).map (β_ T A).hom
              (by rw [show q = -n+1 by omega]; exact (K.shift (-n)).hom.app A x)) ∧
      (homotopy q).map (middle E C) a =
        (homotopy q).map (front E (E ⊗ C)) a +
        (homotopy q).map ((letter P E).hom ≫ E ◁ E ◁ g) z ∧
      (homotopy q).map (E ◁ v) a = z ∧
      e z = (homotopy (-n)).map (l ≫ insert P R _) x ∧
      differential P E R (sphere P) 1 q ((homotopy q).map (letter P E).hom z) = 0 ∧
      ∃ y : filtration V.lim (-n) 1,
        y.val = (homotopy (-n)).map (f ≫ V.lim.compare) x ∧
        Detects V 1 n y.val (e z) ∧
        ∃ cycles : ∀ r, Z V.cpl r 1 n (e z),
          (∀ r (hr : 1 ≤ r), U.symbol 1 r n hr (V.cls 1 n y) =
            (V.pages.page r 1 n).cls (e z) (cycles r)) ∧
          ((V.pages.page 1 1 n).cls (e z) (cycles 1) ≠ 0 →
            V.cls 1 n y ≠ 0 ∧ ∀ r, 1 ≤ r →
              (V.pages.page r 1 n).cls (e z) (cycles r) ≠ 0)

def result : Prop :=
  ∀ {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
    {F : Fiber P R} {D : Resolution F (sphere P)} (V : Data D) (U : Symbols V),
    ModPrime two E → ∃ I : Identification V,
      ∀ n q : ℤ, 0 < q → ∀ h : q = 1-n, Test V U I n q h

end IndexGeometry.TOP05.FirstDetectionSpec
