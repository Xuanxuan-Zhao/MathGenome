import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Tower

noncomputable section
open CategoryTheory MonoidalCategory JointGeometry.StableExact.Specs JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.TowerSpec
open JointGeometry.StableModels.SuspensionGeometry.Specs
open TheoriesSpec AdamsSpec Sequential
universe u
set_option maxHeartbeats 1200000

variable (P : Presentation.{u})
/-- The suspension used to read the connecting map, with the first-coordinate
comparison of stable groups on every strict spectrum. -/
structure Calibration (T : Ho.{u}) where
  hs : HS.{u}
  e : ∀ j, seq P ⋙ homotopy j ≅ stableGroupFunctor j
  compare : letI := P.derived; seq P ⋙ tensorLeft T ≅ suspensionFunctor ⋙ seq P
  shift : letI := P.derived; ∀ j, homotopy j ≅ tensorLeft T ⋙ homotopy (j+1)
  normalized : ∀ (U : SequentialSpectrum.{u}) (j : ℤ),
    (shift j).hom.app ((seq P).obj U) ≫
      (homotopy (j+1)).map (compare.hom.app U) ≫
      (e (j+1)).hom.app (suspensionFunctor.obj U) =
    (e j).hom.app U ≫ (hs.choose U.obj j).hom

structure SphereSystem where
  S : ℤ → Ho.{u}
  a : ∀ i, group (S i) i
  universal : ∀ i, Universal (S i) i (a i)
  zero : S 0 ≅ sphere P
  split : letI := P.derived; ∀ i j k : ℤ, k = i+j → (S k ≅ (S i ⊗ S j))
  test : ∀ i j k h, Universal _ k ((homotopy k).map (split i j k h).hom (a k))
  leftUnit : letI := P.derived; ∀ i, (split 0 i i (by omega)).hom ≫ zero.hom ▷ S i = (λ_ (S i)).inv
  rightUnit : letI := P.derived; ∀ i, (split i 0 i (by omega)).hom ≫ S i ◁ zero.hom = (ρ_ (S i)).inv
  assoc : letI := P.derived; ∀ i j k,
    (split (i+j) k (i+j+k) rfl).hom ≫ (split i j (i+j) rfl).hom ▷ S k ≫
      (α_ (S i) (S j) (S k)).hom =
    (split i (j+k) (i+j+k) (by omega)).hom ≫ S i ◁ (split j k (j+k) rfl).hom
  cal : Calibration P (S 1)
  suspend : ∀ i, (cal.shift i).hom.app (S i) (a i) =
    (homotopy (i+1)).map (split 1 i (i+1) (by omega)).hom (a (i+1))
  interchange : letI := P.derived; letI := P.braiding; ∀ i,
    (homotopy (i+1)).map (β_ (S 1) (S i)).hom ((cal.shift i).hom.app (S i) (a i)) =
      Products.sign i ((homotopy (i+1)).map (split i 1 (i+1) rfl).hom (a (i+1)))

def sphereSystems : Prop :=
  ∀ P : Presentation.{u},
  sphereTests.{u} →
  (∀ {A B C : Ho.{u}} {f : A ⟶ B} {g : B ⟶ C}, Triangle P f g →
    ∀ X, Triangle P (right P f X) (right P g X)) →
  Nonempty (SphereSystem P)
end IndexGeometry.TOP05.TowerSpec
