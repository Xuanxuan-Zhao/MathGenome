import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.MUStableBlocks

noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.MUExternalDescentSpec
open MUAdamsSpec TheoriesSpec AdamsSpec TowerSpec Sequential
open OrthogonalSpec OrthogonalComparison ConvolutionSpec HomotopicalAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {P : TheoriesSpec.Presentation.{0}}
abbrev Comparison (P : TheoriesSpec.Presentation.{0}) :=
  ∀ j, (seq P ⋙ homotopy j) ≅ stableGroupFunctor j

def read (e : orthQ ≅ restriction ⋙ seq P) (ι : Comparison P)
    {A : Sp.{0}} {j : ℤ} {i : ℕ} (x : Cube (restrict A) j i) : group (orthQ.obj A) j :=
  (homotopy j).map (e.inv.app A) ((ι j).inv.app (restrict A) (value x))

def unitStart (P : TheoriesSpec.Presentation.{0}) :
    letI := P.strict
    CubicalLoop 0 ((𝟙_ Sp.{0}).val.level 0) :=
  letI := P.strict
  ⟨ContinuousMap.const _ (P.s 0 ⟨OrthogonalSpec.unit 0⟩), fun _ h => by
    obtain ⟨i,_⟩ := h
    exact Fin.elim0 i⟩

def unitCube (P : TheoriesSpec.Presentation.{0}) :
    letI := P.strict
    Cube (restrict (𝟙_ Sp.{0})) 0 0 :=
  letI := P.strict
  let E := (restrict (𝟙_ Sp.{0})).obj
  mapLoop (E.structureMap 1) (suspendLoop
    (mapLoop (E.structureMap 0) (suspendLoop (unitStart P))))

def Action (e : orthQ ≅ restriction ⋙ seq P) (ι : Comparison P) :
    letI := P.model
    ∀ (X : CofibrantObject Sp.{0}) (p : ℤ) (i : ℕ),
      Cube (restrict X.obj) p i → ℤ → Prop :=
  letI := P.model
  letI := P.strict
  letI := P.closedCof
  letI := P.derived
  letI := P.braiding
  letI := P.descent
  let L := CofibrantObject.ι ⋙ orthQ.{0}
  fun X p i x q =>
  ∃ D : ∀ Y : Ho.{0}, group Y q → group (L.obj X ⊗ Y) (p+q),
    (∀ {Y W : Ho.{0}} (f : Y ⟶ W) (a : group Y q),
      D W ((homotopy q).map f a) = (homotopy (p+q)).map (L.obj X ◁ f) (D Y a)) ∧
    (∀ (Z : CofibrantObject Sp.{0}) (j l : ℕ), Even (tailStart q+j) →
      tailStart (p+q)+l = tailStart p+i+(tailStart q+j) →
      ∀ (v : excessDegree p+i+2+(excessDegree q+j+2) = excessDegree (p+q)+l+2)
        (y : Cube (restrict Z.obj) q j)
        (z : Cube (restrict (X.obj ⊗ Z.obj)) (p+q) l),
        (∀ s t, HEq ((P.d X.obj Z.obj).p (tailStart p+i) (tailStart q+j) (x s) (y t))
          (z (Fin.append s t ∘ (finCongr v).symm))) →
        D (L.obj Z) (read e ι y) =
          (homotopy (p+q)).map (Functor.Monoidal.μIso L X Z).inv (read e ι z)) ∧
    (q = 0 → ∀ a : group (L.obj (𝟙_ _)) q, HEq a (read e ι (unitCube P)) →
      HEq (D _ a) ((homotopy p).map
        ((ρ_ (L.obj X)).inv ≫ L.obj X ◁ (Functor.Monoidal.εIso L).hom) (read e ι x)))

def descent : Prop :=
  ∀ (P : TheoriesSpec.Presentation.{0}) (e : orthQ ≅ restriction ⋙ seq P) (ι : Comparison P),
  letI := P.model
  ∀ (X : CofibrantObject Sp.{0}) (p : ℤ) (i : ℕ), Even (tailStart p+i) →
    ∀ (x : Cube (restrict X.obj) p i) (q : ℤ), Action e ι X p i x q

end IndexGeometry.TOP05.MUExternalDescentSpec
