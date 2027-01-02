import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OrientedBasis

noncomputable section
open CategoryTheory MonoidalCategory HomotopicalAlgebra JointGeometry.Spectra.Specs
open JointTopology.Bundles Projective
namespace IndexGeometry.TOP05.OrientedCapLayersSpec
open ThomSpectra ThomLevels OrthogonalSpec ThomHomologySpec OrientedBasisSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

variable [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
  [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
  [D.Braided] {B : Presentation} {G : Grading} {W : MU B}
  (T : Charts B G W)

abbrev finite (j : ℕ) := Spaces.plus (TopCat.of (Lines ℂ j))
def inclusion (j : ℕ) : BasedMap (finite j) CP :=
  TheoriesSpec.plusMap (A := TopCat.of (Lines ℂ j)) (X := ComplexProjectiveSpec.limitSpace)
    (ComplexProjectiveSpec.stage j)

structure StageSystem where
  U : ∀ j, Free 0 (finite j)
  u : ∀ j, (U j).F.obj ⟶ T.P.F.obj
  gen : ∀ j p, (show Map _ _ from u j).level 0 ((U j).gen p) = T.P.gen (inclusion j p)

variable {T}
def filtration (S : StageSystem T) (E : H) (n : ℤ) :
    ℕ → AddSubgroup (OrientedBasisSpec.pi G (E ⊗ X T) n)
  | 0 => ⊥
  | j+1 => ((G.pi n).map (E ◁ Q.map (S.u j))).hom.range

def Supported (S : StageSystem T) {E : H}
    (b : ∀ i, OrientedBasisSpec.pi G (E ⊗ X T) (d i)) : Prop :=
  ∀ i, b i ∈ filtration S E (d i) (i+1)

def cap (T : Charts B G W) {E : H} (r : MonObj E) (x : Q.obj (W.g 1).F.obj ⟶ E)
    (n : ℤ) (y : OrientedBasisSpec.pi G (E ⊗ X T) n) :
    OrientedBasisSpec.pi G (E ⊗ X T) (n + -2) :=
  (G.rep _ _).symm ((G.add n (-2)).hom ≫ G.rep n _ y ▷ G.S (-2) ≫ capMap T r x)

def calculation : Prop :=
  ∀ [i : ModelCategory C] [j : MonoidalCategory C] [s : SymmetricCategory C]
    [a : (cofibrantObjects C).IsMonoidal] [b : MonoidalCategory H] [c : SymmetricCategory H]
    [e : D.Braided] {B : Presentation} {G : Grading} {W : MU B}
    (T : Charts B G W), B.coherent → ∀ (S : StageSystem T) (E : H) (r : MonObj E),
    (β_ E E).hom ≫ r.mul = r.mul → ∀ x, Normalized T r x → ∀ (n : ℤ) (k : ℕ),
    let F := filtration S E
    let f := cap T r x n
    (∀ y ∈ F n (k+2), f y ∈ F (n + -2) (k+1)) ∧
    (∀ y ∈ F n (k+2), f y ∈ F (n + -2) k → y ∈ F n (k+1)) ∧
    ∀ z ∈ F (n + -2) (k+1), ∃ y ∈ F n (k+2), z - f y ∈ F (n + -2) k

end IndexGeometry.TOP05.OrientedCapLayersSpec
