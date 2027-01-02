import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomExteriorAssoc
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomExteriorRanks

noncomputable section
open CategoryTheory MonoidalCategory
namespace IndexGeometry.TOP05.ThomFunctor.Exterior
open BottSpaceSpec ThomFunctorSpec Block Filtration
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace TripleDescent
variable {B : BU} {F : BottSystem B} {M : Realization B}
  (A : BinaryModel F M) {P Q U P' Q' U' : Base B}
  (a : Over P P') (b : Over Q Q') (c : Over U U')

def cylinderMap (F : BottSystem B) (a : Over P P') (b : Over Q Q') (c : Over U U') :
    Over (pathBase (assocPath F P Q U)) (pathBase (assocPath F P' Q' U')) where
  g := ⟨fun z => (z.1,a.g z.2.1,b.g z.2.2.1,c.g z.2.2.2),by fun_prop⟩
  «over» z := by
    change F.associator (_,P'.f (a.g _),Q'.f (b.g _),U'.f (c.g _)) = _
    rw [a.over,b.over,c.over]
    rfl

local notation "T" => Tobj M A.day

def lhs (P Q U : Base B) :
    letI := A.day.derivedTensor
    (T P ⊗ T Q) ⊗ T U ⟶ T (pathBase (assocPath F P Q U)) :=
  letI := A.day.derivedTensor
  ((A.ext P Q).hom ▷ T U) ≫ (A.ext _ _).hom ≫ A.day.e.functor.map (M.arrow (assocLeft F P Q U))

def rhsIso (P Q U : Base B) :
    letI := A.day.derivedTensor
    (T P ⊗ T Q) ⊗ T U ≅ T (box F P (box F Q U)) :=
  letI := A.day.derivedTensor
  (α_ _ _ _) ≪≫ (Iso.refl (T P) ⊗ᵢ A.ext Q U) ≪≫ A.ext _ _

def compare (P Q U : Base B) :
    M.T (box F P (box F Q U)) ⟶ M.T (pathBase (assocPath F P Q U)) :=
  A.day.e.functor.preimage ((rhsIso A P Q U).inv ≫ lhs A P Q U)

variable (F M) (w : M.Invariance)
abbrev model := (construction F M w).toBinaryModel w
/-- A presentation up to homotopy allows the given classifying map to have
unbounded image even when another representative is in one chart. -/
def Deformable (P : Base B) : Prop :=
  ∃ (g : C(P.X,B.Space)) (r : ℕ), P.f.Homotopic g ∧ Presented (B := B) ⟨P.X,g⟩ r

def stages (E : Exhaustion B) (P Q U : Base B) : Tower (box F P (box F Q U)) :=
  Tower.product F (tower E P) (Tower.product F (tower E Q) (tower E U))

open HomotopicalAlgebra OrthogonalComparison OrthogonalSpec ConvolutionSpec

abbrev towerModel (P Q U : Base B) :=
  Reedy.model M (stages F (construction F M w).exhaustion P Q U)


structure StageData (P Q U : Base B) where
  Y : Sp.{0}
  fib : letI := (construction F M w).day.mc; IsFibrant Y
  j : (resolved M (construction F M w).day (pathBase (assocPath F P Q U))).C ⟶ Y
  cof : letI := (construction F M w).day.mc; Cofibration j
  weak : orthWeak j
  J : letI := (construction F M w).day.mc; PathObject Y
  good : letI := (construction F M w).day.mc; J.IsGood
  f : (towerModel F M w P Q U).cone.pt ⟶ Y
  g : (towerModel F M w P Q U).cone.pt ⟶ Y
  hf : orthQ.map f = (resolved M (construction F M w).day (box F P (box F Q U))).iso.hom ≫
    (construction F M w).day.e.functor.map (compare (model F M w) P Q U) ≫
    (resolved M (construction F M w).day (pathBase (assocPath F P Q U))).iso.inv ≫ orthQ.map j
  hg : orthQ.map g = (resolved M (construction F M w).day (box F P (box F Q U))).iso.hom ≫
    (construction F M w).day.e.functor.map (M.arrow (assocRight F P Q U)) ≫
    (resolved M (construction F M w).day (pathBase (assocPath F P Q U))).iso.inv ≫ orthQ.map j

abbrev StageData.paths {F M w} (s : StageData F M w P Q U) (i : Index) :=
  letI := (construction F M w).day.mc
  let X := towerModel F M w P Q U
  let k := (Reedy.project X.diagram).app i ≫ X.cone.ι.app i
  s.J.RightHomotopy (k ≫ s.f) (k ≫ s.g)

def existenceSpec : Prop :=
  ∀ {B : BU} (F : BottSystem B) (M : Realization B) (w : M.Invariance) (P Q U : Base B),
    ∃ s : StageData F M w P Q U, ∀ i, Nonempty (s.paths i)

def faceSpec : Prop :=
  ∀ {B : BU} {F : BottSystem B} {M : Realization B} {w : M.Invariance}
    {P Q U : Base B} (s : StageData F M w P Q U),
    orthQ.map s.f = orthQ.map s.g ↔
    let A := model F M w
    letI := A.day.derivedTensor
    ((A.ext P Q).hom ▷ Tobj M A.day U) ≫ (A.ext _ _).hom ≫
        A.day.e.functor.map (M.arrow (assocLeft F P Q U)) =
      (α_ _ _ _).hom ≫ (Tobj M A.day P ◁ (A.ext Q U).hom) ≫ (A.ext _ _).hom ≫
        A.day.e.functor.map (M.arrow (assocRight F P Q U))

def restrictionSpec : Prop :=
  ∀ {B : BU} (F : BottSystem B) (M : Realization B) (w : M.Invariance)
    (E : Exhaustion B) (P Q U : Base B) (i : Index),
    M.arrow ((stages F E P Q U).incl i) ≫ compare (model F M w) P Q U =
    M.arrow ((stages F E P Q U).incl i) ≫ M.arrow (assocRight F P Q U)

def comparisonSpec : Prop :=
  ∀ {B : BU} {F : BottSystem B} {M : Realization B} (A : BinaryModel F M) (P Q U : Base B),
    letI := A.day.derivedTensor
    compare A P Q U = M.arrow (assocRight F P Q U) ↔
      ((A.ext P Q).hom ▷ Tobj M A.day U) ≫ (A.ext _ _).hom ≫ A.day.e.functor.map (M.arrow (assocLeft F P Q U)) =
      (α_ _ _ _).hom ≫ (Tobj M A.day P ◁ (A.ext Q U).hom) ≫ (A.ext _ _).hom ≫
        A.day.e.functor.map (M.arrow (assocRight F P Q U))

def naturalSpec : Prop :=
  ∀ {B : BU} {F : BottSystem B} {M : Realization B} (A : BinaryModel F M)
    {P Q U P' Q' U' : Base B} (a : Over P P') (b : Over Q Q') (c : Over U U'),
    M.arrow (boxMap F a (boxMap F b c)) ≫ compare A P' Q' U' =
      compare A P Q U ≫ M.arrow (cylinderMap F a b c)
end TripleDescent
end IndexGeometry.TOP05.ThomFunctor.Exterior
