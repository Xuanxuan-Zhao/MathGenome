import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OrientedThomRealization

noncomputable section
open CategoryTheory MonoidalCategory HomotopicalAlgebra JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.OrientedThomDoubleShiftSpec
open ThomSpectra OrientedBasisSpec OrientedCapLayersSpec OrientedThomRealizationSpec
open Cohomology OrthogonalSpec
open JointGeometry.Telescope.Specs hiding Presentation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

abbrev atLevel [ModelCategory C] {A Z : CofibrantObject C} (v : A ⟶ Z) (n : ℕ) :=
  (show Map _ _ from v.hom).level n

def comparison : Prop :=
  ∀ [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
    [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
    [D.Braided] (B : Presentation) (G : Grading) (W : MU B) (T : Charts B G W),
    B.coherent → ∀ (_ : StageSystem T) (i : ℕ) (_ : Expected.tailStable.{0})
    (X Z : CW.{0}) (P : OrientedBasisSpec.Free (2*i) X.val) (R : OrientedBasisSpec.Free (2*i) Z.val)
    (P' : OrientedBasisSpec.Free (2*(i+1)) (suspension (suspension X.val)))
    (R' : OrientedBasisSpec.Free (2*(i+1)) (suspension (suspension Z.val))),
    ∃ (u : D.obj P.F ≅ D.obj P'.F) (v : D.obj R.F ≅ D.obj R'.F),
      (∀ (a : BasedMap X.val Z.val) (b : P.F ⟶ R.F) (b' : P'.F ⟶ R'.F),
        (∀ x, atLevel b (2*i) (P.gen x) = R.gen (a x)) →
        (∀ x, atLevel b' (2*(i+1)) (P'.gen x) = R'.gen (suspMap (suspMap a) x)) →
        u.hom ≫ D.map b' = D.map b ≫ v.hom) ∧
      (∀ (g : BasedMap X.val (W.A.level i))
        (f : P.F ⟶ (W.g i).F) (f' : P'.F ⟶ (W.g (i+1)).F),
        (∀ x, atLevel f (2*i) (P.gen x) = point (W.g i)
          (cast (congrArg (fun Y : BasedSpace.{0} => ↥Y) (W.h i).1.symm) (g x))) →
        (∀ x, atLevel f' (2*(i+1)) (P'.gen x) = point (W.g (i+1))
          (cast (congrArg (fun Y : BasedSpace.{0} => ↥Y) (W.h (i+1)).1.symm)
            (W.maps i (suspMap (suspMap g) x)))) →
        ∀ push, Canonical W (Nat.le_succ i) push → u.hom ≫ D.map f' = D.map f ≫ push)

end IndexGeometry.TOP05.OrientedThomDoubleShiftSpec
