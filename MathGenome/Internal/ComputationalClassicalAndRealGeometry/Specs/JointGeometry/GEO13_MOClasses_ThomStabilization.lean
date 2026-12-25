import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOClasses_EulerCoordinates

noncomputable section

namespace JointGeometry.MOClasses.ThomStabilization.Specs

open JointGeometry.BO.Specs (UniversalModel IsStabilization)
open JointGeometry.CohomologyRing.Specs (F₂)
open JointGeometry.Homology.Specs (reducedHC)
open JointGeometry.MO.Specs (StructureMaps UsesLineStabilization thomStage)
open JointGeometry.MOClasses.Specs (base stageCohomology)
open JointGeometry.MOClasses.EulerCoordinates.Specs (Stages)
open JointGeometry.SpaceCofibers.Specs (pullback)
open JointGeometry.Spectra.Specs (BasedCW BasedSpace suspension)
open JointGeometry.UniversalBundle (BO)
open P202Specs.CupProduct (H hPullback)

/-- Pullback along the actual structure map, transported to the chosen CW
model, then desuspended by the normalized ordinary suspension comparison. -/
def transition (maps : StructureMaps) (D : JointGeometry.EM.Specs.Family.{0})
    {n : ℕ} (X : BasedCW.{0}) (hx : X.toBasedSpace = thomStage n)
    (d : ℕ) (a : stageCohomology (n + 1) d) : stageCohomology n d :=
  let a' : reducedHC F₂ (thomStage (n + 1)).space ((n : ℤ) + d + 1) :=
    cast (congrArg (fun k : ℤ => ↥(reducedHC F₂ (thomStage (n + 1)).space k))
      (by omega : ((n + 1 : ℕ) : ℤ) + (d : ℤ) = (n : ℤ) + d + 1)) a
  let b := pullback F₂ ((n : ℤ) + d + 1) (maps n) a'
  let b' : reducedHC F₂ (suspension X.toBasedSpace).space ((n : ℤ) + d + 1) :=
    cast (congrArg (fun T : BasedSpace.{0} =>
      ↥(reducedHC F₂ (suspension T).space ((n : ℤ) + d + 1))) hx.symm) b
  cast (congrArg (fun T : BasedSpace.{0} =>
    ↥(reducedHC F₂ T.space ((n : ℤ) + d))) hx)
    ((D.suspensionIso X ((n : ℤ) + d)).inv b')

/-- Stabilization commutes with the ordinary Thom coordinates of the same
universal metric bundles and their specified disk and quotient comparisons. -/
def OrdinaryTransition : Prop :=
  ∀ {B : ∀ m, UniversalModel m} (S : Stages B)
    (maps : StructureMaps), UsesLineStabilization maps →
  ∀ (s : ∀ n, C(BO n, BO (n + 1))), (∀ n, @IsStabilization n (s n)) →
  ∀ (D : JointGeometry.EM.Specs.Family.{0}) (X : ∀ n, BasedCW.{0})
    (hx : ∀ n, (X n).toBasedSpace = thomStage n)
    (n d : ℕ) (x : H F₂ (base (n + 1)) d),
    transition maps D (X n) (hx n) d (S.comparison (n + 1) d x) =
      S.comparison n d (hPullback F₂ (TopCat.ofHom (s n)) d x)

end JointGeometry.MOClasses.ThomStabilization.Specs
