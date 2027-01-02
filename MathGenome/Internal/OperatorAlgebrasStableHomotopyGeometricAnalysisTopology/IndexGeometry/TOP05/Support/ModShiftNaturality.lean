import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ModShiftNaturality
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Theories
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.EMAssembly
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.EMSphereAssembly
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Telescope

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs HomotopicalAlgebra MonoidalCategory
open JointGeometry.StableModels.SuspensionGeometry.Specs
open scoped unitInterval
universe u
namespace IndexGeometry.TOP05.ModShiftNaturality
open OrthogonalSpec OrthogonalComparison ConvolutionSpec TheoriesSpec EMAssemblySpec
open EMHomologyRigidity (sphereCW)
open EMAssembly EMSphereAssembly
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

abbrev circleFree := F₀ (sphereCW.{u} 1)

variable (P : Presentation.{u})
section
open ExactSpec (space)

def stageIso (Q : Sp.{u}) :
    letI := P.strict
    suspensionFunctor.obj (restrict Q) ≅ restrict (Q ⊗ circleFree) :=
  suspensionFunctor.mapIso (insertUnit (P.d Q _)) ≪≫
    dayIso (P.d Q (F₀ (sphereCW 0))) (P.d Q circleFree) (step 0)

lemma stage_apply (Q : Sp.{u}) (n : ℕ) (t : I) (x : Q.val.level n) :
    (stageIso P Q).hom.hom.level n (suspMk _ t x) =
      (P.d Q circleFree).p n 0 x (EnrichedSpec.gen 0 (space (sphereCW 1))
        (EMSphereAssembly.insert (step 0) t Convolution.tip)) :=
  (dayStep_apply (P.d Q (F₀ (sphereCW 0))) (P.d Q circleFree)
    (step 0) n t x Convolution.tip).trans (day_apply _ _ _ _)

def strictIso :
    letI := P.strict
    restriction ⋙ suspensionFunctor ≅ tensorRight circleFree ⋙ restriction :=
  letI := P.strict
  NatIso.ofComponents (stageIso P) (by
    intro Q R f
    apply ObjectProperty.hom_ext
    apply SpectrumMap.ext
    intro n w
    induction w using Cofiber.susInd (Q.val.level n) with
    | h t x =>
      change (stageIso P R).hom.hom.level n (suspMk _ t ((show Map Q R from f).level n x)) =
        (show Map _ _ from f ▷ circleFree).level n
          ((stageIso P Q).hom.hom.level n (suspMk _ t x))
      rw [stage_apply,stage_apply,← tensorHom_id]
      exact (P.maps f (𝟙 circleFree) n 0 x _).symm)
end

open CategoryTheory.Functor (isoWhiskerLeft isoWhiskerRight)
open IndexGeometry.TOP05.Sequential (localizeSpectrum StableHomotopyCategory)

def transport (S : StableHomotopyCategory.{u} ⥤ StableHomotopyCategory.{u}) :=
  P.comparison.inverse ⋙ S ⋙ P.comparison.functor

def orthIso (S : StableHomotopyCategory.{u} ⥤ StableHomotopyCategory.{u})
    (a : suspensionFunctor ⋙ localizeSpectrum ≅ localizeSpectrum ⋙ S) :
    letI := P.strict
    orthQ ⋙ transport P S ≅ tensorRight circleFree ⋙ orthQ := by
  letI := P.strict
  exact isoWhiskerRight P.restricts.some (S ⋙ P.comparison.functor) ≪≫
    isoWhiskerLeft restriction (isoWhiskerRight a.symm P.comparison.functor) ≪≫
    isoWhiskerRight (strictIso P) (image P) ≪≫
    isoWhiskerLeft (tensorRight circleFree) (represents P)

def descended (S : StableHomotopyCategory.{u} ⥤ StableHomotopyCategory.{u})
    (a : suspensionFunctor ⋙ localizeSpectrum ≅ localizeSpectrum ⋙ S) :
    letI := P.derived
    transport P S ≅ tensorLeft (orthQ.obj circleFree) := by
  letI := P.model
  letI := P.strict
  letI := P.closedCof
  letI := P.derived
  letI := P.braiding
  letI := P.descent
  letI : orthQ.{u}.IsLocalization (weakEquivalences Sp) := by
    rw [P.weak_eq]
    infer_instance
  let L := CofibrantObject.ι ⋙ orthQ.{u}
  let C : CofibrantObject Sp.{u} := ⟨circleFree, freeCof P (sphereCW 1)⟩
  let m : L ⋙ tensorRight (orthQ.obj circleFree) ≅
      CofibrantObject.ι ⋙ tensorRight circleFree ⋙ orthQ :=
    NatIso.ofComponents (fun X => Functor.Monoidal.μIso L X C)
      (fun {_ _} f => Functor.LaxMonoidal.μ_natural_left L f C)
  let T := tensorRight (orthQ.obj circleFree)
  exact Localization.liftNatIso L (weakEquivalences (CofibrantObject Sp))
    (L ⋙ transport P S) (L ⋙ T) (transport P S) T
    (isoWhiskerLeft CofibrantObject.ι (orthIso P S a) ≪≫ m.symm) ≪≫
    (BraidedCategory.tensorLeftIsoTensorRight _).symm

theorem result : ModShiftNaturalitySpec.result.{u} := by
  intro P
  letI := P.derived
  obtain ⟨e,⟨a⟩,⟨b⟩⟩ := Triangles.suspensionEquivalence.{u}
  refine ⟨orthQ.obj circleFree,⟨?_⟩⟩
  exact isoWhiskerRight b P.comparison.functor ≪≫
    isoWhiskerLeft localizeSpectrum (isoWhiskerRight P.comparison.unitIso
      (e.functor ⋙ P.comparison.functor)) ≪≫
    isoWhiskerLeft (image P) (descended P e.functor a)

end IndexGeometry.TOP05.ModShiftNaturality
