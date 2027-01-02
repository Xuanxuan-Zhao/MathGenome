import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ModSuspensionTest
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_11
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.EMRepresentNormalization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.EMRepresentLetters
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.EMCellComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Linearize
noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs JointGeometry.StableModels.Specs
namespace IndexGeometry.TOP05.ModSuspensionTest
open IndexGeometry.TOP05.Sequential TheoriesSpec Cohomology ExactSpec OrthogonalSpec EMRepresentSpec OrdinarySpectrumSpec
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem result : statement.{u} := by
  intro ι hr hs P A inst h cells s R I B M
  let F := P.comparison.functor
  let pr := Triangles.additive.{u}.choose
  obtain ⟨c,nat,_,eval,_⟩ := OrdinarySpectrum.cohom ι hr hs A pr
  let d (n : ℕ) (X : CW.{u}) : OrdinarySpectrum.M R n X ≃ M n X :=
    P.comparison.fullyFaithfulFunctor.homEquiv
  let e (n : ℕ) (X : CW.{u}) : M n X ≃ H X.val A n :=
    (d n X).symm.trans (c n X).toEquiv
  have mapped (n : ℕ) (X : CW.{u}) (v : OrdinarySpectrum.M R n X) :
      e n X (F.map v) = c n X v := by
    change c n X ((d n X).symm (d n X v)) = _
    rw [Equiv.symm_apply_apply]
  have he (n : ℕ) (X : CW.{u}) (f : BasedMap X.val (K A n)) :
      e n X (F.map (extend X n R f)) = ev ι f :=
    (mapped n X _).trans (eval n X f)
  have natural (n : ℕ) (X Y : CW.{u}) (g : BasedMap X.val Y.val) (b : M n Y) :
      e n X (F.map (induced (X := X) (Y := Y) g) ≫ b) = pullH g A n (e n Y b) := by
    obtain ⟨v,rfl⟩ := (d n Y).surjective b
    change e n X (F.map (induced (X := X) (Y := Y) g) ≫ F.map v) = pullH g A n (e n Y (F.map v))
    rw [← F.map_comp, mapped, mapped]
    exact nat n (X := X) (Y := Y) g v
  refine ⟨e,he,?_⟩
  intro k l X Y Z a b
  have test (f : BasedMap X.val (K A l)) (ha : a = F.map (extend X l R f)) :
      Suspended (e l X a)
        (e (l+1) Z (F.map (extend Z (l+1) R ((sigma A h l).comp (suspMap f))))) := by
    rw [ha, he, he]
    exact (hs A h l).2 X.val X.property.2 f
  erw [← natural (l+1) Z Y (sigma A h k) b]
  constructor
  · intro compat
    obtain ⟨v,hv⟩ := (d l X).surjective a
    obtain ⟨f,hf⟩ := OrdinarySpectrum.onto A X l v
    have ha : a = F.map (extend X l R f) := hv.symm.trans (congrArg (d l X) hf.symm)
    exact ⟨f,ha,(e (l+1) Z).injective (EMNormalization.suspended_unique compat (test f ha))⟩
  · rintro ⟨f,ha,hb⟩
    erw [hb]
    exact test f ha

end IndexGeometry.TOP05.ModSuspensionTest
