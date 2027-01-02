import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result1_11

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs JointGeometry.StableModels.Specs
namespace IndexGeometry.TOP05.ModSuspensionTest
open IndexGeometry.TOP05.Sequential TheoriesSpec Cohomology ExactSpec OrthogonalSpec EMRepresentSpec OrdinarySpectrumSpec
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def statement : Prop :=
  ∀ (ι : Family.{u}), Represents ι → SuspensionLaw ι →
  ∀ (P : Presentation.{u}) (A : Type u) [AddCommGroup A]
    (h : IsSpectrum (LinearizeSpec.HB A))
    (cells : ∀ i, Nonempty (Spaces.basedCells (K A i)))
    (s : ∀ X : CW.{u}, IsObject (suspension X.val)),
  let R := restrict ⟨LinearizeSpec.HB A,h⟩
  let I := localizeSpectrum ⋙ P.comparison.functor
  let B := fun X : CW.{u} => I.obj (suspensionSpectrumOf (space X))
  let M := fun (n : ℕ) (X : CW.{u}) => B X ⟶ I.obj (levelShift n R)
  ∃ e : ∀ (n : ℕ) (X : CW.{u}), M n X ≃ H X.val A n,
    (∀ (n : ℕ) (X : CW.{u}) (f : BasedMap X.val (K A n)),
      e n X (P.comparison.functor.map (extend X n R f)) = ev ι f) ∧
    ∀ k l : ℕ,
      let X : CW.{u} := ⟨K A k,h.convenient k,cells k⟩
      let Y : CW.{u} := ⟨K A (k+1),h.convenient _,cells _⟩
      let Z := Susp X (s X)
      ∀ (a : M l X) (b : M (l+1) Y),
        Suspended (e l X a) (pullH (sigma A h k) A (l+1) (e (l+1) Y b)) ↔
          ∃ f : BasedMap X.val (K A l),
            a = P.comparison.functor.map (extend X l R f) ∧
            P.comparison.functor.map (ExactSpec.induced (X := Z) (Y := Y) (sigma A h k)) ≫ b =
              P.comparison.functor.map
                (extend Z (l+1) R ((sigma A h l).comp (suspMap f)))

end IndexGeometry.TOP05.ModSuspensionTest
