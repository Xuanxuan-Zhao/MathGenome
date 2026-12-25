import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOClasses

noncomputable section

open CategoryTheory
open JointGeometry.Spectra.Specs
open JointGeometry.MO.Specs
open JointGeometry.Homology.Specs (reducedHC)
open JointGeometry.CohomologyRing.Specs (F₂)
open JointGeometry.SpaceCofibers.Specs (pullback)
open JointGeometry.StableExact.Specs (Cohomology)
open JointGeometry.Telescope.Specs (approximation step tailInclusion)

namespace JointGeometry.MOClasses.SpectrumTransition.Specs

open JointGeometry.MOClasses.Specs

/-- The ordinary transition is pullback along the actual structure map,
followed by the inverse of the normalized suspension isomorphism. -/
def ordinaryTransition (maps : StructureMaps) (D : EM.Specs.Family.{0})
    (X : ℕ → BasedCW.{0}) (hx : ∀ n, (X n).toBasedSpace = thomStage n)
    (n : ℕ) (d : ℤ) (v : stageCohomology (n + 1) d) : stageCohomology n d :=
  let k := (n : ℤ) + d
  let f : BasedMap (suspension (X n).toBasedSpace) (thomStage (n + 1)) :=
    hx n ▸ maps n
  let w : reducedHC F₂ (thomStage (n + 1)).space (k + 1) :=
    cast (congrArg (fun j : ℤ => ↥(reducedHC F₂ (thomStage (n + 1)).space j))
      (show ((n + 1 : ℕ) : ℤ) + d = k + 1 by
        dsimp [k]
        omega)) v
  cast (congrArg (fun T : BasedSpace.{0} => ↥(reducedHC F₂ T.space k)) (hx n))
    ((D.suspensionIso (X n) k).inv (pullback F₂ (k + 1) f w))

namespace Expected

def transitionComparison : Prop :=
  ∀ (maps : StructureMaps) (hc : convenientStages (thomSpectrum maps))
    (X : ℕ → BasedCW.{0}) (hx : ∀ n, (X n).toBasedSpace = thomStage n),
    let E := stableThomSpectrum maps hc
    ∃ (D : EM.Specs.Family.{0}) (S : EM.Specs.ShiftModel.{0}) (c : EM.Specs.Comparison D)
      (P : Preadditive (stableCategory.{0})),
      letI := P
      ∃ b : ∀ n q, Cohomology (approximation E n) (EM.Specs.spectrum D) q ≃
          stageCohomology n q,
        EM.Specs.IsOrdinaryComparison D c ∧
        EM.Specs.IsAdditiveComparison D c ∧
        IsStageComparison E D S c b ∧
        (∀ n q x y, b n q (x + y) = b n q x + b n q y) ∧
        ∀ (h : ∀ n, convenientStableEquivalence (tailInclusion E n)) n (d : ℕ)
          (v : stageCohomology (n + 1) d),
          b n d (step E n h ≫ (b (n + 1) d).symm v) =
            ordinaryTransition maps D X hx n d v

end Expected
end JointGeometry.MOClasses.SpectrumTransition.Specs
