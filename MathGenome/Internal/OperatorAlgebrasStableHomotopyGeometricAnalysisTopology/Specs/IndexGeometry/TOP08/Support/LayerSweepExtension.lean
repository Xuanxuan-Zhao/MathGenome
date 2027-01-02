import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.LayerFramedBands
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.BandSphereIsotopy

noncomputable section
namespace IndexGeometry.TOP08.LayerSweepExtension
open JointTopology HandleData MorseData SideMorse TestSphere LayerFramedBands Set
open SmoothManifolds.ModelData

structure Stage {d q : ℕ} {R : Region.{0} d} (J : Height R) (b : ℝ)
    (U : unitInterval × Surgery.S q → R.W.X) : Prop where
  atLevel : ∀ p, U p ∈ level J.h b
  continuous : Continuous U
  inj : ∀ t, Function.Injective (fun a => U (t,a))
  tests : ∀ {n : ℕ} {s : Set (Euclidean n)} {o : s} {g : s → Surgery.S q}, ContinuousAt g o →
    (∀ f : s → unitInterval, ambient id s (fun x => (f x).val) o →
      ambient id s (fun x => (g x).val) o →
      charts R.W.smooth s (fun x => U (f x,g x)) o) ∧
    (∀ t : unitInterval, charts R.W.smooth s (fun x => U (t,g x)) o →
      ambient id s (fun x => (g x).val) o)

def extendType : Prop :=
  ∀ {d q r : ℕ} {R : Region.{0} d} {J : Height R}
    {W : Window J q (r+1)} {F : Sheet R (r+2) q} (Z : Spanning W F),
    2 ≤ q → 2 ≤ r → q+(r+1) = d → 5 ≤ d → Z.U.nextFeet.Nonempty →
    ∀ (U V : unitInterval × Surgery.S q → R.W.X)
      (hU : Stage J Z.U.c U) (hV : Stage J Z.U.c V),
      (∀ s, U (1,s) = V (0,s)) →
      ∃ I : Isotopy J Z.U.c, LayerPosition.Supported I ∅ ∧
        ∀ s, I.move (⟨U (0,s),hU.atLevel _⟩,1) = ⟨V (1,s),hV.atLevel _⟩

end IndexGeometry.TOP08.LayerSweepExtension
