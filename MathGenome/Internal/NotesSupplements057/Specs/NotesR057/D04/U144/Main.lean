import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D04.U144.Rulings
import MathGenome.Internal.MultivariableAnalysis.Specs.D04.C12.DiskHemisphereAndBoxSigns

open Real Filter Topology
open Specs.D04.C10.RuledAreas
open Specs.D04.C10.RuledAreas.Model
open Specs.D04.C10.AreaIntegral.Model
open Specs.D04.C12.DiskHemisphereAndBoxSigns.Model (disk)
open Specs.D04.C14.EmbeddedManifoldCharts.Model

namespace Specs.NotesR057.D04.U144

/-- R057-D04-144. The angular parameter degenerates at every height.
The positive-height ruling obstruction and the zero-height image are distinct claims. -/
def coneTipType : Prop :=
  cone_apexType ∧ coneRulingsType ∧
  ∀ R : ℝ, 0 < R →
    let D := rectangle 0 (2 * π) 0 1
    cone R 0 '' D = disk R ∧
    IsEmbeddedManifold 1 2 (cone R 0 '' D) ∧
    AreaIntegrable D (cone R 0) (fun _ => 1) ∧
    parametrizedArea D (cone R 0) = π * R^2 ∧
    Tendsto (fun δ => parametrizedArea (coneTruncation δ) (cone R 0))
      (𝓝[>] (0 : ℝ)) (𝓝 (π * R^2))

end Specs.NotesR057.D04.U144
