import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.HeatExpansion
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.FaceBasis

noncomputable section
namespace FourVolumes.EQ01.HeatEdgeExample
open Spatial.Spec Modes.Spec Triple.Spec HeatExpansion.Spec Real Filter Set
open scoped Topology
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000

def interval : Domain 1 :=
  ⟨{x | x 0 ∈ Ioo 0 π}, isOpen_Ioo.preimage (by fun_prop : Continuous fun x : Space 1 => x 0)⟩

def k (j : ℕ) : ℝ := ((j + 1 : ℕ) : ℝ)
def sine (j : ℕ) (s : ℝ) := √(2 / π) * sin (k j * s)
def ev (j : ℕ) := k j ^ 2
def amplitude (j : ℕ) : ℝ :=
  if Odd (j+1) then 2 * √(2 / π) / k j else 0
def term (j : ℕ) (t s : ℝ) : ℝ :=
  if Odd (j+1) then 4 / π * (sin (k j * s) / k j) * exp (-ev j * t) else 0
def temperature (t s : ℝ) := if t = 0 then 1 else ∑' j, term j t s

namespace Spec
def basis : Prop :=
  ∃ e : ℕ → H10 ℝ interval, IsDirichletBasis interval e ev ∧
    (∀ j, (⇑(P201.hZeroUnderlying interval (e j))) =ᵐ[domainMeasure interval]
      fun x => sine j (x 0)) ∧
    ∃ g : Lp ℝ interval 2, (⇑g =ᵐ[domainMeasure interval] fun _ => 1) ∧
      ∀ j, coefficient e g j = amplitude j

def uniform : Prop :=
  ∀ t : ℝ, 0 < t → TendstoUniformly
    (fun m s => ∑ j ∈ Finset.range m, term j t s) (temperature t) atTop

def solution : Prop :=
  ∀ T : {t : ℝ // 0 < t},
    ∃ (i : HilbertTriple ℝ (H10 ℝ interval) (Lp ℝ interval 2))
      (g : Lp ℝ interval 2) (p : EnergyPair ℝ (H10 ℝ interval) T)
      (r : ℝ → Lp ℝ interval 2),
      i.val = P201.hZeroUnderlying interval ∧
      (⇑g =ᵐ[domainMeasure interval] fun _ => 1) ∧
      IsEnergySolution i T (fun _ => stiffness ℝ interval) (fun _ => 0) g p ∧
      IsRepresentative i T p.ofLp.1 r ∧ r 0 = g ∧ Tendsto r (𝓝[>] 0) (𝓝 g) ∧
      ∀ t ∈ Icc 0 T.val, ⇑(r t) =ᵐ[domainMeasure interval] fun x => temperature t (x 0)

def corners : Prop :=
  ∀ a ∈ ({0, π} : Set ℝ), Tendsto (temperature 0) (𝓝[Ioo 0 π] a) (𝓝 1) ∧
    (∀ t : ℝ, 0 < t → temperature t a = 0) ∧
    Tendsto (fun t => temperature t a) (𝓝[>] 0) (𝓝 0)
end Spec
end FourVolumes.EQ01.HeatEdgeExample
