import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MCap
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace Specs.YeChenExp.MCapEnergy

open Base MImages MCap

/-- Angular parametrization of the unit circle. -/
def direction (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

def radialPoint (ρ θ : ℝ) : ℂ := (ρ : ℂ) * direction θ

/-- The principal-angle parametrization gives ordinary arclength on an arc, including
arcs crossing the principal-angle cut. The omitted cut point has arclength zero. -/
def arcAngles (I : Set ℂ) : Set ℝ := Ioo (-Real.pi) Real.pi ∩ direction ⁻¹' I

def IsClosedPositiveArc (I : Set ℂ) : Prop :=
  ∃ a b : ℝ, a < b ∧ b - a < 2 * Real.pi ∧ I = direction '' Icc a b

def IsRadialSector (E I : Set ℂ) (ρ₀ : ℝ) : Prop :=
  IsClosedPositiveArc I ∧ 0 < ρ₀ ∧ ρ₀ < 1 ∧
    ∀ ξ ∈ I, ∀ ρ ∈ Ico ρ₀ 1, (ρ : ℂ) * ξ ∈ E

def truncLog (c₁ L : ℝ) (G : ℂ → ℂ) (z : ℂ) : ℝ :=
  min L (max 0 (Real.log (c₁ / ‖G z‖)))

/-- The norm of the real Fréchet derivative equals the Euclidean gradient norm. -/
def dirichletDensity (c₁ L : ℝ) (G : ℂ → ℂ) (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (‖fderiv ℝ (truncLog c₁ L G) z‖ ^ 2)

def radialSup (c₁ L ρ₀ : ℝ) (G : ℂ → ℂ) (θ : ℝ) : ℝ≥0∞ :=
  ⨆ ρ : Ico ρ₀ 1, ENNReal.ofReal ((truncLog c₁ L G (radialPoint ρ θ)) ^ 2)

def radialConstant (ρ₀ : ℝ) : ℝ := 2 * Real.pi * ((1 - ρ₀) / ρ₀)

def CapEnergyBounds {ι : Type} (E I : Set ℂ) (ρ₀ c₁ : ℝ) (G : ι → ℂ → ℂ) : Prop :=
  ∀ L > 0,
    (∀ i, AEMeasurable (radialSup c₁ L ρ₀ (G i)) (volume.restrict (arcAngles I))) ∧
    AEMeasurable (fun θ => ∑' i, radialSup c₁ L ρ₀ (G i) θ)
      (volume.restrict (arcAngles I)) ∧
    (∑' i, ∫⁻ z in E, dirichletDensity c₁ L (G i) z ∂planeArea) ≤
      ENNReal.ofReal (2 * Real.pi * L) ∧
    (∫⁻ θ in arcAngles I, ∑' i, radialSup c₁ L ρ₀ (G i) θ) ≤
      ENNReal.ofReal (radialConstant ρ₀ * L)

def cap_has_radial_sector_type : Prop :=
  ∀ ξ₀ ∈ T, ∀ s > 0, ∃ I ρ₀,
    I ⊆ T ∩ disk ξ₀ s ∧ IsRadialSector (unitDisk ∩ disk ξ₀ s) I ρ₀

def cap_family_energy_type : Prop :=
  ∀ (ι : Type) (E I : Set ℂ) (ρ₀ c₁ : ℝ) (G : ι → ℂ → ℂ),
    IsRadialSector E I ρ₀ → 0 < c₁ →
    (∀ i, UnivalentOn E (G i)) → (∀ i z, z ∈ E → G i z ≠ 0) →
    (∀ i ξ, ξ ∈ I → c₁ ≤ ‖G i ((ρ₀ : ℂ) * ξ)‖) →
    Pairwise (fun i j => Disjoint (G i '' E) (G j '' E)) →
    Countable ι ∧ CapEnergyBounds E I ρ₀ c₁ G

def cap_single_energy_type : Prop :=
  ∀ (E I : Set ℂ) (ρ₀ : ℝ) (G : ℂ → ℂ),
    IsRadialSector E I ρ₀ → UnivalentOn E G → (∀ z ∈ E, G z ≠ 0) →
    ∃ c₁ > 0, (∀ ξ ∈ I, c₁ ≤ ‖G ((ρ₀ : ℂ) * ξ)‖) ∧
      CapEnergyBounds E I ρ₀ c₁ (fun _ : Unit => G)

/-- The effective lag classes carrying finite limits that are nonconstant on the source disk. -/
def NonconstantLags (c : ℂ) (U : Limits.FreeUltrafilter) (r : ℕ → ℝ)
    (H : SourceDiskData) : Set (Limits.Time (Limits.freeFilter U) ℕ) :=
  {t | ∃ i : ℕ → ℕ, ∃ G, Filter.Germ.ofFun i = t ∧
    IsNonconstantEffectiveSourceImageLimit c U r H i G}

/-- A common lower bound for all finite limits strictly below the terminal lag,
including the finite constant limits, on each fixed compact subset. -/
def source_cap_lower_bound_type : Prop :=
  ∀ c μ Γ U r m H G₀, HasForbiddenCap c μ Γ U r m H G₀ →
    ∀ K : Set ℂ, IsCompact K → K ⊆ unitDisk → ∃ c₁ > 0,
      ∀ (i : ℕ → ℕ) (G : ℂ → ℂ), (∀ᶠ n in Limits.freeFilter U, i n < H.q n) →
        IsSourceImageLimit c U r H i (D12Complex.sphereFinite ∘ G) →
        ∀ z ∈ K, c₁ ≤ ‖G z‖

/-- The cap estimates for any representatives of the nonconstant lag classes. -/
def source_cap_energy_type : Prop :=
  ∀ c μ Γ U r m H G₀, HasForbiddenCap c μ Γ U r m H G₀ →
    IsNonconstantEffectiveSourceImageLimit c U r H (fun _ => 0) G₀ ∧
    Countable (NonconstantLags c U r H) ∧
    ∀ ξ₀ ∈ T, ∀ s : ℝ, 0 < s → s < 1 →
      let E := unitDisk ∩ disk ξ₀ s
      (∀ i G, IsNonconstantEffectiveSourceImageLimit c U r H i G → UnivalentOn E G) →
      (∀ i j G J, IsNonconstantEffectiveSourceImageLimit c U r H i G →
        IsNonconstantEffectiveSourceImageLimit c U r H j J →
        ¬ (i =ᶠ[Limits.freeFilter U] j) → Disjoint (G '' E) (J '' E)) →
      ∀ I ρ₀, IsRadialSector E I ρ₀ →
        ∃ c₁ > 0, ∀ (i : NonconstantLags c U r H → ℕ → ℕ)
            (G : NonconstantLags c U r H → ℂ → ℂ),
          (∀ t, Filter.Germ.ofFun (i t) = t.val ∧
            IsNonconstantEffectiveSourceImageLimit c U r H (i t) (G t)) →
          (∀ t ξ, ξ ∈ I → c₁ ≤ ‖G t ((ρ₀ : ℂ) * ξ)‖) ∧
          CapEnergyBounds E I ρ₀ c₁ G

end Specs.YeChenExp.MCapEnergy
