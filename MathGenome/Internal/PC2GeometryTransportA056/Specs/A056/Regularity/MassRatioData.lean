import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.FirstVariationData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.DensityData
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology

namespace A056.Varifold
variable {N m : ℕ} {U : Set (E N)} (V : Varifold U m)

/-- Weight viewed on the ambient Euclidean space by extension by zero. -/
def ambientWeight : Measure (E N) := V.weight.map Subtype.val

/-- Interior range for the chapter 7 radial formulas. -/

def admissibleRadius (_V : Varifold U m) (a : E N) (r : ℝ) : Prop :=
  1 ≤ m ∧ a ∈ U ∧ 0 < r ∧ Metric.closedBall a r ⊆ U

/-- F, using open balls even at jump radii. -/
def ballMass (a : E N) (r : ℝ) : ℝ≥0∞ := V.ambientWeight (Metric.ball a r)

/-- Unnormalized f. Use toReal on the interior range for real BV formulas. -/
def massRatio (a : E N) (r : ℝ) : ℝ≥0∞ :=
  V.ballMass a r / ENNReal.ofReal r ^ m

def theta (a : E N) : ℝ≥0∞ := density m V.ambientWeight a

def HasTheta (a : E N) (c : ℝ≥0∞) : Prop := hasDensity m V.ambientWeight a c

def densityExists (a : E N) : Prop := ∃ c, V.HasTheta a c

/-- Borel representative wherever the ordinary limit exists. -/
def lowerTheta (a : E N) : ℝ≥0∞ :=
  liminf (densityRatio m V.ambientWeight a) (𝓝[>] (0 : ℝ))

def rescaleDiffeo (V : Varifold U m) (a : E N) (r : ℝ) (hr : 0 < r) :
    C1Diffeomorphism U (η a r '' U) := by
  let g : E N → E N := fun y => r • y + a
  have h₁ : Function.LeftInverse g (η a r) := fun x => by
    simp [g, η, smul_inv_smul₀ hr.ne']
  have h₂ : Function.RightInverse g (η a r) := fun y => by
    simp [g, η, inv_smul_smul₀ hr.ne']
  have hg : ContDiff ℝ 1 g := (contDiff_id.const_smul r).add contDiff_const
  have he : η a r '' U = g ⁻¹' U := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact show g (η a r x) ∈ U from (h₁ x).symm ▸ hx
    · exact fun hy => ⟨g y, hy, h₂ y⟩
  exact ⟨(η a r, g), V.property.1, he.symm ▸ V.property.1.preimage hg.continuous,
    Set.mapsTo_image _ _, fun y hy => show y ∈ g ⁻¹' U from he ▸ hy, ⟨fun x _ => h₁ x, fun y _ => h₂ y⟩,
    ((contDiff_id.sub contDiff_const).const_smul r⁻¹).contDiffOn, hg.contDiffOn⟩

/-- Underlying bundle measure on the expanding domain, as in Varifold.push. -/
def rescale (a : E N) (r : ℝ) (hr : 0 < r) : Measure (GrassmannBundle (η a r '' U) m) :=
  V.push (V.rescaleDiffeo a r hr)

end A056.Varifold

namespace A056.MassRatioDataSpec
def ambientWeightType := ∀ {N m : ℕ} {U : Set (E N)}, Varifold U m → Measure (E N)
def ambientWeightValue : ambientWeightType := @Varifold.ambientWeight

def admissibleRadiusType := ∀ {N m : ℕ} {U : Set (E N)}, Varifold U m → E N → ℝ → Prop
def admissibleRadiusValue : admissibleRadiusType := @Varifold.admissibleRadius

def ballMassType := ∀ {N m : ℕ} {U : Set (E N)}, Varifold U m → E N → ℝ → ℝ≥0∞
def ballMassValue : ballMassType := @Varifold.ballMass

def massRatioType := ∀ {N m : ℕ} {U : Set (E N)}, Varifold U m → E N → ℝ → ℝ≥0∞
def massRatioValue : massRatioType := @Varifold.massRatio

def thetaType := ∀ {N m : ℕ} {U : Set (E N)}, Varifold U m → E N → ℝ≥0∞
def thetaValue : thetaType := @Varifold.theta

def HasThetaType := ∀ {N m : ℕ} {U : Set (E N)}, Varifold U m → E N → ℝ≥0∞ → Prop
def HasThetaValue : HasThetaType := @Varifold.HasTheta

def densityExistsType := ∀ {N m : ℕ} {U : Set (E N)}, Varifold U m → E N → Prop
def densityExistsValue : densityExistsType := @Varifold.densityExists

def lowerThetaType := ∀ {N m : ℕ} {U : Set (E N)}, Varifold U m → E N → ℝ≥0∞
def lowerThetaValue : lowerThetaType := @Varifold.lowerTheta

def rescaleDiffeoType := ∀ {N m : ℕ} {U : Set (E N)}, Varifold U m → ∀ (a : E N) (r : ℝ), 0 < r → C1Diffeomorphism U (η a r '' U)
def rescaleDiffeoValue : rescaleDiffeoType := @Varifold.rescaleDiffeo

def rescaleType := ∀ {N m : ℕ} {U : Set (E N)}, Varifold U m → ∀ (a : E N) (r : ℝ), 0 < r → Measure (GrassmannBundle (η a r '' U) m)
def rescaleValue : rescaleType := @Varifold.rescale

def measurable_lowerTheta : Prop := ∀ {N m : ℕ} {U : Set (E N)} (V : Varifold U m),
  Measurable V.lowerTheta

def theta_eq_lowerTheta : Prop := ∀ {N m : ℕ} {U : Set (E N)} (V : Varifold U m),
  ∀ a, V.densityExists a → V.theta a = V.lowerTheta a

def densityRatio_massRatio : Prop := ∀ {N m : ℕ} {U : Set (E N)} (V : Varifold U m),
  ∀ (a : E N) (r : ℝ), 0 < r →
    densityRatio m V.ambientWeight a r = V.massRatio a r / ω m

def rescale_weight : Prop := ∀ {N m : ℕ} {U : Set (E N)} (V : Varifold U m),
  ∀ (a : E N) (r : ℝ) (hr : 0 < r),
    (V.rescale a r hr).map (fun z => z.1.val) = blowUp m V.ambientWeight a r

end A056.MassRatioDataSpec
