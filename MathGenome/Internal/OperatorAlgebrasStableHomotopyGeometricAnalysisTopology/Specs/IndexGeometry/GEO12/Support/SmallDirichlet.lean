import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.InteriorLp

noncomputable section
open MeasureTheory P201Specs IndexGeometry.GEO12.InteriorLp
open scoped ENNReal
namespace IndexGeometry.GEO12.SmallDirichlet

abbrev X := Space 4
def ball : Domain 4 := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
abbrev μ := domainMeasure ball
abbrev Forces (r : ℕ) (p : ℝ≥0∞) := Fin r → P201Specs.Lp ℝ ball p
abbrev Fields (r : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] := Fin r → W ℝ ball 2 p
abbrev low := ENNReal.ofReal (4 / 3)
abbrev high := ENNReal.ofReal (3 / 2)
instance lowFact : Fact (1 ≤ low) := ⟨by unfold low; rw [ENNReal.one_le_ofReal]; norm_num⟩
instance highFact : Fact (1 ≤ high) := ⟨by unfold high; rw [ENNReal.one_le_ofReal]; norm_num⟩

variable {r : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Domain 4}

/-- Only the value has zero trace, via membership in W₀^{1,p} (order one, exponent p). -/
def ZeroTrace (u : Fields r p) : Prop :=
  ∀ k, ∃ v : P102.U4.SobolevZero ℝ ball 1 p,
    P102.U4.sobolevUnderlying v.val = P102.U4.sobolevUnderlying (u k)

abbrev d0 := P102.U4.zeroSobolevIndex 4 2
def d1 (i : Fin 4) : P102.U4.SobolevIndex 4 2 := ⟨{i}, by simp⟩
def d2 (i j : Fin 4) : P102.U4.SobolevIndex 4 2 := ⟨{i,j}, by simp⟩

/-- In orthonormal normal coordinates centered at zero, x ↦ t x.
The right side f is already scaled by t². -/
def Solves (L : System Ω r) (t : ℝ) (u : Fields r p) (f : Forces r p) : Prop :=
  ZeroTrace u ∧ ∀ k, ∀ᵐ x ∂μ,
    -(∑ i, ∑ j, (L.a i j).val (t • x) * (u k).val (d2 i j) x) +
      ∑ l, ((∑ i, (t * (L.b k l i).val (t • x)) * (u l).val (d1 i) x) +
        (t^2 * (L.c k l).val (t • x)) * (u l).val d0 x) = f k x

def InverseAt (L : System Ω r) (t C : ℝ) (S : Forces r p →L[ℝ] Fields r p) : Prop :=
  ‖S‖ ≤ C ∧ ∀ f u, Solves L t u f ↔ S f = u

def Compatible (A : Forces r low →L[ℝ] Fields r low)
    (B : Forces r high →L[ℝ] Fields r high) : Prop :=
  ∀ (f : Forces r low) (g : Forces r high), (∀ k, ⇑(f k) =ᵐ[μ] ⇑(g k)) →
    ∀ k, ⇑((A f k).val d0) =ᵐ[μ] ⇑((B g k).val d0)

def PairAt (L : System Ω r) (t C : ℝ) : Prop :=
  ∃ (A : Forces r low →L[ℝ] Fields r low) (B : Forces r high →L[ℝ] Fields r high),
    InverseAt L t C A ∧ InverseAt L t C B ∧ Compatible A B

def Normal (L : System Ω r) : Prop :=
  ∀ i j, (L.a i j).val 0 = if i = j then 1 else 0

end IndexGeometry.GEO12.SmallDirichlet

namespace Specs.IndexGeometry.GEO12.SmallDirichlet
open _root_.IndexGeometry.GEO12.SmallDirichlet
/-- Uniform for all coefficients with common local jet bounds on a fixed
coordinate neighbourhood. The radius can depend on these bounds. -/
def smallDirichlet : Prop :=
  ∀ r : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (Ω U : Domain 4), (0 : X) ∈ U → U ≤ Ω →
    ∀ M : ℝ, 0 ≤ M → ∃ ρ : ℝ, 0 < ρ ∧ Metric.closedBall (0 : X) ρ ⊆ U ∧
      ∀ L : System Ω r, Normal L → L.BoundedOn U M →
        ∀ t : ℝ, 0 < t → t ≤ ρ → PairAt L t C
end Specs.IndexGeometry.GEO12.SmallDirichlet
