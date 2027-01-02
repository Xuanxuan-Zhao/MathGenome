import MathGenome.Internal.LinearPDE.P201Specs.Elliptic.LocalW2p
import MathGenome.Internal.LinearPDE.P201Specs.Common.Cutoff

noncomputable section
open MeasureTheory Set P201Specs P201Specs.Elliptic.LocalW2p
open scoped ENNReal ContDiff
namespace IndexGeometry.GEO12.InteriorLp

/-- Real components in local coordinates. The principal matrix acts identically
on every component. Lower order terms can mix all components. -/
structure System {n : ℕ} (Ω : Domain n) (r : ℕ) where
  a : Fin n → Fin n → SmoothCoefficient ℝ Ω
  b : Fin r → Fin r → Fin n → SmoothCoefficient ℝ Ω
  c : Fin r → Fin r → SmoothCoefficient ℝ Ω

variable {n r : ℕ} {Ω : Domain n}

def System.apply (L : System Ω r) (u : Fin r → Distribution ℝ Ω) (k : Fin r) :
    Distribution ℝ Ω :=
  -(∑ i, ∑ j, distributionMultiply (L.a i j) (distributionDerivative {i,j} (u k))) +
    ∑ l, ((∑ i, distributionMultiply (L.b k l i) (distributionDerivative {i} (u l))) +
      distributionMultiply (L.c k l) (u l))

def System.EllipticOn (L : System Ω r) (U : Domain n) (lam : ℝ) : Prop :=
  ∀ x ∈ (U : Set (Space n)), ∀ ξ : Fin n → ℝ,
    lam * (∑ i, ξ i ^ 2) ≤ ∑ i, ∑ j, (L.a i j).val x * ξ i * ξ j

def JetBound (U : Domain n) (B : ℝ) (g : SmoothCoefficient ℝ Ω) : Prop :=
  ∀ x ∈ (U : Set (Space n)), ∀ m : ℕ, m ≤ 2 → ‖iteratedFDeriv ℝ m g.val x‖ ≤ B

def System.BoundedOn (L : System Ω r) (U : Domain n) (B : ℝ) : Prop :=
  (∀ i j, JetBound U B (L.a i j)) ∧ (∀ k l i, JetBound U B (L.b k l i)) ∧
    ∀ k l, JetBound U B (L.c k l)

abbrev Data (n r : ℕ) := Fin r → Space n → ℝ

def Estimate (V U : Domain n) (p : ℝ≥0∞) [Fact (1 ≤ p)] (C : ℝ) (u f : Data n r) : Prop :=
  ∃ w : Fin r → W ℝ V 2 p, (∀ k, RepresentsOn (u k) (w k)) ∧
    (∑ k, ‖w k‖) ≤ C * ∑ k, ((eLpNorm (f k) p (domainMeasure U)).toReal +
      (eLpNorm (u k) p (domainMeasure U)).toReal)

end IndexGeometry.GEO12.InteriorLp

namespace Specs.IndexGeometry.GEO12.InteriorLp
open _root_.IndexGeometry.GEO12.InteriorLp

/-- The constant works simultaneously for all systems with common ellipticity
and C² bounds on U, hence in particular along locally smoothly convergent
families with elliptic limit on a neighbourhood of the closure of U. -/
def uniformInterior : Prop :=
  ∀ (n r : ℕ), 1 ≤ n → ∀ (p : ℝ) (hp : 1 < p),
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
      simpa using ENNReal.ofReal_le_ofReal hp.le⟩
    ∀ (Ω V U : Domain n), RelativelyCompactIn V U → RelativelyCompactIn U Ω →
    ∀ lam B : ℝ, 0 < lam → 0 ≤ B →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : System Ω r), L.EllipticOn U lam → L.BoundedOn U B →
    ∀ (u f : Data n r), (∀ k, LocallyMemLp Ω (ENNReal.ofReal p) (u k)) →
      (∀ k, LocallyMemLp Ω (ENNReal.ofReal p) (f k)) →
      (∀ k, L.apply (fun l => regularDistribution Ω (u l)) k = regularDistribution Ω (f k)) →
      Estimate V U (ENNReal.ofReal p) C u f

end Specs.IndexGeometry.GEO12.InteriorLp
