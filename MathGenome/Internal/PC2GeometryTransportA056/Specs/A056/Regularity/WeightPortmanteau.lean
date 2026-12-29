import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.VarifoldData

noncomputable section
open MeasureTheory Filter Topology Metric
open scoped ENNReal
namespace A056.WeightPortmanteauSpec

/-- Measures on expanding domains are viewed on U by extension by zero
after intersecting with U. Only their behavior on eventual compact pieces matters. -/
def conclusions {N m : ℕ} {U : Set (E N)}
    (v : ℕ → Measure (GrassmannBundle U m)) (V : Varifold U m) : Prop :=
  VaguelyConverges atTop (fun i => (v i).map Prod.fst) V.weight ∧
  (∀ O : Set U, IsOpen O → V.weight O ≤ liminf (fun i => (v i).map Prod.fst O) atTop) ∧
  (∀ K : Set U, IsCompact K → limsup (fun i => (v i).map Prod.fst K) atTop ≤ V.weight K) ∧
  ∀ (x : U) (y : ℕ → U) (r : ℝ), Tendsto y atTop (𝓝 x) → 0 < r →
    closedBall x.val r ⊆ U → V.weight (sphere x r) = 0 →
    Tendsto (fun i => (v i).map Prod.fst (ball (y i) r)) atTop (𝓝 (V.weight (ball x r))) ∧
    ∀ f : GrassmannBundle U m → ℝ, Continuous f →
      Tendsto (fun i => ∫ z in Prod.fst ⁻¹' ball (y i) r, f z ∂v i) atTop
        (𝓝 (∫ z in Prod.fst ⁻¹' ball x r, f z ∂V.val))

def expanding : Prop :=
  ∀ {N m : ℕ} {U : Set (E N)} (v : ℕ → Measure (GrassmannBundle U m))
    (V : Varifold U m) (D : ℕ → Set U),
    (∀ K : Set U, IsCompact K → ∀ᶠ i in atTop, K ⊆ D i) →
    (∀ i (K : Set U), IsCompact K → K ⊆ D i → v i (Prod.fst ⁻¹' K) < ∞) →
    VaguelyConverges atTop v V.val → conclusions v V

def fixed : Prop :=
  ∀ {N m : ℕ} {U : Set (E N)} (v : ℕ → Varifold U m) (V : Varifold U m),
    Varifold.WeaklyConverges atTop v V → conclusions (fun i => (v i).val) V

/-- Push into the ambient bundle and pull back to the limiting open domain.
This allows the approximating domains to extend beyond U. -/
def varying : Prop :=
  ∀ {N m : ℕ} {U : Set (E N)} (W : ℕ → Set (E N))
    (v : ∀ i, Varifold (W i) m) (V : Varifold U m),
    (∀ K : Set (E N), IsCompact K → K ⊆ U → ∀ᶠ i in atTop, K ⊆ W i) →
    let w : ℕ → Measure (GrassmannBundle U m) := fun i =>
      ((v i).val.map (Prod.map Subtype.val id)).comap (Prod.map Subtype.val id)
    VaguelyConverges atTop w V.val → conclusions w V

end A056.WeightPortmanteauSpec
