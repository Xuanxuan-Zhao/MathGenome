import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Base
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Measure.NullMeasurable

noncomputable section

open MeasureTheory

namespace Specs.YeChenExp.CLiftDef

universe u

abbrev CLiftChart_type := ℝ → Set ℂ → (ℂ → ℂ) → ℂ → Type

/-- A lift chart at (x) for the label map (G) with domain (U).
Only values in the chart domain are constrained by the lift equation. -/
structure CLiftChart (M : ℝ) (U : Set ℂ) (G : ℂ → ℂ) (x : ℂ) where
  θ : ℝ
  δ : ℝ
  δ_pos : 0 < δ
  domain : Set ℂ
  J : ℂ → ℂ
  segment_subset : Complex.ofReal '' Set.Icc (1 : ℝ) M ⊆ domain
  univalent : Base.UnivalentOn domain J
  mapsTo : Set.MapsTo J domain U
  at_one : J 1 = x
  lift_eq : ∀ V ∈ domain, G (J V) = Complex.exp (Complex.I * (θ : ℂ) - (δ : ℂ) * V)

abbrev CLiftChart_value : CLiftChart_type := CLiftChart

abbrev CLiftData_type := ℝ → (L : Type u) → [Countable L] → Type u

/-- The input data of Proposition 5.3. A countable discrete labeling is
measurable on (A) when its fibers are Lebesgue measurable in the plane. -/
structure CLiftData (M : ℝ) (L : Type u) [Countable L] where
  one_lt : 1 < M
  A : Set ℂ
  measurable_A : NullMeasurableSet A Base.planeArea
  label : A → L
  measurable_fiber : ∀ l : L,
    NullMeasurableSet {x : ℂ | ∃ hx : x ∈ A, label ⟨x, hx⟩ = l} Base.planeArea
  U : L → Set ℂ
  G : L → ℂ → ℂ
  holomorphic : ∀ l : L, D12Complex.HolomorphicOn (U l) (G l)
  into_disk : ∀ l : L, Set.MapsTo (G l) (U l) Base.unitDisk
  input_mem : ∀ x : A, (x : ℂ) ∈ U (label x)
  chart : ∀ x : A, CLiftChart M (U (label x)) (G (label x)) x

abbrev CLiftData_value : CLiftData_type := fun M L [_] => CLiftData M L

abbrev endpoint_type :=
  ∀ {M : ℝ} {L : Type u} [Countable L] (d : CLiftData M L), d.A → ℂ

/-- The endpoint `Ψ(x) = Jₓ(M)` of the lift. -/
def endpoint : endpoint_type := fun {M} {_} [_] d x => (d.chart x).J (M : ℂ)

def entry_eq_type : Prop :=
  ∀ {M : ℝ} {L : Type u} [Countable L] (d : CLiftData M L) (x : d.A),
    d.G (d.label x) x =
      Complex.exp (Complex.I * ((d.chart x).θ : ℂ) - ((d.chart x).δ : ℂ))

end Specs.YeChenExp.CLiftDef
