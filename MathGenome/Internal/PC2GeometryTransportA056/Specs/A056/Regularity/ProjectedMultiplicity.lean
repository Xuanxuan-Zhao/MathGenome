import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D01_VARIFOLD
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.SurfaceArea

noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal CompactlySupported RealInnerProductSpace
namespace A056.Projected
variable {N m : ℕ} {U : Set (E N)}

abbrev Bundle (N m : ℕ) := E N × G N m

def ambient (W : Varifold U m) : Measure (Bundle N m) :=
  W.val.map (Prod.map Subtype.val id)

def base (P : G N m) (e : E m ≃ₗᵢ[ℝ] planeSubspace P) : E N →L[ℝ] E m :=
  e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (planeSubspace P).orthogonalProjectionOnto

def cylinder (P : G N m) (e : E m ≃ₗᵢ[ℝ] planeSubspace P)
    (K : Set (E m)) (h : ℝ) : Set (E N) :=
  {x | base P e x ∈ K ∧ ‖perpProj P x‖ < h}

def projected (P : G N m) (e : E m ≃ₗᵢ[ℝ] planeSubspace P)
    (h : ℝ) (μ : Measure (Bundle N m)) : Measure (E m) :=
  (μ.withDensity (fun z => {w : Bundle N m | ‖perpProj P w.1‖ < h}.indicator
    (fun w => ENNReal.ofReal (planeJacobian P.val w.2)) z)).map (base P e ∘ Prod.fst)

def count (P : G N m) (e : E m ≃ₗᵢ[ℝ] planeSubspace P)
    (K : Set (E m)) (h : ℝ) (M : Set (E N)) (θ : U → ℝ) : E m → ℝ≥0∞ :=
  weightedMultiplicity (M ∩ cylinder P e K h) (base P e)
    (Function.extend Subtype.val (fun x : U => ENNReal.ofReal (θ x)) 0)

def area : Prop :=
  ∀ {N m : ℕ} {U : Set (E N)}, 1 ≤ m → ∀ (W : Varifold U m)
    {M θ T}, W.Represents M θ T →
    (∀ᵐ x ∂surfaceMeasure U m M, ∃ k : ℕ, θ x = (k : ℝ)) →
    ∀ (P : G N m) (e : E m ≃ₗᵢ[ℝ] planeSubspace P) (K : Set (E m)) (h : ℝ),
    IsCompact K → 0 < h → closure (cylinder P e K h) ⊆ U →
    let f := count P e K h M θ
    AEMeasurable f volume ∧ (∫⁻ x, f x) < ∞ ∧
    (∀ᵐ x ∂volume, ∃ k : ℕ, f x = k) ∧
    (projected P e h (ambient W)).restrict K = volume.withDensity f

/-- Test against any pair of base vectors. Uniformity over Borel tests
bounded by one gives total variation convergence of each entry on K. -/
def convergence : Prop :=
  ∀ {N m : ℕ} {U : ℕ → Set (E N)}, 1 ≤ m →
    ∀ (W : ∀ i, Varifold (U i) m), (∀ i, (W i).IsIntegral) →
    (∀ K : Set (E N), IsCompact K → ∀ᶠ i in atTop, K ⊆ U i) →
    ∀ (P : G N m) (e : E m ≃ₗᵢ[ℝ] planeSubspace P) (b : ℝ), 0 ≤ b →
    VaguelyConverges atTop (fun i => ambient (W i))
      (ENNReal.ofReal b • volume.map (fun x : E m => ((e x : E N), P))) →
    ∀ h : ℝ, 0 < h →
    let ν := fun i => projected P e h (ambient (W i))
    VaguelyConverges atTop ν (ENNReal.ofReal b • volume) ∧
    ∀ K : Set (E m), IsCompact K →
    (∀ᶠ i in atTop, closure (cylinder P e K h) ⊆ U i) ∧
    (∃ C : ℝ≥0∞, C < ∞ ∧ ∀ᶠ i in atTop, ν i K ≤ C) ∧
    ∀ χ : E N → ℝ, Continuous χ → (∀ x, χ x ∈ Icc (0 : ℝ) 1) →
      (∀ x, ‖x‖ ≤ h → χ x = 1) → (∀ x, 2*h ≤ ‖x‖ → χ x = 0) →
      ∀ u v : E m, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
        ∀ g : E m → ℝ, Measurable g → (∀ x, |g x| ≤ 1) → Function.support g ⊆ K →
        |(∫ z, g (base P e z.1) * (χ (perpProj P z.1) *
          ⟪(e u : E N), z.2.val (e v)⟫) ∂ambient (W i)) -
          (∫ x, g x ∂ν i) * ⟪u, v⟫| < ε

end A056.Projected
