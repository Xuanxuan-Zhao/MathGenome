import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D02_FINITE
import Mathlib.Algebra.Polynomial.Roots

noncomputable section
open Polynomial Filter Topology
namespace FourVolumes.AN05.Sheets

variable {n d : ℕ} {P : Ideal (Rn n)} {b : ProjectionBase P d}

def base (b : ProjectionBase P d) (x : Cn n) : Cn d :=
  fun j => b.coords x (Fin.castLE b.le j)

abbrev Trans (n d : ℕ) := {i : Fin n // d ≤ i.val}

def tube (b : ProjectionBase P d) (r : Trans n d → ℝ) : Set (Cn n) :=
  {x | ∀ i : Trans n d, ‖b.coords x i.val‖ < r i}

def form (b : ProjectionBase P d) (c : Fin n → ℂ) (x : Cn n) : ℂ :=
  ∑ i, if d ≤ i.val then c i * b.coords x i else 0

def rep (f : Rn d) : Cn d → ℂ := f.property.choose

def family (p : (Rn d)[X]) (z : Cn d) : ℂ[X] :=
  ∑ j ∈ Finset.range (p.natDegree + 1), C (rep (p.coeff j) z) * X ^ j

def locus {k : ℕ} (g : Fin k → Cn n → ℂ) : Set (Cn n) :=
  {x | ∀ l, g l x = 0}

def Adapted (a : ProjectionData b) (c : Fin n → ℂ) {k : ℕ}
    (g : Fin k → Cn n → ℂ) (r : Trans n d → ℝ) (s : Polyradius d) : Prop :=
  let D := polydisc 0 s
  let U := base b ⁻¹' D ∩ tube b r
  let X₀ := U ∩ locus g
  let δ := rep (projectionDelta a.Q)
  let fiber := fun z => X₀ ∩ base b ⁻¹' {z}
  (∀ l, HolomorphicOn (g l) U) ∧ HolomorphicOn δ D ∧
  (∀ j, HolomorphicOn (fun z => (family a.Q z).coeff j) D) ∧
  (∀ z ∈ D, (family a.Q z).Monic ∧ (family a.Q z).natDegree = a.q ∧
    (family a.Q z).discr = δ z ∧
    ∀ i : Trans n d, ∀ w : ℂ, (family (a.W i.val) z).eval w = 0 → ‖w‖ < r i / 2) ∧
  (∀ x ∈ X₀, (family a.Q (base b x)).eval (form b c x) = 0 ∧
    ∀ i : Trans n d, (family (a.W i.val) (base b x)).eval (b.coords x i.val) = 0 ∧
      δ (base b x) * b.coords x i.val = (family (a.B i) (base b x)).eval (form b c x)) ∧
  (∀ K ⊆ D, IsCompact K → IsCompact (X₀ ∩ base b ⁻¹' K)) ∧
  (∀ z ∈ D, (fiber z).Finite) ∧ fiber 0 = {0} ∧
  ∀ z ∈ D, δ z ≠ 0 →
    Set.BijOn (form b c) (fiber z) {t | (family a.Q z).eval t = 0} ∧
    ∃ V : Set (Cn d), z ∈ V ∧ V ⊆ {y | y ∈ D ∧ δ y ≠ 0} ∧
      ∃ f : Fin a.q → Cn d → Cn n, (∀ j, HolomorphicMapOn (f j) V) ∧
        ∀ y ∈ V, Function.Injective (fun j => f j y) ∧ Set.range (fun j => f j y) = fiber y

end FourVolumes.AN05.Sheets

namespace FourVolumes.AN05.Expected
open Sheets
def ordinarySheets : Prop :=
  ∀ {n d : ℕ} {P : Ideal (Rn n)} {b : ProjectionBase P d} (a : ProjectionData b)
    (c : Fin n → ℂ) (t : Rn n), Ideal.Quotient.mk P t = a.theta →
    t.val = (form b c : Germ (𝓝 (0 : Cn n)) ℂ) →
    ∀ {k : ℕ} (G : Fin k → Rn n) (g : Fin k → Cn n → ℂ),
      Ideal.span (Set.range G) = P →
      (∀ l, (G l).val = (g l : Germ (𝓝 (0 : Cn n)) ℂ)) →
      (d = 0 → a.q = 1 ∧ projectionDelta a.Q = 1) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ r : Trans n d → ℝ, (∀ i, 0 < r i ∧ r i < ε) →
        ∃ η : ℝ, 0 < η ∧ ∀ s : Polyradius d, (∀ j, s.val j < η) → Adapted a c g r s

/-- With the zero ideal the projection keeps the entire coordinate vector. -/
def zeroIdealSheets : Prop :=
  ∀ {n d : ℕ} {P : Ideal (Rn n)} {b : ProjectionBase P d} (a : ProjectionData b),
    P = ⊥ → d = n ∧ a.q = 1 ∧ projectionDelta a.Q = 1
end FourVolumes.AN05.Expected
