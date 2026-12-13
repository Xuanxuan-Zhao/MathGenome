import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.NewtonCells
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.TRO01
import Mathlib.RingTheory.AdjoinRoot

noncomputable section
namespace GeoVolumeTwo.Plane
open Toric Trop Newton Polynomial Filter Topology
universe u

/-- Transverse equation in the first character of a unimodular coordinate system. -/
def transverse {k : Type u} [Field k] (g : CoordLaurent k 2) (a d : M) (r : ℕ) : Prop :=
  (∃ e : M, d 0 * e 1 - d 1 * e 0 = 1) ∧
  ∃ p : k[X], g = chi k a * aeval (chi k d) p ∧
    p.coeff 0 ≠ 0 ∧ p.natDegree = r ∧ 0 ∉ p.roots ∧ p.roots.card = r ∧
    Module.finrank k (k[X] ⧸ Ideal.span {p}) = r

variable {K : Type u} [Field K] (v : RealVal K) (f : CoordLaurent K 2)

/-- All choices of point, lift and normalizing term on the marked open cell. -/
def multiplicity (w : P) (a d : M) (r : ℕ) : Prop :=
  (∃ x : Fin 2 → Kˣ, active v f (vector v x) = active v f w) ∧
  ∀ x : Fin 2 → Kˣ, active v f (vector v x) = active v f w →
    (∃ m, leastCoeff v (rescale x f) m) ∧
    ∀ m (h : leastCoeff v (rescale x f) m), transverse (initialForm v x f m h) a d r

def edges : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] (v : RealVal K),
    (∃ x : Kˣ, unitValue v x ≠ 0) → ∀ f : CoordLaurent K 2, f ≠ 0 →
    closure (vector v '' {x : Fin 2 → Kˣ | Toric.eval K x f = 0}) = tieLocus v f ∧
    (¬ (f.coeff.support : Set M).Nontrivial → tieLocus v f = ∅) ∧
    (∀ d : P, d ≠ 0 → face (f.coeff.support : Set M) d = (f.coeff.support : Set M) →
      ∀ w ∈ tieLocus v f, dual v f w = {z | z-w ∈ spanLine d}) ∧
    ∀ w ∈ tieLocus v f, flat (active v f w) →
      (∃ a b, ends (active v f w) a b) ∧
      ∀ a b, ends (active v f w) a b →
        ∃ (r : ℕ) (d : M), 0 < r ∧ primitive d ∧ primitive (rot d) ∧
          b-a = r • d ∧ multiplicity v f w a d r ∧
          (∀ z ∈ dual v f w, z-w ∈ spanLine (pt (rot d))) ∧
          (∀ n ∈ ({rot d, -rot d} : Set M), primitive n ∧
            ∀ᶠ t : ℝ in 𝓝[>] 0, active v f (w + t • pt n) = active v f w ∧
              multiplicity v f (w + t • pt n) a d r) ∧
          r • rot d + r • (-rot d) = 0

/-- Index incident edges by the starting corners of directed polygon sides. -/
def balancing : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] (v : RealVal K),
    (∃ x : Kˣ, unitValue v x ≠ 0) → ∀ f : CoordLaurent K 2, f ≠ 0 →
    ∀ w : P, ¬ flat (active v f w) →
      ∃ (C : Finset M) (next : M → M) (r : M → ℕ) (d : M → M),
        (∀ a, a ∈ C ↔ corner (active v f w) a) ∧
        (∀ a b, side (active v f w) a b ↔ a ∈ C ∧ next a = b) ∧
        (∀ a ∈ C, 0 < r a ∧ primitive (d a) ∧ primitive (rot (d a)) ∧
          next a - a = r a • d a ∧
          ∀ᶠ t : ℝ in 𝓝[>] 0, ends (active v f (w + t • pt (rot (d a)))) a (next a) ∧
            multiplicity v f (w + t • pt (rot (d a))) a (d a) (r a)) ∧
        ∑ a ∈ C, r a • rot (d a) = 0
end GeoVolumeTwo.Plane
