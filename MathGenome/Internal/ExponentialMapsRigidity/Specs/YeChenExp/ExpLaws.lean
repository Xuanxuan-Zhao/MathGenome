import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Cover
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Exp
import Mathlib.Dynamics.PeriodicPts.Defs

noncomputable section

open Set Function Filter
open scoped BigOperators Topology

namespace Specs.YeChenExp.ExpLaws

open Exp Geometry Base

def hasDerivAt_f_type : Prop :=
  ∀ c z : ℂ, HasDerivAt (f c) (f c z) z

def f_ne_zero_type : Prop :=
  ∀ {c : ℂ}, c ≠ 0 → ∀ z, f c z ≠ 0

def f_universal_cover_type : Prop :=
  ∀ {c : ℂ}, c ≠ 0 →
    PlaneHolomorphicCover univ ({0}ᶜ : Set ℂ) (f c) ∧ SimplyConnectedSpace ℂ

def f_eq_iff_type : Prop :=
  ∀ {c : ℂ}, c ≠ 0 → ∀ x y : ℂ,
    f c x = f c y ↔ ∃ k : ℤ, x = y + (k : ℂ) * (2 * Real.pi * Complex.I)

def f_deck_type : Prop :=
  ∀ {c : ℂ}, c ≠ 0 → ∀ T : ℂ ≃ₜ ℂ,
    (∀ z, f c (T z) = f c z) ↔
      ∃ k : ℤ, ∀ z, T z = z + (k : ℂ) * (2 * Real.pi * Complex.I)

def f_no_limit_infty_type : Prop :=
  ∀ {c : ℂ}, c ≠ 0 → ∀ w : Sphere,
    ¬ Tendsto (fun z : ℂ => D12Complex.sphereFinite (f c z))
      (coclosedCompact ℂ) (𝓝 w)

def f_no_continuous_extension_type : Prop :=
  ∀ {c : ℂ}, c ≠ 0 →
    ¬ ∃ F : Sphere → Sphere, ContinuousAt F (OnePoint.infty : Sphere) ∧
      ∀ z : ℂ, F (D12Complex.sphereFinite z) = D12Complex.sphereFinite (f c z)

def iterate_ne_zero_type : Prop :=
  ∀ {c : ℂ}, c ≠ 0 → ∀ {n : ℕ}, 0 < n → ∀ z : ℂ, (f c)^[n] z ≠ 0

def hasDerivAt_iterate_type : Prop :=
  ∀ (c : ℂ) (n : ℕ) (z : ℂ),
    HasDerivAt ((f c)^[n]) (∏ j ∈ Finset.range n, (f c)^[j + 1] z) z

def iterate_conformal_type : Prop :=
  ∀ {c : ℂ}, c ≠ 0 → ∀ n : ℕ, D12Complex.ConformalOn univ ((f c)^[n])

def iterate_jointly_holomorphic_type : Prop :=
  ∀ n : ℕ, Differentiable ℂ (fun q : ℂ × ℂ => (f q.1)^[n] q.2)

def multiplier_jointly_holomorphic_type : Prop :=
  ∀ n : ℕ, Differentiable ℂ (fun q : ℂ × ℂ => multiplier q.1 n q.2)

def multiplier_mul_period_type : Prop :=
  ∀ {c : ℂ} {p : ℕ} {z : ℂ}, PeriodicPoint c p z → ∀ k : ℕ,
    multiplier c (p * k) z = multiplier c p z ^ k

def least_period_cycle_type : Prop :=
  ∀ {c : ℂ} {p : ℕ} {z : ℂ}, PeriodicPoint c p z →
    let m := minimalPeriod (f c) z
    PeriodicPoint c m z ∧ m ∣ p ∧
      (Attracting c p z ↔ Attracting c m z) ∧
      (Repelling c p z ↔ Repelling c m z)

def iterate_preimage_countable_type : Prop :=
  ∀ {c : ℂ}, c ≠ 0 → ∀ (n : ℕ) {s : Set ℂ},
    s.Countable → (((f c)^[n]) ⁻¹' s).Countable

def periodic_fiber_discrete_type : Prop :=
  ∀ {c : ℂ}, c ≠ 0 → ∀ {p : ℕ}, 0 < p → IsDiscrete {z : ℂ | (f c)^[p] z = z}

def eventually_periodic_countable_type : Prop :=
  ∀ {c : ℂ}, c ≠ 0 →
    {z : ℂ | ∃ m p : ℕ, PeriodicPoint c p ((f c)^[m] z)}.Countable

def re_log_f_div_type : Prop :=
  ∀ {c : ℂ}, c ≠ 0 → ∀ z : ℂ, z.re = Real.log ‖f c z / c‖

def orbit_re_log_type : Prop :=
  ∀ {c : ℂ}, c ≠ 0 → ∀ n : ℕ,
    (a c n).re = Real.log ‖a c (n + 1) / c‖

def orbit_re_tendsto_atBot_type : Prop :=
  ∀ {c : ℂ}, c ≠ 0 → ∀ {n : ℕ → ℕ},
    Tendsto (fun j => a c (n j + 1)) atTop (𝓝 0) →
    Tendsto (fun j => (a c (n j)).re) atTop atBot

def b_pos_type : Prop :=
  ∀ {c : ℂ}, c ≠ 0 → ∀ n : ℕ, 0 < b c n

def recurs_orbit_unbounded_type : Prop :=
  ∀ {c : ℂ}, c ≠ 0 → Recurs c → ∀ R : ℝ, ∃ n : ℕ, (a c n).re < R

end Specs.YeChenExp.ExpLaws
