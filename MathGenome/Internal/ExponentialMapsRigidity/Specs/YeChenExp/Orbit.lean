import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.ClusterPt

open Set Function Filter
open scoped ENNReal Topology

namespace Specs.YeChenExp.Orbit

open Exp

def b_zero_type : Prop :=
  ∀ c : ℂ, b c 0 = ⊤

def b_antitone_type : Prop :=
  ∀ c : ℂ, Antitone (b c)

def b_finite_type : Prop :=
  ∀ (c : ℂ) {n : ℕ}, 0 < n → b c n < ⊤

def b_positive_type : Prop :=
  ∀ {c : ℂ}, c ≠ 0 → ∀ n : ℕ, 0 < b c n

def recurs_iff_inf_norm_type : Prop :=
  ∀ {c : ℂ}, c ≠ 0 →
    (Recurs c ↔ (⨅ j : {n : ℕ // 0 < n}, ‖a c j.val‖) = 0)

def recurs_iff_cluster_type : Prop :=
  ∀ {c : ℂ}, c ≠ 0 →
    (Recurs c ↔ MapClusterPt (0 : ℂ) atTop (a c))

def recurs_iff_subsequence_type : Prop :=
  ∀ {c : ℂ}, c ≠ 0 →
    (Recurs c ↔ ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ j, 0 < n j) ∧
      Tendsto (fun j => a c (n j)) atTop (𝓝 0))

def return_predecessor_type : Prop :=
  ∀ {c : ℂ}, c ≠ 0 → ∀ {n : ℕ → ℕ}, (∀ j, 0 < n j) →
    Tendsto (fun j => a c (n j)) atTop (𝓝 0) →
      (∀ j, (a c (n j - 1)).re = Real.log ‖a c (n j) / c‖) ∧
      Tendsto (fun j => (a c (n j - 1)).re) atTop atBot

def recurs_norm_unbounded_type : Prop :=
  ∀ {c : ℂ}, c ≠ 0 → Recurs c → ∀ R : ℝ, ∃ n : ℕ, R < ‖a c n‖

def orbit_avoids_pullbacks_type : Prop :=
  ∀ {c x : ℂ} {Γ : Set ℂ}, IsClosed Γ → MapsTo (f c) Γ Γ → 0 ∉ Γ →
    MapClusterPt (0 : ℂ) atTop (fun j : ℕ => (f c)^[j] x) →
    ∀ n : ℕ, x ∉ ((f c)^[n]) ⁻¹' Γ

end Specs.YeChenExp.Orbit
