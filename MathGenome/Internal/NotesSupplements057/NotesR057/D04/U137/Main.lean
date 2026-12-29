import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D04.U137.Main
import MathGenome.Internal.NotesSupplements057.NotesR057.D04.U137.Extension
import MathGenome.Internal.MultivariableAnalysis.D04.C15.ManifoldIntegralIndependence

/-! R057-D04-137. Finite localization by weights defined on the manifold. -/
open Set
open scoped ContDiff BigOperators
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C14.EmbeddedManifoldCharts.Model
open Specs.D04.C14.OrientationsAndChartSigns.Model
open Specs.D04.C14.MetricTopFormsAndDensities.Model
open Specs.D04.C15.OrientedManifoldAndDensityIntegrals.Model

open D04.ManifoldIntegralIndependence

namespace NotesR057.D04.U137

theorem intrinsicTopProduct :
  ∀ {r : ℕ∞ω} {k n : ℕ} {M : Set (E n)} (η : TangentTopField r k M),
    ContinuousTopField η → IsCompact (topSupport η) → ∀ w : M → ℝ, Continuous w →
    ContinuousTopField (r := r) (k := k) (M := M) (fun x => w x • η x) ∧
    IsCompact (topSupport (r := r) (k := k) (M := M) (fun x => w x • η x)) := by
  intro r k n M η hη hk w hw
  obtain ⟨W, _, he, hs, _⟩ := extendTopWeight η hk w hw
  refine ⟨?_, hk.of_isClosed_subset isClosed_closure hs⟩
  rw [he]
  exact continuousTopField_weight W W.continuous hη

theorem intrinsicDensityProduct :
  ∀ {n : ℕ} {M : Set (E n)} (ρ : DensityField M),
    Continuous ρ → HasCompactSupport ρ → ∀ w : M → ℝ, Continuous w →
    Continuous (fun x => w x * ρ x) ∧ HasCompactSupport (fun x => w x * ρ x) := by
  intro n M ρ hρ hk w hw
  exact ⟨hw.mul hρ, hk.mul_left⟩

theorem intrinsicOrientedLocalization :
  ∀ {r : ℕ∞ω} {k n : ℕ} {M : Set (E n)}
    (o : PositiveManifoldOrientation r k M) (η : TangentTopField r k M),
    ContinuousTopField η → IsCompact (topSupport η) →
    ∀ {m : ℕ} (w : Fin m → M → ℝ), (∀ j, Continuous (w j)) →
    (∀ x : M, η x ≠ 0 → ∑ j, w j x = 1) →
    ∀ (P : SignedChartPartition o (topSupport η))
      (Q : (j : Fin m) → SignedChartPartition o (topSupport (fun x => w j x • η x))),
    orientedIntegral η P = ∑ j, orientedIntegral (fun x => w j x • η x) (Q j) := by
  intro r k n M o η hc hk m w hw hsum P
  choose W hagree he _hs _ht using fun j => extendTopWeight η hk (w j) (hw j)
  have hW (x : M) (hx : η x ≠ 0) : ∑ j, W j x.val = 1 := by
    refine Eq.trans (Finset.sum_congr rfl fun j _ => hagree j x (subset_closure (s := {y : M | η y ≠ 0}) hx)) (hsum x hx)
  -- Transport the partition types and integrands together.
  suffices ∀ f : Fin m → TangentTopField r k M, f = (fun j x => W j x.val • η x) →
      ∀ Q : (j : Fin m) → SignedChartPartition o (topSupport (f j)),
        orientedIntegral η P = ∑ j, orientedIntegral (f j) (Q j) from this _ (funext he)
  intro f hf
  subst f
  exact oriented_finite_localization o η hc (fun j => W j) (fun j => (W j).continuous) hW P

theorem intrinsicDensityLocalization :
  ∀ {r : ℕ∞ω} {k n : ℕ} {M : Set (E n)}, IsEmbeddedManifold r k M →
    ∀ ρ : DensityField M, Continuous ρ → HasCompactSupport ρ →
    ∀ {m : ℕ} (w : Fin m → M → ℝ), (∀ j, Continuous (w j)) →
    (∀ x : M, ρ x ≠ 0 → ∑ j, w j x = 1) →
    ∀ (P : ChartPartition r k M (tsupport ρ))
      (Q : (j : Fin m) → ChartPartition r k M (tsupport (fun x : M => w j x * ρ x))),
    densityIntegral ρ P = ∑ j, densityIntegral (fun x : M => w j x * ρ x) (Q j) := by
  intro r k n M hM ρ hc hk m w hw hsum P
  choose W hagree he _hs _ht using fun j => extendDensityWeight ρ hk (w j) (hw j)
  have hW (x : M) (hx : ρ x ≠ 0) : ∑ j, W j x.val = 1 := by
    refine Eq.trans (Finset.sum_congr rfl fun j _ => hagree j x (subset_tsupport ρ hx)) (hsum x hx)
  -- Transport the partition types and integrands together.
  suffices ∀ f : Fin m → DensityField M, f = (fun j x => W j x.val * ρ x) →
      ∀ Q : (j : Fin m) → ChartPartition r k M (tsupport (f j)),
        densityIntegral ρ P = ∑ j, densityIntegral (f j) (Q j) from this _ (funext he)
  intro f hf
  subst f
  exact density_finite_localization hM ρ hc (fun j => W j) (fun j => (W j).continuous) hW P

theorem intrinsicZeroLocalization :
  ∀ {r : ℕ∞ω} {n : ℕ} {M : Set (E n)}, IsEmbeddedManifold r 0 M →
    ∀ (o : ZeroManifoldOrientation M) (f : M → ℝ), HasCompactSupport f →
    ∀ {m : ℕ} (w : Fin m → M → ℝ), (∀ x, f x ≠ 0 → ∑ j, w j x = 1) →
    zeroIntegral o f = ∑ j, zeroIntegral o (fun x => w j x * f x) := by
  exact @zero_finite_localization

theorem intrinsicZeroDensityLocalization :
  ∀ {r : ℕ∞ω} {n : ℕ} {M : Set (E n)}, IsEmbeddedManifold r 0 M →
    ∀ ρ : DensityField M, Continuous ρ → HasCompactSupport ρ →
    ∀ {m : ℕ} (w : Fin m → M → ℝ), (∀ j, Continuous (w j)) →
    (∀ x : M, ρ x ≠ 0 → ∑ j, w j x = 1) →
    ∀ P : ChartPartition r 0 M (tsupport ρ),
    densityIntegral ρ P = (∑ᶠ x : M, ρ x) ∧
    (∑ᶠ x : M, ρ x) = ∑ j, (∑ᶠ x : M, w j x * ρ x) := by
  intro r n M hM ρ hc hk m w hw hsum P
  have hprod (j : Fin m) := (intrinsicDensityProduct ρ hc hk (w j) (hw j)).2
  let Q (j : Fin m) := Classical.choice
    (D04.ManifoldIntegral.chart_partition_exists hM _ (hprod j))
  have hp := density_zero_sum hM ρ hk P
  refine ⟨hp, hp.symm.trans ((intrinsicDensityLocalization hM ρ hc hk w hw hsum P Q).trans ?_)⟩
  exact Finset.sum_congr rfl fun j _ => density_zero_sum hM _ (hprod j) (Q j)

end NotesR057.D04.U137
