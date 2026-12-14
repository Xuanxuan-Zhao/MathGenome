import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.LineHarmonic
import MathGenome.Internal.RiemannianGeometry01.Geo0701.LineSuperharmonic
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0504

set_option autoImplicit false

namespace Geo0701.LineHarmonic

open TopologicalSpace MeasureTheory
open SmoothManifolds.AtlasData
open P202.CompleteExponentialData P202.ScalarData
open Geo0701.WeakLaplacianSpec

universe u

theorem busemann_harmonic : Specs.Geo0701.LineHarmonic.busemann_harmonicType.{u} := by
  intro n M _ _ S g hn hcomplete C hC R hR hRic q hq
  let _ : MeasurableSpace M := borel M
  let U : Opens M := ⊤
  let b := LineLimits.busemann g q
  let f : M → ℝ := fun x => b true x + b false x
  have hn' : 1 ≤ n := by omega
  have hbound (forward : Bool) (x y : M) :
      |b forward x - b forward y| ≤ lengthDistance g x y :=
    LineLimits.busemann_lipschitz g (hC := hC) hq forward x y
  have hbLip (forward : Bool) : locallyLipschitz g U (b forward) := by
    intro p hp
    exact ⟨U, hp, le_rfl, 1, fun x _ y _ => by simpa using hbound forward x y⟩
  have hfLip : locallyLipschitz g U f := by
    intro p hp
    refine ⟨U, hp, le_rfl, 2, fun x _ y _ => ?_⟩
    change |(b true x + b false x) - (b true y + b false y)| ≤
      2 * lengthDistance g x y
    rw [add_sub_add_comm]
    calc
      _ ≤ |b true x - b true y| + |b false x - b false y| := abs_add_le _ _
      _ ≤ _ := by linarith [hbound true x y, hbound false x y]
  have hbLE (forward : Bool) : weakLaplacianLE g U (b forward) 0 :=
    LineSuperharmonic.busemann_superharmonic g hn hcomplete hC hR hRic hq forward
  have htest (forward : Bool) :=
    (WeakGradient.le_iff_test_laplacian g C U (b forward) 0 hC hn' (hbLip forward)).mp
      (hbLE forward)
  have hfLE : weakLaplacianLE g U f 0 := by
    apply (WeakGradient.le_iff_test_laplacian g C U f 0 hC hn' hfLip).mpr
    refine ⟨(htest true).1, fun φ hφ hφ₀ => ?_⟩
    obtain ⟨hi₁, hzero, hle₁⟩ := (htest true).2 φ hφ hφ₀
    obtain ⟨hi₂, _, hle₂⟩ := (htest false).2 φ hφ hφ₀
    have hlinear : (fun x => f x * laplacian g C φ x) =
        (fun x => b true x * laplacian g C φ x) +
        (fun x => b false x * laplacian g C φ x) := by
      funext x
      exact add_mul _ _ _
    rw [hlinear]
    refine ⟨hi₁.add hi₂, hzero, ?_⟩
    rw [integral_add' hi₁ hi₂]
    simp only [Pi.zero_apply, zero_mul, integral_zero] at hle₁ hle₂ ⊢
    exact add_nonpos hle₁ hle₂
  let z : M := linePosition q 0
  obtain ⟨hz₁, hz₂⟩ := LineLimits.on_line g (hC := hC) hq 0
  have hz : f z = 0 := by
    change b true z + b false z = 0
    rw [show b true z = -(0 : ℝ) from hz₁, show b false z = 0 from hz₂]
    simp
  have hzU : z ∈ U := Set.mem_univ _
  have hU : IsPreconnected (U : Set M) := isPreconnected_univ
  have hmin (x : M) (_ : x ∈ U) : f z ≤ f x := by
    rw [hz]
    exact LineLimits.sum_nonneg g (hC := hC) hq x
  have hneg : b false = -b true := by
    funext x
    have hx := (C0504.strong_minimum_principle hn g U f hU hfLip hfLE z hzU hmin)
      x (Set.mem_univ x)
    change b true x + b false x = f z at hx
    rw [hz] at hx
    change b false x = -b true x
    linarith
  have hnegLE : weakLaplacianLE g U (-b true) (-(0 : M → ℝ)) := by
    rw [← hneg, neg_zero]
    exact hbLE false
  have hbEq := WeakGradient.eq_of_opposing_inequalities g U (b true) 0 hn'
    (hbLip true) (hbLE true) hnegLE
  refine ⟨hneg, hbEq, fun x => ?_⟩
  exact C0504.weak_harmonic_regularity hn g C hC U (b true) (hbLip true) hbEq x
    (Set.mem_univ x)

end Geo0701.LineHarmonic
