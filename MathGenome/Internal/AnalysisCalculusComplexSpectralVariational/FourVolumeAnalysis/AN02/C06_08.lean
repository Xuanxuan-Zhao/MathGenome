import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C06_08
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.C03_05
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.ChartHessian
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.C06_05

open Set
open scoped ContDiff
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C03.HigherInterfaces.Model
open Specs.D04.C04.RegularLevel.Model
open Specs.D04.C05.Morse (NormalForm)
open Specs.FourVolumeAnalysis.AN02 (LevelMorseStatement subspaceDims)
open D04.RegularLevel.LevelGraph

namespace FourVolumeAnalysis.AN02

private theorem level_morse_of_morse (k r : ℕ∞ω)
    (hk : 2 ≤ k) (hub : k ≤ ∞) (hr : r ≤ k)
    (morse : ∀ {d : ℕ} (A : Set (E d)) (F : E d → ℝ) (u : E d),
      IsOpen A → u ∈ A → ContDiffOn ℝ k F A → fderiv ℝ F u = 0 →
      (∀ v, (∀ w, higherDifferential 2 F u ![v,w] = 0) → v = 0) →
      ∃ p m : ℕ,
        IsGreatest (subspaceDims (fun v => 0 < higherDifferential 2 F u ![v,v])) p ∧
        IsGreatest (subspaceDims (fun v => higherDifferential 2 F u ![v,v] < 0)) m ∧
        p + m = d ∧ NormalForm r A F u p) :
    LevelMorseStatement k r := by
  intro n q U f G c a ℓ hU ha hf hG hsur hl T B hnd
  obtain ⟨_, d, had, ho, hsub, _, _, ht, _, htan⟩ :=
    regular_level_local k U G c a ⟨le_trans (by decide : (1 : ℕ∞ω) ≤ 2) hk, hub⟩ hU hG ha hsur
  let u := d.projection a
  have hu : u ∈ d.A := (inverse_mem d a ⟨ha, had⟩).1
  have hua : d.θ u = a := (inverse_mem d a ⟨ha, had⟩).2
  have hm : MapsTo d.θ d.A U := fun x hx => (theta_mem d x hx).1.1
  obtain ⟨hcrit, hess⟩ := chart_hessian d.open_A hU (ht.of_le hk) (hf.of_le hk)
    (hG.of_le hk) hm hu hua (c := c) (fun x hx => (theta_mem d x hx).1.2) hl
  obtain ⟨hinj, heq, _⟩ := htan u hu
  rw [hua] at heq
  let e : E (n-q) ≃ₗ[ℝ] T :=
    (LinearEquiv.ofInjective (fderiv ℝ d.θ u).toLinearMap hinj).trans
      (LinearEquiv.ofEq _ _ heq)
  have pull (v w : E (n-q)) :
      higherDifferential 2 (f ∘ d.θ) u ![v,w] = B (e v) (e w) := hess v w
  have hn := (nondegenerate_pullback e B).mpr hnd
  obtain ⟨p, m, hp, hneg, hsum, hform⟩ :=
    morse d.A (f ∘ d.θ) u d.open_A hu (hf.comp ht hm) hcrit
      (fun v hv => hn v (fun w => (pull v w).symm.trans (hv w)))
  refine ⟨p, m, ?_, ?_, hsum, ?_⟩
  · rw [← subspaceDims_pullback e]
    simpa only [pull] using hp
  · rw [← subspaceDims_pullback e]
    simpa only [pull] using hneg
  obtain ⟨X, Y, χ, ψ, hX, hY, huX, h0, hXA, hχ, hψ, hleft, hright, hχu, hψ0,
    hcχ, hcψ, hvalue⟩ := hform
  let O := d.ambient ∩ d.projection ⁻¹' X
  refine ⟨O, Y, χ ∘ d.projection, d.θ ∘ ψ, ho.inter (hX.preimage d.projection.continuous),
    fun _ hx => hsub hx.1, ⟨had, huX⟩, hY, h0, ?_, ?_, ?_, ?_, hχu, ?_, ?_, ?_, ?_⟩
  · exact fun _ hx => hχ.mapsTo hx.2.2
  · intro y hy
    have hy' := theta_mem d _ (hXA (hψ hy))
    exact ⟨hy'.1, hy'.2, show d.projection (d.θ (ψ y)) ∈ X by
      rw [projection_theta]
      exact hψ hy⟩
  · intro x hx
    change d.θ (ψ (χ (d.projection x))) = x
    rw [hleft hx.2.2]
    exact (inverse_mem d x ⟨hx.1, hx.2.1⟩).2
  · intro y hy
    change χ (d.projection (d.θ (ψ y))) = y
    rw [projection_theta, hright hy]
  · simp only [Function.comp_apply, hψ0, hua]
  · exact hcχ.comp d.projection.contDiff.contDiffOn (fun _ hx => hx.2)
  · exact (ht.of_le hr).comp hcψ (fun _ hy => hXA (hψ hy))
  · intro y hy
    simpa only [Function.comp_apply, hua] using hvalue y hy

theorem level_morse_finite (r : ℕ) (hr : 1 ≤ r) : LevelMorseStatement (↑(r + 2 : ℕ)) r :=
  level_morse_of_morse _ _ (by exact_mod_cast Nat.le_add_left 2 r) (by simp)
    (by exact_mod_cast Nat.le_add_right r 2) (fun {_} => morse_finite r hr)

theorem level_morse_smooth : LevelMorseStatement ∞ ∞ :=
  level_morse_of_morse _ _ (by simp) le_rfl le_rfl (fun {_} => morse_smooth)

end FourVolumeAnalysis.AN02
