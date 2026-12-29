import MathGenome.Internal.NotesSupplements057.NotesR057.D03.U168.Scale
import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D03.U168.Main
import MathGenome.Internal.SingleVariableAnalysis.SingleVariableAnalysis.Ch13.Endpoints

open SingleVariableAnalysis
open Specs.NotesR057.D03.U168 (fourSeries)

namespace NotesR057.D03.U168

/-- R057-D03-168. Independent endpoint behavior for every positive finite radius. -/
theorem scaledEndpoints (c R : ℝ) (hR : 0 < R) : fourSeries c R (c - R) (c + R) := by
  obtain ⟨_, _, rg, _, gl, _, _, gr, _⟩ := scale (fun _ => 1) c R hR
  obtain ⟨_, _, rh, _, hl, ha, _, hr, _⟩ := scale (fun n => 1 / (n : ℝ)) c R hR
  obtain ⟨_, _, rs, _, _, sl, _, _, sr⟩ := scale (fun n => 1 / (n : ℝ)^2) c R hR
  obtain ⟨_, _, rf, _, fl, _, _, fr, fa⟩ := scale (fun n => (-1 : ℝ)^n / (n : ℝ)) c R hR
  rw [geometric_powerSeries_radius, mul_one] at rg
  rw [harmonic_powerSeries_radius, mul_one] at rh
  rw [reciprocal_square_powerSeries_radius, mul_one] at rs
  rw [reflected_harmonic_powerSeries_radius, mul_one] at rf
  obtain ⟨g₁, g₂⟩ := geometric_powerSeries_endpoints
  obtain ⟨h₁, h₂, h₃⟩ := harmonic_powerSeries_endpoints
  obtain ⟨s₁, s₂⟩ := reciprocal_square_powerSeries_endpoints
  obtain ⟨f₁, f₂, f₃⟩ := reflected_harmonic_powerSeries_endpoints
  exact ⟨⟨rg, mt gl.mp g₁, mt gr.mp g₂⟩,
    ⟨by simp, rh, hl.mpr h₁, mt ha.mp h₃, mt hr.mp h₂⟩,
    ⟨by simp, rs, sl.mpr s₁, sr.mpr s₂⟩,
    ⟨by simp, rf, mt fl.mp f₂, fr.mpr f₁, mt fa.mp f₃⟩⟩

/-- R057-D03-168. Center 2 and radius 3 give the actual tests at -1 and 5. -/
theorem endpointsTwoThree : fourSeries 2 3 (-1) 5 := by
  have h := scaledEndpoints 2 3 (by norm_num)
  norm_num at h
  exact h

end NotesR057.D03.U168
