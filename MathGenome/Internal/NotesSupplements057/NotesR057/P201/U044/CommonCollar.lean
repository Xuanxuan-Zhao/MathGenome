import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P201.U044.CommonCollar
import MathGenome.Internal.NotesSupplements057.NotesR057.P201.U116.Main
import MathGenome.Internal.LinearPDE.P201.Potential.GreenRepresentation

/-! R057-P2-01-044. Uniform choice of collar for the real row formula. -/
open MeasureTheory Set P201Specs
open P201Specs.GreenCollarLocalization P201.GreenCollarLocalization

namespace NotesR057.P201.U044

set_option maxHeartbeats 1000000 in
theorem commonCollar : Specs.commonCollar := by
  intro m Ω hb hboundary x hx g hg htrace
  obtain ⟨r, hr, hball, hC, w, D, τ, hw, hΔw, hτ, ν, vi, hν, hvi, flux⟩ :=
    collar_data Ω x g htrace
  refine ⟨r, hr, hball, hC, w, D, τ, vi, ν, hw, hΔw, hτ, hvi,
    outer_normal Ω x r hr hball ν hν, ?_⟩
  intro u hu
  obtain ⟨β, cut⟩ := cutoff Ω x r hr hball u hu
  obtain ⟨z, q, hz, hq, hΔz⟩ := remainder_data Ω hb x r u β cut
  have ht := remainder_trace Ω x r u β cut hC D z hz
  obtain ⟨_, hi, he⟩ := outer_flux Ω x r hr hball hC D τ vi ν u (D.trace z)
    hν ht (flux _).1 (flux _).2
  have hv := P201.GreenCompactC2.volume_integrability Ω hb hboundary x hx g hg u hu
  refine ⟨D.trace z, ht, hv, hi, ?_, he⟩
  obtain ⟨hiR, σ, hσ, hgreen⟩ :=
    remainder_green Ω x r u β cut hC D w τ g hw hΔw hτ z q hq hΔz
  rw [opposing_trace_zero Ω hb x r hr hC D g hg w hw u β cut.1 z q hz hq σ hσ,
    zero_sub] at hgreen
  obtain ⟨_, _, hc, hk, hs, hxval, hreg, _⟩ := cut
  have eval := U116.dirichlet (n := m + 1) (Nat.succ_pos m) Ω x hx g hg (compactPart β u) hc hk hs
  rw [hxval] at eval
  rw [← eval.2, hgreen, sub_neg_eq_add, ← integral_add hv hiR]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy
  have split : laplacian (compactPart β u) y = laplacian u y - laplacian (remainder β u) y :=
    P201.GreenRepresentation.cutoff_laplacian Ω u hu β hreg y hy
  rw [split]
  ring

end NotesR057.P201.U044
