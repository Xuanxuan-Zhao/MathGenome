import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C06_01
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C14WeakSubsequence

open Filter ExpandedFA.P1
open scoped Topology
universe u v

namespace FourVolumes.EQ01.DirectMethod

theorem attainment : Attainment.{u,v} := by
  intro 𝕜 E _ _ _ _ href K J _ hclosed _ hfinite hlsc hseq
  obtain ⟨a, hb, ha⟩ := hseq
  obtain ⟨k, hk, x, hx⟩ := C14WeakSubsequence.reflexive_weak_subsequence
    𝕜 E href (fun n => (a n : E)) hb
  let y : K := ⟨x, hclosed (a ∘ k) x hx⟩
  have hle := hlsc (a ∘ k) y hx
  have ht : Tendsto (fun n => value (J ((a ∘ k) n))) atTop
      (𝓝 (⨅ z, value (J z))) := ha.comp hk.tendsto_atTop
  rw [ht.liminf_eq] at hle
  have hmin : ∀ z, J y ≤ J z := fun z =>
    WithBot.coe_le_coe.mp (hle.trans (iInf_le (fun t => value (J t)) z))
  obtain ⟨z, hz⟩ := hfinite
  exact ⟨y, (lt_of_le_of_lt (hmin z) (lt_top_iff_ne_top.mpr hz)).ne, hmin⟩

theorem firstVariation : FirstVariation.{v} := by
  intro E _ _ K w Z hK J u _ hmin z hz
  have mem (x : E) : x ∈ K ↔ x - w ∈ Z := by rw [hK]; rfl
  have hu := (mem u).mp u.property
  have hline (t : ℝ) : (u : E) + t • z ∈ K := by
    rw [mem, add_sub_right_comm]
    exact Z.add_mem hu (Z.smul_mem t hz)
  let line : ℝ → K := fun t => ⟨_, hline t⟩
  refine ⟨line, fun _ => rfl, ?_⟩
  intro g d hg hd
  have hzero : line 0 = u := Subtype.ext (by change (u : E) + (0 : ℝ) • z = u; simp)
  have h0 := hg.self_of_nhds
  rw [hzero] at h0
  have hm : IsLocalMin g 0 := by
    filter_upwards [hg] with t ht
    have h := hmin (line t)
    rw [h0, ht] at h
    exact WithTop.coe_le_coe.mp h
  exact hm.hasDerivAt_eq_zero hd

end FourVolumes.EQ01.DirectMethod
