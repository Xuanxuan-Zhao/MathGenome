import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C04_PSH_OPERATIONS
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.PSHClosure
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.PSHComposition
import Batteries.Tactic.OpenPrivate

open Metric Filter Topology Real Set
namespace FourVolumes.AN05
open private Test ofTest testLine strictTest from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.PSHClosure

private lemma uniform_near {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] (x : X) (p : X × Y → Prop)
    (h : ∀ y, ∀ᶠ q in 𝓝 (x,y), p q) :
    ∀ᶠ w in 𝓝 x, ∀ y, p (w,y) := by
  have hs : ({x} : Set X) ×ˢ (univ : Set Y) ⊆ interior {q | p q} := by
    rintro ⟨w,y⟩ ⟨hw,_⟩
    change w = x at hw
    subst w
    exact mem_interior_iff_mem_nhds.mpr (h y)
  obtain ⟨U,V,hU,_,hx,hV,hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ isOpen_interior hs
  filter_upwards [hU.mem_nhds (hx (mem_singleton x))] with w hw y
  exact interior_subset (hUV (show (w,y) ∈ U ×ˢ V from ⟨hw,hV (mem_univ _)⟩))

theorem pshEnvelope : Specs.pshEnvelope := by
  intro n D ι u ho hu hB
  let S := fun w => ⨆ i, u i w
  let U := fun z => limsup S (𝓝[D] z)
  have hp : IsUpperSemicontinuousPotential D U := by
    constructor
    · intro z hz c hc
      obtain ⟨b,hb,hbc⟩ := EReal.exists_between_coe_real hc
      filter_upwards [eventually_eventually_nhdsWithin.mpr
        (eventually_lt_of_limsup_lt hb)] with w hw
      exact (limsup_le_of_le (h := hw.mono fun _ h => h.le)).trans_lt hbc
    · intro z hz
      obtain ⟨B,h⟩ := hB z hz
      have hle : U z ≤ (B : EReal) :=
        limsup_le_of_le (h := h.mono fun _ hw => iSup_le hw)
      exact (hle.trans_lt (EReal.coe_lt_top _)).ne
  apply ofTest ho hp
  intro b d hd a ha
  refine ⟨D,ho,ha,fun r hr hs => strictTest hr ?_⟩
  intro f hf hb
  let x := b + a • d
  let L := fun (w : Cn n) (z : ℂ) => (w - x + b) + z • d
  have he (z : ℂ) : L x z = b + z • d := by simp [L]
  have ht {K : Set ℂ} (z : K) :
      Tendsto (fun q : Cn n × K => L q.1 q.2) (𝓝 (x,z)) (𝓝 (b + (z : ℂ) • d)) := by
    rw [← he]
    exact (show Continuous (fun q : Cn n × K => L q.1 q.2) by unfold L; fun_prop).continuousAt
  letI : CompactSpace (closedBall a r) := isCompact_iff_compactSpace.mp (isCompact_closedBall a r)
  letI : CompactSpace (sphere a r) := isCompact_iff_compactSpace.mp (isCompact_sphere a r)
  have hdisc : ∀ᶠ w in 𝓝 x, ∀ z : closedBall a r, L w z ∈ D := by
    apply uniform_near x (fun q : Cn n × closedBall a r => L q.1 q.2 ∈ D)
    intro z
    exact (ht z).eventually (ho.eventually_mem (hs z.property))
  -- A strict continuous majorant works simultaneously on all nearby translates.
  have hbound : ∀ᶠ w in 𝓝 x, ∀ z : sphere a r, S (L w z) < ↑(f z) := by
    apply uniform_near x (fun q : Cn n × sphere a r => S (L q.1 q.2) < ↑(f q.2))
    intro z
    have hz : b + (z : ℂ) • d ∈ D := hs (sphere_subset_closedBall z.property)
    have hg : limsup S (𝓝 (b + (z : ℂ) • d)) < ↑(f z) := by
      rw [← nhdsWithin_eq_nhds.mpr (ho.mem_nhds hz)]
      exact hb z z.property
    obtain ⟨c,hc,hcf⟩ := EReal.exists_between_coe_real hg
    have hcont : Continuous (fun q : Cn n × sphere a r => f q.2) :=
      hf.restrict.comp continuous_snd
    filter_upwards [(ht z).eventually (eventually_lt_of_limsup_lt hc),
      (hcont.tendsto (x,z)).eventually (lt_mem_nhds (EReal.coe_lt_coe_iff.mp hcf))] with q hq hq'
    exact hq.trans (EReal.coe_lt_coe_iff.mpr hq')
  change limsup S (𝓝[D] x) ≤ _
  rw [nhdsWithin_eq_nhds.mpr (ho.mem_nhds ha)]
  refine limsup_le_of_le (h := ?_)
  filter_upwards [hdisc,hbound] with w hw hw'
  apply iSup_le
  intro i
  have hle := testLine (hu i) (w - x + b) d hd a hr (fun z hz => hw ⟨z,hz⟩) f hf
    (fun z hz => (le_iSup (fun j => u j (L w z)) i).trans (hw' ⟨z,hz⟩).le)
  change u i (w - x + b + a • d) ≤ ↑(circleAverage f a r) at hle
  rwa [add_assoc, show w - x + (b + a • d) = w from sub_add_cancel w x] at hle

theorem pshOperations : Specs.pshOperations :=
  ⟨pshCombination, pshMaximum, PSHComposition.pshConvexComposition,
    pshGlue, pshDecreasing, pshEnvelope⟩

end FourVolumes.AN05
