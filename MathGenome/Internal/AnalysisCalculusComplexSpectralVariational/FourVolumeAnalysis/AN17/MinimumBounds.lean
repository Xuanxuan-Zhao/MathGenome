import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.Equicoercive
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.GammaRestrict
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.C06_GAMMA_ENVELOPE
import Mathlib.Topology.Sequences

open Filter
open scoped Topology ENNReal

namespace FourVolumeAnalysis.AN17
universe u
variable {X : Type u} [MetricSpace X] {F : ℕ → X → ℝ≥0∞} {G : X → ℝ≥0∞}

theorem Equicoercive.compactLevel (he : Equicoercive F) {b : ℝ≥0∞} (hb : b < ∞) :
    ∃ K : Set X, IsCompact K ∧ ∀ j x, F j x ≤ b → x ∈ K := by
  obtain ⟨K, hk, hs⟩ := he b.toReal
  refine ⟨K, hk, fun j x hx => hs (Set.mem_iUnion.mpr ⟨j, ?_⟩)⟩
  change (F j x : EReal) ≤ (b.toReal : EReal)
  rw [EReal.coe_ennreal_toReal hb.ne]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr hx

private theorem attained (h : GammaConverges F G) (hf : (⨅ x, G x) < ∞)
    (he : Equicoercive F) : ∃ x, G x = ⨅ y, G y := by
  obtain ⟨b, hm, hb⟩ := exists_between hf
  obtain ⟨K, hk, hs⟩ := he.compactLevel hb
  have inside (x : X) (hx : G x < b) : x ∈ K := by
    obtain ⟨s, hr⟩ := (h x).2
    apply hk.isClosed.mem_of_tendsto hr.1
    exact ((recoveryEnergyTendsto h hr).eventually_lt_const hx).mono
      fun j hj => hs j (s j) hj.le
  obtain ⟨y, hy⟩ := iInf_lt_iff.mp hm
  have hl : LowerSemicontinuous G := by
    rw [← ((gammaConverges_iff_envelopes F G).mp h).1]
    exact (gammaEnvelopeProperties F).1
  obtain ⟨x, _, hx⟩ := LowerSemicontinuousOn.exists_isMinOn
    ⟨y, inside y hy⟩ hk (hl.lowerSemicontinuousOn K)
  have hmin := isMinOn_iff.mp hx
  refine ⟨x, le_antisymm (le_iInf fun z => ?_) (iInf_le G x)⟩
  by_cases hz : G z < b
  · exact hmin z (inside z hz)
  · exact (hmin y (inside y hy)).trans (hy.le.trans (le_of_not_gt hz))

private theorem eventually_above (h : GammaConverges F G) (he : Equicoercive F)
    {a : ℝ≥0∞} (ha : a < ⨅ x, G x) :
    ∀ᶠ j in atTop, a < ⨅ x, F j x := by
  obtain ⟨b, hab, hb⟩ := exists_between ha
  obtain ⟨K, hk, hs⟩ := he.compactLevel (hb.trans_le le_top)
  by_contra hn
  choose next hnxt hbad using frequently_atTop'.mp (not_eventually.mp hn)
  let u : ℕ → ℕ := Nat.rec 0 (fun _ k => next k)
  let φ := fun n => next (u n)
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun n => hnxt (next (u n))
  have hex (n : ℕ) : ∃ x, F (φ n) x < b :=
    iInf_lt_iff.mp (lt_of_le_of_lt (le_of_not_gt (hbad (u n))) hab)
  choose s hlow using hex
  obtain ⟨x, _, ψ, hψ, ht⟩ := hk.tendsto_subseq (x := s)
    (fun n => hs (φ n) (s n) (hlow n).le)
  have hl := (gammaRestrict h (hφ.comp hψ) x).1 _ ht
  apply hb.not_ge
  refine (iInf_le G x).trans (hl.trans (le_trans liminf_le_limsup ?_))
  exact limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n => (hlow (ψ n)).le)

theorem minimumBounds (h : GammaConverges F G) (hf : (⨅ x, G x) < ∞)
    (he : Equicoercive F) :
    (∃ x, G x = ⨅ y, G y) ∧
    Tendsto (fun j => ⨅ x, F j x) atTop (𝓝 (⨅ x, G x)) := by
  obtain ⟨x, hx⟩ := attained h hf he
  refine ⟨⟨x, hx⟩, tendsto_order.mpr ⟨fun _ ha => eventually_above h he ha, ?_⟩⟩
  intro b hb
  obtain ⟨s, hr⟩ := (h x).2
  exact ((recoveryEnergyTendsto h hr).eventually_lt_const (hx.trans_lt hb)).mono
    fun j hj => (iInf_le (F j) (s j)).trans_lt hj

end FourVolumeAnalysis.AN17
