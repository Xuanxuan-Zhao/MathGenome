import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.ACMaximal
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.ChainUnion
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.ACEscape

open Set Filter
open scoped Topology
namespace FourVolumes.EQ02.ACMaximal
universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {U : Set (ℝ × E)} {f : ℝ → E → E} {I : Set ℝ} {x : ℝ → E}

private lemma no_cluster (hf : LocalCaratheodory U f) (hx : MaximalACSolution U f I x)
    {b : ℝ} {z : E} (hb : b ∈ upperBounds I ∨ b ∈ lowerBounds I) (hz : (b,z) ∈ U)
    (t : ℕ → ℝ) (hi : ∀ n, t n ∈ I) (ht : Tendsto t atTop (𝓝 b))
    (hl : Tendsto (fun n => x (t n)) atTop (𝓝 z)) : False := by
  obtain ⟨J, y, hy, he, hn⟩ := ACEscape.extendAt hf hx.1 hb hz t hi ht hl
  have nh : I ∈ 𝓝 b := mem_of_superset hn (hx.2 J y hy.1 he)
  obtain ⟨a, c, ⟨ha, hc⟩, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp nh
  rcases hb with h | h
  · obtain ⟨d, hd, hd'⟩ := exists_between hc
    exact hd.not_ge (h (sub ⟨ha.trans hd, hd'⟩))
  · obtain ⟨d, hd, hd'⟩ := exists_between ha
    exact hd'.not_ge (h (sub ⟨hd, hd'.trans hc⟩))

theorem isOpen_interval : isOpen_intervalType.{u} := by
  intro E _ _ _ U f I x hf hx
  apply isOpen_iff_mem_nhds.mpr
  intro b hb
  have ne : ¬ (b ∈ upperBounds I ∨ b ∈ lowerBounds I) := fun h =>
    no_cluster hf hx h (hx.1.2.1 b hb) (fun _ => b) (fun _ => hb)
      tendsto_const_nhds tendsto_const_nhds
  obtain ⟨a, ha, hab⟩ : ∃ a ∈ I, a < b := by
    by_contra h
    exact ne (.inr fun _ hi => le_of_not_gt fun l => h ⟨_, hi, l⟩)
  obtain ⟨c, hc, hbc⟩ : ∃ c ∈ I, b < c := by
    by_contra h
    exact ne (.inl fun _ hi => le_of_not_gt fun l => h ⟨_, hi, l⟩)
  exact mem_of_superset (Icc_mem_nhds hab hbc) (hx.1.1.1.out ha hc)

private lemma toIntegral (hx : ACSolution U f I x) : IntegralSolution U f I x := by
  obtain ⟨s, hs⟩ := hx.1.2.nonempty
  exact ⟨s, ACPrimitive.rebase hx s hs⟩

theorem exists_extension : exists_extensionType.{u} := by
  intro E _ _ _ U f I x hf hx
  obtain ⟨J, y, ⟨⟨s, hJ, hs, hg, hc, _, he⟩, hm⟩, ext⟩ :=
    ChainUnion.exists_maximal_extension (toIntegral hx)
  have ac := (ACPrimitive.iff_integral (ξ := y s) hf hJ.1 hg hs).mpr ⟨hc, he⟩
  have hy : MaximalACSolution U f J y :=
    ⟨⟨hJ, hg, ac.1, ac.2.1⟩, fun K w hw => hm K w (toIntegral hw)⟩
  exact ⟨J, y, hy, ext, isOpen_interval hf hy⟩

theorem exists_through : exists_throughType.{u} := by
  intro E _ _ _ U f hf s ξ h
  obtain ⟨a, b, _, _, x, hx, hs, eq⟩ := D02_04.localExistence hf s ξ h
  obtain ⟨J, y, hy, ext, hj⟩ := exists_extension hf hx
  exact ⟨J, y, hy, ⟨ext.1 hs, (ext.2 hs).trans eq⟩, hj⟩

theorem escape : escapeType.{u} := by
  intro E _ _ _ U f I x hf hx b hb K hk sub
  by_contra h
  have freq : ∃ᶠ t in 𝓝[I] b, (t, x t) ∈ K := h
  have hi : ∀ᶠ t in 𝓝[I] b, t ∈ I := self_mem_nhdsWithin
  obtain ⟨t, ht, hall⟩ := exists_seq_forall_of_frequently (freq.and_eventually hi)
  obtain ⟨⟨c,z⟩, hz, φ, hφ, lim⟩ :=
    hk.tendsto_subseq (x := fun n => (t n, x (t n))) (fun n => (hall n).1)
  have time : Tendsto (t ∘ φ) atTop (𝓝 b) :=
    (ht.mono_right nhdsWithin_le_nhds).comp hφ.tendsto_atTop
  have eq : b = c := tendsto_nhds_unique time (continuous_fst.continuousAt.tendsto.comp lim)
  subst c
  exact no_cluster hf hx hb (sub hz) (t ∘ φ) (fun n => (hall (φ n)).2) time (continuous_snd.continuousAt.tendsto.comp lim)

end FourVolumes.EQ02.ACMaximal
