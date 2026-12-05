import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CompactSupportEvolutionCompleteness
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.TimeDependentEvolution

namespace Geo06.CompactSupportEvolutionCompleteness

open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.TangentBundleData _root_.SmoothManifolds.EvolutionData Set
open Specs.Geo06.CompactSupportEvolutionCompleteness

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {B : TangentBundleStructure S}
  {J : Set ℝ} {X : SmoothTimeDependentField B (J ×ˢ (univ : Set M))}
  {F : EvolutionFamily (J ×ˢ (univ : Set M))}

/-- Compact time and state sets give a common neighborhood of zero in elapsed time. -/
private theorem uniform_restart (hD : IsOpen (evolutionDomain F))
    (hdiag : ∀ z : J ×ˢ (univ : Set M), (z.val.1, z.val) ∈ evolutionDomain F)
    {a b : ℝ} (hJ : Icc a b ⊆ J) {K : Set M} (hK : IsCompact K) :
    ∃ U : Set ℝ, IsOpen U ∧ (0 : ℝ) ∈ U ∧
      ∀ u ∈ Icc a b, ∀ p ∈ K, ∀ d ∈ U, (u + d, u, p) ∈ evolutionDomain F := by
  let shift : ℝ × (ℝ × M) → ℝ × (ℝ × M) := fun q => (q.2.1 + q.1, q.2)
  have hc : Continuous shift :=
    ((continuous_fst.comp continuous_snd).add continuous_fst).prodMk continuous_snd
  have hzero : ({0} : Set ℝ) ×ˢ (Icc a b ×ˢ K) ⊆ shift ⁻¹' evolutionDomain F := by
    rintro ⟨d, u, p⟩ ⟨hd, hu, _⟩
    obtain rfl : d = 0 := mem_singleton_iff.mp hd
    simpa only [mem_preimage, shift, add_zero] using
      hdiag ⟨(u, p), hJ hu, mem_univ p⟩
  obtain ⟨U, V, hU, _, h0U, hKV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_Icc.prod hK) (hD.preimage hc) hzero
  refine ⟨U, hU, h0U (mem_singleton 0), fun u hu p hp d hd => ?_⟩
  change shift (d, u, p) ∈ evolutionDomain F
  exact hUV (show (d, u, p) ∈ U ×ˢ V from ⟨hd, hKV ⟨hu, hp⟩⟩)

/-- On a compact time interval with a common support bound, an interior visit
outside the bound yields a constant solution on the entire open subinterval. -/
private theorem constant_solution {a b : ℝ} (hab : Icc a b ⊆ J) {K : Set M}
    (hsupp : ∀ (s : J), (s : ℝ) ∈ Icc a b →
      sectionSupport (fun p : M => X.val ⟨((s : ℝ), p), s.property, mem_univ p⟩) ⊆ K)
    {p : M} (hp : p ∉ K) :
    IsIntegralCurveOn X (Ioo a b) (fun _ => p) := by
  refine ⟨continuous_const.continuousOn, fun t ht => ?_⟩
  have ht' : t ∈ Icc a b := Ioo_subset_Icc_self ht
  let hgraph : (t, p) ∈ J ×ˢ (univ : Set M) := ⟨hab ht', mem_univ p⟩
  have hz : X.val ⟨(t, p), hgraph⟩ = 0 := by
    by_contra hn
    exact hp (hsupp ⟨t, hab ht'⟩ ht' (subset_closure hn))
  refine ⟨hgraph, fun e he hpe => ⟨contDiffAt_const, ?_⟩⟩
  simpa only [hz, map_zero] using hasDerivAt_const t (e p).val

theorem maximal_domain_eq : maximal_domain_eqType.{u} := by
  intro n M _ S B J hJ hInterval X hSupp F hF
  have hΩ : IsOpen (J ×ˢ (univ : Set M)) := hJ.prod isOpen_univ
  obtain ⟨hD, hdiag, _⟩ := TimeDependentEvolution.domain_open_smooth S B _ hΩ X F hF
  have hrestart := TimeDependentEvolution.restart S B _ X F hF
  ext ⟨t, s, p⟩
  constructor
  · rintro ⟨hz, ht⟩
    have hgraph := ((hF ⟨(s, p), hz⟩).2.2.1.2 t ht).choose
    exact ⟨hgraph.1, hz⟩
  · rintro ⟨ht, hz⟩
    let z : J ×ˢ (univ : Set M) := ⟨(s, p), hz⟩
    have hmin : min s t ∈ J := min_rec' (fun r => r ∈ J) hz.1 ht
    have hmax : max s t ∈ J := max_rec' (fun r => r ∈ J) hz.1 ht
    obtain ⟨a, _, ⟨ha, hminRight⟩, hleft⟩ :=
      mem_nhds_iff_exists_Ioo_subset.mp (hJ.mem_nhds hmin)
    obtain ⟨_, b, ⟨hmaxLeft, hb⟩, hright⟩ :=
      mem_nhds_iff_exists_Ioo_subset.mp (hJ.mem_nhds hmax)
    -- Choose closed endpoints strictly inside the two neighborhoods.
    obtain ⟨l, hal, hl⟩ := exists_between ha
    obtain ⟨r, hr, hrb⟩ := exists_between hb
    have hlJ : l ∈ J := hleft ⟨hal, hl.trans hminRight⟩
    have hrJ : r ∈ J := hright ⟨hmaxLeft.trans hr, hrb⟩
    have hslab : Icc l r ⊆ J := hInterval.out hlJ hrJ
    have hs' : s ∈ Ioo l r := ⟨hl.trans_le (min_le_left _ _), (le_max_left _ _).trans_lt hr⟩
    have ht' : t ∈ Ioo l r := ⟨hl.trans_le (min_le_right _ _), (le_max_right _ _).trans_lt hr⟩
    obtain ⟨K, hK, hSlices⟩ := hSupp l r hslab
    refine ⟨hz, ?_⟩
    change t ∈ (F.interval z).carrier
    by_cases hRange : ∀ u ∈ (F.interval z).carrier, u ∈ Ioo l r → F.curve z u ∈ K
    · obtain ⟨U, hU, h0U, hUniform⟩ := uniform_restart hD hdiag hslab hK
      apply (ordConnected_Ioo.isPreconnected.subset_of_closure_inter_subset
        (F.interval z).isOpen ⟨s, hs', (hF z).1⟩ ?_) ht'
      rintro v ⟨hv, hv'⟩
      let V := (fun u : ℝ => v - u) ⁻¹' U ∩ Ioo l r
      have hV : IsOpen V := (hU.preimage (continuous_const.sub continuous_id)).inter isOpen_Ioo
      have hvV : v ∈ V := ⟨by simpa only [mem_preimage, sub_self] using h0U, hv'⟩
      obtain ⟨u, ⟨hvu, hu'⟩, hu⟩ := mem_closure_iff.mp hv V hV hvV
      obtain ⟨hw, hI, _, _⟩ := hrestart z u hu
      have hreach := hUniform u (Ioo_subset_Icc_self hu') (F.curve z u) (hRange u hu hu') (v - u) hvu
      have hnext : (v, u, F.curve z u) ∈ evolutionDomain F := by
        rwa [add_comm u, sub_add_cancel] at hreach
      obtain ⟨_, hnext⟩ := hnext
      exact hI ▸ hnext
    · push Not at hRange
      obtain ⟨u, hu, hu', hout⟩ := hRange
      obtain ⟨hw, hI, _, _⟩ := hrestart z u hu
      let w : J ×ˢ (univ : Set M) := ⟨(u, F.curve z u), hw⟩
      let I : D13Unified.OpenTimeInterval := ⟨⟨Ioo l r, ⟨u, hu'⟩, ordConnected_Ioo⟩, isOpen_Ioo⟩
      have hconst := constant_solution (X := X) hslab hSlices hout
      have hsub := ((hF w).2.2.2 I (fun _ => F.curve z u) hu' rfl hconst).1
      exact hI ▸ hsub ht'

theorem complete_evolution_on_boundaryless : complete_evolution_on_boundarylessType.{u} := by
  intro n a M _ S hS
  obtain ⟨E, hSE, hES, hBundle, hExists⟩ :=
    TimeDependentEvolution.evolution_exists_on_boundaryless S hS
  refine ⟨E, hSE, hES, hBundle, fun B J hOpen hInterval X hSupp => ?_⟩
  obtain ⟨F, hF, _⟩ :=
    hExists B J hOpen hInterval _ (hOpen.prod isOpen_univ) (fun _ hz => hz.1) X
  exact ⟨F, hF, maximal_domain_eq E B J hOpen hInterval X hSupp F hF⟩

end Geo06.CompactSupportEvolutionCompleteness
