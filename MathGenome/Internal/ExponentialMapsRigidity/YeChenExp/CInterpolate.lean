import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CInterpolate
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CChainClosure
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CIntermediateDomain
import Batteries.Tactic.OpenPrivate
import Mathlib.Order.Zorn
import Mathlib.Topology.Order.Monotone

open Set

namespace YeChenExp

open private chainDomain_isDomain riemannComponent radius_lt radius_le mem_maximal_chain
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CChainClosure

private theorem exists_maximalDomainChain {n : ℕ} {Ω : Fin (n + 1) → Set ℂ}
    (hΩ : IsFiniteDomainChain Ω) :
    ∃ C, Maximal (IsAdmissibleDomainChain Ω) C := by
  have hseed : IsAdmissibleDomainChain Ω (range Ω) := by
    refine ⟨?_, mem_range_self, ?_⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
      exact (le_total i j).elim (fun h => Or.inr (hΩ.1 h)) (fun h => Or.inl (hΩ.1 h))
    · rintro _ ⟨i, rfl⟩
      exact ⟨hΩ.2 i, hΩ.1 (Fin.le_last i), hΩ.1 (Fin.zero_le i)⟩
  have hbound : ∀ family ⊆ {C | IsAdmissibleDomainChain Ω C}, IsChain (· ⊆ ·) family →
      family.Nonempty → ∃ ub ∈ {C | IsAdmissibleDomainChain Ω C}, ∀ D ∈ family, D ⊆ ub := by
    intro family hfamily hchain hne
    have hadm {C} (hC : C ∈ family) : IsAdmissibleDomainChain Ω C := hfamily hC
    refine ⟨⋃₀ family, ⟨?_, ?_, ?_⟩, fun C hC => subset_sUnion_of_mem hC⟩
    · intro U hU V hV _
      obtain ⟨C, hC, hUC⟩ := mem_sUnion.mp hU
      obtain ⟨D, hD, hVD⟩ := mem_sUnion.mp hV
      rcases hchain.total hC hD with hCD | hDC
      · exact (hadm hD).1.total (hCD hUC) hVD
      · exact (hadm hC).1.total hUC (hDC hVD)
    · intro i
      obtain ⟨C, hC⟩ := hne
      exact mem_sUnion.mpr ⟨C, hC, (hadm hC).2.1 i⟩
    · intro U hU
      obtain ⟨C, hC, hUC⟩ := mem_sUnion.mp hU
      exact (hadm hC).2.2 U hUC
  obtain ⟨C, _, hC⟩ :=
    zorn_subset_nonempty {C | IsAdmissibleDomainChain Ω C} hbound (range Ω) hseed
  exact ⟨C, hC⟩

/-- On an inclusion chain, the radius determines the inclusion order. -/
private theorem subset_of_radius_le {C : Set (Set ℂ)} (hc : IsChain (· ⊆ ·) C)
    (hd : ∀ U ∈ C, IsChainDomain U) {U V : Set ℂ} (hU : U ∈ C) (hV : V ∈ C)
    (hr : conformalRadius U 0 ≤ conformalRadius V 0) : U ⊆ V := by
  by_contra h
  exact (not_lt_of_ge hr)
    (radius_lt (hd V hV) (hd U hU) (lt_of_le_not_ge ((hc.total hU hV).resolve_left h) h))

private theorem maximalDomainChain_contains_radius {n : ℕ} {Ω : Fin (n + 1) → Set ℂ}
    (hΩ : IsFiniteDomainChain Ω) {C : Set (Set ℂ)}
    (hC : Maximal (IsAdmissibleDomainChain Ω) C) {r : ℝ}
    (hlo : conformalRadius (Ω (Fin.last n)) 0 ≤ r) (hhi : r ≤ conformalRadius (Ω 0) 0) :
    ∃ U ∈ C, conformalRadius U 0 = r := by
  let S := (fun U => conformalRadius U 0) '' C
  change r ∈ S
  by_contra hmissing
  obtain ⟨hc, hmem, hd⟩ := hC.prop
  have hdom U hU := (hd U hU).1
  have hclosed : IsClosed S := maximalDomainChain_radii_closed Ω C hΩ hC
  let lower := S ∩ Iic r
  let upper := S ∩ Ici r
  have hlne : lower.Nonempty := ⟨_, mem_image_of_mem _ (hmem (Fin.last n)), hlo⟩
  have hune : upper.Nonempty := ⟨_, mem_image_of_mem _ (hmem 0), hhi⟩
  have hlb : BddAbove lower := ⟨r, fun _ h => h.2⟩
  have hub : BddBelow upper := ⟨r, fun _ h => h.2⟩
  have hlmax : sSup lower ∈ lower := (hclosed.inter isClosed_Iic).csSup_mem hlne hlb
  have humin : sInf upper ∈ upper := (hclosed.inter isClosed_Ici).csInf_mem hune hub
  have hlr : sSup lower < r :=
    lt_of_le_of_ne hlmax.2 (fun h => hmissing (h ▸ hlmax.1))
  have hru : r < sInf upper :=
    lt_of_le_of_ne humin.2 (fun h => hmissing (h.symm ▸ humin.1))
  obtain ⟨V, hV, hVl⟩ := hlmax.1
  obtain ⟨U, hU, hUu⟩ := humin.1
  change conformalRadius V 0 = sSup lower at hVl
  change conformalRadius U 0 = sInf upper at hUu
  have hrad : conformalRadius V 0 < conformalRadius U 0 := by
    rw [hVl, hUu]
    exact hlr.trans hru
  have hVU : V ⊂ U :=
    lt_of_le_not_ge (subset_of_radius_le hc hdom hV hU hrad.le)
      (fun h => hrad.not_ge (radius_le (hdom U hU) (hdom V hV) h))
  obtain ⟨W, hWd, hWsc, hW0, hVW, hWU⟩ :=
    exists_intermediate_simplyConnected_domain U V
      (chainDomain_isDomain (hdom U hU)) (chainDomain_isDomain (hdom V hV))
      (hdom U hU).2.2.1 (hdom U hU).2.1 (hdom V hV).2.1 (hdom V hV).2.2.2 hVU
  have hW : IsChainDomain W :=
    ⟨hWd.2.1, hWsc, fun h => (hdom U hU).2.2.1
      (univ_subset_iff.mp (h ▸ hWU.le)), hW0⟩
  have hWC : W ∈ C := by
    apply mem_maximal_chain hC hW ((hd V hV).2.1.trans hVW.le)
      (hWU.le.trans (hd U hU).2.2)
    intro Z hZ
    have hZS : conformalRadius Z 0 ∈ S := mem_image_of_mem _ hZ
    rcases le_total (conformalRadius Z 0) r with hz | hz
    · have hzV : conformalRadius Z 0 ≤ conformalRadius V 0 :=
        hVl.symm ▸ le_csSup hlb (show conformalRadius Z 0 ∈ lower from ⟨hZS, hz⟩)
      exact Or.inr ((subset_of_radius_le hc hdom hZ hV hzV).trans hVW.le)
    · have hUz : conformalRadius U 0 ≤ conformalRadius Z 0 :=
        hUu.symm ▸ csInf_le hub (show conformalRadius Z 0 ∈ upper from ⟨hZS, hz⟩)
      exact Or.inl (hWU.le.trans (subset_of_radius_le hc hdom hU hZ hUz))
  have hWS : conformalRadius W 0 ∈ S := mem_image_of_mem _ hWC
  rcases le_total (conformalRadius W 0) r with hw | hw
  · exact (radius_lt (hdom V hV) hW hVW).not_ge
      (hVl.symm ▸ le_csSup hlb (show conformalRadius W 0 ∈ lower from ⟨hWS, hw⟩))
  · exact (radius_lt hW (hdom U hU) hWU).not_ge
      (hUu.symm ▸ csInf_le hub (show conformalRadius W 0 ∈ upper from ⟨hWS, hw⟩))

theorem exists_chainInterpolation : Specs.YeChenExp.CInterpolate.exists_chainInterpolation_type := by
  classical
  intro n Ω hΩ
  obtain ⟨C, hC⟩ := exists_maximalDomainChain hΩ
  obtain ⟨hc, hmem, hd⟩ := hC.prop
  have hdom U hU := (hd U hU).1
  have hpos (i : Fin (n + 1)) : 0 < conformalRadius (Ω i) 0 :=
    conformalRadius_pos (riemannComponent (hΩ.2 i))
  have hR : 0 < chainInitialRadius Ω := hpos 0
  let ρ (K : ℝ) := chainInitialRadius Ω * Real.exp (-K)
  have hρ (i : Fin (n + 1)) : ρ (chainTime Ω i) = conformalRadius (Ω i) 0 := by
    change chainInitialRadius Ω *
      Real.exp (-Real.log (chainInitialRadius Ω / conformalRadius (Ω i) 0)) = _
    rw [Real.exp_neg, Real.exp_log (div_pos hR (hpos i))]
    field_simp
  have hρanti : StrictAnti ρ := by
    intro K L hKL
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (neg_lt_neg hKL)) hR
  have hρzero : ρ 0 = conformalRadius (Ω 0) 0 := by
    simp [ρ, chainInitialRadius, Specs.YeChenExp.CChainDef.chainInitialRadius]
  have hρend : ρ (chainEndTime Ω) = conformalRadius (Ω (Fin.last n)) 0 := hρ (Fin.last n)
  have hex (K : ℝ) (hK : K ∈ Icc 0 (chainEndTime Ω)) :
      ∃ U ∈ C, conformalRadius U 0 = ρ K :=
    maximalDomainChain_contains_radius hΩ hC
      (hρend ▸ hρanti.antitone hK.2) (hρzero ▸ hρanti.antitone hK.1)
  let U (K : ℝ) := if hK : K ∈ Icc 0 (chainEndTime Ω) then (hex K hK).choose else Ω 0
  have hU (K : ℝ) (hK : K ∈ Icc 0 (chainEndTime Ω)) :
      U K ∈ C ∧ conformalRadius (U K) 0 = ρ K := by
    simpa only [U, dite_eq_left hK] using (hex K hK).choose_spec
  refine ⟨U, ?_, fun K hK => ⟨hdom _ (hU K hK).1, (hU K hK).2⟩, ?_⟩
  · intro K hK L hL hKL
    apply subset_of_radius_le hc hdom (hU L hL).1 (hU K hK).1
    rw [(hU L hL).2, (hU K hK).2]
    exact hρanti.antitone hKL
  · intro i
    have hi : chainTime Ω i ∈ Icc 0 (chainEndTime Ω) := by
      constructor
      · apply hρanti.le_iff_ge.mp
        rw [hρ, hρzero]
        exact radius_le (hΩ.2 i) (hΩ.2 0) (hΩ.1 (Fin.zero_le i))
      · apply hρanti.le_iff_ge.mp
        rw [hρend, hρ]
        exact radius_le (hΩ.2 _) (hΩ.2 i) (hΩ.1 (Fin.le_last i))
    have heq := (hU _ hi).2.trans (hρ i)
    exact (subset_of_radius_le hc hdom (hU _ hi).1 (hmem i) heq.le).antisymm
      (subset_of_radius_le hc hdom (hmem i) (hU _ hi).1 heq.ge)

end YeChenExp
