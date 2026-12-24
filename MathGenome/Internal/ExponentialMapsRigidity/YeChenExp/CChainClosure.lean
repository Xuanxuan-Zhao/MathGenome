import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CChainClosure
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CChainDef
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Planar
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch11.HolomorphicCompactness
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch09.Hurwitz
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch05.OpenMapping
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Order.OrderIsoNat
import Mathlib.Topology.Sequences

noncomputable section

open Set Filter D12Complex
open scoped Topology

namespace YeChenExp

abbrev IsAdmissibleDomainChain : Specs.YeChenExp.CChainClosure.IsAdmissibleDomainChain_type :=
  @Specs.YeChenExp.CChainClosure.IsAdmissibleDomainChain

namespace CChainClosure

private theorem zero_mem_disk : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one

private theorem disk_domain : IsDomain unitDisk :=
  ⟨⟨0, zero_mem_disk⟩, Metric.isOpen_ball, (convex_ball (0 : ℂ) 1).isPreconnected⟩

private theorem disk_chainDomain : IsChainDomain unitDisk := by
  refine ⟨disk_domain.2.1, ?_, ?_, zero_mem_disk⟩
  · let : ContractibleSpace unitDisk :=
      (convex_ball (0 : ℂ) 1).contractibleSpace disk_domain.1
    exact inferInstanceAs (SimplyConnectedSpace unitDisk)
  · intro h
    have hz : (1 : ℂ) ∈ unitDisk := h.symm ▸ mem_univ _
    simpa using (mem_ball_zero_iff.mp hz : ‖(1 : ℂ)‖ < 1)

private theorem chainDomain_isDomain {U : Set ℂ} (h : IsChainDomain U) : IsDomain U :=
  ⟨⟨0, h.2.2.2⟩, h.1, h.2.1.isPathConnected.isConnected.isPreconnected⟩

private theorem component_eq {U : Set ℂ} (h : IsChainDomain U) :
    connectedComponentIn U 0 = U :=
  (chainDomain_isDomain h).2.2.connectedComponentIn h.2.2.2

private theorem riemannComponent {U : Set ℂ} (h : IsChainDomain U) :
    IsRiemannComponent U 0 :=
  isRiemannComponent_of_domain h.1 h.2.1 h.2.2.1 h.2.2.2

private theorem radius_lt {U V : Set ℂ} (hU : IsChainDomain U) (hV : IsChainDomain V)
    (h : U ⊂ V) : conformalRadius U 0 < conformalRadius V 0 := by
  apply conformalRadius_lt_of_ssubset (riemannComponent hU) (riemannComponent hV)
  simpa only [component_eq hU, component_eq hV] using h

private theorem radius_le {U V : Set ℂ} (hU : IsChainDomain U) (hV : IsChainDomain V)
    (h : U ⊆ V) : conformalRadius U 0 ≤ conformalRadius V 0 :=
  (eq_or_ssubset_of_subset h).elim (fun h => h ▸ le_rfl) (fun h => (radius_lt hU hV h).le)

private theorem riemann_pair {U : Set ℂ} (h : IsChainDomain U) :
    BiholomorphicPair unitDisk U (normalizedRiemannPair U 0).1 (normalizedRiemannPair U 0).2 ∧
    (normalizedRiemannPair U 0).1 0 = 0 := by
  have hn := (normalized_riemann_pair (riemannComponent h)).2
  rw [component_eq h] at hn
  exact ⟨hn.1, hn.2.1⟩

private theorem radius_ge_of_disk_map {U : Set ℂ} {f : ℂ → ℂ} (hU : IsChainDomain U)
    (hf : HolomorphicOn unitDisk f) (hm : MapsTo f unitDisk U) (hzero : f 0 = 0) :
    ‖deriv f 0‖ ≤ conformalRadius U 0 := by
  have hR : IsRiemannComponent U (f 0) := hzero.symm ▸ riemannComponent hU
  have hcomp : connectedComponentIn U (f 0) = U := hzero.symm ▸ component_eq hU
  have hle := conformalRadius_comp_le (f := f) (riemannComponent disk_chainDomain) hR
    (by simpa only [component_eq disk_chainDomain] using hf)
    (by simpa only [component_eq disk_chainDomain, hcomp] using hm)
  simpa [conformalRadius_unitDisk zero_mem_disk, hzero] using hle

private theorem subset_component {S U : Set ℂ} (hU : IsChainDomain U) (h : U ⊆ S) :
    U ⊆ connectedComponentIn (interior S) 0 :=
  (chainDomain_isDomain hU).2.2.subset_connectedComponentIn hU.2.2.2
    (interior_maximal h hU.1)

private theorem mem_maximal_chain {n : ℕ} {Ω : Fin (n + 1) → Set ℂ}
    {C : Set (Set ℂ)} (hC : Maximal (IsAdmissibleDomainChain Ω) C)
    {U : Set ℂ} (hU : IsChainDomain U) (hlo : Ω (Fin.last n) ⊆ U) (hhi : U ⊆ Ω 0)
    (hcmp : ∀ V ∈ C, U ⊆ V ∨ V ⊆ U) : U ∈ C := by
  apply hC.mem_of_prop_insert
  obtain ⟨hc, hΩ, hd⟩ := hC.prop
  refine ⟨hc.insert (fun V hV _ => hcmp V hV), fun i => mem_insert_of_mem _ (hΩ i), ?_⟩
  intro V hV
  rcases mem_insert_iff.mp hV with rfl | hV
  · exact ⟨hU, hlo, hhi⟩
  · exact hd V hV

private theorem compact_subset_stage {G : ℕ → Set ℂ} (hG : Monotone G)
    (ho : ∀ j, IsOpen (G j)) {K : Set ℂ} (hK : IsCompact K) (hsub : K ⊆ ⋃ j, G j) :
    ∃ j, K ⊆ G j := by
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover G ho hsub
  refine ⟨s.sup id, fun z hz => ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hs hz)
  obtain ⟨hj', hz'⟩ := mem_iUnion.mp hj
  exact hG (Finset.le_sup (f := id) hj') hz'

private theorem increasing_radius_limit {G : ℕ → Set ℂ} (hG : Monotone G)
    (hd : ∀ j, IsChainDomain (G j)) (hU : IsChainDomain (⋃ j, G j)) {a : ℝ}
    (ha : Tendsto (fun j => conformalRadius (G j) 0) atTop (𝓝 a)) :
    a = conformalRadius (⋃ j, G j) 0 := by
  let U := ⋃ j, G j
  have hle (j : ℕ) : conformalRadius (G j) 0 ≤ conformalRadius U 0 :=
    radius_le (hd j) hU (subset_iUnion G j)
  refine le_antisymm (le_of_tendsto' ha hle) ?_
  by_contra! hlt
  have ha0 : 0 ≤ a := le_of_tendsto_of_tendsto' tendsto_const_nhds ha
    (fun j => (conformalRadius_pos (riemannComponent (hd j))).le)
  have hr := conformalRadius_pos (riemannComponent hU)
  obtain ⟨t, hta, ht⟩ := exists_between ((div_lt_iff₀ hr).2 (by simpa using hlt) :
    a / conformalRadius U 0 < 1)
  have ht0 : 0 < t := (div_nonneg ha0 hr.le).trans_lt hta
  let ψ := (normalizedRiemannPair U 0).1
  obtain ⟨⟨hψ, _, hmaps, _, _, _⟩, hzero⟩ := riemann_pair hU
  have hball : Metric.closedBall (0 : ℂ) t ⊆ unitDisk := Metric.closedBall_subset_ball ht
  have hc : ContinuousOn ψ unitDisk := fun z hz => (hψ.2 z hz).continuousAt.continuousWithinAt
  obtain ⟨j, hj⟩ := compact_subset_stage hG (fun j => (hd j).1)
    ((isCompact_closedBall 0 t).image_of_continuousOn (hc.mono hball))
    (image_subset_iff.mpr (hmaps.mono_left hball))
  let F := fun z : ℂ => ψ ((t : ℂ) * z)
  have hscale (z : ℂ) (hz : z ∈ unitDisk) : (t : ℂ) * z ∈ Metric.closedBall 0 t := by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
    exact mul_le_of_le_one_right ht0.le (mem_ball_zero_iff.mp hz).le
  have hF : HolomorphicOn unitDisk F :=
    ⟨disk_domain.2.1, fun z hz =>
      (hψ.2 _ (hball (hscale z hz))).comp z
        ((differentiableAt_const (t : ℂ)).mul differentiableAt_id)⟩
  have hmapF : MapsTo F unitDisk (G j) := fun z hz => hj ⟨_, hscale z hz, rfl⟩
  have hF0 : F 0 = 0 := by simpa [F] using hzero
  have hder : ‖deriv F 0‖ = t * conformalRadius U 0 := by
    have hl : HasDerivAt (fun z : ℂ => (t : ℂ) * z) (t : ℂ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (t : ℂ))
    have hp : HasDerivAt ψ (deriv ψ 0) ((fun z : ℂ => (t : ℂ) * z) 0) := by
      simpa using (hψ.2 0 zero_mem_disk).hasDerivAt
    have h := hp.comp 0 hl
    have hd' : HasDerivAt F (deriv ψ 0 * (t : ℂ)) 0 := by
      simpa [F, Function.comp_def] using h
    rw [hd'.deriv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, mul_comm]
    rfl
  have hbound := radius_ge_of_disk_map (hd j) hF hmapF hF0
  have hjle : conformalRadius (G j) 0 ≤ a :=
    (show Monotone (fun k => conformalRadius (G k) 0) from
      fun k l h => radius_le (hd k) (hd l) (hG h)).ge_of_tendsto ha j
  exact (not_lt_of_ge (hjle.trans' (hder ▸ hbound))) (by
    simpa only [mul_comm] using (div_lt_iff₀ hr).mp hta)


/-- Schwarz's lemma in the coordinates of the first domain bounds the image of
each compact subdisk inside a fixed compact subset of that domain. -/
private theorem riemann_maps_locally_bounded {G : ℕ → Set ℂ} (hG : Antitone G)
    (hd : ∀ j, IsChainDomain (G j)) :
    Specs.D12Complex.Ch11.HolomorphicCompactness.LocallyBounded_value unitDisk
      (range fun j => (normalizedRiemannPair (G j) 0).1) := by
  intro K hK hsub
  let ψ := (normalizedRiemannPair (G 0) 0).1
  let φ := (normalizedRiemannPair (G 0) 0).2
  obtain ⟨⟨hψ, hφ, _, hφmap, hleft, hright⟩, hzero⟩ := riemann_pair (hd 0)
  have hφ0 : φ 0 = 0 := by
    simpa only [hzero] using hleft zero_mem_disk
  have hz (j : ℕ) (z : ℂ) (hz : z ∈ unitDisk) :
      ‖φ ((normalizedRiemannPair (G j) 0).1 z)‖ ≤ ‖z‖ := by
    obtain ⟨⟨hf, _, hmap, _, _, _⟩, hf0⟩ := riemann_pair (hd j)
    have hs (w : ℂ) (hw : w ∈ unitDisk) :
        (normalizedRiemannPair (G j) 0).1 w ∈ G 0 := hG (Nat.zero_le j) (hmap hw)
    exact Complex.norm_le_norm_of_mapsTo_ball
      (fun w hw => ((hφ.2 _ (hs w hw)).comp w (hf.2 w hw)).differentiableWithinAt)
      (fun w hw => Metric.ball_subset_closedBall (hφmap (hs w hw)))
      (show φ ((normalizedRiemannPair (G j) 0).1 0) = 0 by rw [hf0, hφ0])
      (mem_ball_zero_iff.mp hz)
  obtain ⟨w, hw, hmax⟩ := (hK.insert 0).exists_isMaxOn (insert_nonempty 0 K)
    (continuous_norm.continuousOn (s := insert 0 K))
  have hw' : w ∈ unitDisk := by
    rcases mem_insert_iff.mp hw with rfl | hw
    · exact zero_mem_disk
    · exact hsub hw
  have hball : Metric.closedBall (0 : ℂ) ‖w‖ ⊆ unitDisk :=
    Metric.closedBall_subset_ball (mem_ball_zero_iff.mp hw')
  have hcont : ContinuousOn ψ (Metric.closedBall 0 ‖w‖) :=
    fun z hz => (hψ.2 _ (hball hz)).continuousAt.continuousWithinAt
  have hc := (isCompact_closedBall 0 ‖w‖).image_of_continuousOn hcont
  obtain ⟨M, hM, hb⟩ := hc.isBounded.exists_pos_norm_le
  refine ⟨M, hM.le, ?_⟩
  rintro _ ⟨j, rfl⟩ z hzK
  have hs := hG (Nat.zero_le j) ((riemann_pair (hd j)).1.2.2.1 (hsub hzK))
  exact hb _ ⟨_, mem_closedBall_zero_iff.mpr ((hz j z (hsub hzK)).trans
    (hmax (mem_insert_of_mem _ hzK))), hright hs⟩

private theorem decreasing_radius_limit {G : ℕ → Set ℂ} (hG : Antitone G)
    (hd : ∀ j, IsChainDomain (G j))
    (hU : IsChainDomain (connectedComponentIn (interior (⋂ j, G j)) 0)) {a : ℝ}
    (ha : Tendsto (fun j => conformalRadius (G j) 0) atTop (𝓝 a)) :
    a = conformalRadius (connectedComponentIn (interior (⋂ j, G j)) 0) 0 := by
  let U := connectedComponentIn (interior (⋂ j, G j)) 0
  have hUG (j : ℕ) : U ⊆ G j :=
    (connectedComponentIn_subset _ _).trans (interior_subset.trans (iInter_subset G j))
  have hle : conformalRadius U 0 ≤ a := le_of_tendsto_of_tendsto' tendsto_const_nhds ha
    (fun j => radius_le hU (hd j) (hUG j))
  have ha0 : 0 < a := (conformalRadius_pos (riemannComponent hU)).trans_le hle
  let f := fun j => (normalizedRiemannPair (G j) 0).1
  have hf (j : ℕ) : HolomorphicOn unitDisk (f j) := (riemann_pair (hd j)).1.1
  have hf0 (j : ℕ) : f j 0 = 0 := (riemann_pair (hd j)).2
  obtain ⟨σ, g, hσ, hg, hconv⟩ := HolomorphicCompactness.subsequence_holomorphic_limit
    unitDisk (range f) disk_domain.2.1 (by rintro _ ⟨j, rfl⟩; exact hf j)
    (riemann_maps_locally_bounded hG hd) f (fun j => mem_range_self j)
  have hg0 : g 0 = 0 :=
    tendsto_nhds_unique (hconv.tendsto_at zero_mem_disk)
      (by simpa only [hf0] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) _ _))
  have hdiff : ∀ᶠ j in atTop, DifferentiableOn ℂ (f (σ j)) unitDisk :=
    Eventually.of_forall fun j w hw => ((hf (σ j)).2 w hw).differentiableWithinAt
  have hder := ((hconv.deriv hdiff disk_domain.2.1).tendsto_at zero_mem_disk).norm
  have heqa : ‖deriv g 0‖ = a :=
    tendsto_nhds_unique hder (ha.comp hσ.tendsto_atTop)
  have hnc : ¬ ∃ c : ℂ, ∀ z ∈ unitDisk, g z = c := by
    rintro ⟨c, hc⟩
    have he : g =ᶠ[𝓝 0] fun _ => c :=
      Filter.mem_of_superset (disk_domain.2.1.mem_nhds zero_mem_disk) hc
    have hzero : deriv g 0 = 0 := he.deriv_eq.trans (deriv_const _ _)
    exact ha0.ne' (by simpa only [hzero, norm_zero] using heqa.symm)
  have hmaps (m : ℕ) : MapsTo g unitDisk (G m) := by
    intro z hz
    by_contra hnot
    let H := fun j w => f (σ (j + m)) w - g z
    let h := fun w => g w - g z
    have hH (j : ℕ) : HolomorphicOn unitDisk (H j) :=
      ⟨disk_domain.2.1, fun w hw => ((hf (σ (j + m))).2 w hw).sub (differentiableAt_const (g z))⟩
    have hh : HolomorphicOn unitDisk h :=
      ⟨disk_domain.2.1, fun w hw => (hg.2 w hw).sub (differentiableAt_const (g z))⟩
    have hconv' : TendstoLocallyUniformlyOn H h atTop unitDisk := by
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact disk_domain.2.1] at hconv ⊢
      intro K hKU hK
      have hKconv := Metric.tendstoUniformlyOn_iff.mp (hconv K hKU hK)
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [(tendsto_add_atTop_nat m).eventually (hKconv ε hε)] with j hj w hw
      simpa only [h, H, dist_sub_right] using hj w hw
    have homit (j : ℕ) (w : ℂ) (hw : w ∈ unitDisk) : H j w ≠ 0 := by
      intro he
      have hmem := (riemann_pair (hd (σ (j + m)))).1.2.2.1 hw
      have hij : m ≤ σ (j + m) := (Nat.le_add_left m j).trans (hσ.id_le (j + m))
      exact hnot ((sub_eq_zero.mp he) ▸ hG hij hmem)
    rcases Hurwitz.zero_free_or_identically_zero unitDisk H h disk_domain hH hh hconv' homit
      with hfree | hconst
    · exact hfree z hz (sub_self _)
    · exact hnc ⟨g z, fun w hw => sub_eq_zero.mp (hconst hw)⟩
  have himage := OpenMapping.image_open_of_nonconstant unitDisk g disk_domain hg hnc
    unitDisk disk_domain.2.1 subset_rfl
  have hmapsU : MapsTo g unitDisk U := by
    have hsub : g '' unitDisk ⊆ interior (⋂ j, G j) :=
      interior_maximal (image_subset_iff.mpr (fun z hz => mem_iInter.mpr
        (fun j => hmaps j hz))) himage
    have hpre : IsPreconnected (g '' unitDisk) :=
      disk_domain.2.2.image g (fun z hz => (hg.2 z hz).continuousAt.continuousWithinAt)
    have hmem : (0 : ℂ) ∈ g '' unitDisk := ⟨0, zero_mem_disk, hg0⟩
    exact image_subset_iff.mp (hpre.subset_connectedComponentIn hmem hsub)
  exact le_antisymm (heqa ▸ radius_ge_of_disk_map hU hg hmapsU hg0) hle


private theorem increasing_chain_limit {n : ℕ} {Ω : Fin (n + 1) → Set ℂ}
    {C : Set (Set ℂ)} (hC : Maximal (IsAdmissibleDomainChain Ω) C)
    {G : ℕ → Set ℂ} (hG : Monotone G) (hm : ∀ j, G j ∈ C) {a : ℝ}
    (ha : Tendsto (fun j => conformalRadius (G j) 0) atTop (𝓝 a)) :
    a ∈ (fun U => conformalRadius U 0) '' C := by
  obtain ⟨hc, hΩ, hd⟩ := hC.prop
  have hdom (j : ℕ) := (hd (G j) (hm j)).1
  obtain ⟨hu, hsc⟩ := increasing_domain_union G hG (fun j => chainDomain_isDomain (hdom j))
    (fun j => (hdom j).2.1)
  have hhi : (⋃ j, G j) ⊆ Ω 0 := iUnion_subset fun j => (hd _ (hm j)).2.2
  have hlo : Ω (Fin.last n) ⊆ ⋃ j, G j :=
    (hd _ (hm 0)).2.1.trans (subset_iUnion G 0)
  have hU : IsChainDomain (⋃ j, G j) :=
    ⟨hu.2.1, hsc, fun he => (hd _ (hΩ 0)).1.2.2.1
      (univ_subset_iff.mp (he ▸ hhi)), hlo (hd _ (hΩ (Fin.last n))).1.2.2.2⟩
  have hmem : (⋃ j, G j) ∈ C := by
    apply mem_maximal_chain hC hU hlo hhi
    intro V hV
    by_cases h : ∀ j, G j ⊆ V
    · exact Or.inl (iUnion_subset h)
    · obtain ⟨j, hj⟩ := not_forall.mp h
      exact Or.inr (((hc.total (hm j) hV).resolve_left hj).trans (subset_iUnion G j))
  exact ⟨_, hmem, (increasing_radius_limit hG hdom hU ha).symm⟩

private theorem decreasing_chain_limit {n : ℕ} {Ω : Fin (n + 1) → Set ℂ}
    {C : Set (Set ℂ)} (hC : Maximal (IsAdmissibleDomainChain Ω) C)
    {G : ℕ → Set ℂ} (hG : Antitone G) (hm : ∀ j, G j ∈ C) {a : ℝ}
    (ha : Tendsto (fun j => conformalRadius (G j) 0) atTop (𝓝 a)) :
    a ∈ (fun U => conformalRadius U 0) '' C := by
  let U := connectedComponentIn (interior (⋂ j, G j)) (0 : ℂ)
  obtain ⟨hc, hΩ, hd⟩ := hC.prop
  have hdom (j : ℕ) := (hd (G j) (hm j)).1
  have hlow := (hd _ (hΩ (Fin.last n))).1
  have hlo' : Ω (Fin.last n) ⊆ ⋂ j, G j := subset_iInter fun j => (hd _ (hm j)).2.1
  have hlo : Ω (Fin.last n) ⊆ U := subset_component hlow hlo'
  have hhi' (j : ℕ) : U ⊆ G j :=
    (connectedComponentIn_subset _ _).trans (interior_subset.trans (iInter_subset G j))
  have hhi : U ⊆ Ω 0 := (hhi' 0).trans (hd _ (hm 0)).2.2
  obtain ⟨hu, hsc⟩ := decreasing_domain_component G hG (fun j => chainDomain_isDomain (hdom j))
    (fun j => (hdom j).2.1) 0 (interior_maximal hlo' hlow.1 hlow.2.2.2)
  have hU : IsChainDomain U :=
    ⟨hu.2.1, hsc, fun he => (hd _ (hΩ 0)).1.2.2.1
      (univ_subset_iff.mp (he ▸ hhi)), hlo hlow.2.2.2⟩
  have hmem : U ∈ C := by
    apply mem_maximal_chain hC hU hlo hhi
    intro V hV
    by_cases h : ∀ j, V ⊆ G j
    · exact Or.inr (subset_component (hd _ hV).1 (subset_iInter h))
    · obtain ⟨j, hj⟩ := not_forall.mp h
      exact Or.inl ((hhi' j).trans ((hc.total hV (hm j)).resolve_left hj))
  exact ⟨_, hmem, (decreasing_radius_limit hG hdom hU ha).symm⟩

end CChainClosure

open CChainClosure in
theorem maximalDomainChain_radii_closed :
    Specs.YeChenExp.CChainClosure.maximalDomainChain_radii_closed_type := by
  classical
  intro n Ω C _ hC
  apply IsSeqClosed.isClosed
  intro r a hr ha
  choose G hG hrad using hr
  obtain ⟨σ, hσ | hσ⟩ := exists_increasing_or_nonincreasing_subseq (· ⊆ ·) G
  all_goals
    have ht := ha.comp σ.strictMono.tendsto_atTop
    have hconv : Tendsto (fun j => conformalRadius (G (σ j)) 0) atTop (𝓝 a) := by
      simpa only [Function.comp_def, hrad] using ht
  · apply increasing_chain_limit hC _ (fun j => hG (σ j)) hconv
    intro i j hij
    rcases hij.lt_or_eq with hij | rfl
    · exact hσ i j hij
    · exact subset_rfl
  · apply decreasing_chain_limit hC _ (fun j => hG (σ j)) hconv
    intro i j hij
    rcases hij.lt_or_eq with hij | rfl
    · exact (hC.prop.1.total (hG (σ i)) (hG (σ j))).resolve_left (hσ i j hij)
    · exact subset_rfl

end YeChenExp
