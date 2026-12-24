import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClSign
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClLattes
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClTorsion
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

noncomputable section

open Filter Set Topology
open D12Complex (SphereCoordinate sphereCoordinate)

namespace YeChenII

abbrev flatSignLocalDegree := ClSignSpec.flatSignLocalDegree
abbrev flatSignBranchValues := ClSignSpec.flatSignBranchValues

private theorem two_nsmul_eq_zero_iff_neg {G : Type*} [AddGroup G] (u : G) :
    (2 : ℕ) • u = 0 ↔ u = -u := by
  rw [two_nsmul]
  exact ⟨eq_neg_of_add_eq_zero_left, fun h => (congrArg (fun v => u + v) h).trans (add_neg_cancel u)⟩

private theorem sign_fiber {Λ : FullLattice} {π : FlatTorus Λ → DiskSpec.S}
    (hπ : IsFlatSignQuotient Λ π) (u : FlatTorus Λ) :
    π ⁻¹' {π u} = {u, -u} := by
  ext v
  change π v = π u ↔ v = u ∨ v = -u
  rw [eq_comm (a := π v)]
  exact hπ.fiber_iff u v

private theorem sign_neighborhood (Λ : FullLattice) (z : ℂ) :
    ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ InjOn (flatProjection Λ) U ∧
      (flatProjection Λ z ≠ -flatProjection Λ z →
        ∀ a ∈ U, ∀ b ∈ U, flatProjection Λ b ≠ -flatProjection Λ a) := by
  let p := flatProjection Λ
  obtain ⟨e, he, hz⟩ := exists_flatChart Λ z
  have hp : InjOn p e.target := by
    intro a ha b hb hab
    exact e.symm.injOn ha hb ((he ha).trans (hab.trans (he hb).symm))
  by_cases h : p z = -p z
  · exact ⟨e.target, e.open_target, hz, hp, fun h' => (h' h).elim⟩
  · obtain ⟨b, hb⟩ := exists_flatLatticeBasis Λ
    let : T2Space (FlatTorus Λ) :=
      (flatBasisEquiv Λ b hb).toHomeomorph.isEmbedding.t2Space
    obtain ⟨V, W, hV, hW, hzV, hzW, hd⟩ := t2_separation h
    have hc : Continuous p := QuotientAddGroup.continuous_mk
    refine ⟨e.target ∩ (p ⁻¹' V ∩ (fun w => -p w) ⁻¹' W),
      e.open_target.inter ((hV.preimage hc).inter (hW.preimage hc.neg)),
      ⟨hz, hzV, hzW⟩, hp.mono inter_subset_left, ?_⟩
    intro _ a ha b hb hab
    exact (Set.disjoint_left.mp hd) hb.2.1 (hab ▸ ha.2.2)

private theorem sign_coordinate_data {Λ : FullLattice} {π : FlatTorus Λ → DiskSpec.S}
    (hπ : IsFlatSignQuotient Λ π) :
    ∀ z : ℂ, ContinuousAt (π ∘ flatProjection Λ) z ∧
      ∀ c : SphereCoordinate, π (flatProjection Λ z) ∈ (sphereCoordinate c).source →
        D12Complex.HolomorphicGermAt (sphereCoordinate c ∘ π ∘ flatProjection Λ) z := by
  have h : DiskSpec.PlaneSphereHolomorphicOn univ
      (π ∘ flatProjection Λ) := by
    simpa only [ClFlatSpec.FlatSphereHolomorphicOn, preimage_univ] using hπ.holomorphic
  intro z
  refine ⟨(h.2 z trivial).1, fun c hc => ?_⟩
  exact ((D12Complex.planeSphereHolomorphicAt_iff_chart _ z c hc).mp (h.2 z trivial)).2

private theorem sign_coordinate_order {Λ : FullLattice} {π : FlatTorus Λ → DiskSpec.S}
    (hπ : IsFlatSignQuotient Λ π) (z : ℂ) (c : SphereCoordinate)
    (hc : π (flatProjection Λ z) ∈ (sphereCoordinate c).source) :
    let g := sphereCoordinate c ∘ π ∘ flatProjection Λ
    analyticOrderAt (fun w => g w - g z) z = (flatSignLocalDegree Λ (flatProjection Λ z) : ℕ∞) := by
  classical
  let p := flatProjection Λ
  let g : ℂ → ℂ := sphereCoordinate c ∘ π ∘ p
  change analyticOrderAt (fun w => g w - g z) z = _
  obtain ⟨V, hV, hzV, hpinj, havoid⟩ := sign_neighborhood Λ z
  let Ω := V ∩ (π ∘ p) ⁻¹' (sphereCoordinate c).source
  have hop : IsOpen (sphereCoordinate c).source := by
    cases c
    · exact D12Complex.finiteChart_homeomorph.1
    · exact D12Complex.infinityChart_homeomorph.1
  have hcont : Continuous (π ∘ p) :=
    continuous_iff_continuousAt.mpr fun w => (sign_coordinate_data hπ w).1
  have hΩ : IsOpen Ω := hV.inter (hop.preimage hcont)
  have hzΩ : z ∈ Ω := ⟨hzV, hc⟩
  have hg : D12Complex.HolomorphicOn Ω g :=
    ⟨hΩ, fun w hw => ((sign_coordinate_data hπ w).2 c hw.2).differentiableAt⟩
  have hsign {a b : ℂ} (ha : a ∈ Ω) (hb : b ∈ Ω) (hab : g b = g a) :
      p b = p a ∨ p b = -p a :=
    (hπ.fiber_iff (p a) (p b)).mp
      ((sphereCoordinate c).injOn ha.2 hb.2 hab.symm)
  have hregular (hn : p z ≠ -p z) : InjOn g Ω := by
    intro a ha b hb hab
    rcases hsign ha hb hab.symm with h | h
    · exact hpinj ha.1 hb.1 h.symm
    · exact (havoid hn a ha.1 b hb.1 h).elim
  have hnotConst : ¬ (∀ᶠ w in 𝓝 z, g w = g z) := by
    intro heq
    have hnear : ∀ᶠ w in 𝓝[≠] z, (w ∈ Ω ∧ g w = g z) ∧ w ≠ z :=
      (eventually_nhdsWithin_of_eventually_nhds
        ((show ∀ᶠ w in 𝓝 z, w ∈ Ω from hΩ.mem_nhds hzΩ).and heq)).and self_mem_nhdsWithin
    obtain ⟨w, ⟨hw, hwg⟩, hwz⟩ := hnear.exists
    apply hwz
    by_cases h : p z = -p z
    · apply hpinj hw.1 hzV
      simpa only [← h, or_self] using hsign hzΩ hw hwg
    · exact hregular h hw hzΩ hwg
  obtain ⟨m, hm, r, hr, U, φ, ψ, hzU, hUΩ, hpair, _, hpow, _, hcount, _, horder⟩ :=
    D12Complex.LocalMappingNormalForm.local_mapping_normal_form Ω g z hg hzΩ hnotConst
  have hnear : ∀ᶠ w in 𝓝[≠] (g z), w ∈ Metric.ball (g z) (r ^ m) ∧ w ≠ g z :=
    (eventually_nhdsWithin_of_eventually_nhds
      (Metric.ball_mem_nhds _ (pow_pos hr _))).and self_mem_nhdsWithin
  obtain ⟨w, hw, hwz⟩ := hnear.exists
  let F := {a ∈ U | g a = w}
  have hfin : F.Finite := (hcount w hw hwz).1
  have hcard : F.ncard = m := (hcount w hw hwz).2
  -- The projection embeds the local fiber into a sign orbit.
  have hupper : m ≤ 2 := by
    obtain ⟨a, ha⟩ := (Set.ncard_pos hfin).mp (by rwa [hcard])
    have hsub : ∀ b ∈ F, p b ∈ ({p a, -p a} : Set (FlatTorus Λ)) :=
      fun b hb => hsign (hUΩ ha.1) (hUΩ hb.1) (hb.2.trans ha.2.symm)
    calc
      m = F.ncard := hcard.symm
      _ ≤ ({p a, -p a} : Set (FlatTorus Λ)).ncard :=
        Set.ncard_le_ncard_of_injOn p hsub (hpinj.mono fun b (hb : b ∈ F) => (hUΩ hb.1).1)
      _ ≤ 2 := by simpa using Set.ncard_insert_le (p a) ({-p a} : Set (FlatTorus Λ))
  rw [horder]
  change (m : ℕ∞) = (flatSignLocalDegree Λ (p z) : ℕ∞)
  unfold flatSignLocalDegree ClSignSpec.flatSignLocalDegree
  by_cases ht : (2 : ℕ) • p z = 0
  · have hne : m ≠ 1 := by
      intro hm1
      have hginj : InjOn g U := by
        intro a ha b hb hab
        apply hpair.2.2.2.2.1.injOn ha hb
        have heq : φ a ^ m = φ b ^ m :=
          (hpow a ha).symm.trans ((congrArg (fun t => t - g z) hab).trans (hpow b hb))
        simpa only [hm1, pow_one] using heq
      -- At a fixed point the sign involution lifts to reflection about z.
      let R : ℂ → ℂ := fun w => z + (z - w)
      have hRz : R z = z := by simp [R]
      have hRcont : ContinuousAt R z := continuousAt_const.add (continuousAt_const.sub continuousAt_id)
      have hnear : ∀ᶠ w in 𝓝[≠] z, w ∈ U ∧ R w ∈ U ∧ w ≠ z := by
        have hU := hpair.1.1.mem_nhds hzU
        have hRU : ∀ᶠ w in 𝓝 z, R w ∈ U := hRcont (hRz.symm ▸ hU)
        exact (eventually_nhdsWithin_of_eventually_nhds hU).and
          ((eventually_nhdsWithin_of_eventually_nhds hRU).and self_mem_nhdsWithin)
      obtain ⟨v, hv, hRv, hvz⟩ := hnear.exists
      have hpR : p (R v) = -p v := by
        change p (z + (z - v)) = -p v
        rw [map_add, map_sub, ← add_sub_assoc, ← two_nsmul, ht, zero_sub]
      have heq : g v = g (R v) :=
        congrArg (sphereCoordinate c) ((hπ.fiber_iff _ _).mpr (Or.inr hpR))
      have hwr := hginj hv hRv heq
      change v = z + (z - v) at hwr
      exact hvz (by linear_combination hwr / 2)
    have hm2 : m = 2 := by omega
    simp [ht, hm2]
  · have hsub : InjOn g Ω := hregular ((two_nsmul_eq_zero_iff_neg _).not.mp ht)
    have hm1 : m = 1 := by
      have hle : F.ncard ≤ 1 := (Set.ncard_le_one hfin).mpr
        (fun _ ha _ hb => hsub (hUΩ ha.1) (hUΩ hb.1) (ha.2.trans hb.2.symm))
      omega
    simp [ht, hm1]

theorem flatSign_localDegree : ClSignSpec.flatSign_localDegree_type := by
  classical
  intro Λ π hπ u n
  constructor
  · rintro ⟨_, z, rfl, _, c, hc, _, ho⟩
    exact ENat.natCast_inj.mp (ho.symm.trans (sign_coordinate_order hπ z c hc))
  · rintro rfl
    obtain ⟨z, rfl⟩ : ∃ z, flatProjection Λ z = u := QuotientAddGroup.mk_surjective u
    let c := GermSpec.chosenChart .sphere (π (flatProjection Λ z))
    have hc : π (flatProjection Λ z) ∈ (sphereCoordinate c).source :=
      Germs.chart_valid .sphere _
    have hg := sign_coordinate_data hπ z
    refine ⟨?_, z, rfl, hg.1, c, hc, ?_, sign_coordinate_order hπ z c hc⟩
    · unfold ClSignSpec.flatSignLocalDegree
      split <;> decide
    · exact Complex.analyticAt_iff_eventually_differentiableAt.mpr
        ((D12Complex.holomorphicGermAt_iff_eventually _ _).mp (hg.2 c hc))

theorem flatSign_degree : ClSignSpec.flatSign_degree_type := by
  classical
  intro Λ π hπ y
  obtain ⟨u, rfl⟩ := hπ.surjective y
  have hf : (π ⁻¹' {π u}).Finite := by rw [sign_fiber hπ]; exact (finite_singleton _).insert _
  refine ⟨hf, ?_⟩
  let := hf.fintype
  rw [finsum_eq_finsetSum_of_support_subset (s := Finset.univ) _ (by simp)]
  by_cases ht : (2 : ℕ) • u = 0
  · have hu := (two_nsmul_eq_zero_iff_neg u).mp ht
    have heq (v : π ⁻¹' {π u}) : v.val = u := by
      rcases (hπ.fiber_iff u v.val).mp v.property.symm with h | h
      · exact h
      · exact h.trans hu.symm
    have hcard : Fintype.card (π ⁻¹' {π u}) = 1 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, sign_fiber hπ, ← hu]
      simp
    simp [heq, ClSignSpec.flatSignLocalDegree, ht, hcard]
  · have hne := (two_nsmul_eq_zero_iff_neg u).not.mp ht
    have heq (v : π ⁻¹' {π u}) : flatSignLocalDegree Λ v.val = 1 := by
      rcases (hπ.fiber_iff u v.val).mp v.property.symm with hv | hv
      · simp [show v.val = u from hv, ClSignSpec.flatSignLocalDegree, ht]
      · simp [show v.val = -u from hv, ClSignSpec.flatSignLocalDegree, ht]
    have hcard : Fintype.card (π ⁻¹' {π u}) = 2 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, sign_fiber hπ, ncard_pair hne]
    simp [heq, hcard]

theorem flatSign_branchValues : ClSignSpec.flatSign_branchValues_type := by
  classical
  intro Λ π hπ
  have hc : (flatTorsion Λ 2).ncard = 4 := flatTorsion_card Λ 2 (by decide)
  have hf := Set.finite_of_ncard_ne_zero (hc.trans_ne (by decide))
  have hinj : InjOn π (flatTorsion Λ 2) := by
    intro u hu v _ huv
    rcases (hπ.fiber_iff u v).mp huv with h | h
    · exact h.symm
    · exact ((two_nsmul_eq_zero_iff_neg u).mp hu).trans h.symm
  refine ⟨?_, hf.image π, hinj.ncard_image.trans hc⟩
  ext y
  change (∃ u, (2 : ℕ) • u = 0 ∧ π u = y) ↔
    ∃ u, π u = y ∧ HasFlatSphereMultiplicity Λ π u 2
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, rfl, (flatSign_localDegree Λ π hπ u 2).mpr (by
      simp [ClSignSpec.flatSignLocalDegree, hu])⟩
  · rintro ⟨u, rfl, hu⟩
    refine ⟨u, ?_, rfl⟩
    have h := (flatSign_localDegree Λ π hπ u 2).mp hu
    by_contra ht
    simp [ClSignSpec.flatSignLocalDegree, ht] at h

end YeChenII
