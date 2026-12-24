import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LNondiscrete
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LReturnComponent
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LTimeGroup
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M164
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LDiscreteCap
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LInitialIso
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LReturnComponent
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LTimeGroup
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M164
noncomputable section

open Set Filter Function Metric Topology D12Complex
open scoped Topology

namespace YeChenExp

open Specs.YeChenExp
open Specs.YeChenExp.MCap (IsNonconstantEffectiveSourceImageLimit)
open Specs.YeChenExp.MImages (SourceDiskData sourceImage IsSourceImageLimit)
open private locallyUniformly_of_holomorphicConvergesOn locallyUniformly_comp
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LInitialIso
open private sphereMetric sphere_dist from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NormalUltra

private theorem pair_continuousOn {A B : Set ℂ} {f g : ℂ → ℂ}
    (h : BiholomorphicPair A B f g) : ContinuousOn f A :=
  fun z hz => (h.1.2 z hz).continuousAt.continuousWithinAt

section SourceImages

attribute [local instance] sphereMetric

private theorem sourceLimit_tendsto {c U r H i P}
    (h : IsSourceImageLimit c U r H i P) {z : ℂ} (hz : z ∈ Base.unitDisk) :
    Tendsto (fun n => sphereFinite (sourceImage c r H n (i n) z)) (freeFilter U) (𝓝 (P z)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h.2 {z} isCompact_singleton (singleton_subset_iff.mpr hz) ε hε] with n hn
  rw [dist_comm, sphere_dist]
  exact hn z (mem_singleton z)

private theorem sourceLimit_initialIterate
    {c U r d a} {H : SourceDiskData} {X J G : ℂ → ℂ}
    (hc : c ≠ 0) (hr : IsScale U r) (hd : PositiveTime U d)
    (ha : a ∈ identityConvergenceSet c U r d) (hq : H.q = d)
    (hX : BiholomorphicPair Base.unitDisk (returnComponent c U r d a) X J)
    (hchart : HolomorphicConvergesOn (freeFilter U) (fun _ => Base.unitDisk) Base.unitDisk
      (fun n z => H.chart n (d n) z / (r n : ℂ)) X)
    {i : ℕ → ℕ} (hi : IsNonconstantEffectiveSourceImageLimit c U r H i G) :
    ∃ Q P : ℂ → ℂ, let A := returnComponent c U r d a
      let C := returnComponent c U r d (Q a)
      EqOn G (Q ∘ X) Base.unitDisk ∧
      BiholomorphicPair A C Q P ∧
      HolomorphicConvergesOn (freeFilter U) (fun _ => univ) C (rescaledIterate c r i) P := by
  let A := returnComponent c U r d a
  let k : ℕ → ℕ := fun n => d n - i n
  let χ : ℕ → ℂ → ℂ := fun n z => H.chart n (d n) z / (r n : ℂ)
  have hk : ∀ᶠ n in freeFilter U, k n ≤ d n := Eventually.of_forall fun _ => Nat.sub_le _ _
  have hχ := locallyUniformly_of_holomorphicConvergesOn hchart
  have heq (n : ℕ) (z : ℂ) : Scales.rescaledIterate c r k n (χ n z) =
      sourceImage c r H n (i n) z := by
    have hn : (r n : ℂ) ≠ 0 := by exact_mod_cast (hr.1 n).ne'
    simp only [Scales.rescaledIterate, k, χ, mul_div_cancel₀ _ hn]
    change _ = (Exp.f c)^[H.q n - i n] (H.chart n (H.q n) z) / (r n : ℂ)
    rw [hq]
  have : (freeFilter U).NeBot := U.1.neBot
  obtain ⟨L, hL, hcst | ⟨Q, hQ, _, _, hconv⟩⟩ := initialIterate_limit hc hr hd ha hk
  · obtain ⟨b, hb⟩ := hcst
    have hconst (z : ℂ) (hz : z ∈ Base.unitDisk) : sphereFinite (G z) = b := by
      obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hX.2.1.1 (X z) (hX.2.2.1 hz)
      let K := closedBall (X z) (ρ / 2)
      have hKA : K ⊆ A :=
        (closedBall_subset_ball (half_lt_self hρ)).trans hball
      have hχK : ∀ᶠ n in freeFilter U, χ n z ∈ K :=
        (hχ.tendsto_at hz).eventually (closedBall_mem_nhds _ (half_pos hρ))
      have hlim : Tendsto (fun n => sphereFinite (sourceImage c r H n (i n) z))
          (freeFilter U) (𝓝 b) := by
        apply Metric.tendsto_nhds.mpr
        intro ε hε
        filter_upwards [hχK, (hL K (isCompact_closedBall _ _) hKA).2 ε hε] with n hn hn'
        rw [dist_comm, sphere_dist, ← heq]
        simpa only [hb (hKA hn), comp_apply, Base.chordal] using hn' (χ n z) hn
      exact tendsto_nhds_unique (sourceLimit_tendsto hi.2.2.1 hz) hlim
    obtain ⟨z, hz, w, hw, hne⟩ := hi.2.2.2
    exact (hne (sphereFinite_injective ((hconst z hz).trans (hconst w hw).symm))).elim
  · have hcomp := locallyUniformly_comp hX.1.1 hX.2.1.1
        (fun z hz => (hQ.1.2 z hz).continuousAt.continuousWithinAt) (pair_continuousOn hX)
        hX.2.2.1 (locallyUniformly_of_holomorphicConvergesOn hconv) hχ
    have hG : EqOn G (Q ∘ X) Base.unitDisk := by
      intro z hz
      apply sphereFinite_injective
      apply tendsto_nhds_unique (sourceLimit_tendsto hi.2.2.1 hz)
      have hpoint : Tendsto (fun n => sourceImage c r H n (i n) z) (freeFilter U)
          (𝓝 ((Q ∘ X) z)) :=
        (hcomp.tendsto_at hz).congr' (Eventually.of_forall fun n => heq n z)
      exact continuous_sphereFinite.continuousAt.tendsto.comp hpoint
    obtain ⟨_, P, hQP, hP⟩ := initialIterate_biholomorphic hc hr hd ha hk hconv hQ.2
    have hki : (fun n => d n - k n) =ᶠ[freeFilter U] i := by
      filter_upwards [hi.2.1] with n hn
      rw [hq] at hn
      dsimp [k]
      omega
    refine ⟨Q, P, hG, hQP, hP.1, ?_, ?_⟩
    · filter_upwards [hP.2.1, rescaledIterate_congr c U r _ _ hki] with n hn he
      rwa [← he]
    · intro K hK hKC
      refine ⟨(hP.2.2 hK hKC).1, ?_⟩
      exact (hP.2.2 hK hKC).2.congr ((rescaledIterate_congr c U r _ _ hki).mono fun _ he _ _ => congrFun he _)

end SourceImages

private theorem transition_limit {c U r} {i j : ℕ → ℕ} {A C : Set ℂ} {Q P R S : ℂ → ℂ}
    (hr : IsScale U r) (hij : ∀ᶠ n in freeFilter U, i n ≤ j n)
    (hi : BiholomorphicPair A C Q P) (hj : BiholomorphicPair A C R S)
    (hP : HolomorphicConvergesOn (freeFilter U) (fun _ => univ) C (rescaledIterate c r i) P)
    (hS : HolomorphicConvergesOn (freeFilter U) (fun _ => univ) C (rescaledIterate c r j) S) :
    TendstoLocallyUniformlyOn (rescaledIterate c r (fun n => j n - i n)) (S ∘ Q)
      (freeFilter U) A := by
  have : (freeFilter U).NeBot := U.1.neBot
  have himage : P '' C = A :=
    subset_antisymm (image_subset_iff.mpr hi.2.2.2.1)
      (fun z hz => ⟨Q z, hi.2.2.1 hz, hi.2.2.2.2.1 hz⟩)
  obtain ⟨V, g, L, _, _, hpair, happ, hL, _⟩ :=
    inverseOnCompacta (freeFilter U) (fun _ => univ) C (rescaledIterate c r i) P hP
      hi.2.2.2.2.2.injOn
  rw [himage] at hpair hL
  have hg : EqOn g Q A := by
    intro z hz
    conv_lhs => rw [← hi.2.2.2.2.1 hz]
    exact hpair.2.2.2.2.1 (hi.2.2.1 hz)
  have hcomp := locallyUniformly_comp hi.1.1 hi.2.1.1
    (fun z hz => (hj.2.1.2 z hz).continuousAt.continuousWithinAt)
    (fun z hz => (hpair.2.1.2 z hz).continuousAt.continuousWithinAt)
    hpair.2.2.2.1 (locallyUniformly_of_holomorphicConvergesOn hS)
    (locallyUniformly_of_holomorphicConvergesOn hL)
  apply TendstoLocallyUniformlyOn.congr_right _ (fun z hz => congrArg S (hg hz))
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hi.1.1).mpr
  intro K hKA hK
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact hi.1.1).mp hcomp K hKA hK
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε, (hL.2.2 hK hKA).1,
    happ, rescaledIterate_sub_comp c U r i j hr hij] with n hn hKn hp he z hz
  have heval := congrFun he (L n z)
  simp only [comp_apply, hp.2.2.2.2.2 (hKn hz)] at heval
  simpa only [comp_apply, ← heval] using hn z hz

private theorem exists_displaced_chart_cap {A : Set ℂ} {X J : ℂ → ℂ}
    (hX : BiholomorphicPair Base.unitDisk A X J) (B : Subgroup (Aut A))
    (hdisc : DiscreteTopology B) (hcomm : ∀ f g : B, f * g = g * f) :
    ∃ ξ ∈ Base.T, ∃ s : ℝ, 0 < s ∧ s < 1 ∧
      let E := Base.unitDisk ∩ Base.disk ξ s
      ∀ f ∈ B, f ≠ 1 → ∀ z ∈ E, ∀ w ∈ E, Aut.toPlaneMap f (X z) ≠ X w := by
  classical
  let e := Aut.homeomorphOfPair hX
  let he := Aut.holomorphicEquiv_homeomorphOfPair hX
  let φ := Aut.congr e he
  let D := B.comap φ.toMonoidHom
  have hDdisc : DiscreteTopology D := by
    let := hdisc
    exact (((Aut.congrHomeomorph e he).isEmbedding.comp IsEmbedding.subtypeVal).codRestrict
      (B : Set (Aut A)) (fun x : D => x.property)).discreteTopology
  have hDcomm : ∀ f ∈ D, ∀ g ∈ D, Commute f g := by
    intro f hf g hg
    apply φ.injective
    simp only [map_mul]
    exact congrArg Subtype.val (hcomm ⟨φ f, hf⟩ ⟨φ g, hg⟩)
  obtain ⟨S, _, hS, hcap⟩ := LDiscreteCap.discrete_abelian_displaced_cap D hDdisc hDcomm
  have hpts : ({1, -1, Complex.I} : Finset ℂ).card = 3 := by
    have h₁ : (1 : ℂ) ≠ -1 := by norm_num
    have h₂ : (1 : ℂ) ≠ Complex.I := by
      intro h
      have := congrArg Complex.im h
      simp at this
    have h₃ : (-1 : ℂ) ≠ Complex.I := by
      intro h
      have := congrArg Complex.im h
      simp at this
    simp [h₁, h₂, h₃]
  obtain ⟨ξ, hξ, hξS⟩ : ∃ ξ ∈ Base.T, ξ ∉ S := by
    by_contra! hall
    have hsub : ({1, -1, Complex.I} : Finset ℂ) ⊆ S := by
      intro x hx
      apply hall
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp [Base.T]
    have h := Finset.card_le_card hsub
    omega
  obtain ⟨s, hs, hs', hdisp⟩ := hcap ξ hξ hξS
  refine ⟨ξ, hξ, s, hs, hs', ?_⟩
  intro E f hf hf1 z hz w hw hfw
  let F := φ.symm f
  have hF : F ∈ D := by
    change φ (φ.symm f) ∈ B
    simpa using hf
  have hF1 : F ≠ 1 := by
    intro h
    apply hf1
    simpa [F] using congrArg φ h
  have heval : e (F ⟨z, hz.1⟩) = e ⟨w, hw.1⟩ := by
    have hfz : φ F (e ⟨z, hz.1⟩) = f (e ⟨z, hz.1⟩) :=
      congrArg (fun g : Aut A => g (e ⟨z, hz.1⟩)) (φ.apply_symm_apply f)
    rw [Aut.congr_apply, e.symm_apply_apply] at hfz
    refine hfz.trans (Subtype.ext ?_)
    rw [← Aut.toPlaneMap_apply_coe]
    exact hfw
  have hval := congrArg Subtype.val (e.injective heval)
  have hm : w ∈ Aut.toPlaneMap F '' (Base.unitDisk ∩ Base.disk ξ s) :=
    ⟨z, hz, (Aut.toPlaneMap_apply_coe F ⟨z, hz.1⟩).trans hval⟩
  exact Set.disjoint_left.mp (hdisp F hF hF1) hm hw

private theorem disjoint_source_cap_images {c μ U r d a} {H : SourceDiskData} {X J : ℂ → ℂ}
    (hno : Specs.YeChenExp.LTimeGroup.positiveReturnLimit_ne_one_type)
    (hreg : MRegime.MRegime c μ) (hr : IsScale U r) (hd : PositiveTime U d)
    (ha : a ∈ identityConvergenceSet c U r d) (hq : H.q = d)
    (hX : BiholomorphicPair Base.unitDisk (returnComponent c U r d a) X J)
    (hchart : HolomorphicConvergesOn (freeFilter U) (fun _ => Base.unitDisk) Base.unitDisk
      (fun n z => H.chart n (d n) z / (r n : ℂ)) X)
    {E : Set ℂ} (hE : E ⊆ Base.unitDisk)
    (hdisp : let A := returnComponent c U r d a
      ∀ f ∈ returnGroup c U r A, f ≠ 1 →
        ∀ z ∈ E, ∀ w ∈ E, Aut.toPlaneMap f (X z) ≠ X w)
    {i j : ℕ → ℕ} {G K : ℂ → ℂ}
    (hi : IsNonconstantEffectiveSourceImageLimit c U r H i G)
    (hj : IsNonconstantEffectiveSourceImageLimit c U r H j K)
    (hij : ∀ᶠ n in freeFilter U, i n < j n) :
    Disjoint (G '' E) (K '' E) := by
  let A := returnComponent c U r d a
  have hA : IsOpen A := hX.2.1.1
  have hAne : A.Nonempty := ⟨a, mem_connectedComponentIn ha⟩
  obtain ⟨Q, P, hG, hQP, hP⟩ := sourceLimit_initialIterate hreg.1.1 hr hd ha hq hX hchart hi
  obtain ⟨R, S, hK, hRS, hS⟩ := sourceLimit_initialIterate hreg.1.1 hr hd ha hq hX hchart hj
  apply Set.disjoint_left.mpr
  rintro v ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
  have hzA := hX.2.2.1 (hE hz)
  have hwA := hX.2.2.1 (hE hw)
  have hmeet : R (X w) = Q (X z) := (hK (hE hw)).symm.trans (hwz.trans (hG (hE hz)))
  have hC : returnComponent c U r d (R a) = returnComponent c U r d (Q a) := by
    unfold returnComponent
    have h₁ := connectedComponentIn_eq (hQP.2.2.1 hzA)
    have h₂ := connectedComponentIn_eq (hRS.2.2.1 hwA)
    rw [hmeet] at h₂
    exact h₂.trans h₁.symm
  rw [hC] at hRS hS
  have hpair : BiholomorphicPair A A (S ∘ Q) (P ∘ R) := by
    refine ⟨⟨hA, ?_⟩, ⟨hA, ?_⟩, hRS.2.2.2.1.comp hQP.2.2.1,
      hQP.2.2.2.1.comp hRS.2.2.1, ?_, ?_⟩
    · exact fun z hz => (hRS.2.1.2 _ (hQP.2.2.1 hz)).comp z (hQP.1.2 z hz)
    · exact fun z hz => (hQP.2.1.2 _ (hRS.2.2.1 hz)).comp z (hRS.1.2 z hz)
    · intro z hz
      simp only [comp_apply, hRS.2.2.2.2.2 (hQP.2.2.1 hz), hQP.2.2.2.2.1 hz]
    · intro z hz
      simp only [comp_apply, hQP.2.2.2.2.2 (hRS.2.2.1 hz), hRS.2.2.2.2.1 hz]
  obtain ⟨F, hF, _⟩ := Aut.exists_eqOn_of_biholomorphicPair hpair
  let k : ℕ → ℕ := fun n => j n - i n
  have hlim := transition_limit hr (hij.mono fun _ hn => hn.le) hQP hRS hP hS
  have hkeff : k ∈ effectiveTimes c U r := by
    obtain ⟨δ, hδ, he⟩ := (mem_effectiveTimes_iff c U r j hr).mp hj.1
    exact (mem_effectiveTimes_iff c U r k hr).mpr
      ⟨δ, hδ, he.mono fun n hn l hl hle => hn l hl (hle.trans (Nat.sub_le _ _))⟩
  have hret : PositiveReturnLimit c U r A (signedOfNat U k) F :=
    ⟨k, rfl, hij.mono (fun _ hn => Nat.sub_pos_of_lt hn), hkeff,
      hlim.congr_right (fun _ hz => (hF hz).symm)⟩
  have hFmem : F ∈ returnGroup c U r A := Subgroup.subset_closure ⟨_, hret⟩
  refine hdisp F hFmem (hno hreg hr hA hAne hret) z hz w hw ?_
  rw [hF hzA, comp_apply, ← hmeet]
  exact hRS.2.2.2.2.1 hwA

/-- Nondiscreteness from the maximal-return chart, the positive-time group
statements, and the common-cap obstruction. -/
theorem returnGroup_nondiscrete_conditional
    (hcomponent : Specs.YeChenExp.LReturnComponent.maximalReturnComponent_type)
    (hno : Specs.YeChenExp.LTimeGroup.positiveReturnLimit_ne_one_type)
    (hgroup : Specs.YeChenExp.LTimeGroup.signedReturnTimes_group_type)
    (hnocap : Specs.YeChenExp.M164.source_no_forbidden_cap_type) :
    Specs.YeChenExp.LNondiscrete.returnGroup_nondiscrete_type := by
  classical
  intro c μ Γ U r d a hreg hΓ hr ha hrec A hdis hdisk
  have haA : a ∈ A := mem_connectedComponentIn hrec.2.1
  obtain ⟨_, ⟨H, X, J, _, hq, hH, hX, _, hchart, hcap, _, _⟩, _⟩ :=
    hcomponent 0 hreg hΓ hr ha hrec hdis
  have hcomm := (hgroup hreg hr hX.2.1.1 ⟨a, haA⟩).2.1
  obtain ⟨ξ, hξ, s, hs, hs', hdisp⟩ :=
    exists_displaced_chart_cap hX (returnGroup c U r A) hdisk hcomm
  let E := Base.unitDisk ∩ Base.disk ξ s
  have hE : E ⊆ Base.unitDisk := inter_subset_left
  apply hnocap c μ Γ U r 0 H X
  refine ⟨hH, hcap, ξ, hξ, s, hs, hs', ⟨?_, ?_⟩, ?_, ?_⟩
  · exact ⟨hX.1.1.inter isOpen_ball, fun z hz => hX.1.2 z (hE hz)⟩
  · exact hX.2.2.2.2.1.injOn.mono hE
  · intro i G hi
    obtain ⟨Q, P, heq, hpair, _⟩ :=
      sourceLimit_initialIterate hreg.1.1 hr hrec.1 hrec.2.1 hq hX hchart hi
    have hQX : HolomorphicOn Base.unitDisk (Q ∘ X) :=
      ⟨hX.1.1, fun z hz => (hpair.1.2 _ (hX.2.2.1 hz)).comp z (hX.1.2 z hz)⟩
    refine ⟨⟨hX.1.1.inter isOpen_ball, ?_⟩, ?_⟩
    · intro z hz
      exact ((hQX.2 z (hE hz)).differentiableWithinAt.congr (fun _ hy => heq hy)
        (heq (hE hz))).differentiableAt (hX.1.1.mem_nhds (hE hz))
    · intro z hz w hw he
      apply hX.2.2.2.2.1.injOn (hE hz) (hE hw)
      apply hpair.2.2.2.2.1.injOn (hX.2.2.1 (hE hz)) (hX.2.2.1 (hE hw))
      exact (heq (hE hz)).symm.trans (he.trans (heq (hE hw)))
  · intro i j G K hi hj hij
    have hlt : (∀ᶠ n in freeFilter U, i n < j n) ∨ (∀ᶠ n in freeFilter U, j n < i n) :=
      Ultrafilter.eventually_or.mp (show ∀ᶠ n in U.1, i n < j n ∨ j n < i n from
        (Ultrafilter.eventually_not.mpr hij).mono fun _ hn => lt_or_gt_of_ne hn)
    rcases hlt with h | h
    · exact disjoint_source_cap_images hno hreg hr hrec.1 hrec.2.1 hq hX hchart hE hdisp hi hj h
    · exact (disjoint_source_cap_images hno hreg hr hrec.1 hrec.2.1 hq hX hchart hE hdisp hj hi h).symm

end YeChenExp

theorem _root_.«YeChenExp».«returnGroup_nondiscrete» : _root_.«Specs».«YeChenExp».«LNondiscrete».«returnGroup_nondiscrete_type» :=
  @_root_.«YeChenExp».«returnGroup_nondiscrete_conditional» (@_root_.«YeChenExp».«maximalReturnComponent») (@_root_.«YeChenExp».«positiveReturnLimit_ne_one») (@_root_.«YeChenExp».«signedReturnTimes_group») (@_root_.«YeChenExp».«source_no_forbidden_cap»)
