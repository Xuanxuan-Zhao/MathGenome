import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LTimeGroup
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M153
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MTimeSum
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LReturns
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.InverseLimit
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ExpLaws

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M153
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MTimeSum
noncomputable section

open Filter Set Function
open scoped Topology
open Specs.YeChenExp.LTimeGroup Specs.YeChenExp.MTimeSum Specs.YeChenExp.M153
open Specs.YeChenExp.Limits (HolomorphicConvergesOn)

namespace YeChenExp

private theorem localUniform_iff_joint {l : Filter ℕ} {A : Set ℂ} (hA : IsOpen A)
    {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} (hf : ContinuousOn f A) :
    TendstoLocallyUniformlyOn F f l A ↔
      ∀ z ∈ A, Tendsto (fun p : ℕ × ℂ => F p.1 p.2) (l ×ˢ 𝓝 z) (𝓝 (f z)) := by
  rw [hA.tendstoLocallyUniformlyOn_iff_forall_tendsto]
  refine forall₂_congr fun z hz => ?_
  have hc : Tendsto (fun p : ℕ × ℂ => f p.2) (l ×ˢ 𝓝 z) (𝓝 (f z)) :=
    ((hf z hz).continuousAt (hA.mem_nhds hz)).tendsto.comp tendsto_snd
  exact ⟨hc.congr_uniformity, fun h =>
    (Uniform.tendsto_nhds_left.1 hc).uniformity_trans (Uniform.tendsto_nhds_right.1 h)⟩

private theorem localUniform_comp {l : Filter ℕ} {A B : Set ℂ}
    (hA : IsOpen A) (hB : IsOpen B) {F G : ℕ → ℂ → ℂ} {f g : ℂ → ℂ}
    (hf : ContinuousOn f A) (hg : ContinuousOn g B) (hmap : MapsTo g B A)
    (hF : TendstoLocallyUniformlyOn F f l A) (hG : TendstoLocallyUniformlyOn G g l B) :
    TendstoLocallyUniformlyOn (fun n => F n ∘ G n) (f ∘ g) l B := by
  apply (localUniform_iff_joint hB (hf.comp hg hmap)).2
  intro z hz
  exact ((localUniform_iff_joint hA hf).1 hF (g z) (hmap hz)).comp
    (tendsto_fst.prodMk ((localUniform_iff_joint hB hg).1 hG z hz))

private theorem holomorphic_of_localUniform {l : Filter ℕ} {A : Set ℂ} {F : ℕ → ℂ → ℂ}
    {f : ℂ → ℂ} (hf : D12Complex.HolomorphicOn A f)
    (hF : ∀ n, D12Complex.HolomorphicOn A (F n))
    (h : TendstoLocallyUniformlyOn F f l A) :
    HolomorphicConvergesOn l (fun _ => A) A F f :=
  ⟨hf, Eventually.of_forall hF, fun _ hK hKA => ⟨Eventually.of_forall fun _ => hKA,
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hf.1).1 h _ hKA hK⟩⟩

private theorem rescaled_holomorphic (c : ℂ) (r : ℕ → ℝ) (i : ℕ → ℕ) (n : ℕ)
    {A : Set ℂ} (hA : IsOpen A) : D12Complex.HolomorphicOn A (rescaledIterate c r i n) := by
  have hf : Differentiable ℂ (f c) := fun z => (hasDerivAt_f c z).differentiableAt
  exact ⟨hA, fun z _ =>
    (((hf.iterate (i n)).comp (differentiable_id.const_mul (r n : ℂ))).div_const _) z⟩

private theorem signedOfNat_add (U : FreeUltrafilter) (i j : ℕ → ℕ) :
    signedOfNat U (fun n => i n + j n) = signedOfNat U i + signedOfNat U j := by
  change Germ.ofFun (fun n => ((i n + j n : ℕ) : ℤ)) =
    Germ.ofFun (fun n => (i n : ℤ) + (j n : ℤ))
  simp only [Int.natCast_add]

theorem positiveReturnLimit_add_conditional (hsum : sum_mem_effectiveTimes_type) :
    positiveReturnLimit_add_type := by
  intro c μ U r A s t H K hreg hr hA hH hK
  obtain ⟨i, rfl, hi, hie, hiu⟩ := hH
  obtain ⟨j, rfl, hj, hje, hju⟩ := hK
  have heff : (fun n => i n + j n) ∈ effectiveTimes c U r := by
    let times : Fin 2 → ℕ → ℕ := ![i, j]
    have htimes : ∀ k, times k ∈ effectiveTimes c U r := by
      intro k
      fin_cases k
      · exact hie
      · exact hje
    change (fun n => i n + j n) ∈ Specs.YeChenExp.Scales.effectiveTimes c U r
    simpa [times, Fin.sum_univ_two] using hsum c μ U r hreg hr 2 times htimes
  have hpos : PositiveTime U (fun n => i n + j n) :=
    hi.mono fun n hn => Nat.add_pos_left hn _
  have hcomp {a b : ℕ → ℕ} {E D : Aut A}
      (ha : TendstoLocallyUniformlyOn (rescaledIterate c r a) (Aut.toPlaneMap E) (freeFilter U) A)
      (hb : TendstoLocallyUniformlyOn (rescaledIterate c r b) (Aut.toPlaneMap D) (freeFilter U) A) :
      TendstoLocallyUniformlyOn (rescaledIterate c r (fun n => a n + b n))
        (Aut.toPlaneMap (E * D)) (freeFilter U) A := by
    have h := localUniform_comp hA hA
      (fun z hz => ((Aut.biholomorphicPair hA E).1.2 z hz).continuousAt.continuousWithinAt)
      (fun z hz => ((Aut.biholomorphicPair hA D).1.2 z hz).continuousAt.continuousWithinAt)
      D.mapsTo ha hb
    exact (h.congr (fun n z _ => congrFun (rescaledIterate_add c r a b n (hr.1 n).ne').symm z))
      |>.congr_right (fun z hz => (Aut.mul_apply E D hz).symm)
  exact ⟨⟨_, signedOfNat_add U i j, hpos, heff, hcomp hiu hju⟩,
    ⟨_, signedOfNat_add U i j, hpos, heff, by
      change TendstoLocallyUniformlyOn (rescaledIterate c r (fun n => i n + j n))
        (Aut.toPlaneMap (K * H)) (freeFilter U) A
      convert hcomp hju hiu using 2
      exact funext fun n => Nat.add_comm ..⟩⟩

theorem positiveReturnLimit_ne_one_conditional
    (hexclude : countability_and_exclusion_of_identity_limits_type) :
    positiveReturnLimit_ne_one_type := by
  intro c μ U r A t H hreg hr hA hne hH heq
  subst H
  obtain ⟨i, _, hip, hie, hiu⟩ := hH
  obtain ⟨z, hz⟩ := hne
  obtain ⟨ρ, hρ, hρA⟩ := Metric.isOpen_iff.mp hA z hz
  have hlim := (hiu.mono hρA).congr_right (fun _ hz' => Aut.one_apply (hρA hz'))
  exact (hexclude c μ U r hreg hr).2.2 i z ρ hie hip hρ
    (holomorphic_of_localUniform ⟨Metric.isOpen_ball, fun z _ => differentiableAt_id⟩
      (fun n => rescaled_holomorphic c r i n Metric.isOpen_ball) hlim)

theorem positiveReturnLimit_sub_conditional (hdown : mem_effectiveTimes_of_le_type) :
    positiveReturnLimit_sub_type := by
  intro c U r A s t H K hr hA hst hH hK
  obtain ⟨i, rfl, _, _, hiu⟩ := hH
  obtain ⟨j, rfl, _, hje, hju⟩ := hK
  have hij : ∀ᶠ n in freeFilter U, i n < j n := by
    have hcast := Germ.coe_lt.mp hst
    exact hcast.mono fun n hn => by exact_mod_cast hn
  have hle := hij.mono fun _ hn => hn.le
  let d : ℕ → ℕ := fun n => j n - i n
  have hd : signedOfNat U d = signedOfNat U j - signedOfNat U i := by
    change Germ.ofFun (fun n => (d n : ℤ)) =
      Germ.ofFun (fun n => (j n : ℤ) - (i n : ℤ))
    apply Germ.coe_eq.mpr
    exact hle.mono fun n hn => Int.natCast_sub hn
  refine ⟨d, hd, hij.mono fun _ hn => Nat.sub_pos_of_lt hn,
    hdown c U r d j (.of_forall fun _ => Nat.sub_le ..) hje, ?_⟩
  let : NeBot (freeFilter U) := inferInstanceAs (NeBot (U.1 : Filter ℕ))
  have hHpair := Aut.biholomorphicPair hA H
  have hKpair := Aut.biholomorphicPair hA K
  have hinj : InjOn (Aut.toPlaneMap H) A := hHpair.2.2.2.2.1.injOn
  have himage : Aut.toPlaneMap H '' A = A := by
    refine Subset.antisymm hHpair.2.2.1.image_subset ?_
    exact fun z hz => ⟨_, hHpair.2.2.2.1 hz, hHpair.2.2.2.2.2 hz⟩
  -- The inverse branches are eventually defined on each compact subset of A.
  obtain ⟨V, g, G, _, _, hpair, hright, hG, _⟩ :=
    inverseOnCompacta (freeFilter U) (fun _ => A) A
      (rescaledIterate c r i) (Aut.toPlaneMap H)
      (holomorphic_of_localUniform hHpair.1 (fun n => rescaled_holomorphic c r i n hA) hiu) hinj
  rw [himage] at hpair hG
  have hg : EqOn g (Aut.toPlaneMap H⁻¹) A :=
    fun z hz => hinj (hpair.2.2.2.1 hz) (hHpair.2.2.2.1 hz)
      ((hpair.2.2.2.2.2 hz).trans (hHpair.2.2.2.2.2 hz).symm)
  have hGu : TendstoLocallyUniformlyOn G g (freeFilter U) A :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hA).2
      (fun _ hCA hC => (hG.2.2 hC hCA).2)
  have hcomp := localUniform_comp hA hA
    (fun z hz => (hKpair.1.2 z hz).continuousAt.continuousWithinAt)
    (fun z hz => (hpair.2.1.2 z hz).continuousAt.continuousWithinAt)
    hpair.2.2.2.1 hju hGu
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hA).2
  intro C hCA hC
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact hA).1
    (hcomp.congr_right (g := Aut.toPlaneMap (K * H⁻¹)) (fun z hz => by
      rw [Aut.mul_apply K H⁻¹ hz]
      exact congrArg (Aut.toPlaneMap K) (hg hz))) C hCA hC
  have heq : ∀ᶠ n in freeFilter U, EqOn (fun z => rescaledIterate c r j n (G n z))
      (rescaledIterate c r d n) C := by
    filter_upwards [hright, (hG.2.2 hC hCA).1, rescaledIterate_sub_comp c U r i j hr hle]
      with n hRn hCn hSn z hz
    change rescaledIterate c r j n (G n z) = rescaledIterate c r d n z
    rw [hSn]
    change rescaledIterate c r d n (rescaledIterate c r i n (G n z)) = _
    rw [hRn.2.2.2.2.2 (hCn hz)]
  exact hu.congr heq

private theorem signedReturn_neg {c : ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {A : Set ℂ} {t : SignedTime U} {H : Aut A} (h : SignedReturnLimit c U r A t H) :
    SignedReturnLimit c U r A (-t) H⁻¹ := by
  rcases h with hp | ⟨rfl, rfl⟩ | hn
  · exact Or.inr (Or.inr (by simpa using hp))
  · exact Or.inr (Or.inl (by simp))
  · exact Or.inl hn

theorem signedReturnTimes_group_conditional (hsum : sum_mem_effectiveTimes_type)
    (hdown : mem_effectiveTimes_of_le_type)
    (hexclude : countability_and_exclusion_of_identity_limits_type) :
    signedReturnTimes_group_type := by
  intro c μ U r A hreg hr hA hne
  let P := PositiveReturnLimit c U r A
  let S := SignedReturnLimit c U r A
  let action := returnAutomorphism c U r A
  let group := returnGroup c U r A
  have hplus {s t : SignedTime U} {H K : Aut A} (h : P s H) (k : P t K) :
      P (s + t) (H * K) ∧ P (s + t) (K * H) :=
    positiveReturnLimit_add_conditional hsum hreg hr hA h k
  have hdiff {s t : SignedTime U} {H K : Aut A} (hst : s < t) (h : P s H) (k : P t K) :
      P (t - s) (K * H⁻¹) :=
    positiveReturnLimit_sub_conditional hdown hr hA hst h k
  have hnonid {t : SignedTime U} {H : Aut A} (h : P t H) : H ≠ 1 :=
    positiveReturnLimit_ne_one_conditional hexclude hreg hr hA hne h
  have hcomm {s t : SignedTime U} {H K : Aut A} (h : P s H) (k : P t K) : Commute H K :=
    PositiveReturnLimit.unique (hplus h k).1 (hplus h k).2
  have hzero : S 0 1 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  -- Compare the positive representatives to decide the sign of their difference.
  have hmixed {s t : SignedTime U} {H K : Aut A} (h : P s H) (k : P t K) :
      S (s - t) (H * K⁻¹) := by
    rcases lt_trichotomy s t with hst | rfl | hts
    · have hd := signedReturn_neg (Or.inl (hdiff hst h k) : S (t - s) (K * H⁻¹))
      simpa only [neg_sub, mul_inv_rev, inv_inv] using hd
    · have heq := PositiveReturnLimit.unique h k
      subst K
      simpa only [sub_self, mul_inv_cancel] using hzero
    · exact Or.inl (hdiff hts k h)
  have hadd {s t : SignedTime U} {H K : Aut A} (h : S s H) (k : S t K) :
      S (s + t) (H * K) := by
    rcases h with hp | ⟨rfl, rfl⟩ | hn
    · rcases k with kp | ⟨rfl, rfl⟩ | kn
      · exact Or.inl (hplus hp kp).1
      · rw [add_zero, mul_one]
        exact Or.inl hp
      · simpa only [sub_neg_eq_add, inv_inv] using hmixed hp kn
    · simpa only [zero_add, one_mul] using k
    · rcases k with kp | ⟨rfl, rfl⟩ | kn
      · have hh := hmixed kp hn
        rw [sub_neg_eq_add, inv_inv, add_comm t s] at hh
        have hKH : K * H = H * K := by simpa only [inv_inv] using (hcomm kp hn).inv_right.eq
        exact hKH ▸ hh
      · rw [add_zero, mul_one]
        exact Or.inr (Or.inr hn)
      · exact Or.inr (Or.inr (by simpa only [neg_add, mul_inv_rev] using (hplus hn kn).2))
  let T : AddSubgroup (SignedTime U) :=
    { carrier := signedReturnTimes c U r A
      zero_mem' := mem_signedReturnTimes_iff.mpr ⟨1, hzero⟩
      add_mem' := fun hs ht => by
        obtain ⟨H, hH⟩ := mem_signedReturnTimes_iff.mp hs
        obtain ⟨K, hK⟩ := mem_signedReturnTimes_iff.mp ht
        exact mem_signedReturnTimes_iff.mpr ⟨H * K, hadd hH hK⟩
      neg_mem' := fun hs => by
        obtain ⟨H, hH⟩ := mem_signedReturnTimes_iff.mp hs
        exact mem_signedReturnTimes_iff.mpr ⟨H⁻¹, signedReturn_neg hH⟩ }
  have hspec (t : T) : S (t : SignedTime U) (action t) :=
    returnAutomorphism_spec.mpr ⟨t.property, rfl⟩
  -- Map into the ambient automorphism group first, then identify the range.
  let φ : Multiplicative T →* Aut A :=
    { toFun := fun t => action (t.toAdd : T).val
      map_one' := returnAutomorphism_zero c U r A
      map_mul' := fun s t => by
        exact (returnAutomorphism_spec.mp (hadd (hspec s.toAdd) (hspec t.toAdd))).2 }
  have hpos_group {t : SignedTime U} {H : Aut A} (h : P t H) : H ∈ group :=
    Subgroup.subset_closure ⟨t, h⟩
  have hmem (t : Multiplicative T) : φ t ∈ group := by
    change action t.toAdd ∈ group
    rcases hspec t.toAdd with hp | ⟨_, h1⟩ | hn
    · exact hpos_group hp
    · rw [h1]
      exact group.one_mem
    · simpa only [inv_inv] using group.inv_mem (hpos_group hn)
  have hsurj : group ≤ φ.range := by
    change Subgroup.closure {H | ∃ t, P t H} ≤ φ.range
    apply (Subgroup.closure_le φ.range).2
    rintro H ⟨t, ht⟩
    obtain ⟨htT, hAct⟩ := returnAutomorphism_spec.mp (Or.inl ht : S t H)
    exact ⟨Multiplicative.ofAdd (⟨t, htT⟩ : T), hAct⟩
  let ψ : Multiplicative T →* group := φ.codRestrict group hmem
  have hbij : Bijective ψ := by
    constructor
    · apply (injective_iff_map_eq_one ψ).mpr
      intro t ht
      have h1 : action t.toAdd = 1 := congrArg Subtype.val ht
      have ht0 : (t.toAdd : SignedTime U) = 0 := by
        have htS := hspec t.toAdd
        rw [h1] at htS
        rcases htS with hp | ⟨ht0, _⟩ | hn
        · exact (hnonid hp rfl).elim
        · exact ht0
        · exact (hnonid (by simpa only [inv_one] using hn) rfl).elim
      exact congrArg Multiplicative.ofAdd (Subtype.ext ht0 : t.toAdd = (0 : T))
    · intro H
      obtain ⟨t, ht⟩ := MonoidHom.mem_range.mp (hsurj H.property)
      exact ⟨t, Subtype.ext ht⟩
  let e := MulEquiv.ofBijective ψ hbij
  refine ⟨⟨T, rfl, e, fun _ => rfl⟩, ?_, ?_⟩
  · intro H K
    obtain ⟨s, rfl⟩ := hbij.2 H
    obtain ⟨t, rfl⟩ := hbij.2 K
    rw [← map_mul, ← map_mul, mul_comm s t]
  · intro H hH hH1
    obtain ⟨t, ht⟩ := MonoidHom.mem_range.mp (hsurj hH)
    have hh : S (t.toAdd : SignedTime U) H := ht ▸ hspec t.toAdd
    rcases hh with hp | ⟨_, h1⟩ | hn
    · exact ⟨_, Or.inl hp⟩
    · exact (hH1 h1).elim
    · exact ⟨_, Or.inr hn⟩

end YeChenExp

theorem _root_.«YeChenExp».«positiveReturnLimit_add» : _root_.«Specs».«YeChenExp».«LTimeGroup».«positiveReturnLimit_add_type» :=
  @_root_.«YeChenExp».«positiveReturnLimit_add_conditional» (@_root_.«YeChenExp».«sum_mem_effectiveTimes»)
theorem _root_.«YeChenExp».«positiveReturnLimit_ne_one» : _root_.«Specs».«YeChenExp».«LTimeGroup».«positiveReturnLimit_ne_one_type» :=
  @_root_.«YeChenExp».«positiveReturnLimit_ne_one_conditional» (@_root_.«YeChenExp».«countability_and_exclusion_of_identity_limits»)
theorem _root_.«YeChenExp».«positiveReturnLimit_sub» : _root_.«Specs».«YeChenExp».«LTimeGroup».«positiveReturnLimit_sub_type» :=
  @_root_.«YeChenExp».«positiveReturnLimit_sub_conditional» (@_root_.«YeChenExp».«mem_effectiveTimes_of_le»)
theorem _root_.«YeChenExp».«signedReturnTimes_group» : _root_.«Specs».«YeChenExp».«LTimeGroup».«signedReturnTimes_group_type» :=
  @_root_.«YeChenExp».«signedReturnTimes_group_conditional» (@_root_.«YeChenExp».«sum_mem_effectiveTimes») (@_root_.«YeChenExp».«mem_effectiveTimes_of_le») (@_root_.«YeChenExp».«countability_and_exclusion_of_identity_limits»)
