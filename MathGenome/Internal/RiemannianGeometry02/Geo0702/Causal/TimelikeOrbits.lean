import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.TimeFunctions
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Flow
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.TimelikeOrbits
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.PiecewiseCurves
import Mathlib.Analysis.Calculus.ContDiff.RCLike

set_option autoImplicit false

namespace Geo0702.Causal

open Set Filter MeasureTheory
open scoped Topology
open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open SmoothManifolds.VectorFieldData SmoothManifolds.IntegralCurveData
open SmoothManifolds.MaximalFlowData
open P202.MetricData P202.CurveData

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
variable {X : Spacetime S} {V : SmoothField (tangentStructure S)}
variable {F : CurveFamily M}

private theorem integral_curve_causal {I : D13Unified.OpenTimeInterval} {c : ℝ → M}
    (hc : IsIntegralCurveOn V I.carrier c)
    (hV : ∀ p, V.val p ∈ X.timeOrientation.future p) :
    IsFutureCausalOnInterval X.timeOrientation c I.carrier := by
  refine ⟨I.ordConnected, ?_⟩
  intro a b hab hsub
  refine ⟨hab, ⟨hc.1.mono hsub, ?_⟩, ?_⟩
  · intro t ht
    have htI := hsub ht
    obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 (c t)
    have hcont := hc.1.continuousAt (I.isOpen.mem_nhds htI)
    have hpre : c ⁻¹' e.source ∈ 𝓝 t := hcont (e.open_source.mem_nhds hp)
    have hsmooth : ContDiffAt ℝ 1 (fun s => (e (c s)).val) t :=
      (hc.2 t htI e he hp).1.of_le (by simp)
    obtain ⟨K, U, hU, hLip⟩ := hsmooth.exists_lipschitzOnWith
    refine ⟨e, he, hp, U ∩ c ⁻¹' e.source,
      nhdsWithin_le_nhds (inter_mem hU hpre), fun _ hx => hx.2,
      K, hLip.mono inter_subset_left⟩
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    have htI := hsub (Ioo_subset_Icc_self ht)
    obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 (c t)
    have hv : HasVelocityAt S c t (V.val (c t)) :=
      ⟨hc.1.continuousAt (I.isOpen.mem_nhds htI), e, he, hp, (hc.2 t htI e he hp).2⟩
    rw [P202.Geometry.PiecewiseCurves.velocity_eq hv]
    exact ⟨hv, @subset_closure _ (fiberTopology S (c t)) _ _ (hV (c t))⟩

private theorem orbit_injOn (hX : GloballyHyperbolic X)
    (hV : ∀ p, V.val p ∈ X.timeOrientation.future p)
    (hF : IsMaximalFamily V F) (p : M) :
    InjOn (F.curve p) (F.interval p).carrier := by
  let I := (F.interval p).carrier
  let c := F.curve p
  have hc := (hF p).2.2.1
  have hcausal := integral_curve_causal hc hV
  let : T2Space M := S.topologicalManifold.hausdorff
  have no_repeat : ∀ a ∈ I, ∀ b ∈ I, a < b → c a ≠ c b := by
    intro a ha b hb hab heq
    have hsub : Icc a b ⊆ I := (F.interval p).ordConnected.out ha hb
    have hconst : ∀ t ∈ Icc a b, c t = c a := by
      intro t ht
      by_contra hne
      obtain ⟨U, W, hU, _, haU, htW, hUW⟩ := t2_separation (Ne.symm hne)
      obtain ⟨A, hA, haA, hAU⟩ := hX.1 (c a) U hU haU
      have htA := hA.2 a b c (hcausal.2 a b hab.le hsub) haA (heq ▸ haA) ht
      exact (Set.disjoint_left.mp hUW) (hAU htA) htW
    let m : ℝ := (a + b) / 2
    have hm : m ∈ Ioo a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hmI := hsub (Ioo_subset_Icc_self hm)
    obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 (c m)
    have hder := (hc.2 m hmI e he hp).2
    have hEq : (fun _ : ℝ => (e (c a)).val) =ᶠ[𝓝 m] (fun t => (e (c t)).val) := by
      filter_upwards [Ioo_mem_nhds hm.1 hm.2] with t ht
      rw [hconst t (Ioo_subset_Icc_self ht)]
    have hz := ((hasDerivAt_const m (e (c a)).val).congr_of_eventuallyEq hEq.symm)
    have hvz := hder.unique hz
    obtain ⟨v, _, hv⟩ := X.timeOrientation.component (c m)
    let : TopologicalSpace (TangentSpace S (c m)) := fiberTopology S (c m)
    have htimelike := connectedComponentIn_subset _ v (hv ▸ hV (c m))
    exact htimelike.1 (((tangentStructure S).fiberCoordinates.equiv e he (c m) hp).injective
      (by simpa only [map_zero] using hvz))
  intro a ha b hb heq
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact (no_repeat a ha b hb hab heq).elim
  · rfl
  · exact (no_repeat b hb a ha hba heq.symm).elim

omit [TopologicalSpace M] in
/-- An ordered change of parameter preserves convergence at the upper end,
including when either of the two maps to the common trace has pauses. -/
private theorem transfer_tail
    {A B L : Type*} [LinearOrder A] [LinearOrder B] [LinearOrder L]
    {c : A → M} {d : B → M} {e : L → M} {α : A → L} {β : B → L}
    (hα : Monotone α) (hαs : Function.Surjective α)
    (hβ : Monotone β) (hβs : Function.Surjective β)
    (hc : ∀ t, c t = e (α t)) (hd : ∀ t, d t = e (β t))
    {U : Set M} (b : B) (hU : ∀ w, b ≤ w → d w ∈ U) :
    ∃ a : A, ∀ t, a ≤ t → c t ∈ U := by
  obtain ⟨a, ha⟩ := hαs (β b)
  refine ⟨a, fun t ht => ?_⟩
  obtain ⟨w, hw⟩ := hβs (α t)
  by_cases hbw : b ≤ w
  · rw [hc, ← hw, ← hd]
    exact hU w hbw
  · have heq : β w = β b :=
      le_antisymm (hβ (le_of_not_ge hbw)) (by rw [hw, ← ha]; exact hα ht)
    rw [hc, ← hw, heq, ← hd]
    exact hU b le_rfl

/-- For an open cut, continuity up to the cut gives a tail in any neighborhood
of the value at the cut. This also applies with the parameter order reversed. -/
private theorem tail_at_open_cut {A : Type*} [LinearOrder A] [DenselyOrdered A]
    [TopologicalSpace A] [OrderTopology A] [NoMinOrder A] [NoMaxOrder A]
    {d : A → M} {J : Set A} {s a : A} {U : Set M}
    (hs : s ∈ J) (ha : a ∈ J ∩ Iio s) (hJ : OrdConnected J)
    (hc : ContinuousOn d (Icc a s)) (hU : U ∈ 𝓝 (d s)) :
    ∃ v : (J ∩ Iio s : Set A), ∀ w : (J ∩ Iio s : Set A), v ≤ w → d w ∈ U := by
  have hnear : d ⁻¹' U ∈ 𝓝[Icc a s] s := hc s ⟨ha.2.le, le_rfl⟩ hU
  obtain ⟨N, hN, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hnear
  obtain ⟨l, r, hslr, hlr⟩ := mem_nhds_iff_exists_Ioo_subset.mp hN
  obtain ⟨v, hv, hvs⟩ := exists_between (max_lt ha.2 hslr.1)
  refine ⟨⟨v, hJ.out ha.1 hs ⟨(le_max_left _ _).trans hv.le, hvs.le⟩, hvs⟩, ?_⟩
  intro w hw
  exact hsub ⟨hlr ⟨(le_max_right _ _).trans_lt (hv.trans_le hw),
    w.property.2.trans hslr.2⟩, (le_max_left _ _).trans (hv.le.trans hw), w.property.2.le⟩

/-- A nonzero restart time pointing toward a putative end sends the limiting
point away from itself. Nearby orbit points must remain close to the limit
even after this restart, which contradicts continuity of the time map. -/
private theorem orbit_has_no_end (hF : IsMaximalFamily V F)
    (hinj : ∀ p, InjOn (F.curve p) (F.interval p).carrier)
    (p z : M) (ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    (hlim : ∀ U ∈ 𝓝 z, ∃ a ∈ (F.interval p).carrier,
      ∀ t ∈ (F.interval p).carrier, ε * a ≤ ε * t → F.curve p t ∈ U) : False := by
  obtain ⟨a, b, hab, hsub⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp ((F.interval z).isOpen.mem_nhds (hF z).1)
  have hshift : ∃ h ∈ (F.interval z).carrier, 0 < ε * h := by
    rcases hε with rfl | rfl
    · obtain ⟨h, hh, hb⟩ := exists_between hab.2
      exact ⟨h, hsub ⟨hab.1.trans hh, hb⟩, by simpa using hh⟩
    · obtain ⟨h, ha, hh⟩ := exists_between hab.1
      exact ⟨h, hsub ⟨ha, hh.trans hab.2⟩, by simpa using hh⟩
  obtain ⟨h, hh, hsign⟩ := hshift
  have hdiff : z ≠ F.curve z h := by
    intro heq
    have he := hinj z (hF z).1 hh ((hF z).2.1.trans heq)
    simp [← he] at hsign
  let : T2Space M := S.topologicalManifold.hausdorff
  obtain ⟨U, W, hU, hW, hzU, hzW, hdis⟩ := t2_separation hdiff
  have hpair : ContinuousAt (fun q : M => (h, q)) z :=
    continuous_const.continuousAt.prodMk continuousAt_id
  have hOpen := Geo0702.Flow.autonomous_flow.2.2.1 S (tangentStructure S) V F hF
  have hDom := hpair (hOpen.1.mem_nhds (show (h, z) ∈ flowDomain F from hh))
  have hImage := ((hOpen.2 (h, z) hh).1.comp hpair) (hW.mem_nhds hzW)
  obtain ⟨t, ht, htail⟩ := hlim _ (inter_mem (hU.mem_nhds hzU) (inter_mem hDom hImage))
  obtain ⟨_, htz, htW⟩ := htail t ht le_rfl
  obtain ⟨hLife, hLaw⟩ := Geo0702.Flow.autonomous_flow.2.2.2.1 S
    (tangentStructure S) V F hF p t ht
  change h ∈ (F.interval (F.curve p t)).carrier at htz
  rw [hLife] at htz
  change t + h ∈ (F.interval p).carrier at htz
  have horder : ε * t ≤ ε * (t + h) := by rw [mul_add]; linarith
  have htU := (htail (t + h) htz horder).1
  change F.curve (F.curve p t) h ∈ W at htW
  rw [hLaw h htz] at htW
  exact Set.disjoint_left.mp hdis htU htW

private theorem future_extension_gives_limit {c : ℝ → M} {I : Set ℝ}
    (hI : I.Nonempty) (hext : HasFutureCausalExtension X c I) :
    ∃ z : M, ∀ U ∈ 𝓝 z, ∃ a ∈ I, ∀ t ∈ I, a ≤ t → c t ∈ U := by
  obtain ⟨d, J, s, hd, hs, hmatch, _⟩ := hext
  refine ⟨d s, fun U hU => ?_⟩
  have transfer {K : Set ℝ} (h : SameOrientedCurve c I d K)
      (htail : ∃ v : K, ∀ w : K, v ≤ w → d w ∈ U) :
      ∃ a ∈ I, ∀ t ∈ I, a ≤ t → c t ∈ U := by
    obtain ⟨L, _, e, α, β, _, _, hα, hαs, _, hβ, hβs, hc, hde⟩ := h
    obtain ⟨v, hv⟩ := htail
    obtain ⟨a, ha⟩ := transfer_tail hα hαs hβ hβs hc hde v hv
    exact ⟨a, a.property, fun t ht hat => ha ⟨t, ht⟩ hat⟩
  rcases hmatch with h | h
  · apply transfer h
    obtain ⟨p, hp⟩ := hI
    obtain ⟨_, _, _, α, _, _, _, _, _, _, _, hβs, _, _⟩ := h
    obtain ⟨a, _⟩ := hβs (α ⟨p, hp⟩)
    exact tail_at_open_cut hs a.property hd.1
      (hd.2 a s a.property.2.le (hd.1.out a.property.1 hs)).2.1.1 hU
  · apply transfer h
    refine ⟨⟨s, hs, show s ≤ s from le_rfl⟩, fun w hw => ?_⟩
    have he : w.val = s := le_antisymm w.property.2 hw
    exact he.symm ▸ mem_of_mem_nhds hU

private theorem past_extension_gives_limit {c : ℝ → M} {I : Set ℝ}
    (hI : I.Nonempty) (hext : HasPastCausalExtension X c I) :
    ∃ z : M, ∀ U ∈ 𝓝 z, ∃ a ∈ I, ∀ t ∈ I, t ≤ a → c t ∈ U := by
  obtain ⟨d, J, s, hd, hs, hmatch, _⟩ := hext
  refine ⟨d s, fun U hU => ?_⟩
  have transfer {K : Set ℝ} (h : SameOrientedCurve c I d K)
      (htail : ∃ v : K, ∀ w : K, w ≤ v → d w ∈ U) :
      ∃ a ∈ I, ∀ t ∈ I, t ≤ a → c t ∈ U := by
    obtain ⟨L, _, e, α, β, _, _, hα, hαs, _, hβ, hβs, hc, hde⟩ := h
    obtain ⟨v, hv⟩ := htail
    obtain ⟨a, ha⟩ := transfer_tail (A := (↥I)ᵒᵈ) (B := (↥K)ᵒᵈ) (L := (↥L)ᵒᵈ)
      hα.dual hαs hβ.dual hβs hc hde v hv
    exact ⟨(OrderDual.ofDual a).val, (OrderDual.ofDual a).property,
      fun t ht hta => ha (OrderDual.toDual ⟨t, ht⟩) hta⟩
  rcases hmatch with h | h
  · apply transfer h
    obtain ⟨p, hp⟩ := hI
    obtain ⟨_, _, _, α, _, _, _, _, _, _, _, hβs, _, _⟩ := h
    obtain ⟨a, _⟩ := hβs (α ⟨p, hp⟩)
    have ha : s < a.val := a.property.2
    have hcont := (hd.2 s a ha.le (hd.1.out hs a.property.1)).2.1.1
    have hcontDual : ContinuousOn d (Icc (α := ℝᵒᵈ) a.val s) :=
      hcont.mono fun _ ht => ⟨ht.2, ht.1⟩
    exact tail_at_open_cut (A := ℝᵒᵈ) hs a.property hd.1.dual hcontDual hU
  · apply transfer h
    refine ⟨⟨s, hs, show s ≤ s from le_rfl⟩, fun w hw => ?_⟩
    have he : w.val = s := le_antisymm hw w.property.2
    exact he.symm ▸ mem_of_mem_nhds hU

theorem timelike_orbits_inextendible :
    Specs.Geo0702.Causal.TimelikeOrbits.TimelikeOrbitsInextendible.{u} := by
  intro n M _ S X hX V hV F hF p
  have hinj := orbit_injOn hX hV hF
  have hI := (F.interval p).nonempty
  refine ⟨hI, integral_curve_causal (hF p).2.2.1 hV, ?_, ?_⟩
  · intro hext
    obtain ⟨z, hz⟩ := future_extension_gives_limit hI hext
    apply orbit_has_no_end hF hinj p z 1 (Or.inl rfl)
    simpa only [one_mul] using hz
  · intro hext
    obtain ⟨z, hz⟩ := past_extension_gives_limit hI hext
    apply orbit_has_no_end hF hinj p z (-1) (Or.inr rfl)
    simpa only [neg_mul, one_mul, neg_le_neg_iff] using hz

theorem timelike_orbits_meet_cauchy_levels :
    Specs.Geo0702.Causal.TimelikeOrbits.TimelikeOrbitsMeetCauchyLevels.{u} := by
  intro n M _ S X hX V hV F hF T hT p r
  have hc := timelike_orbits_inextendible X hX V hV F hF p
  have hr : r ∈ (T ∘ F.curve p) '' (F.interval p).carrier := by
    rw [hT.2 _ _ hc]
    exact mem_univ _
  obtain ⟨s, hs, heq⟩ := hr
  refine ⟨s, ⟨hs, heq⟩, ?_⟩
  have hinj := orbit_injOn hX hV hF p
  have hstrict : StrictMonoOn (T ∘ F.curve p) (F.interval p).carrier := by
    intro a ha b hb hab
    exact hT.1.2 _ _
      ⟨a, b, F.curve p, hc.2.1.2 a b hab.le ((F.interval p).ordConnected.out ha hb),
        rfl, rfl⟩ (fun h => hab.ne (hinj ha hb h))
  rintro t ⟨ht, htr⟩
  exact hstrict.injOn ht hs (htr.trans heq.symm)

/-- An individually supplied maximal integral curve may be used in the family
formulation. The interval and the curve at its initial point are kept verbatim. -/
theorem maximal_curve_in_family {p : M} {I : D13Unified.OpenTimeInterval} {c : ℝ → M}
    (hc : IsMaximalThrough V p I c) :
    ∃ F : CurveFamily M, IsMaximalFamily V F ∧ F.interval p = I ∧ F.curve p = c := by
  classical
  obtain ⟨F, hF⟩ := Geo0702.Flow.autonomous_flow.1 S (tangentStructure S) V
  let G : CurveFamily M := ⟨Function.update F.interval p I, Function.update F.curve p c⟩
  refine ⟨G, ?_, Function.update_self p I F.interval, Function.update_self p c F.curve⟩
  intro q
  by_cases hq : q = p
  · subst q
    simpa only [G, Function.update_self] using hc
  · simpa only [G, Function.update_of_ne hq] using hF q

end Geo0702.Causal
