import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Branching.AnalyticBoundary
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Proper
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.RegularJordan
import MathGenome.Internal.ODEDynamics.D13Unified.Ch21.Collar
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Maps
import Mathlib.Analysis.Convex.Contractible
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Function Filter Topology
open scoped Topology

namespace YeChenII.AnalyticBoundary

open AnalyticBoundarySpec GermSpec ProperSpec
open DiskSpec (S)
open BranchdefsSpec (IsAnalyticBorderedDomain IsAnalyticJordanCurve IsProperAnalyticBoundaryMap)
open private continuousOn_holomorphic open_holomorphic nonconstant_restrict critical_closed
  degree_positive model_locallyPathConnected from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Proper
open private holomorphic_restrict chart_inverse_continuous chart_open analytic_germ coordinate_at
  homeChart
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

local instance : LocallyPathConnectedSpace S := model_locallyPathConnected .sphere

private abbrev H := Holomorphic (M := .sphere) (N := .sphere)
private abbrev P := ProperOn (M := .sphere) (N := .sphere)
private abbrev deg := degree (M := .sphere) (N := .sphere)

private theorem maps_to_closure {V W U : Set S} {p q : S → S}
    (hU : closure V ⊆ U) (hq : H U q) (he : EqOn q p V)
    (hm : MapsTo p V W) : MapsTo q (closure V) (closure W) :=
  Set.MapsTo.closure_of_continuousOn (fun _ hx => (he hx).symm ▸ hm hx : MapsTo q V W)
    ((continuousOn_holomorphic hq).mono hU)

private theorem proper_boundary {V W U : Set S} {p q : S → S}
    (hV : IsOpen V) (hW : IsOpen W) (hp : P V W p) (hU : closure V ⊆ U)
    (hq : H U q) (he : EqOn q p V) : MapsTo q (frontier V) (frontier W) := by
  obtain ⟨hm, hp⟩ := hp
  intro a ha
  rw [frontier, hV.interior_eq] at ha
  rw [frontier, hW.interior_eq]
  refine ⟨maps_to_closure hU hq he hm ha.1, ?_⟩
  intro hqa
  obtain ⟨K, hK, hqaK, hKW⟩ := exists_compact_subset hW hqa
  let K' : Set W := Subtype.val ⁻¹' K
  have hK' : IsCompact K' := by
    apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    rwa [image_preimage_eq_of_subset (by simpa using hKW)]
  let p' : V → W := fun x => ⟨p x, hm x.property⟩
  let A : Set S := Subtype.val '' (p' ⁻¹' K')
  have hA : IsClosed A := ((hp.isCompact_preimage hK').image continuous_subtype_val).isClosed
  have hqK : ∀ᶠ b in 𝓝 a, q b ∈ interior K :=
    ((Germs.holomorphic_iff (M := .sphere) (N := .sphere) U q).mp hq).2 a (hU ha.1) |>.1
      (isOpen_interior.mem_nhds hqaK)
  have hfreq : (𝓝[V] a).NeBot := mem_closure_iff_clusterPt.mp ha.1
  have haA : a ∈ closure A := by
    apply mem_closure_iff_clusterPt.mpr
    have hle : 𝓝[V] a ≤ 𝓝[A] a := by
      refine le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hqK] with b hb hqb
      exact ⟨⟨b, hb⟩, show p b ∈ K from he hb ▸ interior_subset hqb, rfl⟩
    exact hfreq.mono hle
  rw [hA.closure_eq] at haA
  obtain ⟨b, _, rfl⟩ := haA
  exact ha.2 b.property

theorem boundary_maps_to : boundary_maps_to_type := by
  intro V W U p q hp hU hq he
  exact proper_boundary hp.1.1 hp.2.1.1 hp.2.2.2.1 hU hq he

private theorem nonconstant_of_proper {V W : Set S} {p : S → S}
    (hV : IsAnalyticBorderedDomain V) (hp : P V W p) : ComponentwiseNonconstant V p := by
  obtain ⟨hm, hp⟩ := hp
  intro x hx he
  have he' : EqOn p (fun _ => p x) V :=
    (hV.2.1.isPreconnected.connectedComponentIn hx) ▸ he
  let y : W := ⟨p x, hm hx⟩
  have hall : (fun x : V => (⟨p x, hm x.property⟩ : W)) ⁻¹' {y} = univ := by
    ext z
    simp only [mem_preimage, mem_singleton_iff, mem_univ, iff_true]
    exact Subtype.ext (he' z.property)
  have hK := hp.isCompact_preimage (K := {y}) isCompact_singleton
  rw [hall] at hK
  have hclosed : IsClosed V := by
    convert (hK.image continuous_subtype_val).isClosed using 1
    simp
  obtain ⟨n, hn, C, hC, _, heC⟩ := hV.2.2
  obtain ⟨γ, _, _, hr, _⟩ := hC ⟨0, hn⟩
  have hmem : γ 0 ∈ frontier V := heC ▸ mem_iUnion_of_mem ⟨0, hn⟩ (hr ▸ mem_range_self 0)
  rwa [frontier, hV.1.interior_eq, hclosed.closure_eq, sdiff_self] at hmem

/-- The closure of the source lies in one component of the extension domain.
Restricting to that component discards any unrelated constant pieces. -/
private theorem connected_extension {V W : Set S} {p : S → S}
    (hp : IsProperAnalyticBoundaryMap V W p) :
    ∃ U q, closure V ⊆ U ∧ H U q ∧ ComponentwiseNonconstant U q ∧
      EqOn q p V ∧ ∀ a ∈ frontier V, deg q a = 1 := by
  obtain ⟨U, q, hU, hq, he, hreg⟩ := hp.2.2.2.2
  change H U q at hq
  obtain ⟨x, hx⟩ := hp.1.2.1.nonempty
  let A := connectedComponentIn U x
  have hA := (open_holomorphic hq).connectedComponentIn (x := x)
  have hs : closure V ⊆ A :=
    hp.1.2.1.isPreconnected.closure.subset_connectedComponentIn (subset_closure hx) hU
  refine ⟨A, q, hs, holomorphic_restrict hq hA (connectedComponentIn_subset U x),
    ?_, he, hreg⟩
  intro z hz hzconst
  have hAc : IsPreconnected A := isPreconnected_connectedComponentIn
  rw [hAc.connectedComponentIn hz] at hzconst
  have hconst : EqOn p (fun _ => p x) (connectedComponentIn V x) := by
    intro a ha
    have haV := connectedComponentIn_subset V x ha
    exact (he haV).symm.trans
      ((hzconst (hs (subset_closure haV))).trans
        ((hzconst (hs (subset_closure hx))).symm.trans (he hx)))
  exact nonconstant_of_proper hp.1 hp.2.2.2.1 x hx hconst

private theorem degree_eqOn {V : Set S} {p q : S → S}
    (hV : IsOpen V) (he : EqOn p q V) {a : S} (ha : a ∈ V) : deg p a = deg q a := by
  let c := chosenChart .sphere a
  let d := chosenChart .sphere (q a)
  have hc : a ∈ (chart c).source := Germs.chart_valid .sphere a
  have hnear : ∀ᶠ z in 𝓝 (chart c a), (chart c).symm z ∈ V := by
    have hcont := chart_inverse_continuous c ((chart c).map_source hc)
    have hm : (chart c).symm (chart c a) ∈ V := by rwa [(chart c).left_inv hc]
    exact hcont (hV.mem_nhds hm)
  change DegreeDefsSpec.localDegree p a = DegreeDefsSpec.localDegree q a
  unfold DegreeDefsSpec.localDegree DegreeDefsSpec.localDegreeIn
  simp only [he ha]
  unfold analyticOrderNatAt
  apply congrArg ENat.toNat
  apply analyticOrderAt_congr
  exact hnear.mono fun z hz =>
    congrArg (fun w : S => chart d w - chart d (q a)) (he hz)

theorem finite_critical_set : finite_critical_set_type := by
  intro V W p hp
  obtain ⟨U, q, hU, hq, hn, he, hr⟩ := connected_extension hp
  let A := (Subtype.val ⁻¹' criticalPoints U q : Set U)
  let K := (Subtype.val ⁻¹' closure V : Set U)
  have hK : IsCompact K := by
    apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    rw [image_preimage_eq_of_subset (by simpa using hU)]
    exact isClosed_closure.isCompact
  have hcompact := (hK.inter_right (critical_closed hq hn)).image
    (continuous_subtype_val : Continuous (Subtype.val : U → S))
  have hsub : Subtype.val '' (K ∩ A) ⊆ criticalPoints U q := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  have hf := hcompact.finite ((Germs.discrete_critical hq hn).1.mono hsub)
  apply hf.subset
  intro x hx
  have hxU := hU (subset_closure hx.1)
  refine ⟨⟨x, hxU⟩, ⟨subset_closure hx.1, hxU, ?_⟩, rfl⟩
  change 1 < deg q x
  rw [degree_eqOn hp.1.1 he hx.1]
  exact hx.2

theorem comp : comp_type := by
  intro V W Y p q hp hq
  obtain ⟨Up, p', hUp, hp', hnp', hep, hrp⟩ := connected_extension hp
  obtain ⟨Uq, q', hUq, hq', hnq', heq, hrq⟩ := connected_extension hq
  obtain ⟨hmp, hpp⟩ := hp.2.2.2.1
  obtain ⟨hmq, hpq⟩ := hq.2.2.2.1
  let A := Up ∩ p' ⁻¹' Uq
  have hoA : IsOpen A := (continuousOn_holomorphic hp').isOpen_inter_preimage
    (open_holomorphic hp') (open_holomorphic hq')
  have hVA : closure V ⊆ A := fun _ hx =>
    ⟨hUp hx, hUq (maps_to_closure hUp hp' hep hmp hx)⟩
  have hAUp : A ⊆ Up := inter_subset_left
  have hmaps : MapsTo p' A Uq := fun _ hx => hx.2
  have hpA := holomorphic_restrict hp' hoA hAUp
  refine ⟨hp.1, hq.2.1, Germs.holomorphic_comp (show H V p from hp.2.2.1) (show H W q from hq.2.2.1) hmp,
    ⟨hmq.comp hmp, hpq.comp hpp⟩, A, q' ∘ p', hVA,
    Germs.holomorphic_comp hpA hq' hmaps, ?_, ?_⟩
  · intro x hx
    simp only [comp_apply, hep hx, heq (hmp hx)]
  · intro a ha
    have hb := boundary_maps_to hp hUp hp' hep ha
    change deg (q' ∘ p') a = 1
    calc
      _ = deg p' a * deg q' (p' a) := Germs.degree_comp hpA hq' hmaps
        (nonconstant_restrict hp' hnp' hoA hAUp) hnq' (hVA (frontier_subset_closure ha))
      _ = 1 := by simp only [hrp a ha, hrq _ hb, one_mul]

private abbrev UnitCircle := AddCircle (1 : ℝ)

private theorem periods_of_lift {E : Type*} [TopologicalSpace E] {p : E → UnitCircle}
    (hp : IsCoveringMap p) (hf : (p ⁻¹' {0}).Finite)
    (Γ : C(ℝ, E)) (hΓ : ∀ t : ℝ, p (Γ t) = (t : UnitCircle)) :
    ∃ n : ℤ, 0 < n ∧ ∀ s t : ℝ,
      Γ s = Γ t ↔ (s : AddCircle (n : ℝ)) = (t : AddCircle (n : ℝ)) := by
  have hshift (k : ℤ) (t : ℝ) : ((t + (k : ℝ) : ℝ) : UnitCircle) = t := by
    rw [AddCircle.coe_add, show (k : ℝ) = k • (1 : ℝ) by simp,
        AddCircle.coe_zsmul, AddCircle.coe_period, zsmul_zero, add_zero]
  have hper (k : ℤ) {s : ℝ} (he : Γ (s + k) = Γ s) : Periodic Γ (k : ℝ) := by
    have h := hp.eq_of_comp_eq (Γ.continuous.comp (continuous_id.add continuous_const))
      Γ.continuous (g₁ := fun t => Γ (t + (k : ℝ))) (g₂ := Γ)
      (funext fun t => by simp only [comp_apply, hΓ, hshift]) s he
    exact fun t => congrFun h t
  let G : AddSubgroup ℤ :=
    { carrier := {k | Periodic Γ (k : ℝ)}
      zero_mem' := by simp [Periodic]
      add_mem' := by
        intro a b ha hb t
        simpa only [Int.cast_add] using (show Γ (t + ((a : ℝ) + (b : ℝ))) = Γ t by
          rw [← add_assoc, (show Periodic Γ (b : ℝ) from hb) (t + a),
            (show Periodic Γ (a : ℝ) from ha) t])
      neg_mem' := fun {a} ha => by
        change Periodic Γ ((-a : ℤ) : ℝ)
        simpa only [Int.cast_neg] using (show Periodic Γ (a : ℝ) from ha).neg }
  have heq (s t : ℝ) : Γ s = Γ t ↔ ∃ k : ℤ, k ∈ G ∧ s - t = (k : ℝ) := by
    constructor
    · intro he
      have hst : (s : UnitCircle) = (t : UnitCircle) := by rw [← hΓ, ← hΓ, he]
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq_iff_sub_mem.mp hst)
      have hk' : s - t = (k : ℝ) := by simpa using hk.symm
      have e : t + (k : ℝ) = s := by linarith
      exact ⟨k, hper k (e.symm ▸ he), hk'⟩
    · rintro ⟨k, hk, he⟩
      have e : t + (k : ℝ) = s := by linarith
      rw [← e]
      exact hk t
  have hex : ∃ k : ℤ, k ∈ G ∧ k ≠ 0 := by
    let : Finite (p ⁻¹' ({0} : Set UnitCircle)) := hf
    let v : ℤ → p ⁻¹' ({0} : Set UnitCircle) :=
      fun k => ⟨Γ k, by simp [hΓ]⟩
    obtain ⟨a, b, he, hab⟩ := not_injective_iff.mp (not_injective_infinite_finite v)
    refine ⟨a - b, hper (a - b) (s := (b : ℝ)) ?_, sub_ne_zero.mpr hab⟩
    have ee : (b : ℝ) + ((a - b : ℤ) : ℝ) = (a : ℝ) := by push_cast; ring
    rw [ee]
    exact congrArg Subtype.val he
  obtain ⟨g, hg⟩ := (G.isAddCyclic_iff_exists_zmultiples_eq_top).mp G.isAddCyclic
  have hg0 : g ≠ 0 := by
    rintro rfl
    obtain ⟨k, hk, hk0⟩ := hex
    rw [← hg] at hk
    obtain ⟨a, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hk
    exact hk0 (zsmul_zero a)
  have hpos : ∃ n : ℤ, 0 < n ∧ AddSubgroup.zmultiples n = G := by
    rcases lt_or_gt_of_ne hg0 with h | h
    · exact ⟨-g, neg_pos.mpr h, AddSubgroup.zmultiples_neg.trans hg⟩
    · exact ⟨g, h, hg⟩
  obtain ⟨n, hn, hGn⟩ := hpos
  refine ⟨n, hn, fun s t => ?_⟩
  rw [heq, QuotientAddGroup.eq_iff_sub_mem, ← hGn]
  constructor
  · rintro ⟨k, hk, he⟩
    obtain ⟨l, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hk
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨l, by simpa [zsmul_eq_mul] using he.symm⟩
  · intro h
    obtain ⟨l, hl⟩ := AddSubgroup.mem_zmultiples_iff.mp h
    exact ⟨l • n, AddSubgroup.zsmul_mem_zmultiples n l, by
      simpa [zsmul_eq_mul] using hl.symm⟩

/-- Lift the universal real parametrization. Integer periods form a nonzero
subgroup because one fiber is finite. The image is open by local lifting
and closed by compactness of the quotient by the period group. -/
private theorem circle_component {E : Type*} [TopologicalSpace E] [T2Space E]
    {p : E → UnitCircle} (hp : IsCoveringMap p) (hf : (p ⁻¹' {0}).Finite)
    (x : E) :
    ∃ (n : ℤ) (γ : UnitCircle → E), 0 < n ∧ Continuous γ ∧ Injective γ ∧
      range γ = connectedComponent x ∧ IsOpen (connectedComponent x) ∧
      ∀ t : ℝ, p (γ (t : UnitCircle)) = ((t * (n : ℝ) : ℝ) : UnitCircle) := by
  obtain ⟨t₀, ht₀⟩ := QuotientAddGroup.mk'_surjective _ (p x)
  let c : C(ℝ, UnitCircle) := ⟨(↑), AddCircle.continuous_mk' 1⟩
  obtain ⟨Γ, ⟨hx, hΓ⟩, _⟩ := hp.existsUnique_continuousMap_lifts c t₀ x ht₀.symm
  have hΓ' : ∀ t : ℝ, p (Γ t) = (t : UnitCircle) := congrFun hΓ
  obtain ⟨n, hn, hperiod⟩ := periods_of_lift hp hf Γ hΓ'
  let m : ℝ := n
  have hm : m ≠ 0 := by dsimp [m]; exact_mod_cast hn.ne'
  let γ₀ : AddCircle m → E := Quotient.lift Γ (fun s t h =>
    (hperiod s t).mpr (Quotient.sound h))
  let e := AddCircle.homeomorphAddCircle (p := (1 : ℝ)) (q := m) one_ne_zero hm
  let γ : UnitCircle → E := γ₀ ∘ e
  have hγ₀ : Continuous γ₀ := by
    exact (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples m)).continuous_iff.mpr Γ.continuous
  have hγ : Continuous γ := hγ₀.comp e.continuous
  have hi₀ : Injective γ₀ := by
    intro a b h
    induction a, b using Quotient.inductionOn₂ with
    | _ s t => exact (hperiod s t).mp h
  have hr : range γ = range Γ := by
    refine (e.surjective.range_comp γ₀).trans ?_
    exact ((QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples m)).range_comp γ₀).symm
  have hopen : IsOpen (range Γ) :=
    (IsLocalHomeomorph.of_comp (hΓ.symm ▸ AddCircle.isLocalHomeomorph_coe 1)
      hp.isLocalHomeomorph Γ.continuous).isOpenMap.isOpen_range
  have hclosed : IsClosed (range Γ) := by rw [← hr]; exact (isCompact_range hγ).isClosed
  have hxr : x ∈ range Γ := ⟨t₀, hx⟩
  have hcomp := ((isPreconnected_range Γ.continuous).subset_connectedComponent hxr).antisymm
    (IsClopen.connectedComponent_subset ⟨hclosed, hopen⟩ hxr)
  refine ⟨n, γ, hn, hγ, hi₀.comp e.injective, hr.trans hcomp, hcomp ▸ hopen, ?_⟩
  intro t
  change p (γ₀ (e (t : UnitCircle))) = _
  rw [AddCircle.homeomorphAddCircle_apply_mk, inv_one, one_mul]
  exact hΓ' _

private theorem sphere_local_homeomorph {f : S → S} {a : S}
    (hf : H univ f) (ha : deg f a = 1) :
    ∃ e : OpenPartialHomeomorph S S, a ∈ e.source ∧ EqOn f e e.source := by
  obtain ⟨U, V, g, haU, _, _, hU, hV, hm, hg, hl, hr⟩ :=
    Germs.local_inverse hf (mem_univ a) ha
  exact ⟨{ source := U
           target := V
           toFun := f
           invFun := g
           map_source' := hm
           map_target' := hg
           left_inv' := hl
           right_inv' := hr
           open_source := open_holomorphic hU
           open_target := open_holomorphic hV
           continuousOn_toFun := continuousOn_holomorphic hU
           continuousOn_invFun := continuousOn_holomorphic hV }, haU, fun _ _ => rfl⟩

private theorem rat_data {d : ℕ} (r : Rat d) :
    H univ r.val ∧ Continuous r.val ∧ (∃ a b, r.val a ≠ r.val b) := by
  have hh : H univ r.val := rat_holomorphic r
  refine ⟨hh, continuousOn_univ.mp (continuousOn_holomorphic hh), ?_⟩
  by_contra! h
  obtain ⟨a⟩ := (inferInstance : Nonempty S)
  exact rat_nonconstant r ⟨r.val a, funext fun x => h x a⟩

private theorem regular_preimage_degree {f : S → S} {C : Set S}
    (hf : H univ f) (hn : ComponentwiseNonconstant univ f)
    (hC : Disjoint C (f '' DegreeDefsSpec.criticalSet univ f))
    {a : S} (ha : f a ∈ C) : deg f a = 1 := by
  have hpos : 0 < deg f a := degree_positive hf hn (mem_univ a)
  have hle : ¬ 1 < deg f a := fun h =>
    Set.disjoint_left.mp hC ha (mem_image_of_mem _ ⟨mem_univ a, h⟩)
  omega

private theorem rat_boundary_cover {d : ℕ} (r : Rat d) {C : Set S}
    (hC : Disjoint C (r.val '' DegreeDefsSpec.criticalSet univ r.val)) :
    IsCoveringMap (C.restrictPreimage r.val) := by
  obtain ⟨hh, hc, hn⟩ := rat_data r
  apply IsCoveringMapOn.isCoveringMap_restrictPreimage
  apply hc.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    (fun y _ => rat_fibers_finite r y)
  apply IsLocalHomeomorphOn.mk
  intro a ha
  exact sphere_local_homeomorph hh
    (regular_preimage_degree hh (Proper.sphere_componentwiseNonconstant hn) hC ha)

private theorem analytic_chart_curve {f : S → S} {V : Set S} {α : ℝ → S}
    (hf : H V f) {t : ℝ} (hα : ContinuousAt α t) (ht : α t ∈ V)
    {c d : Model.sphere.Chart} (hc : α t ∈ (chart c).source)
    (hd : f (α t) ∈ (chart d).source)
    (h : AnalyticAt ℝ (fun s => chart c (α s)) t) :
    AnalyticAt ℝ (fun s => chart d (f (α s))) t := by
  let F := coordinateMap c d f
  have hF : AnalyticAt ℂ F (chart c (α t)) := analytic_germ.mp
    (((Germs.holomorphic_iff (M := .sphere) (N := .sphere) V f).mp hf).2 _ ht |>.2 c d hc hd)
  have ha := (hF.restrictScalars (𝕜 := ℝ)).comp (f := fun s => chart c (α s)) h
  apply ha.congr
  filter_upwards [hα ((chart_open c).mem_nhds hc)] with s hs
  exact coordinate_at hs

private theorem deriv_chart_curve {f : S → S} {V : Set S} {α : ℝ → S}
    (hf : H V f) {t : ℝ} (hα : ContinuousAt α t) (ht : α t ∈ V)
    {c d : Model.sphere.Chart} (hc : α t ∈ (chart c).source)
    (hd : f (α t) ∈ (chart d).source)
    (h : DifferentiableAt ℝ (fun s => chart c (α s)) t) :
    deriv (fun s => chart d (f (α s))) t =
      deriv (coordinateMap c d f) (chart c (α t)) * deriv (fun s => chart c (α s)) t := by
  let F := coordinateMap c d f
  have hF : AnalyticAt ℂ F (chart c (α t)) := analytic_germ.mp
    (((Germs.holomorphic_iff (M := .sphere) (N := .sphere) V f).mp hf).2 _ ht |>.2 c d hc hd)
  have hD := (hF.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
    h.hasDerivAt
  have he : (fun s => chart d (f (α s))) =ᶠ[𝓝 t] F ∘ (fun s => chart c (α s)) := by
    filter_upwards [hα ((chart_open c).mem_nhds hc)] with s hs
    exact (coordinate_at hs (f := f) (d := d)).symm
  simpa [ContinuousLinearMap.toSpanSingleton_apply, mul_comm] using (hD.congr_of_eventuallyEq he).deriv

private theorem analytic_lifted_circle {f : S → S} (hf : H univ f)
    {δ : UnitCircle → S} (hδ : Continuous δ) (hi : Injective δ)
    {γ : UnitCircle → S}
    (hγ : ∀ t : ℝ, ∃ d : Model.sphere.Chart,
      γ (t : UnitCircle) ∈ (chart d).source ∧
      AnalyticAt ℝ (fun s : ℝ => chart d (γ (s : UnitCircle))) t ∧
      deriv (fun s : ℝ => chart d (γ (s : UnitCircle))) t ≠ 0)
    {n : ℤ} (hn : 0 < n)
    (hproj : ∀ t : ℝ, f (δ (t : UnitCircle)) = γ ((t * (n : ℝ) : ℝ) : UnitCircle))
    (hregular : ∀ t : ℝ, deg f (δ (t : UnitCircle)) = 1) :
    IsAnalyticJordanCurve (range δ) := by
  refine ⟨δ, hδ, hi, rfl, ?_⟩
  intro t
  let α : ℝ → S := fun s => δ (s : UnitCircle)
  let β : ℝ → S := fun s => γ ((s * (n : ℝ) : ℝ) : UnitCircle)
  obtain ⟨d, hd, hβan, hβder⟩ := hγ (t * (n : ℝ))
  have hα : Continuous α := hδ.comp (AddCircle.continuous_mk' 1)
  have hnt : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hscale : HasDerivAt (fun s : ℝ => s * (n : ℝ)) (n : ℝ) t := by
    simpa using (hasDerivAt_id t).mul_const (n : ℝ)
  have hβa : AnalyticAt ℝ (fun s => chart d (β s)) t :=
    hβan.comp (f := fun s : ℝ => s * (n : ℝ)) (analyticAt_id.mul analyticAt_const)
  have hβd : deriv (fun s => chart d (β s)) t ≠ 0 := by
    have hdscale := hβan.differentiableAt.hasDerivAt.scomp t
      (h := fun s : ℝ => s * (n : ℝ)) hscale
    change HasDerivAt (fun s => chart d (β s)) _ t at hdscale
    rw [hdscale.deriv]
    exact smul_ne_zero hnt hβder
  obtain ⟨U, V, g, htU, htV, _, hu, hg, _, _, hleft, _⟩ :=
    Germs.local_inverse hf (mem_univ (α t)) (hregular t)
  have hβα (s : ℝ) : β s = f (α s) := (hproj s).symm
  have hβ : ContinuousAt β t :=
    (continuousOn_univ.mp (continuousOn_holomorphic hf)).continuousAt.comp
      (f := α) hα.continuousAt |>.congr (Eventually.of_forall fun s => (hβα s).symm)
  have het : g (β t) = α t := by rw [hβα]; exact hleft htU
  let c := chosenChart .sphere (α t)
  have hc := Germs.chart_valid .sphere (α t)
  have hd' : f (α t) ∈ (chart d).source := hβα t ▸ hd
  have hc' : g (β t) ∈ (chart c).source := het.symm ▸ hc
  have hArep : (fun s => chart c (g (β s))) =ᶠ[𝓝 t] (fun s => chart c (α s)) := by
    filter_upwards [hα.continuousAt ((open_holomorphic hu).mem_nhds htU)] with s hs
    exact congrArg (chart c) (by rw [hβα]; exact hleft hs)
  have hαa := (analytic_chart_curve hg hβ ((hβα t).symm ▸ htV : β t ∈ V) hd hc' hβa).congr hArep
  refine ⟨c, hc, hαa, ?_⟩
  have hder := deriv_chart_curve hf hα.continuousAt (mem_univ (α t)) hc hd' hαa.differentiableAt
  have hder' : deriv (fun s => chart d (β s)) t =
      deriv (coordinateMap c d f) (chart c (α t)) * deriv (fun s => chart c (α s)) t := by
    simpa only [hβα] using hder
  intro hz
  change deriv (fun s => chart c (α s)) t = 0 at hz
  exact hβd (by rw [hder', hz, mul_zero])

private theorem rational_lifted_components {d : ℕ} (r : Rat d)
    {C : Set S} (hC : IsAnalyticJordanCurve C)
    (hreg : Disjoint C (r.val '' DegreeDefsSpec.criticalSet univ r.val)) :
    let E := r.val ⁻¹' C
    ∀ x : E,
      IsAnalyticJordanCurve (Subtype.val '' connectedComponent x) ∧
      IsOpen (connectedComponent x) := by
  intro E x
  obtain ⟨γ, hcγ, hiγ, hrγ, haγ⟩ := hC
  let g : UnitCircle → C := fun t => ⟨γ t, hrγ ▸ mem_range_self t⟩
  have hg : Bijective g := by
    refine ⟨fun a b h => hiγ (congrArg Subtype.val h), ?_⟩
    intro y
    have hy : (y : S) ∈ range γ := hrγ.symm ▸ y.property
    obtain ⟨t, ht⟩ := hy
    exact ⟨t, Subtype.ext ht⟩
  let gₕ := (hcγ.subtype_mk _ : Continuous g).homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hg)
  let p : E → UnitCircle := gₕ.symm ∘ C.restrictPreimage r.val
  have hcov : IsCoveringMap p := (rat_boundary_cover r hreg).homeomorph_comp gₕ.symm
  have hbase (x : E) : r.val x = γ (p x) :=
    congrArg Subtype.val (gₕ.apply_symm_apply (C.restrictPreimage r.val x)).symm
  have hfin : (p ⁻¹' {0}).Finite := by
    apply (Set.Finite.preimage Subtype.val_injective.injOn (rat_fibers_finite r (γ 0))).subset
    intro z hz
    exact (hbase z).trans (congrArg γ (mem_singleton_iff.mp hz))
  obtain ⟨n, δ, hn, hδ, hiδ, hrδ, hopen, hpδ⟩ := circle_component hcov hfin x
  have hsphere : IsAnalyticJordanCurve (range (Subtype.val ∘ δ : UnitCircle → S)) := by
    refine analytic_lifted_circle (rat_holomorphic r) (continuous_subtype_val.comp hδ)
      (Subtype.val_injective.comp hiδ) (γ := γ) haγ hn ?_ ?_
    · intro t
      exact (hbase (δ (t : UnitCircle))).trans (congrArg γ (hpδ t))
    · intro t
      obtain ⟨hh, _, hn⟩ := rat_data r
      exact regular_preimage_degree hh (Proper.sphere_componentwiseNonconstant hn)
        hreg (δ (t : UnitCircle)).property
  rw [range_comp, hrδ] at hsphere
  exact ⟨hsphere, hopen⟩

private theorem sphere_collar {C : Set S} (hC : IsAnalyticJordanCurve C)
    (p : S) (hp : p ∉ C) :
    ∃ (b : OpenPartialHomeomorph (UnitCircle × ℝ) S) (a : ℝ), 0 < a ∧
      b.source = univ ×ˢ Ioo (-a) a ∧
      (∀ u ∈ b.source, b u ∈ C ↔ u.2 = 0) ∧ C ⊆ b.target := by
  obtain ⟨γ, hγ, hiγ, hrγ, haγ⟩ := hC
  obtain ⟨e, M, hM, he, hp'⟩ := jordanProjectionChart p
  let J := D12Complex.Mobius.inverseCoefficients M
  have hJ := D12Complex.Mobius.regular_inverseCoefficients M hM
  have hsymm : (e.symm : S → S) = D12Complex.Mobius.mobiusMap J := by
    funext z
    apply e.injective
    rw [e.apply_symm_apply]
    exact ((D12Complex.Mobius.mobiusMap_inverse M hM).2 z).symm.trans
      (congrFun he (D12Complex.Mobius.mobiusMap J z)).symm
  obtain ⟨r, hr⟩ := (degree_one_iff_mobius (e.symm : S → S)).mpr ⟨J, hJ, hsymm⟩
  have hhol : H univ e.symm := hr ▸ rat_holomorphic r
  have hnon := Proper.sphere_componentwiseNonconstant (hr ▸ (rat_data r).2.2)
  let c : Model.sphere.Chart := .finite
  have hy (t : UnitCircle) : e.symm (γ t) ∈ (chart c).source := by
    change e.symm (γ t) ≠ D12Complex.sphereInfty
    intro h
    have ht : γ t = p := (e.apply_symm_apply (γ t)).symm.trans
      ((congrArg e h).trans hp')
    exact hp (ht ▸ hrγ ▸ mem_range_self t)
  let η : UnitCircle → ℂ := fun t => chart c (e.symm (γ t))
  have hiη : Injective η := fun a b h =>
    hiγ (e.symm.injective ((chart c).injOn (hy a) (hy b) h))
  have hη (t : ℝ) : AnalyticAt ℝ (fun s : ℝ => η (s : UnitCircle)) t ∧
      deriv (fun s : ℝ => η (s : UnitCircle)) t ≠ 0 := by
    let α : ℝ → S := γ ∘ ((↑) : ℝ → UnitCircle)
    have hα : Continuous α := hγ.comp (AddCircle.continuous_mk' 1)
    obtain ⟨(d : Model.sphere.Chart), hd, hadd, hdn⟩ := haγ t
    have ha : AnalyticAt ℝ (fun s => chart d (α s)) t := hadd
    have ht : α t ∈ univ := mem_univ _
    refine ⟨analytic_chart_curve hhol hα.continuousAt ht hd (hy _) ha, ?_⟩
    change deriv (fun s => chart c (e.symm (α s))) t ≠ 0
    rw [deriv_chart_curve hhol hα.continuousAt ht hd (hy _) ha.differentiableAt]
    apply mul_ne_zero _ hdn
    apply mt (Germs.derivative_order d c hhol hnon ht hd (hy _)).2.mpr
    intro hc
    have hb := rat_localDegree_le r (α t)
    rw [hr] at hb
    exact (not_lt_of_ge hb) hc.2
  open Specs.D13Unified.Ch21.Collar in
  obtain ⟨v, a, ha, _, _, b₀, hb₀, he₀, _, _, _, _, _, _, _, _⟩ :=
    D13Unified.Ch21.Collar.collar_exists η
      ⟨contDiff_iff_contDiffAt.mpr fun t => (hη t).1.contDiffAt, hiη, fun t => (hη t).2⟩
  let h := (homeChart c).symm.trans e.toOpenPartialHomeomorph
  let b := b₀.trans h
  have hs : b.source = b₀.source := by
    change b₀.source ∩ b₀ ⁻¹' h.source = b₀.source
    have hu : h.source = univ := by
      change (homeChart c).target ∩ _ = univ
      simp [c, homeChart, D12Complex.finiteChart]
    simp [hu]
  have hzero (t : UnitCircle) : (t, (0 : ℝ)) ∈ b.source := by
    rw [hs, hb₀]
    exact ⟨mem_univ _, by linarith, ha⟩
  have hval (t : UnitCircle) : b (t, 0) = γ t := by
    change e ((homeChart c).symm (b₀ (t, 0))) = γ t
    rw [he₀]
    change e ((chart c).symm (η t + (0 : ℝ) • v t)) = _
    rw [zero_smul, add_zero]
    change e ((chart c).symm (chart c (e.symm (γ t)))) = _
    rw [(chart c).left_inv (hy t), e.apply_symm_apply]
  refine ⟨b, a, ha, hs.trans hb₀, ?_, ?_⟩
  · intro u hu
    constructor
    · intro hcu
      have : b u ∈ range γ := hrγ.symm ▸ hcu
      obtain ⟨t, ht⟩ := this
      exact congrArg Prod.snd (b.injOn hu (hzero t) (ht.symm.trans (hval t).symm))
    · intro hu'
      have heq : u = (u.1, 0) := Prod.ext rfl hu'
      rw [heq, hval]
      exact hrγ ▸ mem_range_self _
  · intro z hz
    have : z ∈ range γ := hrγ.symm ▸ hz
    obtain ⟨t, rfl⟩ := this
    rw [← hval]
    exact b.map_source (hzero t)

private theorem circle_box {O : Set (UnitCircle × ℝ)} (ho : IsOpen O)
    {u : UnitCircle} (hu : (u, (0 : ℝ)) ∈ O) :
    ∃ (J : Set UnitCircle) (b : ℝ), IsOpen J ∧ IsPreconnected J ∧ u ∈ J ∧
      0 < b ∧ J ×ˢ Ioo (-b) b ⊆ O := by
  obtain ⟨U, hU, V, hV, hs⟩ := mem_nhds_prod_iff.mp (ho.mem_nhds hu)
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℝ)) u
  let q : ℝ → UnitCircle := ((↑) : ℝ → UnitCircle)
  have hq := AddCircle.isLocalHomeomorph_coe (1 : ℝ)
  obtain ⟨a, ha, haU⟩ := Metric.mem_nhds_iff.mp (hq.continuous.continuousAt hU)
  obtain ⟨b, hb, hbV⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨q '' Metric.ball t a, b, hq.isOpenMap _ Metric.isOpen_ball,
    (convex_ball t a).isPreconnected.image _ hq.continuous.continuousOn,
    mem_image_of_mem _ (Metric.mem_ball_self ha), hb, ?_⟩
  apply (Set.prod_mono (image_subset_iff.mpr haU) _).trans hs
  intro z hz
  apply hbV
  simpa [Real.dist_eq, abs_lt] using hz

private theorem collar_frontier_open {f : S → S} {D W : Set S}
    (hf : H univ f) (hnf : ComponentwiseNonconstant univ f)
    (hD : IsOpen D) (hWo : IsOpen W) {x₀ : S}
    (hW : W = connectedComponentIn (f ⁻¹' D) x₀)
    (hsub : frontier W ⊆ f ⁻¹' frontier D)
    (hreg : Disjoint (frontier D) (f '' DegreeDefsSpec.criticalSet univ f))
    (b : OpenPartialHomeomorph (UnitCircle × ℝ) S)
    (hequator : ∀ u ∈ b.source, b u ∈ frontier D ↔ u.2 = 0)
    (htrace : frontier D ⊆ b.target) :
    IsOpen (Subtype.val ⁻¹' frontier W : Set ↑(f ⁻¹' frontier D)) := by
  have hcont := continuousOn_univ.mp (continuousOn_holomorphic hf)
  have hopen : IsOpenMap f := fun O hO => Germs.open_image hf hnf hO (subset_univ O)
  let A := f ⁻¹' D
  have hAo : IsOpen A := hD.preimage hcont
  have hAf : frontier A = f ⁻¹' frontier D :=
    (hopen.preimage_frontier_eq_frontier_preimage hcont D).symm
  have hWA : W ⊆ A := hW ▸ connectedComponentIn_subset A x₀
  rw [isOpen_iff_mem_nhds]
  intro x hx
  let z := (x : S)
  have hz : z ∈ frontier W := hx
  have hzC := hsub hz
  obtain ⟨e, hze, he⟩ := sphere_local_homeomorph hf
    (regular_preimage_degree hf hnf hreg hzC)
  let B := b.trans e.symm
  let u := b.symm (f z)
  have hbtu : f z ∈ b.target := htrace hzC
  have huB : u ∈ B.source := by
    refine ⟨b.map_target hbtu, ?_⟩
    change b u ∈ e.target
    rw [b.right_inv hbtu, he hze]
    exact e.map_source hze
  have hu0 : u.2 = 0 := (hequator u huB.1).mp (by rwa [show b u = f z from b.right_inv hbtu])
  have hBu : B u = z := by
    change e.symm (b u) = z
    rw [b.right_inv hbtu, he hze, e.left_inv hze]
  have hpB (v : UnitCircle × ℝ) (hv : v ∈ B.source) : f (B v) = b v := by
    have hvt : b v ∈ e.target := hv.2
    change f (e.symm (b v)) = b v
    rw [he (e.map_target hvt), e.right_inv hvt]
  obtain ⟨J, a, hJopen, hJconn, huJ, ha, hbox⟩ :=
    circle_box B.open_source (show (u.1, (0 : ℝ)) ∈ B.source from
      (Prod.ext rfl hu0 : u = (u.1, 0)) ▸ huB)
  let N := B '' (J ×ˢ Ioo (-a) a)
  let E := f ⁻¹' frontier D
  have hNo : IsOpen N := B.isOpen_image_of_subset_source (hJopen.prod isOpen_Ioo) hbox
  have hzN : z ∈ N := ⟨u, ⟨huJ, by rw [hu0]; exact ⟨by linarith, ha⟩⟩, hBu⟩
  have hside (l r : ℝ) (hlr : Ioo l r ⊆ Ioo (-a) a)
      (h0 : (0 : ℝ) ∈ closure (Ioo l r)) (hne : (0 : ℝ) ∉ Ioo l r)
      (hmeet : (B '' (J ×ˢ Ioo l r) ∩ W).Nonempty) :
      N ∩ E ⊆ frontier W := by
    let T := J ×ˢ Ioo l r
    have hT : T ⊆ B.source := (Set.prod_mono subset_rfl hlr).trans hbox
    have hPc : IsPreconnected (B '' T) :=
      (hJconn.prod isPreconnected_Ioo).image _ (B.continuousOn.mono hT)
    have hsA : B '' T ⊆ A ∪ (closure A)ᶜ := by
      rintro _ ⟨v, hv, rfl⟩
      have hfA : B v ∉ frontier A := by
        rw [hAf]
        change f (B v) ∉ frontier D
        rw [hpB v (hT hv), hequator v (hT hv).1]
        exact fun h => hne (h ▸ hv.2)
      rw [frontier, hAo.interior_eq] at hfA
      by_cases h : B v ∈ A
      · exact Or.inl h
      · exact Or.inr fun hcl => hfA ⟨hcl, h⟩
    have hsA' := hPc.subset_left_of_subset_union hAo isClosed_closure.isOpen_compl
      (Set.disjoint_left.mpr fun _ h₁ h₂ => h₂ (subset_closure h₁)) hsA
      (hmeet.mono (inter_subset_inter_right _ hWA))
    obtain ⟨y, hyT, hyW⟩ := hmeet
    have hsW : B '' T ⊆ W := by
      rw [hW] at hyW ⊢
      rw [connectedComponentIn_eq hyW]
      exact hPc.subset_connectedComponentIn hyT hsA'
    rintro _ ⟨⟨v, hv, rfl⟩, hvE⟩
    have hv0 : v.2 = 0 := by
      apply (hequator v (hbox hv).1).mp
      exact hpB v (hbox hv) ▸ hvE
    have hcl : v ∈ closure T := by
      rw [closure_prod_eq]
      exact ⟨subset_closure hv.1, hv0 ▸ h0⟩
    rw [frontier, hWo.interior_eq]
    refine ⟨closure_mono hsW ((B.continuousAt (hbox hv)).continuousWithinAt.mem_closure_image hcl), ?_⟩
    intro h
    have h' : f (B v) ∈ frontier D := hvE
    rw [frontier, hD.interior_eq] at h'
    exact h'.2 (hWA h)
  have hmeet := mem_closure_iff.mp (frontier_subset_closure hz) N hNo hzN
  obtain ⟨y, ⟨v, hv, rfl⟩, hyW⟩ := hmeet
  have hvne : v.2 ≠ 0 := by
    intro hzv
    have hcf := (hequator v (hbox hv).1).mpr hzv
    rw [← hpB v (hbox hv), frontier, hD.interior_eq] at hcf
    exact hcf.2 (hWA hyW)
  have hvsub : N ∩ E ⊆ frontier W := by
    rcases lt_or_gt_of_ne hvne with hlt | hgt
    · apply hside (-a) 0 (Ioo_subset_Ioo_right ha.le)
      · rw [closure_Ioo (by linarith)]
        exact ⟨by linarith, le_rfl⟩
      · simp
      · exact ⟨B v, mem_image_of_mem _ ⟨hv.1, hv.2.1, hlt⟩, hyW⟩
    · apply hside 0 a (Ioo_subset_Ioo_left (by linarith))
      · rw [closure_Ioo ha.ne]
        exact ⟨le_rfl, ha.le⟩
      · simp
      · exact ⟨B v, mem_image_of_mem _ ⟨hv.1, hgt, hv.2.2⟩, hyW⟩
  exact Filter.mem_of_superset ((hNo.preimage continuous_subtype_val).mem_nhds hzN)
    (fun y hy => hvsub ⟨hy, y.property⟩)


private theorem finite_boundary_family {C F : Set S} (hC : IsCompact C)
    (hF : F ⊆ C) (hne : F.Nonempty) (hcl : IsClopen (Subtype.val ⁻¹' F : Set C))
    (hcurves : ∀ x : C, IsAnalyticJordanCurve (Subtype.val '' connectedComponent x) ∧
      IsOpen (connectedComponent x)) :
    ∃ n : ℕ, 0 < n ∧ ∃ J : Fin n → Set S,
      (∀ i, IsAnalyticJordanCurve (J i)) ∧ Pairwise (fun i j => Disjoint (J i) (J j)) ∧
      F = ⋃ i, J i := by
  classical
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let curve (x : C) : Set S := Subtype.val '' connectedComponent x
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover
    (fun x : C => connectedComponent x) (fun x => (hcurves x).2)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_connectedComponent⟩)
  let I := (T.filter fun x : C => (x : S) ∈ F).image curve
  have himage (y : S) (hy : y ∈ F) : ∃ J ∈ I, y ∈ J := by
    let x : C := ⟨y, hF hy⟩
    obtain ⟨z, hzT, hxz⟩ := mem_iUnion₂.mp (hT (mem_univ x))
    have hzx := connectedComponent_eq hxz
    have hyz : (z : S) ∈ F :=
      hcl.connectedComponent_subset (show x ∈ Subtype.val ⁻¹' F from hy)
        (hzx ▸ mem_connectedComponent (x := z))
    exact ⟨curve z, Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hzT, hyz⟩, rfl⟩,
      mem_image_of_mem _ hxz⟩
  have hIn : I.Nonempty := by
    obtain ⟨y, hy⟩ := hne
    obtain ⟨J, hJ, _⟩ := himage y hy
    exact ⟨J, hJ⟩
  let e := I.equivFin.symm
  refine ⟨I.card, Finset.card_pos.mpr hIn, fun i => (e i).val, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨z, _, hz⟩ := Finset.mem_image.mp ((e i).property)
    change IsAnalyticJordanCurve (e i).val
    rw [← hz]
    exact (hcurves z).1
  · intro i j hij
    obtain ⟨z, _, hz⟩ := Finset.mem_image.mp ((e i).property)
    obtain ⟨w, _, hw⟩ := Finset.mem_image.mp ((e j).property)
    have hn : connectedComponent z ≠ connectedComponent w := by
      intro h
      apply hij (e.injective (Subtype.ext (by rw [← hz, ← hw]; exact congrArg (Subtype.val '' ·) h)))
    change Disjoint (e i).val (e j).val
    rw [← hz, ← hw]
    apply Set.disjoint_left.mpr
    rintro y ⟨a, ha, hay⟩ ⟨b, hb, hby⟩
    have hab : a = b := Subtype.val_injective (hay.trans hby.symm)
    exact Set.disjoint_left.mp (connectedComponent_disjoint hn) ha (hab.symm ▸ hb)
  · apply subset_antisymm
    · intro y hy
      obtain ⟨J, hJ, hyJ⟩ := himage y hy
      obtain ⟨i, hi⟩ := e.surjective (⟨J, hJ⟩ : I)
      exact mem_iUnion.mpr ⟨i, hi.symm ▸ hyJ⟩
    · intro y hy
      obtain ⟨i, hyi⟩ := mem_iUnion.mp hy
      obtain ⟨z, hzf, hz⟩ := Finset.mem_image.mp ((e i).property)
      have hzF : z ∈ Subtype.val ⁻¹' F := (Finset.mem_filter.mp hzf).2
      obtain ⟨x, hx, rfl⟩ := hz.symm ▸ hyi
      exact hcl.connectedComponent_subset hzF hx

private theorem one_curve_domain {D : Set S} (hD : IsOpen D) (hc : IsConnected D)
    (hγ : IsAnalyticJordanCurve (frontier D)) : IsAnalyticBorderedDomain D := by
  refine ⟨hD, hc, 1, by decide, fun _ => frontier D, fun _ => hγ, ?_, ?_⟩
  · intro i j h
    exact (h (Subsingleton.elim i j)).elim
  · ext y
    exact ⟨fun h => mem_iUnion.mpr ⟨0, h⟩, fun h => (mem_iUnion.mp h).choose_spec⟩

theorem pullback : pullback_type := by
  intro d r D x hD hc hγ hreg hx
  obtain ⟨hf, hcont, hn⟩ := rat_data r
  have hnc := Proper.sphere_componentwiseNonconstant hn
  let W := connectedComponentIn (r.val ⁻¹' D) x
  have hWo : IsOpen W := (hD.preimage hcont).connectedComponentIn
  have hWc : IsConnected W := isConnected_connectedComponentIn_iff.mpr hx
  have hp : P W D r.val := by
    have h := (Proper.component_restriction (f := r.val) (x := x)
      hf hnc (Proper.sphere_proper hf) hD (subset_univ D) (mem_univ x) hx).1
    simpa only [univ_inter, hc.isPreconnected.connectedComponentIn hx] using h
  have hsub : frontier W ⊆ r.val ⁻¹' frontier D :=
    proper_boundary hWo hD hp (subset_univ _) hf (fun _ _ => rfl)
  have hxC : r.val x ∉ frontier D := by
    rw [frontier, hD.interior_eq]
    exact fun h => h.2 hx
  obtain ⟨b, _, _, _, htwo, htrace⟩ := sphere_collar hγ (r.val x) hxC
  have hrel := collar_frontier_open hf hnc hD hWo (x₀ := x) rfl hsub hreg b htwo htrace
  have hne : (frontier W).Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro h
    have hcl := isClopen_iff_frontier_eq_empty.mpr h
    have he := (isClopen_iff.mp hcl).resolve_left hWc.nonempty.ne_empty
    obtain ⟨γ, _, _, hγr, _⟩ := hγ
    have heC : γ 0 ∈ frontier D := hγr ▸ mem_range_self _
    obtain ⟨z, hz⟩ := rat_surjective r (γ 0)
    have hzW : z ∈ W := he.symm ▸ mem_univ z
    have hzD := connectedComponentIn_subset (r.val ⁻¹' D) x hzW
    rw [frontier, hD.interior_eq] at heC
    exact heC.2 (hz ▸ hzD)
  have hfin := finite_boundary_family (isClosed_frontier.preimage hcont |>.isCompact)
    hsub hne ⟨isClosed_frontier.preimage continuous_subtype_val, hrel⟩
    (rational_lifted_components r hγ hreg)
  exact ⟨⟨hWo, hWc, hfin⟩, one_curve_domain hD hc hγ,
    holomorphic_restrict hf hWo (subset_univ _), hp, univ, r.val, subset_univ _, hf,
    fun _ _ => rfl, fun z hz => regular_preimage_degree hf hnc hreg (hsub hz)⟩

theorem iterate_arrow : iterate_arrow_type := by
  intro d r D x j k hD hc hγ hjk hx hk hkj
  obtain ⟨hh, _, hn⟩ := rat_data r
  obtain ⟨rk, hrk⟩ := rat_iterate r k
  obtain ⟨rl, hrl⟩ := rat_iterate r (k - j)
  obtain ⟨rj, hrj⟩ := rat_iterate r j
  let W := connectedComponentIn (RatdefsSpec.ratIterate r k ⁻¹' D) x
  let Z := connectedComponentIn (RatdefsSpec.ratIterate r (k - j) ⁻¹' D)
    (RatdefsSpec.ratIterate r j x)
  have hfact : RatdefsSpec.ratIterate r (k - j) ∘ RatdefsSpec.ratIterate r j =
      RatdefsSpec.ratIterate r k := by
    change r.val^[k-j] ∘ r.val^[j] = r.val^[k]
    rw [← iterate_add, Nat.sub_add_cancel hjk]
  have hx' : RatdefsSpec.ratIterate r (k - j) (RatdefsSpec.ratIterate r j x) ∈ D := by
    change (RatdefsSpec.ratIterate r (k - j) ∘ RatdefsSpec.ratIterate r j) x ∈ D
    rw [hfact]
    exact hx
  have hW : IsProperAnalyticBoundaryMap W D (RatdefsSpec.ratIterate r k) := by
    rw [← hrk] at hk hx
    simpa only [W, ← hrk] using pullback rk hD hc hγ hk hx
  have hZ : IsProperAnalyticBoundaryMap Z D (RatdefsSpec.ratIterate r (k - j)) := by
    rw [← hrl] at hkj hx'
    simpa only [Z, ← hrl] using pullback rl hD hc hγ hkj hx'
  have hp : P W Z (RatdefsSpec.ratIterate r j) :=
    (Proper.iterate_components hh hn hD hjk hx).1
  have hholj : H univ (RatdefsSpec.ratIterate r j) := hrj ▸ rat_holomorphic rj
  have hholl : H univ (RatdefsSpec.ratIterate r (k - j)) := hrl ▸ rat_holomorphic rl
  have hnj : ComponentwiseNonconstant univ (RatdefsSpec.ratIterate r j) :=
    Proper.sphere_componentwiseNonconstant (hrj ▸ (rat_data rj).2.2)
  have hnl : ComponentwiseNonconstant univ (RatdefsSpec.ratIterate r (k - j)) :=
    Proper.sphere_componentwiseNonconstant (hrl ▸ (rat_data rl).2.2)
  refine ⟨hW.1, hZ.1, holomorphic_restrict hholj hW.1.1 (subset_univ _), hp,
    univ, RatdefsSpec.ratIterate r j, subset_univ _, hholj, fun _ _ => rfl, ?_⟩
  intro z hz
  have hmaps := proper_boundary hW.1.1 hD hW.2.2.2.1 (subset_univ _)
    (hrk ▸ rat_holomorphic rk) (fun _ _ => rfl) hz
  have hreg := regular_preimage_degree (hrk ▸ rat_holomorphic rk)
    (Proper.sphere_componentwiseNonconstant (hrk ▸ (rat_data rk).2.2)) hk hmaps
  have hdeg := Germs.degree_comp hholj hholl (fun _ _ => mem_univ _) hnj hnl (mem_univ z)
  rw [hfact] at hdeg
  have hm : deg (RatdefsSpec.ratIterate r j) z *
      deg (RatdefsSpec.ratIterate r (k - j)) (RatdefsSpec.ratIterate r j z) = 1 := hdeg.symm.trans hreg
  exact Nat.eq_one_of_dvd_one ⟨_, hm.symm⟩

end YeChenII.AnalyticBoundary
