import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Proper
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Lift
import Mathlib.Topology.LocalAtTarget
import Batteries.Tactic.OpenPrivate

noncomputable section

open Function Set Filter Topology
open scoped Topology

namespace YeChenII.Proper

open GermSpec ProperSpec

open private holomorphic_restrict homeChart homeChart_equiv identity_of_germ chart_open chart_nhdsNE analytic_germ holomorphic_id from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private locallyPathConnected_of_basis model_basis from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Lift

private theorem continuousOn_holomorphic {M N : Model} {U : Set M.Point}
    {f : M.Point → N.Point} (hf : Holomorphic U f) : ContinuousOn f U :=
  fun x hx => ((Germs.holomorphic_iff U f).mp hf).2 x hx |>.1.continuousWithinAt

private theorem open_holomorphic {M N : Model} {U : Set M.Point}
    {f : M.Point → N.Point} (hf : Holomorphic U f) : IsOpen U :=
  ((Germs.holomorphic_iff U f).mp hf).1

private local instance model_locallyPathConnected (M : Model) : LocallyPathConnectedSpace M.Point :=
  locallyPathConnected_of_basis (model_basis (M := M))

private theorem nonconstant_restrict {M N : Model} {U W : Set M.Point} {f : M.Point → N.Point}
    (hf : Holomorphic U f) (hn : ComponentwiseNonconstant U f) (hW : IsOpen W)
    (hWU : W ⊆ U) : ComponentwiseNonconstant W f := by
  intro x hx heq
  have hg := Germs.holomorphic_const U (f x) (open_holomorphic hf)
  apply hn x (hWU hx)
  apply identity_of_germ hf hg isPreconnected_connectedComponentIn
    (connectedComponentIn_subset U x) (mem_connectedComponentIn (hWU hx))
  exact Filter.Eventually.mono ((hW.connectedComponentIn (x := x)).mem_nhds (mem_connectedComponentIn hx))
    fun z hz => heq hz

theorem surjective : surjective_type := by
  intro M N U V f hf hn hU hV hp
  obtain ⟨h, hp⟩ := hp
  let p : U → V := fun x => ⟨f x, h x.property⟩
  have hrange : range p = Subtype.val ⁻¹' (f '' U) := by
    ext y
    exact ⟨fun ⟨x, hx⟩ => ⟨x, x.property, congrArg Subtype.val hx⟩,
      fun ⟨x, hx, he⟩ => ⟨⟨x, hx⟩, Subtype.ext he⟩⟩
  have ho : IsOpen (range p) := hrange ▸
    (Germs.open_image hf hn (open_holomorphic hf) subset_rfl).preimage continuous_subtype_val
  let : ConnectedSpace V := isConnected_iff_connectedSpace.mp hV
  have hn' : (range p).Nonempty := by
    obtain ⟨x, hx⟩ := hU
    exact ⟨p ⟨x, hx⟩, mem_range_self _⟩
  have hall : range p = univ := ((isClopen_iff.mp ⟨hp.isClosed_range, ho⟩).resolve_left hn'.ne_empty)
  intro y hy
  have hm : (⟨y, hy⟩ : V) ∈ range p := hall ▸ mem_univ _
  obtain ⟨x, hx⟩ := hm
  exact ⟨x, x.property, congrArg Subtype.val hx⟩

theorem finite_fibers : finite_fibers_type := by
  intro M N U V f hf hn hp y
  obtain ⟨h, hp⟩ := hp
  let p : U → V := fun x => ⟨f x, h x.property⟩
  by_cases hy : y ∈ V
  · have hc := hp.isCompact_preimage (K := ({(⟨y, hy⟩ : V)} : Set V)) isCompact_singleton
    have heq : Subtype.val '' (p ⁻¹' {(⟨y, hy⟩ : V)}) = {x ∈ U | f x = y} := by
      ext x
      exact ⟨fun ⟨z, hz, e⟩ => e ▸ ⟨z.property, congrArg Subtype.val (mem_singleton_iff.mp hz)⟩,
        fun ⟨hx, he⟩ => ⟨⟨x, hx⟩, mem_singleton_iff.mpr (Subtype.ext he), rfl⟩⟩
    exact (heq ▸ hc.image continuous_subtype_val).finite (Germs.discrete_fibers y hf hn).1
  · have he : {x ∈ U | f x = y} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x hx => hy (hx.2 ▸ h hx.1)
    rw [he]
    exact finite_empty


/-- Restrict a proper map to a relatively closed part of an inverse image. -/
private theorem proper_closed_restriction {M N : Model} {U W : Set M.Point}
    {V D : Set N.Point} {f : M.Point → N.Point}
    (hp : ProperOn U V f) (hDV : D ⊆ V)
    (hW : W ⊆ U ∩ f ⁻¹' D)
    (hc : IsClosed (Subtype.val ⁻¹' W : Set ↑(U ∩ f ⁻¹' D : Set M.Point))) :
    ProperOn W D f := by
  obtain ⟨hm, hp⟩ := hp
  let p : U → V := fun x => ⟨f x, hm x.property⟩
  let D' : Set V := Subtype.val ⁻¹' D
  let A : Set M.Point := U ∩ f ⁻¹' D
  let e : A ≃ₜ (p ⁻¹' D') :=
    { toFun := fun x => ⟨⟨x, x.property.1⟩, x.property.2⟩
      invFun := fun x => ⟨x.val, x.val.property, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let d : D' ≃ₜ D :=
    { toFun := fun y => ⟨y.val, y.property⟩
      invFun := fun y => ⟨⟨y, hDV y.property⟩, y.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let i : W ≃ₜ (Subtype.val ⁻¹' W : Set A) :=
    { toFun := fun x => ⟨⟨x, hW x.property⟩, x.property⟩
      invFun := fun x => ⟨x.val, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let q := d ∘ D'.restrictPreimage p ∘ e
  have hq : IsProperMap q := d.isProperMap.comp ((hp.restrictPreimage D').comp e.isProperMap)
  exact ⟨fun x hx => (hW hx).2, (hq.restrict hc).comp i.isProperMap⟩

theorem component_restriction : component_restriction_type := by
  intro M N U V D f x hf hn hp ho hDV hx hfx
  let A : Set M.Point := U ∩ f ⁻¹' D
  let W := connectedComponentIn A x
  let Z := connectedComponentIn D (f x)
  have hxA : x ∈ A := ⟨hx, hfx⟩
  have hxW : x ∈ W := mem_connectedComponentIn hxA
  have hWU : W ⊆ U := (connectedComponentIn_subset A x).trans inter_subset_left
  have hcont := continuousOn_holomorphic hf
  have hA : IsOpen A := hcont.isOpen_inter_preimage (open_holomorphic hf) ho
  have hW : IsOpen W := hA.connectedComponentIn
  have hZ : IsConnected Z := isConnected_connectedComponentIn_iff.mpr hfx
  have hmaps : MapsTo f W Z :=
    fun y hy => connectedComponentIn_mono (f x) (image_subset_iff.mpr (show MapsTo f A D from inter_subset_right))
      ((hcont.mono (inter_subset_left : A ⊆ U)).mapsTo_connectedComponentIn hxA hy)
  have hsub : U ∩ f ⁻¹' Z ⊆ A := inter_subset_inter_right _ (preimage_mono (connectedComponentIn_subset D _))
  have hclosed : IsClosed (Subtype.val ⁻¹' W : Set A) := by
    change IsClosed (Subtype.val ⁻¹' connectedComponentIn A x : Set A)
    rw [connectedComponentIn_eq_image hxA, preimage_image_eq _ Subtype.val_injective]
    exact isClosed_connectedComponent
  let incl : ↑(U ∩ f ⁻¹' Z : Set M.Point) → A := fun y => ⟨y, hsub y.property⟩
  have hclosed' : IsClosed (Subtype.val ⁻¹' W : Set ↑(U ∩ f ⁻¹' Z : Set M.Point)) :=
    hclosed.preimage (continuous_subtype_val.subtype_mk (fun y => hsub y.property) :
      Continuous incl)
  have hproper := proper_closed_restriction hp ((connectedComponentIn_subset D _).trans hDV)
    (fun y hy => ⟨hWU hy, hmaps hy⟩) hclosed'
  exact ⟨hproper, surjective (holomorphic_restrict hf hW hWU)
    (nonconstant_restrict hf hn hW hWU) ⟨x, hxW⟩ hZ hproper⟩

private theorem degree_near {M N : Model} {U : Set M.Point} {f : M.Point → N.Point}
    (hf : Holomorphic U f) (hn : ComponentwiseNonconstant U f) {x : M.Point} (hx : x ∈ U) :
    ∀ᶠ y in 𝓝[≠] x, y ∉ criticalPoints U f := by
  by_contra h
  have hfreq := not_eventually.mp h
  simp only [not_not] at hfreq
  let c := chosenChart M x
  let d := chosenChart N (f x)
  have hc := Germs.chart_valid M x
  have hd := Germs.chart_valid N (f x)
  have hAt := ((Germs.holomorphic_iff U f).mp hf).2 x hx
  have ha := (analytic_germ.mp (hAt.2 c d hc hd)).deriv
  have hzfreq : ∃ᶠ z in 𝓝[≠] chart c x, deriv (coordinateMap c d f) z = 0 := by
    apply Filter.Frequently.filter_mono (f := map (chart c) (𝓝[≠] x)) _ (chart_nhdsNE c hc)
    rw [frequently_map]
    have hcNear : ∀ᶠ y in 𝓝[≠] x, y ∈ (chart c).source :=
      nhdsWithin_le_nhds ((chart_open c).mem_nhds hc)
    have hdNear : ∀ᶠ y in 𝓝[≠] x, f y ∈ (chart d).source :=
      nhdsWithin_le_nhds (hAt.1 ((chart_open d).mem_nhds hd))
    exact ((hfreq.and_eventually hcNear).and_eventually hdNear).mono
      fun y hy => (Germs.derivative_order c d hf hn hy.1.1.1 hy.1.2 hy.2).2.mp hy.1.1
  have hz := analyticOrderAt_eq_top.mpr (ha.frequently_zero_iff_eventually_zero.mp hzfreq)
  rw [(Germs.derivative_order c d hf hn hx hc hd).1] at hz
  exact ENat.natCast_ne_top _ hz

private theorem degree_positive {M N : Model} {U : Set M.Point} {f : M.Point → N.Point}
    (hf : Holomorphic U f) (hn : ComponentwiseNonconstant U f) {x : M.Point} (hx : x ∈ U) :
    0 < degree f x := by
  obtain ⟨_, _, _, _, _, h, _⟩ :=
    Germs.power_normal_form _ _ hf hn hx (Germs.chart_valid M x) (Germs.chart_valid N (f x))
  exact h

private theorem critical_closed {M N : Model} {U : Set M.Point} {f : M.Point → N.Point}
    (hf : Holomorphic U f) (hn : ComponentwiseNonconstant U f) :
    IsClosed (Subtype.val ⁻¹' criticalPoints U f : Set U) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have he : ∀ᶠ y in 𝓝 (x : M.Point), y ∉ criticalPoints U f :=
    (eventually_nhdsWithin_iff.mp (degree_near hf hn x.property)).mono fun y hy hc =>
      (hy (fun e => hx (show (x : M.Point) ∈ criticalPoints U f from (mem_singleton_iff.mp e) ▸ hc))) hc
  exact continuous_subtype_val.continuousAt he

private theorem regular_open {M N : Model} {U : Set M.Point} {V : Set N.Point}
    {f : M.Point → N.Point} (hf : Holomorphic U f) (hn : ComponentwiseNonconstant U f)
    (hV : IsOpen V) (hp : ProperOn U V f) : IsOpen (V \ CriticalValues U f) := by
  obtain ⟨hm, hp⟩ := hp
  let p : U → V := fun x => ⟨f x, hm x.property⟩
  have hcl := hp.isClosedMap _ (critical_closed hf hn)
  have heq : Subtype.val '' (p '' (Subtype.val ⁻¹' criticalPoints U f))ᶜ =
      V \ CriticalValues U f := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨z.property, ?_⟩
      rintro ⟨x, hx, hfx⟩
      exact hz ⟨⟨x, hx.1⟩, hx, Subtype.ext hfx⟩
    · rintro ⟨hy, hny⟩
      refine ⟨⟨y, hy⟩, ?_, rfl⟩
      rintro ⟨x, hx, hfx⟩
      exact hny ⟨x, hx, congrArg Subtype.val hfx⟩
  rw [← heq]
  exact hV.isOpenEmbedding_subtypeVal.isOpenMap _ hcl.isOpen_compl

theorem regular_cover : regular_cover_type := by
  intro M N U V f hf hn hUne hV hVc hp
  let R := V \ CriticalValues U f
  let W := U ∩ f ⁻¹' R
  change LiftSpec.HolomorphicCover W R f
  have hR := regular_open hf hn hV hp
  have hW : IsOpen W := (continuousOn_holomorphic hf).isOpen_inter_preimage (open_holomorphic hf) hR
  have hfW := holomorphic_restrict hf hW (inter_subset_left : W ⊆ U)
  have hnW := nonconstant_restrict hf hn hW (inter_subset_left : W ⊆ U)
  have hproper : ProperOn W R f :=
    proper_closed_restriction hp sdiff_subset subset_rfl (by convert isClosed_univ using 1; ext y; exact iff_of_true y.property trivial)
  have hsurj : SurjOn f W R := by
    intro y hy
    obtain ⟨x, hx, he⟩ := surjective hf hn hUne hVc hp hy.1
    exact ⟨x, ⟨hx, show f x ∈ R from he.symm ▸ hy⟩, he⟩
  have hinv : CoverdefsSpec.HasHolomorphicLocalInverses (Holomorphic (M := N) (N := M)) W R f := by
    intro x hx
    have hdeg : degree f x = 1 := by
      have hncrit : ¬ 1 < degree f x := fun h => hx.2.2 ⟨x, ⟨hx.1, h⟩, rfl⟩
      have hpos := degree_positive hf hn hx.1
      omega
    obtain ⟨A, B, g, hxA, hfxB, hAW, hfA, hgB, hfAB, hgBA, hl, hr⟩ :=
      Germs.local_inverse hfW hx hdeg
    let Z := B ∩ R
    let E := A ∩ f ⁻¹' Z
    have hZ : IsOpen Z := (open_holomorphic hgB).inter hR
    have hE : IsOpen E := (continuousOn_holomorphic hfA).isOpen_inter_preimage
      (open_holomorphic hfA) hZ
    exact ⟨E, Z, g, hE, hZ, ⟨hxA, hfxB, hx.2⟩, ⟨hfxB, hx.2⟩,
      inter_subset_left.trans hAW, inter_subset_right, fun _ hy => hy.2,
      fun y hy => ⟨hgBA hy.1, show f (g y) ∈ Z from (hr hy.1).symm ▸ hy⟩,
      fun _ hy => hl hy.1, fun _ hy => hr hy.1,
      holomorphic_restrict hgB hZ inter_subset_left⟩
  obtain ⟨hm, hproper⟩ := hproper
  let p : W → R := fun x => ⟨f x, hm x.property⟩
  refine ⟨hfW, hR, ⟨hm, ?_, ?_⟩, hinv⟩
  · intro y
    obtain ⟨x, hx, he⟩ := hsurj y.property
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  · apply isCoveringMap_iff_isCoveringMapOn_univ.mpr
    apply hproper.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    · intro y _
      exact (finite_fibers hfW hnW ⟨hm, hproper⟩ y).preimage Subtype.val_injective.injOn |>.subset
        (fun x hx => ⟨x.property, congrArg Subtype.val (mem_singleton_iff.mp hx)⟩)
    · rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
      intro x _
      obtain ⟨E, Z, g, hE, hZ, hxE, _, hEW, _, _, _, hl, _, _⟩ := hinv x x.property
      let E' : Set W := Subtype.val ⁻¹' E
      have hE' : IsOpen E' := hE.preimage continuous_subtype_val
      refine ⟨E', hE'.mem_nhds hxE, ?_⟩
      apply isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
      refine ⟨hproper.continuous.comp continuous_subtype_val, ?_, ?_⟩
      · intro a b he
        apply Subtype.ext
        apply Subtype.ext
        exact (hl a.property).symm.trans ((congrArg g (congrArg Subtype.val he)).trans (hl b.property))
      · intro O hO
        let i : E' → M.Point := Subtype.val ∘ Subtype.val
        have hi : IsOpenEmbedding i :=
          hW.isOpenEmbedding_subtypeVal.comp hE'.isOpenEmbedding_subtypeVal
        have hiW : i '' O ⊆ W := by rintro _ ⟨a, _, rfl⟩; exact a.val.property
        have ho := Germs.open_image hfW hnW (hi.isOpenMap O hO) hiW
        have he : E'.domRestrict p '' O = Subtype.val ⁻¹' (f '' (i '' O)) := by
          ext y
          constructor
          · rintro ⟨a, ha, rfl⟩
            exact ⟨i a, ⟨a, ha, rfl⟩, rfl⟩
          · rintro ⟨b, ⟨a, ha, rfl⟩, he⟩
            exact ⟨a, ha, Subtype.ext he⟩
        rw [he]
        exact ho.preimage continuous_subtype_val

theorem pointed_inverse : pointed_inverse_type := by
  intro M N U V D f x hf hn hV hc hp hD hs hDR hx hfx
  have hcov := regular_cover hf hn ⟨x, hx⟩ hV hc hp
  obtain ⟨W, g, hW, hWU, hgx, hg, hmg, hmf, hl, hr⟩ :=
    Lift.holomorphic_sheet hcov hD hs hDR hfx ⟨hx, hDR hfx⟩ rfl
  exact ⟨W, g, hW, hWU.trans inter_subset_left, hgx, hg, hmg, hmf, hl, hr⟩


/-- A holomorphic map from the whole sphere is proper by compactness. -/
theorem sphere_proper {f : DiskSpec.S → DiskSpec.S}
    (hf : Holomorphic (M := .sphere) (N := .sphere) univ f) :
    ProperOn (M := .sphere) (N := .sphere) univ univ f := by
  let : CompactSpace (univ : Set DiskSpec.S) := isCompact_iff_compactSpace.mp isCompact_univ
  have hc := continuousOn_univ.mp (continuousOn_holomorphic hf)
  exact ⟨fun _ _ => mem_univ _, (hc.comp continuous_subtype_val).subtype_mk _ |>.isProperMap⟩

/-- Nonconstancy on the sphere gives nonconstancy on its single component. -/
theorem sphere_componentwiseNonconstant {f : DiskSpec.S → DiskSpec.S}
    (hn : ∃ a b, f a ≠ f b) : ComponentwiseNonconstant (univ : Set DiskSpec.S) f := by
  obtain ⟨a, b, hab⟩ := hn
  intro y _ he
  simp only [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ] at he
  exact hab ((he (mem_univ a)).trans (he (mem_univ b)).symm)

theorem iterate_components : iterate_components_type := by
  intro f V x j k hf hn hV hjk hx
  have hconn : IsConnected (univ : Set DiskSpec.S) := isConnected_univ
  have hs : Surjective f := by
    intro y
    obtain ⟨a, _, ha⟩ := surjective hf (sphere_componentwiseNonconstant hn) hconn.nonempty hconn
      (sphere_proper hf) (mem_univ y)
    exact ⟨a, ha⟩
  have hiter (n : ℕ) : Holomorphic (M := .sphere) (N := .sphere) univ (f^[n]) := by
    induction n with
    | zero => exact holomorphic_id
    | succ n ih =>
      rw [iterate_succ]
      exact Germs.holomorphic_comp hf ih (fun _ _ => mem_univ _)
  have hnciter : ComponentwiseNonconstant (univ : Set DiskSpec.S) (f^[j]) := by
    obtain ⟨a, b, hab⟩ := hn
    obtain ⟨a', ha'⟩ := hs.iterate j a
    obtain ⟨b', hb'⟩ := hs.iterate j b
    apply sphere_componentwiseNonconstant
    exact ⟨a', b', fun h => hab (congrArg f (ha'.symm.trans (h.trans hb')))⟩
  let D := (f^[k-j]) ⁻¹' V
  have hoD : IsOpen D :=
    hV.preimage (continuousOn_univ.mp (continuousOn_holomorphic (hiter _)))
  have he : f^[k-j] ∘ f^[j] = f^[k] := by rw [← iterate_add, Nat.sub_add_cancel hjk]
  have hxD : (f^[j]) x ∈ D := by
    change (f^[k-j] ∘ f^[j]) x ∈ V
    rwa [he]
  have hres := component_restriction (f := f^[j]) (x := x) (hiter j) hnciter
    (sphere_proper (hiter j))
    hoD (subset_univ D) (mem_univ x) hxD
  simpa only [D, univ_inter, ← preimage_comp, he] using hres

private theorem fiberMultiplicity_eq_sum {M N : Model} {U : Set M.Point}
    {f : M.Point → N.Point} {y : N.Point} (h : {x ∈ U | f x = y}.Finite) :
    FiberMultiplicity U f y = ∑ x ∈ h.toFinset, degree f x := by
  rw [FiberMultiplicity, dite_eq_left h]

/-- The weighted fiber in a sufficiently small power neighborhood has the
same size over the center as over the nearby regular points. -/
private theorem local_multiplicity {M N : Model} {U O : Set M.Point} {V : Set N.Point}
    {f : M.Point → N.Point} {a : M.Point}
    (hf : Holomorphic U f) (hn : ComponentwiseNonconstant U f) (hp : ProperOn U V f)
    (ha : a ∈ U) (hO : IsOpen O) (haO : a ∈ O) :
    ∃ (W : Set M.Point) (D : Set N.Point), IsOpen W ∧ a ∈ W ∧ W ⊆ U ∩ O ∧
      IsOpen D ∧ f a ∈ D ∧ ∀ y ∈ D, FiberMultiplicity W f y = degree f a := by
  classical
  obtain ⟨G, hG, hoG, haG⟩ := eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (degree_near hf hn ha))
  let A := (U ∩ O) ∩ G
  have hA : IsOpen A := ((open_holomorphic hf).inter hO).inter hoG
  have haA : a ∈ A := ⟨⟨ha, haO⟩, haG⟩
  have hAU : A ⊆ U := inter_subset_left.trans inter_subset_left
  let c := chosenChart M a
  let d := chosenChart N (f a)
  let C := chart c
  let E := chart d
  have hc : a ∈ C.source := Germs.chart_valid M a
  have hd : f a ∈ E.source := Germs.chart_valid N (f a)
  obtain ⟨r, P, φ, ψ, hr, hm, haP, hP, hpB, _, _, himg, hcount, hcenter⟩ :=
    Germs.power_normal_form c d (holomorphic_restrict hf hA hAU)
      (nonconstant_restrict hf hn hA hAU) haA hc hd
  have hoP : IsOpen P := hpB.1.1
  let W := C.symm '' P
  let B := Metric.ball (E (f a)) (r ^ degree f a)
  let D := E.symm '' B
  have hPT : P ⊆ C.target := fun _ h => (hP h).1
  have hBT : B ⊆ E.target := by
    rw [show B = coordinateMap c d f '' P from himg.symm]
    rintro z ⟨w, hw, rfl⟩
    exact E.map_source (hP hw).2.2
  have hoW : IsOpen W := by
    have h := (homeChart c).isOpen_image_symm_of_subset_target (t := P) hoP
    change P ⊆ (homeChart c).toPartialEquiv.target →
      IsOpen ((homeChart c).toPartialEquiv.symm '' P) at h
    rw [homeChart_equiv] at h
    exact h hPT
  have hoD : IsOpen D := by
    have h := (homeChart d).isOpen_image_symm_of_subset_target (t := B) Metric.isOpen_ball
    change B ⊆ (homeChart d).toPartialEquiv.target →
      IsOpen ((homeChart d).toPartialEquiv.symm '' B) at h
    rw [homeChart_equiv] at h
    exact h hBT
  have haW : a ∈ W := ⟨C a, haP, C.left_inv hc⟩
  have hWa : W ⊆ A := by rintro _ ⟨z, hz, rfl⟩; exact (hP hz).2.1
  have hWC : W ⊆ C.source := by rintro _ ⟨z, hz, rfl⟩; exact C.map_target (hPT hz)
  have hCP : MapsTo C W P := by
    rintro _ ⟨z, hz, rfl⟩
    rwa [C.right_inv (hPT hz)]
  have hDE : D ⊆ E.source := by rintro _ ⟨z, hz, rfl⟩; exact E.map_target (hBT hz)
  have hEB : MapsTo E D B := by
    rintro _ ⟨z, hz, rfl⟩
    rwa [E.right_inv (hBT hz)]
  refine ⟨W, D, hoW, haW, hWa.trans inter_subset_left, hoD,
    ⟨E (f a), Metric.mem_ball_self (pow_pos hr _), E.left_inv hd⟩, ?_⟩
  intro y hy
  have hfin : {z ∈ W | f z = y}.Finite :=
    (finite_fibers hf hn hp y).subset (fun z hz => ⟨hAU (hWa hz.1), hz.2⟩)
  rw [fiberMultiplicity_eq_sum hfin]
  by_cases hya : y = f a
  · subst y
    have hsingle : {z ∈ W | f z = f a} = {a} := by
      ext z
      constructor
      · intro hz
        apply mem_singleton_iff.mpr
        apply C.injOn (hWC hz.1) hc
        apply (hcenter _ (hCP hz.1)).mp
        change E (f (C.symm (C z))) = E (f a)
        rw [C.left_inv (hWC hz.1), hz.2]
      · intro hz
        obtain rfl := mem_singleton_iff.mp hz
        exact ⟨haW, rfl⟩
    have he : hfin.toFinset = {a} := by ext z; simp [hsingle]
    rw [he, Finset.sum_singleton]
  · have hb : E y ≠ E (f a) := fun h => hya (E.injOn (hDE hy) hd h)
    obtain ⟨_, hcard⟩ := hcount (E y) (hEB hy) hb
    have hbij : BijOn C {z ∈ W | f z = y}
        {z ∈ P | coordinateMap c d f z = E y} := by
      refine ⟨?_, fun z hz w hw => C.injOn (hWC hz.1) (hWC hw.1), ?_⟩
      · intro z hz
        refine ⟨hCP hz.1, ?_⟩
        change E (f (C.symm (C z))) = E y
        rw [C.left_inv (hWC hz.1), hz.2]
      · intro z hz
        exact ⟨C.symm z, ⟨⟨z, hz.1, rfl⟩,
          E.injOn (hP hz.1).2.2 (hDE hy) hz.2⟩, C.right_inv (hPT hz.1)⟩
    have hreg (z) (hz : z ∈ hfin.toFinset) : degree f z = 1 := by
      have hz' := hfin.mem_toFinset.mp hz
      have hza : z ≠ a := fun e => hya (e ▸ hz'.2).symm
      have hzu := hAU (hWa hz'.1)
      have hnc : ¬ 1 < degree f z := fun h => hG z (hWa hz'.1).2 hza ⟨hzu, h⟩
      have hpos := degree_positive hf hn hzu
      omega
    rw [Finset.sum_congr rfl hreg, Finset.sum_const, smul_eq_mul, mul_one,
      ← Set.ncard_eq_toFinset_card _ hfin]
    exact hbij.ncard_eq.trans hcard

theorem locally_constant_multiplicity : locally_constant_multiplicity_type := by
  intro M N U V f hf hn hV hp y hy
  classical
  let F : Set M.Point := {x ∈ U | f x = y}
  have hfin : F.Finite := finite_fibers hf hn hp y
  let : Fintype F := hfin.fintype
  obtain ⟨O, hO, hdis⟩ := hfin.t2_separation
  choose W D hW haW hWO hD hyD hsum using
    fun a : F => local_multiplicity hf hn hp a.property.1 (hO a).2 (hO a).1
  obtain ⟨hm, hproper⟩ := hp
  let p : U → V := fun x => ⟨f x, hm x.property⟩
  let L : Set M.Point := ⋃ a : F, W a
  have hoL : IsOpen L := isOpen_iUnion hW
  have hclosed := hproper.isClosedMap _
    (hoL.isClosed_compl.preimage (f := (Subtype.val : U → M.Point)) continuous_subtype_val)
  let Q : Set V := (p '' (Subtype.val ⁻¹' Lᶜ))ᶜ
  have hyQ : (⟨y, hy⟩ : V) ∈ Q := by
    rintro ⟨x, hx, he⟩
    let a : F := ⟨x, x.property, congrArg Subtype.val he⟩
    exact hx (mem_iUnion.mpr ⟨a, haW a⟩)
  let G := (Subtype.val '' Q) ∩ ⋂ a : F, D a
  have hG : IsOpen G := (hV.isOpenEmbedding_subtypeVal.isOpenMap Q hclosed.isOpen_compl).inter
    (isOpen_iInter_of_finite hD)
  have hyG : y ∈ G := ⟨⟨⟨y, hy⟩, hyQ, rfl⟩, mem_iInter.mpr fun a =>
    a.property.2 ▸ hyD a⟩
  refine ⟨G, hG, hyG, fun z hz => ?_, ?_⟩
  · obtain ⟨v, _, rfl⟩ := hz.1
    exact v.property
  · intro z hz
    let K (a : F) : Set M.Point := {x ∈ W a | f x = z}
    have hzfin := finite_fibers hf hn (show ProperOn U V f from ⟨hm, hproper⟩) z
    have hk (a : F) : (K a).Finite :=
      hzfin.subset (fun x hx => ⟨(hWO a hx.1).1, hx.2⟩)
    have hpair : ((Finset.univ : Finset F) : Set F).PairwiseDisjoint
        (fun a => (hk a).toFinset) := by
      intro a _ b _ hab
      apply Finset.disjoint_left.mpr
      intro x hxa hxb
      exact Set.disjoint_left.mp (hdis a.property b.property (fun e => hab (Subtype.ext e)))
        (hWO a ((hk a).mem_toFinset.mp hxa).1).2 (hWO b ((hk b).mem_toFinset.mp hxb).1).2
    have hcover : Finset.univ.biUnion (fun a : F => (hk a).toFinset) = hzfin.toFinset := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Set.Finite.mem_toFinset]
      refine ⟨fun ⟨a, ha⟩ => ⟨(hWO a ha.1).1, ha.2⟩, ?_⟩
      intro hx
      obtain ⟨v, hv, hvz⟩ := hz.1
      have hxL : x ∈ L := by
        by_contra h
        exact hv ⟨⟨x, hx.1⟩, h, Subtype.ext (hx.2.trans hvz.symm)⟩
      obtain ⟨a, hxa⟩ := mem_iUnion.mp hxL
      exact ⟨a, hxa, hx.2⟩
    rw [fiberMultiplicity_eq_sum hzfin, fiberMultiplicity_eq_sum (show {x ∈ U | f x = y}.Finite from hfin),
      ← hcover, Finset.sum_biUnion hpair]
    have ht (a : F) : ∑ x ∈ (hk a).toFinset, degree f x = degree f a := by
      exact (fiberMultiplicity_eq_sum (show {x ∈ W a | f x = z}.Finite from hk a)).symm.trans
        (hsum a z (mem_iInter.mp hz.2 a))
    simp only [ht]
    exact (Finset.sum_subtype hfin.toFinset (fun x => hfin.mem_toFinset) (degree f)).symm

end YeChenII.Proper
