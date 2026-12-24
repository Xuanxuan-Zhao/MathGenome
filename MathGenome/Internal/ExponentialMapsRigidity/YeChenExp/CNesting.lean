import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CNesting
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSeams
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Jordan
import Mathlib.Topology.Compactness.SigmaCompact

noncomputable section

open Filter Function Set Topology
open Specs.YeChenExp.JordanSides (RegularJordanLoop ParameterCircle IsJordanSides)
open Specs.YeChenExp.CNesting (AnnulusNestingOn)

namespace YeChenExp

private theorem component_eq_side {c : RegularJordanLoop} {D E : Set ℂ}
    (h : IsJordanSides c D E) {z : ℂ} (hz : z ∈ D) :
    connectedComponentIn c.traceᶜ z = D := by
  have hD : D ⊆ c.traceᶜ := fun _ hw => h.union_eq ▸ Or.inl hw
  have hsub : D ⊆ connectedComponentIn c.traceᶜ z :=
    h.connected_inside.isPreconnected.subset_connectedComponentIn hz hD
  refine subset_antisymm ?_ hsub
  have hc := connectedComponentIn_subset c.traceᶜ z
  have hu : connectedComponentIn c.traceᶜ z ⊆ D ∪ E := by rwa [h.union_eq]
  rcases (isPreconnected_connectedComponentIn (x := z) (F := c.traceᶜ)).subset_or_subset
      h.open_inside h.open_outside h.disjoint hu with h₁ | h₂
  · exact h₁
  · exact (disjoint_left.mp h.disjoint hz (h₂ (mem_connectedComponentIn (hD hz)))).elim

private theorem section_sides {H : ℝ} (hH : 0 < H) {Φ : ℝ → AddCircle H → ℂ}
    {x : ℝ} {c : RegularJordanLoop}
    (hc : ∀ t : ℝ, c.curve (t : ParameterCircle) = Φ x (↑(H * t))) :
    c.trace = range (Φ x) ∧ ∃ E, IsJordanSides c (annulusInnerDisk Φ x) E := by
  have hk : c.trace = range (Φ x) := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
      exact ⟨_, (hc t).symm⟩
    · rintro ⟨t, rfl⟩
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
      exact ⟨(↑(t / H) : ParameterCircle), by rw [hc, mul_div_cancel₀ _ hH.ne']⟩
  obtain ⟨D, E, h, _⟩ := regularJordanSeparation c
  refine ⟨hk, E, ?_⟩
  have heq : annulusInnerDisk Φ x = D := by
    unfold annulusInnerDisk Specs.YeChenExp.CAnnulusDef.annulusInnerDisk
    change {z ∈ (range (Φ x))ᶜ | Bornology.IsBounded
      (connectedComponentIn (range (Φ x))ᶜ z)} = D
    rw [← hk]
    ext z
    constructor
    · rintro ⟨hz, hb⟩
      rcases (show z ∈ D ∪ E from h.union_eq ▸ hz) with hd | he
      · exact hd
      · have hE : E ⊆ connectedComponentIn c.traceᶜ z :=
          h.connected_outside.isPreconnected.subset_connectedComponentIn he
            (fun _ hw => h.union_eq ▸ Or.inr hw)
        exact (h.unbounded_outside (hb.subset hE)).elim
    · intro hz
      exact ⟨h.union_eq ▸ Or.inl hz, component_eq_side h hz ▸ h.bounded_inside⟩
  exact heq.symm ▸ h

private def stripImage {H : ℝ} (Φ : ℝ → AddCircle H → ℂ) (J : Set ℝ) : Set ℂ :=
  range (fun z : J × AddCircle H => Φ z.1.val z.2)

private theorem mem_stripImage {H : ℝ} {Φ : ℝ → AddCircle H → ℂ} {J : Set ℝ} {z : ℂ} :
    z ∈ stripImage Φ J ↔ ∃ x ∈ J, ∃ v, Φ x v = z := by
  constructor
  · rintro ⟨⟨⟨x, hx⟩, v⟩, rfl⟩
    exact ⟨x, hx, v, rfl⟩
  · rintro ⟨x, hx, v, rfl⟩
    exact ⟨(⟨x, hx⟩, v), rfl⟩

private theorem stripImage_open {H : ℝ} {Φ : ℝ → AddCircle H → ℂ} {l r : ℝ}
    (ho : IsOpenMap (fun z : Ioo l r × AddCircle H => Φ z.1.val z.2))
    {J : Set ℝ} (hJ : IsOpen J) (hsub : J ⊆ Ioo l r) : IsOpen (stripImage Φ J) := by
  let g := fun z : Ioo l r × AddCircle H => Φ z.1.val z.2
  let S : Set (Ioo l r × AddCircle H) := (fun z => (z.1 : ℝ)) ⁻¹' J
  have heq : g '' S = stripImage Φ J := by
    ext z
    rw [mem_stripImage]
    exact ⟨fun ⟨w, hw, hwz⟩ => ⟨w.1, hw, w.2, hwz⟩,
      fun ⟨x, hx, v, hv⟩ => ⟨(⟨x, hsub hx⟩, v), hx, hv⟩⟩
  rw [← heq]
  exact ho S (hJ.preimage (continuous_subtype_val.comp continuous_fst))

private theorem stripImage_compact {H l r : ℝ} [Fact (0 < H)]
    {Φ : ℝ → AddCircle H → ℂ} (hc : Continuous (annulusCylinderMap Φ l r))
    {s t : ℝ} (hsub : Icc s t ⊆ Icc l r) : IsCompact (stripImage Φ (Icc s t)) := by
  let : CompactSpace (Icc s t) := isCompact_iff_compactSpace.mp isCompact_Icc
  let inc : Icc s t × AddCircle H → Icc l r × AddCircle H :=
    fun z => (⟨z.1.val, hsub z.1.property⟩, z.2)
  have hinc : Continuous inc :=
    (continuous_subtype_val.comp continuous_fst |>.subtype_mk _).prodMk continuous_snd
  exact isCompact_range (hc.comp hinc)

private theorem left_edge_nhds {H l r : ℝ} {Φ : ℝ → AddCircle H → ℂ}
    (ho : IsOpenMap (fun z : Ioo l r × AddCircle H => Φ z.1.val z.2))
    {s t : ℝ} (hs : s ∈ Ioo l r) (ht : t ∈ Ioo l r) (hst : s < t)
    {W : Set ℂ} (hm : stripImage Φ (Ioo l s) ⊆ W)
    (hband : stripImage Φ (Icc s t) ⊆ W) (v : AddCircle H) :
    W ∈ 𝓝 (Φ s v) := by
  have hopen := stripImage_open ho isOpen_Ioo (Ioo_subset_Ioo_right ht.2.le)
  refine mem_of_superset (hopen.mem_nhds (mem_stripImage.mpr ⟨s, ⟨hs.1, hst⟩, v, rfl⟩)) ?_
  intro z hz
  obtain ⟨x, hx, w, rfl⟩ := mem_stripImage.mp hz
  rcases lt_or_ge x s with h | h
  · exact hm (mem_stripImage.mpr ⟨x, ⟨hx.1, h⟩, w, rfl⟩)
  · exact hband (mem_stripImage.mpr ⟨x, ⟨h, hx.2.le⟩, w, rfl⟩)

private theorem right_edge_nhds {H l r : ℝ} {Φ : ℝ → AddCircle H → ℂ}
    (ho : IsOpenMap (fun z : Ioo l r × AddCircle H => Φ z.1.val z.2))
    {s t : ℝ} (hs : s ∈ Ioo l r) (ht : t ∈ Ioo l r) (hst : s < t)
    {W : Set ℂ} (hp : stripImage Φ (Ioo t r) ⊆ W)
    (hband : stripImage Φ (Icc s t) ⊆ W) (v : AddCircle H) :
    W ∈ 𝓝 (Φ t v) := by
  have hopen := stripImage_open ho isOpen_Ioo (Ioo_subset_Ioo_left hs.1.le)
  refine mem_of_superset (hopen.mem_nhds (mem_stripImage.mpr ⟨t, ⟨hst, ht.2⟩, v, rfl⟩)) ?_
  intro z hz
  obtain ⟨x, hx, w, rfl⟩ := mem_stripImage.mp hz
  rcases lt_or_ge t x with h | h
  · exact hp (mem_stripImage.mpr ⟨x, ⟨h, hx.2⟩, w, rfl⟩)
  · exact hband (mem_stripImage.mpr ⟨x, ⟨hx.1.le, h⟩, w, rfl⟩)

private theorem cylinderNesting {H l r : ℝ} [Fact (0 < H)] {Φ : ℝ → AddCircle H → ℂ}
    (he : Topology.IsEmbedding (annulusCylinderMap Φ l r))
    (ho : IsOpenMap (fun z : Ioo l r × AddCircle H => Φ z.1.val z.2))
    {c : ℝ → RegularJordanLoop} {D E : ℝ → Set ℂ}
    (hk : ∀ x ∈ Ioo l r, (c x).trace = range (Φ x))
    (hs : ∀ x ∈ Ioo l r, IsJordanSides (c x) (D x) (E x)) :
    (∀ ⦃x y⦄, x ∈ Ioo l r → y ∈ Ioo l r → x < y → closure (D y) ⊆ D x) ∨
    (∀ ⦃x y⦄, x ∈ Ioo l r → y ∈ Ioo l r → x < y → closure (D x) ⊆ D y) := by
  have hinj {x y : ℝ} (hx : x ∈ Icc l r) (hy : y ∈ Icc l r)
      {v w : AddCircle H} (h : Φ x v = Φ y w) : x = y :=
    congrArg (fun z : Icc l r × AddCircle H => z.1.val)
      (he.injective (a₁ := (⟨x, hx⟩, v)) (a₂ := (⟨y, hy⟩, w)) h)
  have htrace {x y : ℝ} (hx : x ∈ Ioo l r) (hy : y ∈ Ioo l r) (hxy : x ≠ y) :
      Disjoint (c x).trace (c y).trace := by
    rw [hk x hx, hk y hy]
    apply disjoint_left.mpr
    rintro z ⟨v, rfl⟩ ⟨w, hw⟩
    exact hxy (hinj (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) hw.symm)
  have pick (x : ℝ) (hx : x ∈ Ioo l r) (J : Set ℝ) (hJ : J ⊆ Ioo l r)
      (hp : IsPreconnected J) (hn : x ∉ J) :
      stripImage Φ J ⊆ D x ∨ stripImage Φ J ⊆ E x := by
    have : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp hp
    let inc : J × AddCircle H → Icc l r × AddCircle H :=
      fun z => (⟨z.1.val, Ioo_subset_Icc_self (hJ z.1.property)⟩, z.2)
    have hc : Continuous inc :=
      (continuous_subtype_val.comp continuous_fst |>.subtype_mk _).prodMk continuous_snd
    have hpc : IsPreconnected (stripImage Φ J) :=
      isPreconnected_range (he.continuous.comp hc)
    apply hpc.subset_or_subset (hs x hx).open_inside (hs x hx).open_outside (hs x hx).disjoint
    rw [(hs x hx).union_eq, hk x hx]
    rintro z hz ⟨w, hw⟩
    obtain ⟨y, hy, v, hv⟩ := mem_stripImage.mp hz
    exact hn ((hinj (Ioo_subset_Icc_self (hJ hy)) (Ioo_subset_Icc_self hx)
      (hv.trans hw.symm)) ▸ hy)
  have orientation (x : ℝ) (hx : x ∈ Ioo l r) :
      (stripImage Φ (Ioo x r) ⊆ D x ∧ stripImage Φ (Ioo l x) ⊆ E x) ∨
      (stripImage Φ (Ioo l x) ⊆ D x ∧ stripImage Φ (Ioo x r) ⊆ E x) := by
    have hsplit {z : ℂ} (hz : z ∈ stripImage Φ (Ioo l r)) (hn : z ∉ (c x).trace) :
        z ∈ stripImage Φ (Ioo l x) ∨ z ∈ stripImage Φ (Ioo x r) := by
      obtain ⟨y, hy, v, hv⟩ := mem_stripImage.mp hz
      rcases lt_trichotomy y x with h | rfl | h
      · exact Or.inl (mem_stripImage.mpr ⟨y, ⟨hy.1, h⟩, v, hv⟩)
      · exact (hn (hk y hx ▸ ⟨v, hv⟩)).elim
      · exact Or.inr (mem_stripImage.mpr ⟨y, ⟨h, hy.2⟩, v, hv⟩)
    have hmeet (S : Set ℂ) (hS : frontier S = (c x).trace)
        (hSc : S ⊆ (c x).traceᶜ) :
        ∃ z ∈ S, z ∈ stripImage Φ (Ioo l x) ∨ z ∈ stripImage Φ (Ioo x r) := by
      let z₀ := Φ x 0
      have hz₀ : z₀ ∈ frontier S := hS.symm ▸ hk x hx ▸ mem_range_self _
      have hO := stripImage_open ho isOpen_Ioo (Subset.rfl (s := Ioo l r))
      obtain ⟨z, hzO, hzS⟩ := mem_closure_iff.mp (frontier_subset_closure hz₀)
        _ hO (mem_stripImage.mpr ⟨x, hx, 0, rfl⟩)
      exact ⟨z, hzS, hsplit hzO (hSc hzS)⟩
    rcases pick x hx (Ioo l x) (Ioo_subset_Ioo_right hx.2.le) isPreconnected_Ioo
        (by simp) with hl | hl <;>
      rcases pick x hx (Ioo x r) (Ioo_subset_Ioo_left hx.1.le) isPreconnected_Ioo
        (by simp) with hr | hr
    · obtain ⟨z, hz, hz'⟩ := hmeet _ (hs x hx).frontier_outside
        (fun _ hw => (hs x hx).union_eq ▸ Or.inr hw)
      exact (disjoint_left.mp (hs x hx).disjoint (hz'.elim (@hl z) (@hr z)) hz).elim
    · exact Or.inr ⟨hl, hr⟩
    · exact Or.inl ⟨hr, hl⟩
    · obtain ⟨z, hz, hz'⟩ := hmeet _ (hs x hx).frontier_inside
        (fun _ hw => (hs x hx).union_eq ▸ Or.inl hw)
      exact (disjoint_left.mp (hs x hx).disjoint hz (hz'.elim (@hl z) (@hr z))).elim
  let P := fun x => stripImage Φ (Ioo x r) ⊆ D x
  let M := fun x => stripImage Φ (Ioo l x) ⊆ D x
  have hp {x y} (hx : x ∈ Ioo l r) (hy : y ∈ Ioo l r) (hxy : x < y) (h : P x) :
      closure (D y) ⊆ D x := by
    apply (jordanNesting _ _ _ _ _ _ (hs x hx) (hs y hy) (htrace hx hy hxy.ne)).1.mp
    rw [hk y hy]
    rintro z ⟨v, rfl⟩
    exact h (mem_stripImage.mpr ⟨y, ⟨hxy, hy.2⟩, v, rfl⟩)
  have hm {x y} (hx : x ∈ Ioo l r) (hy : y ∈ Ioo l r) (hxy : x < y) (h : M y) :
      closure (D x) ⊆ D y := by
    apply (jordanNesting _ _ _ _ _ _ (hs x hx) (hs y hy) (htrace hx hy hxy.ne)).2.1.mp
    rw [hk x hx]
    rintro z ⟨v, rfl⟩
    exact h (mem_stripImage.mpr ⟨x, ⟨hx.1, hxy⟩, v, rfl⟩)
  have hc {x y} (hx : x ∈ Ioo l r) (hy : y ∈ Ioo l r) (hxy : x < y) :
      P x → M y → False := by
    intro hpx hmy
    have hcl := (hm hx hy hxy hmy).trans (subset_closure.trans (hp hx hy hxy hpx))
    have hz : Φ x 0 ∈ (c x).trace := hk x hx ▸ mem_range_self _
    have hz' : Φ x 0 ∈ closure (D x) := frontier_subset_closure ((hs x hx).frontier_inside.symm ▸ hz)
    exact (show Φ x 0 ∈ (c x).traceᶜ from (hs x hx).union_eq ▸ Or.inl (hcl hz')) hz
  -- If both facing sides were exterior, adjoining both closed disks would
  -- give a bounded nonempty clopen subset of the plane.
  have hc' {x y} (hx : x ∈ Ioo l r) (hy : y ∈ Ioo l r) (hxy : x < y) :
      M x → P y → False := by
    intro hmx hpy
    let W := stripImage Φ (Icc x y) ∪ closure (D x) ∪ closure (D y)
    have hband : stripImage Φ (Icc x y) ⊆ W := fun _ hz => Or.inl (Or.inl hz)
    have hleft : closure (D x) ⊆ W := fun _ hz => Or.inl (Or.inr hz)
    have hright : closure (D y) ⊆ W := fun _ hz => Or.inr hz
    have hnleft (v : AddCircle H) := left_edge_nhds ho hx hy hxy
      (hmx.trans (subset_closure.trans hleft)) hband v
    have hnright (v : AddCircle H) := right_edge_nhds ho hx hy hxy
      (hpy.trans (subset_closure.trans hright)) hband v
    have hclosed := stripImage_compact he.continuous
      (Icc_subset_Icc hx.1.le hy.2.le)
    have hopen : IsOpen W := by
      apply isOpen_iff_mem_nhds.mpr
      have hside (t : ℝ) (ht : t ∈ Ioo l r) {z : ℂ} (hz : z ∈ closure (D t)) :
          z ∈ D t ∨ z ∈ range (Φ t) := by
        rwa [closure_eq_self_union_frontier, (hs t ht).frontier_inside, hk t ht] at hz
      rintro z ((hz | hz) | hz)
      · obtain ⟨t, ht, v, rfl⟩ := mem_stripImage.mp hz
        rcases eq_or_lt_of_le ht.1 with rfl | hxt
        · exact hnleft v
        rcases eq_or_lt_of_le ht.2 with rfl | hty
        · exact hnright v
        · exact mem_of_superset
            ((stripImage_open ho isOpen_Ioo (Ioo_subset_Ioo hx.1.le hy.2.le)).mem_nhds
              (mem_stripImage.mpr ⟨t, ⟨hxt, hty⟩, v, rfl⟩))
            (fun _ hz => by
              obtain ⟨t, ht, v, rfl⟩ := mem_stripImage.mp hz
              exact hband (mem_stripImage.mpr ⟨t, Ioo_subset_Icc_self ht, v, rfl⟩))
      · rcases hside x hx hz with hd | ⟨v, rfl⟩
        · exact mem_of_superset ((hs x hx).open_inside.mem_nhds hd) (subset_closure.trans hleft)
        · exact hnleft v
      · rcases hside y hy hz with hd | ⟨v, rfl⟩
        · exact mem_of_superset ((hs y hy).open_inside.mem_nhds hd) (subset_closure.trans hright)
        · exact hnright v
    have hW : W = univ := IsClopen.eq_univ
      ⟨(hclosed.isClosed.union isClosed_closure).union isClosed_closure, hopen⟩
      ((hs x hx).connected_inside.nonempty.mono (subset_closure.trans hleft))
    have hb : Bornology.IsBounded W := (hclosed.isBounded.union
      (hs x hx).bounded_inside.closure).union (hs y hy).bounded_inside.closure
    exact (hs x hx).unbounded_outside (hb.subset (hW ▸ subset_univ _))
  by_cases hall : ∀ x ∈ Ioo l r, P x
  · exact Or.inl (fun _ _ hx hy hxy => hp hx hy hxy (hall _ hx))
  · push Not at hall
    obtain ⟨x, hx, hnx⟩ := hall
    have hmx : M x := ((orientation x hx).resolve_left (fun h => hnx h.1)).1
    have hM : ∀ z ∈ Ioo l r, M z := by
      intro z hz
      rcases lt_trichotomy z x with h | rfl | h
      · exact ((orientation z hz).resolve_left (fun hpz => hc hz hx h hpz.1 hmx)).1
      · exact hmx
      · exact ((orientation z hz).resolve_left (fun hpz => hc' hx hz h hmx hpz.1)).1
    exact Or.inr (fun _ _ hx hy hxy => hm hx hy hxy (hM _ hy))

private theorem strip_fill_of_side {H l r : ℝ} [Fact (0 < H)]
    {Φ : ℝ → AddCircle H → ℂ}
    (hc : Continuous (annulusCylinderMap Φ l r))
    (ho : IsOpenMap (fun z : Ioo l r × AddCircle H => Φ z.1.val z.2))
    {s t : ℝ} (hs : s ∈ Ioo l r) (ht : t ∈ Ioo l r)
    {outer inner : Set ℂ} {co ci : RegularJordanLoop} {Eo Ei : Set ℂ}
    (houter : IsJordanSides co outer Eo) (hinner : IsJordanSides ci inner Ei)
    (hends : (range (Φ s) = co.trace ∧ range (Φ t) = ci.trace) ∨
      (range (Φ s) = ci.trace ∧ range (Φ t) = co.trace))
    (hsub : stripImage Φ (Ioo s t) ⊆ outer \ closure inner)
    (hedge : ∀ z ∈ ci.trace, stripImage Φ (Icc s t) ∪ closure inner ∈ 𝓝 z)
    (hinside : closure inner ⊆ outer) :
    stripImage Φ (Ioo s t) = outer \ closure inner := by
  -- Filling the inner edge makes the band relatively clopen in the outer disk.
  let W := stripImage Φ (Ioo s t) ∪ closure inner
  let K := stripImage Φ (Icc s t) ∪ closure inner
  have hW : W ⊆ K := by
    rintro z (hz | hz)
    · obtain ⟨x, hx, v, rfl⟩ := mem_stripImage.mp hz
      exact Or.inl (mem_stripImage.mpr ⟨x, Ioo_subset_Icc_self hx, v, rfl⟩)
    · exact Or.inr hz
  have hcW : outer ∩ K ⊆ W := by
    rintro z ⟨hzo, hz | hz⟩
    · obtain ⟨x, hx, v, rfl⟩ := mem_stripImage.mp hz
      have hedge' (z : ℂ) (hz : z ∈ outer) (h : z ∈ co.trace ∨ z ∈ ci.trace) :
          z ∈ W := by
        rcases h with h | h
        · exact ((show z ∈ co.traceᶜ from houter.union_eq ▸ Or.inl hz) h).elim
        · exact Or.inr (frontier_subset_closure (hinner.frontier_inside.symm ▸ h))
      rcases eq_or_lt_of_le hx.1 with rfl | hsx
      · exact hedge' _ hzo (hends.elim
          (fun h => Or.inl (h.1 ▸ mem_range_self v)) (fun h => Or.inr (h.1 ▸ mem_range_self v)))
      rcases eq_or_lt_of_le hx.2 with rfl | hxt
      · exact hedge' _ hzo (hends.elim
          (fun h => Or.inr (h.2 ▸ mem_range_self v)) (fun h => Or.inl (h.2 ▸ mem_range_self v)))
      · exact Or.inl (mem_stripImage.mpr ⟨x, ⟨hsx, hxt⟩, v, rfl⟩)
    · exact Or.inr hz
  have hWopen : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    rintro z (hz | hz)
    · exact mem_of_superset
        ((stripImage_open ho isOpen_Ioo (Ioo_subset_Ioo hs.1.le ht.2.le)).mem_nhds hz)
        (fun _ h => Or.inl h)
    · rw [closure_eq_self_union_frontier, hinner.frontier_inside] at hz
      rcases hz with hz | hz
      · exact mem_of_superset (hinner.open_inside.mem_nhds hz)
          (fun _ h => Or.inr (subset_closure h))
      · exact mem_of_superset
          (inter_mem (houter.open_inside.mem_nhds
            (hinside (frontier_subset_closure (hinner.frontier_inside.symm ▸ hz)))) (hedge z hz))
          hcW
  have hK : IsClosed K := (stripImage_compact hc
    (Icc_subset_Icc hs.1.le ht.2.le)).isClosed.union isClosed_closure
  have hcover : outer ⊆ W ∪ Kᶜ := by
    intro z hz
    by_cases hk : z ∈ K
    · exact Or.inl (hcW ⟨hz, hk⟩)
    · exact Or.inr hk
  have hoW : outer ⊆ W := by
    rcases houter.connected_inside.isPreconnected.subset_or_subset hWopen hK.isOpen_compl
        (disjoint_left.mpr (fun _ hz hzc => hzc (hW hz))) hcover with h | h
    · exact h
    · obtain ⟨z, hz⟩ := hinner.connected_inside.nonempty
      exact (h (hinside (subset_closure hz)) (Or.inr (subset_closure hz))).elim
  exact subset_antisymm hsub (fun z hz => (hoW hz.1).resolve_right hz.2)

private theorem cylinder_fill {H l r : ℝ} [Fact (0 < H)]
    {Φ : ℝ → AddCircle H → ℂ}
    (hc : Continuous (annulusCylinderMap Φ l r))
    (ho : IsOpenMap (fun z : Ioo l r × AddCircle H => Φ z.1.val z.2))
    {c : ℝ → RegularJordanLoop} {D E : ℝ → Set ℂ}
    (hk : ∀ x ∈ Ioo l r, (c x).trace = range (Φ x))
    (hsides : ∀ x ∈ Ioo l r, IsJordanSides (c x) (D x) (E x))
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (horder : ∀ ⦃x y⦄, x ∈ Ioo l r → y ∈ Ioo l r → 0 < σ * (y - x) →
      closure (D y) ⊆ D x)
    {s t : ℝ} (hs : s ∈ Ioo l r) (ht : t ∈ Ioo l r) (hst : s ≤ t) :
    stripImage Φ (Ioo s t) = if σ = 1 then D s \ closure (D t) else D t \ closure (D s) := by
  rcases eq_or_lt_of_le hst with rfl | hst
  · have he : stripImage Φ (Ioo s s) = ∅ := by
      ext z
      simp [mem_stripImage]
    simp only [he, sdiff_eq_empty.mpr subset_closure, ite_self]
  have htrace {x : ℝ} (hx : x ∈ Ioo l r) (v : AddCircle H) :
      Φ x v ∈ closure (D x) ∧ Φ x v ∉ D x := by
    have hm : Φ x v ∈ (c x).trace := hk x hx ▸ mem_range_self v
    exact ⟨frontier_subset_closure ((hsides x hx).frontier_inside.symm ▸ hm),
      fun h => (show Φ x v ∈ (c x).traceᶜ from (hsides x hx).union_eq ▸ Or.inl h) hm⟩
  rcases hσ with rfl | rfl
  · rw [ite_eq_left rfl]
    refine strip_fill_of_side hc ho hs ht (hsides s hs) (hsides t ht)
      (Or.inl ⟨(hk s hs).symm, (hk t ht).symm⟩) ?_ ?_ (horder hs ht (by linarith))
    · intro z hz
      obtain ⟨x, hx, v, rfl⟩ := mem_stripImage.mp hz
      have hx' : x ∈ Ioo l r := Ioo_subset_Ioo hs.1.le ht.2.le hx
      exact ⟨horder hs hx' (by have := hx.1; linarith) (htrace hx' v).1,
        fun h => (htrace hx' v).2 (horder hx' ht (by have := hx.2; linarith) h)⟩
    · rw [hk t ht]
      rintro z ⟨v, rfl⟩
      apply right_edge_nhds ho hs ht hst ?_ (fun _ h => Or.inl h) v
      intro z hz
      obtain ⟨x, hx, w, rfl⟩ := mem_stripImage.mp hz
      have hx' : x ∈ Ioo l r := ⟨ht.1.trans hx.1, hx.2⟩
      exact Or.inr (subset_closure (horder ht hx' (by have := hx.1; linarith) (htrace hx' w).1))
  · rw [ite_eq_right (by norm_num)]
    refine strip_fill_of_side hc ho hs ht (hsides t ht) (hsides s hs)
      (Or.inr ⟨(hk s hs).symm, (hk t ht).symm⟩) ?_ ?_ (horder ht hs (by linarith))
    · intro z hz
      obtain ⟨x, hx, v, rfl⟩ := mem_stripImage.mp hz
      have hx' : x ∈ Ioo l r := Ioo_subset_Ioo hs.1.le ht.2.le hx
      exact ⟨horder ht hx' (by have := hx.2; linarith) (htrace hx' v).1,
        fun h => (htrace hx' v).2 (horder hx' hs (by have := hx.1; linarith) h)⟩
    · rw [hk s hs]
      rintro z ⟨v, rfl⟩
      apply left_edge_nhds ho hs ht hst ?_ (fun _ h => Or.inl h) v
      intro z hz
      obtain ⟨x, hx, w, rfl⟩ := mem_stripImage.mp hz
      have hx' : x ∈ Ioo l r := ⟨hx.1, hx.2.trans hs.2⟩
      exact Or.inr (subset_closure (horder hs hx' (by have := hx.2; linarith) (htrace hx' w).1))

private theorem section_image {H : ℝ} (hH : 0 < H) {Φ : ℝ → AddCircle H → ℂ}
    {F : ℂ → ℂ} (hf : Differentiable ℂ F) {x : ℝ} {c d : RegularJordanLoop}
    (hc : ∀ t : ℝ, c.curve (t : ParameterCircle) = Φ x (↑(H * t)))
    (hd : ∀ t : ℝ, d.curve (t : ParameterCircle) = F (Φ x (↑(H * t)))) :
    let D := annulusInnerDisk Φ x
    let A := annulusInnerDisk (fun x y => F (Φ x y)) x
    BijOn F (closure D) (closure A) ∧ F '' D = A := by
  dsimp only
  obtain ⟨_, E, hE⟩ := section_sides hH hc
  obtain ⟨_, B, hB⟩ := section_sides (Φ := fun x y => F (Φ x y)) hH hd
  have heq (t : ParameterCircle) : d.curve t = F (c.curve t) := by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
    rw [hd, hc]
  obtain ⟨hb, ⟨g, hg⟩, _⟩ := jordanImage _ _ _ _ _ _ univ F hE hB
    (subset_univ _) ⟨isOpen_univ, fun z _ => hf z⟩ heq
  exact ⟨hb, (D12Complex.biholomorphicPair_bijOn _ _ _ _ hg).1.image_eq⟩

private theorem period_positive {p q : ℕ} {a b : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) :
    0 < returnHeight p q a b := by
  change 0 < ((q : ℝ) * a + (p : ℝ) * b) /
    (Specs.YeChenExp.CReturnDef.returnGCD p q : ℝ)
  have hg : 0 < Specs.YeChenExp.CReturnDef.returnGCD p q :=
    Nat.gcd_pos_of_pos_left _ hp
  positivity

private theorem section_family {H l r : ℝ} {Φ : ℝ → AddCircle H → ℂ}
    (hH : 0 < H) (hlr : l ≤ r)
    (h : ∀ x ∈ Icc l r, ∃ c : RegularJordanLoop,
      ∀ t : ℝ, c.curve (t : ParameterCircle) = Φ x (↑(H * t))) :
    ∃ (c : ℝ → RegularJordanLoop) (E : ℝ → Set ℂ),
      (∀ x ∈ Ioo l r, ∀ t : ℝ, (c x).curve (t : ParameterCircle) = Φ x (↑(H * t))) ∧
      (∀ x ∈ Ioo l r, (c x).trace = range (Φ x)) ∧
      ∀ x ∈ Ioo l r, IsJordanSides (c x) (annulusInnerDisk Φ x) (E x) := by
  classical
  have hex (x : ℝ) : ∃ (c : RegularJordanLoop) (E : Set ℂ),
      x ∈ Ioo l r → (∀ t : ℝ, c.curve (t : ParameterCircle) = Φ x (↑(H * t))) ∧
        c.trace = range (Φ x) ∧ IsJordanSides c (annulusInnerDisk Φ x) E := by
    by_cases hx : x ∈ Ioo l r
    · obtain ⟨c, hc⟩ := h x (Ioo_subset_Icc_self hx)
      obtain ⟨hk, E, hE⟩ := section_sides hH hc
      exact ⟨c, E, fun _ => ⟨hc, hk, hE⟩⟩
    · obtain ⟨c, _⟩ := h l ⟨le_rfl, hlr⟩
      exact ⟨c, ∅, fun h => (hx h).elim⟩
  choose c E hc using hex
  exact ⟨c, E, fun x hx => (hc x hx).1, fun x hx => (hc x hx).2.1, fun x hx => (hc x hx).2.2⟩

private theorem annulusNestingOn_fixed {ι : Type} {l : Ultrafilter ι}
    {f : ℂ → ℂ} {I : Set ℝ} {chart : ι → ℂ → ℂ} {p q : ι → ℕ} {a b α γ : ℝ} :
    ReturnData l f I chart p q a b → IsAnnulusInterval I α γ →
    ∃ (U V : ι → Set ℂ) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧
      ∀ C > (0 : ℝ), ∀ᶠ i in l.toFilter,
        ∀ u : ℕ, (u : ℝ) ≤ C * (returnTime (p i) (q i) : ℝ) →
          AnnulusNestingOn (annulusPhi f (chart i) (U i) (V i) (p i) (q i) a b)
            (f^[u]) α γ σ := by
  intro hData hInterval
  have hf := hData.1
  have hIo := hData.2.2.1
  have hIord := hData.2.2.2.2.1
  have ha := hData.2.2.2.2.2.1
  have hb := hData.2.2.2.2.2.2.1
  have hpos := hData.2.2.2.2.2.2.2.1
  -- Use the same branches on a larger cylinder to have open neighborhoods
  -- of both edge curves. All smaller annuli are restrictions of this map.
  obtain ⟨l₀, L, _, hLn, hlI⟩ :=
    exists_Icc_mem_subset_of_mem_nhds (hIo.mem_nhds (hInterval.2 ⟨le_rfl, hInterval.1⟩))
  obtain ⟨R, r₀, _, hRn, hrI⟩ :=
    exists_Icc_mem_subset_of_mem_nhds (hIo.mem_nhds (hInterval.2 ⟨hInterval.1, le_rfl⟩))
  have hLi : α ∈ Ioo l₀ L := by
    rw [← interior_Icc]
    exact mem_interior_iff_mem_nhds.mpr hLn
  have hRi : γ ∈ Ioo R r₀ := by
    rw [← interior_Icc]
    exact mem_interior_iff_mem_nhds.mpr hRn
  have hl₀ := hLi.1
  have hL := hLi.2
  have hR := hRi.1
  have hr₀ := hRi.2
  have hlr : l₀ ≤ r₀ := hl₀.le.trans (hInterval.1.trans hr₀.le)
  have hLarge : IsAnnulusInterval I l₀ r₀ :=
    ⟨hlr, hIord.out (hlI ⟨le_rfl, hl₀.le.trans hL.le⟩)
      (hrI ⟨hR.le.trans hr₀.le, le_rfl⟩)⟩
  have hsub : Icc α γ ⊆ Ioo l₀ r₀ := fun _ hx => ⟨hl₀.trans_le hx.1, hx.2.trans_lt hr₀⟩
  obtain ⟨U, V, hSeam⟩ := annulusSeams hData hLarge
  let Φ := fun i => annulusPhi f (chart i) (U i) (V i) (p i) (q i) a b
  let D := fun i => annulusInnerDisk (Φ i)
  let Inward := fun i (σ : ℝ) => ∀ ⦃x y : ℝ⦄, x ∈ Ioo l₀ r₀ → y ∈ Ioo l₀ r₀ →
    0 < σ * (y - x) → closure (D i y) ⊆ D i x
  have hOrientation : ∀ᶠ i in l.toFilter, Inward i 1 ∨ Inward i (-1) := by
    filter_upwards [hpos, hSeam 1 zero_lt_one] with i hi h
    have hH := period_positive hi.1 hi.2 ha hb
    have : Fact (0 < returnHeight (p i) (q i) a b) := ⟨hH⟩
    obtain ⟨he, ho, hc⟩ := h 0 (by simpa only [Nat.cast_zero, one_mul] using (Nat.cast_nonneg (α := ℝ) (returnTime (p i) (q i))))
    simp only [iterate_zero, id_eq, id_comp] at he ho hc
    obtain ⟨c, E, _, hk, hs⟩ := section_family hH hlr hc
    rcases cylinderNesting he ho hk hs with h | h
    · exact Or.inl (fun _ _ hx hy hxy => h hx hy (by linarith))
    · exact Or.inr (fun _ _ hx hy hxy => h hy hx (by linarith))
  have hChoose : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ᶠ i in l.toFilter, Inward i σ := by
    rcases l.eventually_or.mp hOrientation with h | h
    · exact ⟨1, Or.inl rfl, h⟩
    · exact ⟨-1, Or.inr rfl, h⟩
  obtain ⟨σ, hσ, hInward⟩ := hChoose
  refine ⟨U, V, σ, hσ, ?_⟩
  intro C hC
  filter_upwards [hpos, hSeam C hC, hInward] with i hi hSeq hOrder
  intro u hu
  have hH := period_positive hi.1 hi.2 ha hb
  have : Fact (0 < returnHeight (p i) (q i) a b) := ⟨hH⟩
  let Ψ := fun x y => (f^[u]) (Φ i x y)
  let A := annulusInnerDisk Ψ
  obtain ⟨he, ho, hc⟩ := hSeq u hu
  obtain ⟨_, _, hOrig⟩ := hSeq 0 (by simpa only [Nat.cast_zero] using mul_nonneg hC.le (Nat.cast_nonneg (α := ℝ) (returnTime (p i) (q i))))
  simp only [iterate_zero, id_eq] at hOrig
  obtain ⟨c, E, hc', hk, hsides⟩ := section_family (Φ := Ψ) hH hlr hc
  have hImage (x : ℝ) (hx : x ∈ Ioo l₀ r₀) :
      BijOn (f^[u]) (closure (D i x)) (closure (A x)) ∧ (f^[u]) '' D i x = A x := by
    obtain ⟨c₀, hc₀⟩ := hOrig x (Ioo_subset_Icc_self hx)
    exact section_image hH (hf.iterate u) hc₀ (hc' x hx)
  have hA {x y : ℝ} (hx : x ∈ Ioo l₀ r₀) (hy : y ∈ Ioo l₀ r₀)
      (hxy : 0 < σ * (y - x)) : closure (A y) ⊆ A x := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := (hImage y hy).1.surjOn hz
    rw [← (hImage x hx).2]
    exact ⟨w, hOrder hx hy hxy hw, rfl⟩
  let inc : Icc α γ × AddCircle (returnHeight (p i) (q i) a b) →
      Icc l₀ r₀ × AddCircle (returnHeight (p i) (q i) a b) :=
    fun z => (⟨z.1.val, Ioo_subset_Icc_self (hsub z.1.property)⟩, z.2)
  have hinc : Topology.IsEmbedding inc := by
    have hval : Topology.IsEmbedding (fun x : Icc α γ => (⟨x.val,
        Ioo_subset_Icc_self (hsub x.property)⟩ : Icc l₀ r₀)) :=
      (IsEmbedding.of_comp_iff (g := ((↑) : Icc l₀ r₀ → ℝ))
        IsEmbedding.subtypeVal).mp IsEmbedding.subtypeVal
    exact hval.prodMap Topology.IsEmbedding.id
  refine ⟨he.comp hinc, fun x hx => hc x (Ioo_subset_Icc_self (hsub hx)),
    fun x hx => hImage x (hsub hx), ?_⟩
  intro s hs t ht hst
  have inter (x : ℝ) (hx : x ∈ Icc s t) : x ∈ Ioo l₀ r₀ :=
    hsub ⟨hs.1.trans hx.1, hx.2.trans ht.2⟩
  exact ⟨⟨hσ, fun x hx y hy hxy => hOrder (inter x hx) (inter y hy) hxy⟩,
    ⟨hσ, fun x hx y hy hxy => hA (inter x hx) (inter y hy) hxy⟩,
    cylinder_fill (Φ := Ψ) he.continuous ho hk hsides σ hσ (fun _ _ hx hy hxy => hA hx hy hxy) (hsub hs) (hsub ht) hst⟩

private theorem annulusNestingOn_mono {H α γ α' γ' σ : ℝ}
    {Φ : ℝ → AddCircle H → ℂ} {F : ℂ → ℂ}
    (h : AnnulusNestingOn Φ F α' γ' σ) (hsub : Icc α γ ⊆ Icc α' γ') :
    AnnulusNestingOn Φ F α γ σ := by
  let inc : Icc α γ × AddCircle H → Icc α' γ' × AddCircle H :=
    fun z => (⟨z.1.val, hsub z.1.property⟩, z.2)
  have hinc : IsEmbedding inc := by
    have hval : IsEmbedding (fun x : Icc α γ => (⟨x.val, hsub x.property⟩ : Icc α' γ')) :=
      (IsEmbedding.of_comp_iff (g := ((↑) : Icc α' γ' → ℝ))
        IsEmbedding.subtypeVal).mp IsEmbedding.subtypeVal
    exact hval.prodMap IsEmbedding.id
  obtain ⟨he, hc, hF, hs⟩ := h
  exact ⟨he.comp hinc, fun x hx => hc x (hsub hx), fun x hx => hF x (hsub hx),
    fun s hs' t ht => hs s (hsub hs') t (hsub ht)⟩

/-- A compact exhaustion of an open real interval can be taken by closed intervals. -/
private theorem intervalExhaustion {I : Set ℝ} (hI : IsOpen I)
    (hne : I.Nonempty) (hord : OrdConnected I) :
    ∃ lo hi : ℕ → ℝ, (∀ n, IsAnnulusInterval I (lo n) (hi n)) ∧
      ∀ {α γ}, IsAnnulusInterval I α γ →
        ∃ n, ∀ m ≥ n, Icc α γ ⊆ Icc (lo m) (hi m) := by
  have := hI.locallyCompactSpace
  let K := CompactExhaustion.choice I
  obtain ⟨x, hx⟩ := hne
  let A (n : ℕ) : Set ℝ := insert x (Subtype.val '' K n)
  have hAc (n : ℕ) : IsCompact (A n) := ((K.isCompact n).image continuous_subtype_val).insert x
  have hAn (n : ℕ) : (A n).Nonempty := ⟨x, mem_insert x _⟩
  have hAI (n : ℕ) : A n ⊆ I := by
    rintro z (rfl | ⟨z', _, rfl⟩)
    · exact hx
    · exact z'.property
  have hlo (n : ℕ) := (hAc n).isLeast_sInf (hAn n)
  have hhi (n : ℕ) := (hAc n).isGreatest_sSup (hAn n)
  refine ⟨fun n => sInf (A n), fun n => sSup (A n), ?_, ?_⟩
  · intro n
    exact ⟨(hlo n).2 (hhi n).1, hord.out (hAI n (hlo n).1) (hAI n (hhi n).1)⟩
  · intro α γ h
    obtain ⟨n₁, hn₁⟩ := K.exists_mem (⟨α, h.2 ⟨le_rfl, h.1⟩⟩ : I)
    obtain ⟨n₂, hn₂⟩ := K.exists_mem (⟨γ, h.2 ⟨h.1, le_rfl⟩⟩ : I)
    refine ⟨max n₁ n₂, fun m hm => Icc_subset_Icc ?_ ?_⟩
    · exact (hlo m).2 (mem_insert_of_mem _ ⟨_, K.subset ((le_max_left ..).trans hm) hn₁, rfl⟩)
    · exact (hhi m).2 (mem_insert_of_mem _ ⟨_, K.subset ((le_max_right ..).trans hm) hn₂, rfl⟩)

private theorem diagonalChoice {ι : Type} {l : Filter ι} {bound : ι → ℕ}
    (hb : Tendsto bound l atTop) {good : ℕ → ι → Prop}
    (hg : ∀ n, ∀ᶠ i in l, good n i) :
    ∃ level : ι → ℕ, Tendsto level l atTop ∧ ∀ᶠ i in l, good (level i) i := by
  classical
  let level i := Nat.findGreatest (fun n => good n i) (bound i)
  refine ⟨level, tendsto_atTop.mpr ?_, ?_⟩
  · intro n
    filter_upwards [tendsto_atTop.mp hb n, hg n] with i hi hni
    exact Nat.le_findGreatest hi hni
  · filter_upwards [hg 0] with i hi
    exact Nat.findGreatest_spec (P := fun n => good n i) (Nat.zero_le (bound i)) hi

theorem annulusNesting : Specs.YeChenExp.CNesting.annulusNesting_type := by
  intro ι l f I chart p q a b hData
  obtain ⟨hf, hfne, hI, hne, hord, ha, hb, hpos, hcharts, hp, hq, hov⟩ := hData
  have hData : ReturnData l f I chart p q a b :=
    ⟨hf, hfne, hI, hne, hord, ha, hb, hpos, hcharts, hp, hq, hov⟩
  obtain ⟨lo, hi, hinterval, hcover⟩ := intervalExhaustion hI hne hord
  choose U V sign hsign hnest using fun n => annulusNestingOn_fixed hData (hinterval n)
  let good (n : ℕ) (i : ι) : Prop := ∀ u : ℕ, (u : ℝ) ≤ ((n : ℝ) + 1) * (returnTime (p i) (q i) : ℝ) →
    AnnulusNestingOn (annulusPhi f (chart i) (U n i) (V n i) (p i) (q i) a b)
      (f^[u]) (lo n) (hi n) (sign n)
  have hgood (n : ℕ) : ∀ᶠ i in l.toFilter, good n i :=
    hnest n ((n : ℝ) + 1) (by positivity)
  -- The diverging slice count caps the diagonal search at each index.
  -- A fixed interval and time cutoff fit inside every sufficiently high level.
  have hbound := returnSliceCount_tendsto l f I chart p q a b hI hne hord ha hb hpos hcharts hp hq
  obtain ⟨level, hlevel, hchosen⟩ := diagonalChoice hbound hgood
  have hor : ∀ᶠ i in l.toFilter, sign (level i) = 1 ∨ sign (level i) = -1 :=
    Eventually.of_forall (fun i => hsign (level i))
  have hσ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ᶠ i in l.toFilter, sign (level i) = σ := by
    rcases l.eventually_or.mp hor with h | h
    · exact ⟨1, Or.inl rfl, h⟩
    · exact ⟨-1, Or.inr rfl, h⟩
  obtain ⟨σ, hσ, heq⟩ := hσ
  refine ⟨fun i => U (level i) i, fun i => V (level i) i, σ, hσ, ?_⟩
  intro α γ h C hC
  obtain ⟨n, hn⟩ := hcover h
  obtain ⟨k, hk⟩ := exists_nat_gt C
  filter_upwards [hchosen, heq, tendsto_atTop.mp hlevel n, tendsto_atTop.mp hlevel k]
    with i hgood' hσ' hni hki
  intro u hu
  have hC' : C ≤ (level i : ℝ) + 1 := by
    have hki' : (k : ℝ) ≤ (level i : ℝ) := by exact_mod_cast hki
    linarith
  have hu' := hu.trans (mul_le_mul_of_nonneg_right hC' (Nat.cast_nonneg _))
  have hnest' := hgood' u hu'
  rw [hσ'] at hnest'
  exact annulusNestingOn_mono hnest' (hn (level i) hni)

end YeChenExp
