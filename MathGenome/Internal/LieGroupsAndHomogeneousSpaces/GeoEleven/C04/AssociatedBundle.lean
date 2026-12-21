import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C04.AssociatedBundle
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C04.BundleGluing
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Module.TransferInstance

open Set Topology TopologicalSpace MulOpposite
open scoped Manifold ContDiff

namespace GeoEleven.AssociatedBundle

open Specs.GeoEleven.BundleCharts
open Specs.GeoEleven.AssociatedBundle (Total orbitSetoid unitSection EquivariantMaps
  associatedBundleStatement associatedFiberModuleStatement associatedVectorBundleStatement
  associatedBundleType associatedFiberModuleType associatedVectorBundleType)

open private gluedAtlas gluedAtlas_isManifold gluedAtlas_chart_smooth
  from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C04.BundleGluing

abbrev mk : Specs.GeoEleven.AssociatedBundle.mkType :=
  @Specs.GeoEleven.AssociatedBundle.mk

abbrev base : Specs.GeoEleven.AssociatedBundle.baseType :=
  @Specs.GeoEleven.AssociatedBundle.base

private theorem mk_eq_iff {H P F : Type*} [Group H] [MulAction Hᵐᵒᵖ P] [MulAction H F]
    {p q : P} {v w : F} :
    mk (H := H) p v = mk (H := H) q w ↔
      ∃ h : H, op h • p = q ∧ h⁻¹ • v = w :=
  ⟨Quotient.exact, fun h => @Quotient.sound _ (orbitSetoid H) (p, v) (q, w) h⟩

private theorem associatedFiberModuleForModels {B P H V 𝕜 : Type*} [Group H]
    [MulAction Hᵐᵒᵖ P] [MulAction H V] [RCLike 𝕜] [NormedAddCommGroup V]
    [NormedSpace 𝕜 V] :
    associatedFiberModuleStatement (B := B) (P := P) (H := H) (V := V) (𝕜 := 𝕜) := by
  classical
  intro π hover surj torsor linear b
  obtain ⟨p₀, hp₀⟩ := surj b
  let E := {x : Total H P V // base π hover x = b}
  let frame (p : P) (hp : π p = b) : V → E := fun v => ⟨mk (H := H) p v, hp⟩
  have bij (p : P) (hp : π p = b) : Function.Bijective (frame p hp) := by
    constructor
    · intro v w h
      obtain ⟨g, hg, hw⟩ := mk_eq_iff.mp (congrArg Subtype.val h)
      have hg' := (torsor p p rfl).unique hg (by simp : op (1 : H) • p = p)
      simpa [hg'] using hw
    · rintro ⟨x, hx⟩
      obtain ⟨⟨q, w⟩, rfl⟩ := Quotient.exists_rep x
      obtain ⟨g, hg, _⟩ := torsor p q (hp.trans hx.symm)
      exact ⟨g • w, Subtype.ext (mk_eq_iff.mpr ⟨g, hg, inv_smul_smul _ _⟩)⟩
  let e := (Equiv.ofBijective (frame p₀ hp₀) (bij p₀ hp₀)).symm
  let A : AddCommGroup E := e.addCommGroup
  let a : E ≃+ V :=
    { toEquiv := e
      map_add' := fun x y => e.apply_symm_apply (e x + e y) }
  let S : Module 𝕜 E := a.module 𝕜
  refine ⟨A, S, ?_⟩
  intro p hp
  obtain ⟨g, hg, _⟩ := torsor p₀ p (hp₀.trans hp.symm)
  obtain ⟨L, hL⟩ := linear g
  refine ⟨L.trans (a.linearEquiv 𝕜).symm, fun v => Subtype.ext ?_⟩
  change mk (H := H) p₀ (L v) = mk (H := H) p v
  exact mk_eq_iff.mpr ⟨g, hg, by rw [hL, inv_smul_smul]⟩

section Charts

variable {EB EP EH EF : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [NormedAddCommGroup EH] [NormedSpace ℝ EH]
  [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {B P H F : Type*}
  [TopologicalSpace B] [ChartedSpace EB B]
  [TopologicalSpace P] [ChartedSpace EP P]
  [TopologicalSpace H] [ChartedSpace EH H]
  [TopologicalSpace F] [ChartedSpace EF F]
  [Group H] [MulAction Hᵐᵒᵖ P] [MulAction H F]
  {π : P → B}

local notation "Q" => Total H P F
local notation "IP" => 𝓘(ℝ, EP)
local notation "IB" => 𝓘(ℝ, EB)
local notation "IF" => 𝓘(ℝ, EF)
local notation "IH" => 𝓘(ℝ, EH)
local notation "IQ" => 𝓘(ℝ, EB × EF)

variable (c : PrincipalBundleChart (EB := EB) (EP := EP) (EH := EH) H π)

private theorem unit_mem {b : B} (hb : b ∈ c.baseSet) :
    unitSection c b ∈ c.chart.source :=
  c.chart.map_target (c.target_eq ▸ ⟨hb, mem_univ _⟩)

private theorem chart_unit {b : B} (hb : b ∈ c.baseSet) :
    c.chart (unitSection c b) = (b, 1) :=
  c.chart.right_inv (c.target_eq ▸ ⟨hb, mem_univ _⟩)

private theorem base_unit {b : B} (hb : b ∈ c.baseSet) :
    π (unitSection c b) = b :=
  ((c.over_base _ (unit_mem c hb)).symm.trans (congrArg Prod.fst (chart_unit c hb)))

private theorem act_unit {p : P} (hp : π p ∈ c.baseSet)
    (hover : RightActionOverValue H π) :
    op (c.chart p).2 • unitSection c (π p) = p := by
  have hs := unit_mem c hp
  have hp' : p ∈ c.chart.source := c.source_eq ▸ hp
  have ha : op (c.chart p).2 • unitSection c (π p) ∈ c.chart.source := by
    rw [c.source_eq, mem_preimage, hover, base_unit c hp]
    exact hp
  apply c.chart.injOn ha hp'
  rw [c.equivariant _ hs, chart_unit c hp, one_mul, ← c.over_base p hp']

private theorem smooth_unit :
    ContMDiffOn IB IP ∞ (unitSection c) c.baseSet := by
  exact c.smooth_invFun.comp ((contMDiff_id.prodMk contMDiff_const).contMDiffOn)
    (fun b hb => c.target_eq ▸ ⟨hb, mem_univ _⟩)

variable (hover : RightActionOverValue H π)

omit [TopologicalSpace F] in
include hover in
private theorem chart_invariant {x y : P × F}
    (hxy : mk (H := H) x.1 x.2 = mk (H := H) y.1 y.2)
    (hx : π x.1 ∈ c.baseSet) :
    (π x.1, (c.chart x.1).2 • x.2) = (π y.1, (c.chart y.1).2 • y.2) := by
  obtain ⟨g, hg, hv⟩ := mk_eq_iff.mp hxy
  rw [← hg, ← hv, hover, c.equivariant _ (c.source_eq ▸ hx)]
  simp [mul_smul]

private noncomputable def forward (x : Q) : B × F :=
  (π x.out.1, (c.chart x.out.1).2 • x.out.2)

omit [TopologicalSpace F] in
include hover in
private theorem forward_mk {p : P} (f : F) (hp : π p ∈ c.baseSet) :
    forward c (mk (H := H) p f) = (π p, (c.chart p).2 • f) :=
  (chart_invariant c hover (x := (p, f)) (y := (mk (H := H) p f).out)
    (Quotient.out_eq _).symm hp).symm

omit [TopologicalSpace H] in
private theorem continuous_base (hπ : Continuous π) :
    Continuous (base π hover : Q → B) :=
  isQuotientMap_quotient_mk'.continuous_iff.mpr (hπ.comp continuous_fst)

variable [ContMDiffSMul 𝓘(ℝ, EH) 𝓘(ℝ, EF) ∞ H F]

private theorem smooth_forward_rep (hπ : ContMDiff IP IB ∞ π) :
    ContMDiffOn ((IP).prod IF) ((IB).prod IF) ∞
      (fun x : P × F => (π x.1, (c.chart x.1).2 • x.2))
      ((fun x : P × F => π x.1) ⁻¹' (c.baseSet : Set B)) := by
  have hm : MapsTo (Prod.fst : P × F → P)
      ((fun x : P × F => π x.1) ⁻¹' (c.baseSet : Set B)) c.chart.source := by
    rw [c.source_eq]
    exact fun _ hx => hx
  have hs : ContMDiffOn ((IP).prod IF) ((IB).prod IH) ∞
      (fun x : P × F => c.chart x.1) _ :=
    c.smooth_toFun.comp contMDiff_fst.contMDiffOn hm
  have hfst : ContMDiff ((IP).prod IF) IB ∞ (fun x : P × F => π x.1) :=
    hπ.comp contMDiff_fst
  have hg : ContMDiffOn ((IP).prod IF) IH ∞ (fun x : P × F => (c.chart x.1).2) _ :=
    fun x hx => (hs x hx).snd
  exact hfst.contMDiffOn.prodMk (hg.smul contMDiff_snd.contMDiffOn)

private noncomputable def orbitChart (hπ : ContMDiff IP IB ∞ π) :
    OpenPartialHomeomorph Q (B × F) where
  toFun := forward c
  invFun x := mk (H := H) (unitSection c x.1) x.2
  source := base π hover ⁻¹' c.baseSet
  target := (c.baseSet : Set B) ×ˢ univ
  map_source' := by
    intro q hq
    have he : π q.out.1 = base π hover q :=
      congrArg (base π hover) (Quotient.out_eq q)
    refine ⟨?_, mem_univ _⟩
    change π q.out.1 ∈ c.baseSet
    rwa [he]
  map_target' := by
    intro x hx
    change π (unitSection c x.1) ∈ c.baseSet
    rw [base_unit c hx.1]
    exact hx.1
  left_inv' := by
    intro q hq
    obtain ⟨⟨p, f⟩, rfl⟩ := Quotient.exists_rep q
    have hp : π p ∈ c.baseSet := hq
    change mk (H := H) (unitSection c (forward c (mk (H := H) p f)).1)
      (forward c (mk (H := H) p f)).2 = mk (H := H) p f
    rw [forward_mk c hover f hp]
    exact mk_eq_iff.mpr ⟨_, act_unit c hp hover, inv_smul_smul _ _⟩
  right_inv' := by
    intro x hx
    change forward c (mk (H := H) (unitSection c x.1) x.2) = x
    have hb := base_unit c hx.1
    have hm : π (unitSection c x.1) ∈ c.baseSet := by rw [hb]; exact hx.1
    rw [forward_mk c hover _ hm, hb, chart_unit c hx.1]
    simp
  open_source := c.baseSet.isOpen.preimage (continuous_base hover hπ.continuous)
  open_target := c.baseSet.isOpen.prod isOpen_univ
  continuousOn_toFun := by
    let S : Set Q := base π hover ⁻¹' c.baseSet
    have he : IsQuotientMap (S.restrictPreimage (@Quotient.mk' (P × F) (orbitSetoid H))) :=
      isQuotientMap_quotient_mk'.restrictPreimage_isOpen
        (c.baseSet.isOpen.preimage (continuous_base hover hπ.continuous))
    rw [continuousOn_iff_continuous_domRestrict, he.continuous_iff]
    apply (continuousOn_iff_continuous_domRestrict.mp
      (smooth_forward_rep (EF := EF) (F := F) c hπ).continuousOn).congr
    rintro ⟨⟨p, f⟩, hp⟩
    exact (forward_mk c hover f hp).symm
  continuousOn_invFun := by
    apply continuous_quotient_mk'.comp_continuousOn
    exact ((smooth_unit c).continuousOn.comp continuous_fst.continuousOn
      (fun _ hx => hx.1)).prodMk continuous_snd.continuousOn

omit [TopologicalSpace H] in
private theorem quotient_t2 [T2Space B] [T2Space F]
    {ι : Type*} {U : ι → Opens B} (e : ι → OpenPartialHomeomorph Q (B × F))
    (hs : ∀ i, (e i).source = base π hover ⁻¹' (U i : Set B))
    (cover : ∀ b : B, ∃ i, b ∈ U i)
    (hb : Continuous (base π hover : Q → B)) : T2Space Q := by
  constructor
  intro x y hxy
  by_cases h : base π hover x = base π hover y
  · obtain ⟨i, hi⟩ := cover (base π hover x)
    let x' : (e i).source := ⟨x, (hs i).symm ▸ hi⟩
    have hy : base π hover y ∈ U i := h ▸ hi
    let y' : (e i).source := ⟨y, (hs i).symm ▸ hy⟩
    have : T2Space (e i).source := (e i).toHomeomorphSourceTarget.symm.t2Space
    have hn : x' ≠ y' := fun he => hxy (congrArg Subtype.val he)
    obtain ⟨s, t, hs', ht', hx, hy', hd⟩ := t2_separation hn
    have emb := (e i).open_source.isOpenEmbedding_subtypeVal
    exact ⟨_, _, emb.isOpenMap s hs', emb.isOpenMap t ht', ⟨x', hx, rfl⟩, ⟨y', hy', rfl⟩,
      hd.image Subtype.val_injective.injOn (subset_univ _) (subset_univ _)⟩
  · obtain ⟨s, t, hs', ht', hx, hy, hd⟩ := t2_separation h
    exact ⟨_, _, hs'.preimage hb, ht'.preimage hb, hx, hy, hd.preimage _⟩

omit [TopologicalSpace H] in
private theorem quotient_secondCountable [SecondCountableTopology B] [SecondCountableTopology F]
    {ι : Type*} {U : ι → Opens B} (e : ι → OpenPartialHomeomorph Q (B × F))
    (hs : ∀ i, (e i).source = base π hover ⁻¹' (U i : Set B))
    (cover : ∀ b : B, ∃ i, b ∈ U i) : SecondCountableTopology Q := by
  obtain ⟨J, hJ, hUnion⟩ := isOpen_iUnion_countable (fun i => (U i : Set B))
    (fun i => (U i).isOpen)
  let : Countable J := hJ.to_subtype
  let (i : J) : SecondCountableTopology (e i.val).source :=
    (e i.val).toHomeomorphSourceTarget.secondCountableTopology
  apply secondCountableTopology_of_countable_cover
    (U := fun i : J => (e i.val).source) (fun i => (e i.val).open_source)
  apply eq_univ_of_forall
  intro q
  have hq : base π hover q ∈ ⋃ i, (U i : Set B) := mem_iUnion.mpr (cover _)
  rw [← hUnion] at hq
  obtain ⟨i, hi⟩ := mem_iUnion.mp hq
  obtain ⟨hij, hqi⟩ := mem_iUnion.mp hi
  exact mem_iUnion.mpr ⟨⟨i, hij⟩, (hs i).symm ▸ hqi⟩

private theorem sectionsEquiv
    [ChartedSpace (EB × EF) Q] [LieGroup 𝓘(ℝ, EH) ∞ H]
    (hp : SmoothPrincipalBundleValue (EB := EB) (EP := EP) (EH := EH) H π)
    {ι : Type*} (c : ι → PrincipalBundleChart (EB := EB) (EP := EP) (EH := EH) H π)
    (cover : ∀ b : B, ∃ i, b ∈ (c i).baseSet)
    (d : ι → BundleChart (EB := EB) (EP := EB × EF) (EF := EF)
      (base π hp.2.2.2.1 : Q → B) F)
    (hbase : ∀ i, (d i).baseSet = (c i).baseSet)
    (he : ∀ i (p : P) (f : F), π p ∈ (c i).baseSet →
      (d i).chart (mk (H := H) p f) = (π p, ((c i).chart p).2 • f))
    (hq : ContMDiff ((IP).prod IF) IQ ∞ (fun x : P × F => mk (H := H) x.1 x.2)) :
    ∃ e : EquivariantMaps (EP := EP) (EF := EF) (H := H) (P := P) (F := F) ≃
        {s : B → Q // SmoothBundleSectionValue (EB := EB) (EP := EB × EF)
          (base π hp.2.2.2.1) s},
      ∀ u p, (e u).val (π p) = mk (H := H) p (u.val p) := by
  classical
  let β : Q → B := base π hp.2.2.2.1
  have frame (p q : P) (h : π p = π q) : ∃ g : H, op g • p = q := by
    obtain ⟨i, hi⟩ := cover (π p)
    have hj : π q ∈ (c i).baseSet := h ▸ hi
    let a := ((c i).chart p).2
    let b := ((c i).chart q).2
    have ha : op a • unitSection (c i) (π p) = p := act_unit (c i) hi hp.2.2.2.1
    have hb : op b • unitSection (c i) (π p) = q := by
      rw [h]
      exact act_unit (c i) hj hp.2.2.2.1
    refine ⟨a⁻¹ * b, ?_⟩
    rw [← ha, op_smul_op_smul, mul_inv_cancel_left, hb]
  have inj (p : P) : Function.Injective (mk (H := H) p : F → Q) := by
    intro v w hv
    obtain ⟨i, hi⟩ := cover (π p)
    have hvw := congrArg (fun q => ((d i).chart q).2) hv
    change ((d i).chart (mk p v)).2 = ((d i).chart (mk p w)).2 at hvw
    rw [he i p v hi, he i p w hi] at hvw
    exact (MulAction.injective _) hvw
  let U := EquivariantMaps (EP := EP) (EF := EF) (H := H) (P := P) (F := F)
  let S := {s : B → Q // SmoothBundleSectionValue (EB := EB) (EP := EB × EF) β s}
  let p₀ (b : B) := (hp.2.1 b).choose
  have hp₀ (b : B) : π (p₀ b) = b := (hp.2.1 b).choose_spec
  let toSection (u : U) (b : B) : Q := mk (H := H) (p₀ b) (u.val (p₀ b))
  have toSection_eq (u : U) (p : P) :
      toSection u (π p) = mk (H := H) p (u.val p) := by
    obtain ⟨g, hg⟩ := frame (p₀ (π p)) p (hp₀ (π p))
    exact mk_eq_iff.mpr ⟨g, hg, (u.property.2 (p₀ (π p)) g).symm.trans (congrArg u.val hg)⟩
  have smooth_toSection (u : U) : ContMDiff IB IQ ∞ (toSection u) := by
    intro b
    obtain ⟨i, hi⟩ := cover b
    have hlocal := (smooth_unit (c i)).contMDiffAt ((c i).baseSet.isOpen.mem_nhds hi)
    have hs := hq.contMDiffAt.comp b (hlocal.prodMk (u.property.1.contMDiffAt.comp b hlocal))
    refine hs.congr_of_eventuallyEq ?_
    filter_upwards [(c i).baseSet.isOpen.mem_nhds hi] with b' hb'
    change toSection u b' = mk (H := H) (unitSection (c i) b') (u.val (unitSection (c i) b'))
    simpa only [base_unit (c i) hb'] using toSection_eq u (unitSection (c i) b')
  have rep (s : S) (p : P) : ∃ v : F, mk (H := H) p v = s.val (π p) := by
    obtain ⟨⟨q, w⟩, hqw⟩ := Quotient.exists_rep (s.val (π p))
    have h : π q = π p := (congrArg β hqw).trans (s.property.2 (π p))
    obtain ⟨g, hg⟩ := frame p q h.symm
    exact ⟨g • w, (mk_eq_iff.mpr ⟨g, hg, inv_smul_smul _ _⟩).trans hqw⟩
  let toMap (s : S) (p : P) : F := (rep s p).choose
  have toMap_eq (s : S) (p : P) : mk (H := H) p (toMap s p) = s.val (π p) :=
    (rep s p).choose_spec
  have toMap_coord (s : S) (i : ι) (p : P) (hi : π p ∈ (c i).baseSet) :
      toMap s p = ((c i).chart p).2⁻¹ • ((d i).chart (s.val (π p))).2 := by
    rw [← toMap_eq s p, he i p _ hi]
    exact (inv_smul_smul _ _).symm
  have smooth_toMap (s : S) : ContMDiff IP IF ∞ (toMap s) := by
    intro p
    obtain ⟨i, hi⟩ := cover (π p)
    have hmem : p ∈ (c i).chart.source := (c i).source_eq ▸ hi
    have hmem' : s.val (π p) ∈ (d i).chart.source := by
      rw [(d i).source_eq, hbase i]
      change β (s.val (π p)) ∈ (c i).baseSet
      rw [s.property.2]
      exact hi
    have hs := (d i).smooth_toFun.contMDiffAt ((d i).chart.open_source.mem_nhds hmem')
    have hc := (c i).smooth_toFun.contMDiffAt ((c i).chart.open_source.mem_nhds hmem)
    have h₁ : ContMDiffAt IP IH ∞ (fun p => ((c i).chart p).2⁻¹) p :=
      (contMDiff_snd.contMDiffAt.comp p hc).inv
    have h₂ : ContMDiffAt IP IF ∞ (fun p => ((d i).chart (s.val (π p))).2) p :=
      contMDiff_snd.contMDiffAt.comp p (hs.comp p (s.property.1.contMDiffAt.comp p hp.1.contMDiffAt))
    refine (h₁.smul h₂).congr_of_eventuallyEq ?_
    filter_upwards [((c i).baseSet.isOpen.preimage hp.1.continuous).mem_nhds hi] with p' hp'
    exact toMap_coord s i p' hp'
  let sf (u : U) : S := ⟨toSection u, smooth_toSection u, hp₀⟩
  let uf (s : S) : U := ⟨toMap s, smooth_toMap s, fun p g => by
    apply inj (op g • p)
    rw [toMap_eq s, hp.2.2.2.1, ← toMap_eq s p]
    exact mk_eq_iff.mpr ⟨g, rfl, rfl⟩⟩
  refine ⟨{ toFun := sf, invFun := uf, left_inv := ?_, right_inv := ?_ }, toSection_eq⟩
  · intro u
    apply Subtype.ext
    funext p
    exact inj p ((toMap_eq (sf u) p).trans (toSection_eq u p))
  · intro s
    apply Subtype.ext
    funext b
    exact (toMap_eq s (p₀ b)).trans (congrArg s.val (hp₀ b))

omit [ContMDiffSMul 𝓘(ℝ, EH) 𝓘(ℝ, EF) ∞ H F] in
set_option maxHeartbeats 600000 in
private theorem associatedBundleForModels :
    associatedBundleStatement (EB := EB) (EP := EP) (EH := EH) (EF := EF)
      (B := B) (P := P) (H := H) (F := F) := by
  classical
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ π hp ι c cover
  let β : Q → B := base π hp.2.2.2.1
  let e := fun i => orbitChart (EF := EF) (F := F) (c i) hp.2.2.2.1 hp.1
  have hsource i : (e i).source = β ⁻¹' (c i).baseSet := rfl
  have htarget i : (e i).target = (c i).baseSet ×ˢ (univ : Set F) := rfl
  have he i (p : P) (f : F) (h : π p ∈ (c i).baseSet) :
      e i (mk (H := H) p f) = (π p, ((c i).chart p).2 • f) :=
    forward_mk (c i) hp.2.2.2.1 f h
  have he₀ i (x : Q) : (e i x).1 = β x :=
    congrArg β (Quotient.out_eq x)
  have overlap i j (x : B × F) (hx : x ∈ ((e j).symm.trans (e i)).source) :
      x.1 ∈ (c i).baseSet ∧ x.1 ∈ (c j).baseSet := by
    have hj : x.1 ∈ (c j).baseSet := hx.1.1
    have hi : π (unitSection (c j) x.1) ∈ (c i).baseSet := hx.2
    rw [base_unit (c j) hj] at hi
    exact ⟨hi, hj⟩
  have ht i j (b : B) (f : F) (hi : b ∈ (c i).baseSet) (hj : b ∈ (c j).baseSet) :
      e i ((e j).symm (b, f)) = (b, ((c i).chart (unitSection (c j) b)).2 • f) := by
    have hb := base_unit (c j) hj
    have h : π (unitSection (c j) b) ∈ (c i).baseSet := by rwa [hb]
    change e i (mk (H := H) (unitSection (c j) b) f) = _
    rw [he i _ _ h, hb]
  let J := (IB).prod IF
  have htransition i j : ContMDiffOn J J ∞ ((e j).symm.trans (e i))
      ((e j).symm.trans (e i)).source := by
    let S := ((e j).symm.trans (e i)).source
    have hsec : ContMDiffOn J IP ∞ (fun x : B × F => unitSection (c j) x.1) S :=
      (smooth_unit (c j)).comp contMDiff_fst.contMDiffOn (fun x hx => (overlap i j x hx).2)
    have hmaps : MapsTo (fun x : B × F => unitSection (c j) x.1) S (c i).chart.source := by
      intro x hx
      obtain ⟨hi, hj⟩ := overlap i j x hx
      rw [(c i).source_eq, mem_preimage, base_unit (c j) hj]
      exact hi
    have hg : ContMDiffOn J IH ∞ (fun x : B × F => ((c i).chart (unitSection (c j) x.1)).2) S :=
      fun x hx => (((c i).smooth_toFun.comp hsec hmaps) x hx).snd
    refine (contMDiff_fst.contMDiffOn.prodMk (hg.smul contMDiff_snd.contMDiffOn)).congr ?_
    rintro ⟨b, f⟩ hx
    exact ht i j b f (overlap i j _ hx).1 (overlap i j _ hx).2
  have covered (q : Q) : ∃ i, q ∈ (e i).source := cover (β q)
  let : ChartedSpace (EB × EF) (B × F) := prodChartedSpace EB B EF F
  let C := gluedAtlas (H := ModelProd EB EF) e covered
  let C' : ChartedSpace (EB × EF) Q := C
  let gl := gluedAtlas_isManifold e covered htransition
  have hman : IsManifold IQ ∞ Q := by
    rw [modelWithCornersSelf_prod]
    exact gl
  let := hman
  have hd i : ContMDiffOn IQ J ∞ (e i) (e i).source ∧
      ContMDiffOn J IQ ∞ (e i).symm (e i).target := by
    rw [modelWithCornersSelf_prod]
    apply gluedAtlas_chart_smooth J e _ i
    intro j a ha
    exact ⟨j, a, ha, rfl⟩
  have hb : ContMDiff IQ IB ∞ β := by
    intro q
    obtain ⟨i, hi⟩ := covered q
    refine (contMDiff_fst.contMDiffAt.comp q
      ((hd i).1.contMDiffAt ((e i).open_source.mem_nhds hi))).congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun x => (he₀ i x).symm
  have hq : ContMDiff ((IP).prod IF) IQ ∞ (fun x : P × F => mk (H := H) x.1 x.2) := by
    intro x
    obtain ⟨i, hi⟩ := cover (π x.1)
    let S : Set (P × F) := (fun x => π x.1) ⁻¹' (c i).baseSet
    have hS : IsOpen S := (c i).baseSet.isOpen.preimage (hp.1.continuous.comp continuous_fst)
    have hm : MapsTo (fun y : P × F => (π y.1, ((c i).chart y.1).2 • y.2)) S (e i).target :=
      fun y hy => ⟨hy, mem_univ _⟩
    refine (((hd i).2.comp (smooth_forward_rep (EF := EF) (F := F) (c i) hp.1) hm).contMDiffAt
      (hS.mem_nhds hi)).congr_of_eventuallyEq ?_
    filter_upwards [hS.mem_nhds hi] with y hy
    change mk (H := H) y.1 y.2 = (e i).symm (π y.1, ((c i).chart y.1).2 • y.2)
    rw [← he i y.1 y.2 hy, (e i).left_inv (show mk (H := H) y.1 y.2 ∈ (e i).source from hy)]
  let d i : BundleChart (EB := EB) (EP := EB × EF) (EF := EF) β F :=
    { baseSet := (c i).baseSet
      chart := e i
      source_eq := hsource i
      target_eq := htarget i
      over_base := fun x _ => he₀ i x
      smooth_toFun := (hd i).1
      smooth_invFun := (hd i).2 }
  refine ⟨quotient_t2 hp.2.2.2.1 e hsource cover hb.continuous,
    quotient_secondCountable hp.2.2.2.1 e hsource cover, C', hman, hb, ?_, hq, ?_,
    d, fun _ => rfl, he, (fun _ _ _ _ => rfl), ht, ?_⟩
  · rintro ⟨f⟩
    exact ⟨hb, fun b => by obtain ⟨p, rfl⟩ := hp.2.1 b; exact ⟨mk (H := H) p f, rfl⟩,
      fun b => by obtain ⟨i, hi⟩ := cover b; exact ⟨d i, hi⟩⟩
  · intro q
    obtain ⟨i, hi⟩ := covered q
    let W : Opens Q := ⟨(e i).source, (e i).open_source⟩
    have hcoord : ContMDiff IQ J ∞ (fun x : W => e i x.val) :=
      (hd i).1.comp_contMDiff contMDiff_subtype_val (fun x => x.property)
    have hbase : ContMDiff IQ IB ∞ (fun x : W => (e i x.val).1) :=
      contMDiff_fst.comp hcoord
    refine ⟨W, hi, fun x => (unitSection (c i) (e i x.val).1, (e i x.val).2), ?_, ?_⟩
    · exact ((smooth_unit (c i)).comp_contMDiff hbase
        (fun x => ((e i).map_source x.property).1)).prodMk (contMDiff_snd.comp hcoord)
    · intro x
      exact (e i).left_inv x.property
  · exact sectionsEquiv hp c cover d (fun _ => rfl) he hq

end Charts

section SmoothLinear

variable {EB EP EH B P H V 𝕜 : Type*}
  [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V]
  [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [NormedAddCommGroup EH] [NormedSpace ℝ EH]
  [TopologicalSpace B] [ChartedSpace EB B]
  [TopologicalSpace P] [ChartedSpace EP P]
  [TopologicalSpace H] [ChartedSpace EH H]
  [Group H] [MulAction Hᵐᵒᵖ P] [MulAction H V]

set_option maxHeartbeats 600000 in
private theorem associatedVectorBundleForModels :
    associatedVectorBundleStatement (EB := EB) (EP := EP) (EH := EH) (B := B) (P := P)
      (H := H) (V := V) (𝕜 := 𝕜) := by
  classical
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ π hp ι c cover linear
  let n := Module.finrank ℝ V
  let ncoords : V ≃L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  have : SecondCountableTopology V := ncoords.toHomeomorph.secondCountableTopology
  obtain ⟨_, _, C, hC, hb, _, _, _, d, hd, he, _, ht, _⟩ :=
    associatedBundleForModels (EF := V) (F := V) π hp c cover
  let β : Total H P V → B := base π hp.2.2.2.1
  let E (b : B) := {q : Total H P V // β q = b}
  have torsor (p q : P) (hq : π p = π q) : ∃! h : H, op h • p = q := by
    obtain ⟨i, hi⟩ := cover (π p)
    have hj : π q ∈ (c i).baseSet := hq ▸ hi
    have hs : p ∈ (c i).chart.source := (c i).source_eq ▸ hi
    let a := ((c i).chart p).2
    let b := ((c i).chart q).2
    have ha : op a • unitSection (c i) (π p) = p := act_unit (c i) hi hp.2.2.2.1
    have hb' : op b • unitSection (c i) (π p) = q := by
      rw [hq]
      exact act_unit (c i) hj hp.2.2.2.1
    refine ⟨a⁻¹ * b, ?_, ?_⟩
    · change op (a⁻¹ * b) • p = q
      rw [← ha, op_smul_op_smul, mul_inv_cancel_left, hb']
    · intro g hg
      have h := congrArg (fun p : P => ((c i).chart p).2) hg
      change ((c i).chart (op g • p)).2 = b at h
      rw [(c i).equivariant p hs g] at h
      exact eq_inv_mul_of_mul_eq h
  have fibers (b : B) := associatedFiberModuleForModels π hp.2.2.2.1 hp.2.1 torsor linear b
  let A (b : B) : AddCommGroup (E b) := (fibers b).choose
  let M (b : B) : @Module 𝕜 (E b) _ (A b).toAddCommMonoid := (fibers b).choose_spec.choose
  let : ∀ b, AddCommGroup (E b) := A
  let : ∀ b, Module 𝕜 (E b) := M
  have frames (b : B) (p : P) (hp' : π p = b) :
      ∃ L : V ≃ₗ[𝕜] E b, ∀ v, L v = ⟨mk (H := H) p v, hp'⟩ :=
    (fibers b).choose_spec.choose_spec p hp'
  refine ⟨C, hC, hb, A, M, d, hd, ?_, ?_⟩
  · intro i b hi
    obtain ⟨L, hL⟩ := frames b (unitSection (c i) b) (base_unit (c i) hi)
    refine ⟨L.symm, ?_, fun v => congrArg Subtype.val (hL v)⟩
    intro q
    obtain ⟨v, rfl⟩ := L.surjective q
    rw [L.symm_apply_apply, hL]
    have hmem : π (unitSection (c i) b) ∈ (c i).baseSet := by
      rw [base_unit (c i) hi]
      exact hi
    change ((d i).chart (mk (H := H) (unitSection (c i) b) v)).2 = v
    rw [he i _ _ hmem, chart_unit (c i) hi]
    exact one_smul _ _
  · intro i j b hi hj
    obtain ⟨L, hL⟩ := linear ((c i).chart (unitSection (c j) b)).2
    exact ⟨L, fun v => (ht i j b v hi hj).trans (congrArg (Prod.mk b) (hL v).symm)⟩

end SmoothLinear

theorem associatedBundle : associatedBundleType := @associatedBundleForModels

theorem associatedFiberModule : associatedFiberModuleType := @associatedFiberModuleForModels

theorem associatedVectorBundle : associatedVectorBundleType := @associatedVectorBundleForModels

end GeoEleven.AssociatedBundle
