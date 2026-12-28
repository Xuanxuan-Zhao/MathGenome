import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCancelWallComparison
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCancelRimAlignment
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCancelFirstSeam
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCancelFaceExtension
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCancelFirstRelative
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCancelFirstReduction

noncomputable section
namespace JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam
open HandleData SurgeryData SmoothManifolds Domain Set Filter Topology
open CancelData (Point Width H P Y)
open FramedFilling Radial
open scoped ContDiff
universe u
set_option maxHeartbeats 800000

namespace Repair


section Transfer
open StepCompare (sectorPlots sharp_open sharp_test Patch sector_local inner)
variable {n k q : ℕ} {W Y : Body.{u} n} {a : Wall k q → W.X}
  {P₀ : Pushout W Y a} {R : Rounding P₀} {ρ : DRound.Rounding}
  {e : Width} {b s : ℝ}

structure Tune (R : Rounding P₀) (ρ : DRound.Rounding) (e : Width) (b s : ℝ) where
  T : Transport R ρ e b
  h : angle R.radius ≃ₜ rounded ρ e R.radius
  E : Y.X ≃ₜ Y.X
  he : ∀ p, p.val ∉ square s → (h p).val = p.val
  eq : ∀ z x, E (raw R (z,x)) = T.chart (z,h x)
  off : ∀ y ∉ range R.chart, (E : Y.X → Y.X) =ᶠ[𝓝 y] id

lemma Tune.smooth (T : Tune R ρ e b s) (y : Y.X) (hy : y ∉ inner R s) :
    matchesAt (sectorPlots R id) (charts Y.smooth) T.E y := by
  intro m U f z hz
  by_cases hc : ContinuousAt f z
  · by_cases hx : f z ∈ range (StepCompare.sharp R)
    · obtain ⟨g,hg,hgf⟩ := StepCompare.patchLift R hc hx
      let a := fun x : Patch R => (x.1,T.h x.2)
      have hs : s < ‖(g z).2.val‖ := by
        by_contra! hn
        rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at hn
        exact hy ⟨g z,hn,hgf.eq_of_nhds.trans hz⟩
      have hn : seamPlots k q (angle R.radius) U g z ↔
          seamPlots k q (rounded ρ e R.radius) U (a ∘ g) z := by
        apply goodCongr
        filter_upwards [(continuous_subtype_val.continuousAt.comp hg.snd).norm.eventually
          (lt_mem_nhds hs)] with v hv
        have he := T.he (g v).2 (by
          intro h
          have hb : ‖(g v).2.val‖ ≤ s := by
            rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
            exact max_le h.1.le h.2.le
          exact hv.not_ge hb)
        exact congrArg (fun t => ((g v).1.1.val,(g v).1.2.val,t)) he.symm
      have h₁ : sectorPlots R id U f z ↔ sectorPlots R id U (StepCompare.sharp R ∘ g) z :=
        ⟨fun h => (sector_local R id).congr h hgf.symm,fun h => (sector_local R id).congr h hgf⟩
      have he' : T.T.chart ∘ a ∘ g =ᶠ[𝓝 z] T.E ∘ f := by
        filter_upwards [hgf] with v hv
        exact (T.eq (g v).1 (g v).2).symm.trans (congrArg T.E hv)
      exact h₁.trans ((sharp_test R _ m U g z rfl).symm.trans (hn.trans
        ((T.T.chart_product.2 _ m U (a ∘ g) z rfl).trans (DGlue.chartsCongr _ he'))))
    have hh := StepCompare.outside_test R hx (f:=f) (x:=z) rfl
    rw [StepCompare.sharp_range] at hx
    have he' : T.E ∘ f =ᶠ[𝓝 z] f := hc.eventually (T.off _ hx)
    exact hh.trans (DGlue.chartsCongr _ he'.symm)
  exact iff_of_false (fun h => hc ((sector_local R id).cont h))
    (fun h => hc (T.E.isEmbedding.isInducing.continuousAt_iff.mpr h.1))

end Transfer



section RegionCorrection
open RimCoordinates FirstChart
variable {d k q : ℕ} [NeZero k] [NeZero q] {A L M : Closed.{u} d}
  {C : Cobordism A L} {D : Cobordism A M}
  {a : Framing L k (q+1)} {N : Framing M (k+1) q}
  {S : Step C.outgoing D.outgoing a} {p : Prepared S.endMap N}
  {B : PlaneChart p} {w : B.WidthChoice} {G : UnionSpace w.transition}
  {e : Width} {c : Collared C} {r b s : ℝ}
  (T : Tune S.glue.rounding p.r e b s)
local notation "D₀" => S.glue.rounding.radius

def enlargeA {r t : ℝ} (hr : r ≤ t) : angle r → angle t :=
  Set.inclusion fun _ hx => ⟨square_mono hr hx.1,hx.2⟩

lemma restrict_squeeze (he : 4*e.val < r) (h : s < r) (hr : r ≤ D₀) :
    ∃ m : angle r ≃ₜ rounded p.r e r,
      (∀ x, x.val ∉ square s → (m x).val = x.val) ∧
      ∀ x, T.h (enlargeA hr x) = Set.inclusion (rounded_mono hr) (m x) := by
  have iff (x : angle D₀) : x.val ∈ square r ↔ (T.h x).val ∈ square r := by
    constructor
    · intro hx
      by_contra hn
      let y : angle D₀ := ⟨(T.h x).val,(T.h x).property.1,by
        have hh := (T.h x).property.2
        change 0 ≤ CancelData.M p.r e (T.h x).val.1 (T.h x).val.2 at hh
        have hm : e.val ≤ |(T.h x).val.1 - (T.h x).val.2| ∨
            0 ≤ (T.h x).val.1 ∨ 0 ≤ (T.h x).val.2 := by
          by_cases v : e.val ≤ |(T.h x).val.1 - (T.h x).val.2|
          · exact .inl v
          right
          by_contra! ht
          have hb := ((p.r e.val e.property).choose_spec.2.2.2.2 (T.h x).val.1 (T.h x).val.2).2.1
          unfold CancelData.M at hh
          have hepos := e.property
          apply hn
          rw [max_def] at hb
          split at hb <;> exact ⟨abs_lt.mpr ⟨by linarith [neg_le_abs ((T.h x).val.1 - (T.h x).val.2)],by linarith⟩,
            abs_lt.mpr ⟨by linarith [le_abs_self ((T.h x).val.1 - (T.h x).val.2)],by linarith⟩⟩
        rcases hm with hm|hm
        · unfold CancelData.M at hh
          rw [((p.r e.val e.property).choose_spec.2.2.2.2 _ _).2.2.1 hm] at hh
          exact le_max_iff.mp hh
        exact hm⟩
      have hy : y.val ∉ square s := fun u => hn (square_mono h.le u)
      have heq : y = x := T.h.injective (Subtype.ext (T.he y hy))
      exact hn (show y.val ∈ square r by rwa [heq])
    intro hx
    by_contra hn
    rw [T.he x (fun u => hn (square_mono h.le u))] at hx
    exact hn hx
  let f : angle r → rounded p.r e r :=
    fun x => ⟨(T.h (enlargeA hr x)).val,(iff _).mp x.property.1,(T.h (enlargeA hr x)).property.2⟩
  let g : rounded p.r e r → angle r := fun x =>
    let y := T.h.symm (Set.inclusion (rounded_mono hr) x)
    ⟨y.val,(iff y).mpr (by unfold y;rw [T.h.apply_symm_apply];exact x.property.1),y.property.2⟩
  have h₁ (x : angle r) : T.h (enlargeA hr x) = Set.inclusion (rounded_mono hr) (f x) := rfl
  have h₂ (y : rounded p.r e r) : enlargeA hr (g y) = T.h.symm (Set.inclusion (rounded_mono hr) y) := rfl
  have em : IsEmbedding (enlargeA hr) := IsEmbedding.inclusion (show angle r ⊆ angle D₀ from fun _ hx => ⟨square_mono hr hx.1,hx.2⟩)
  have er : IsEmbedding (Set.inclusion (rounded_mono (ρ:=p.r) (e:=e) hr)) := IsEmbedding.inclusion _
  have hi : Function.LeftInverse g f := by
    intro x
    apply em.injective
    rw [h₂,← h₁,T.h.symm_apply_apply]
  have hj : Function.RightInverse g f := by
    intro y
    apply er.injective
    rw [← h₁,h₂,T.h.apply_symm_apply]
  have cf : Continuous f := er.isInducing.continuous_iff.mpr (T.h.continuous.comp em.continuous)
  have cg : Continuous g := em.isInducing.continuous_iff.mpr (T.h.symm.continuous.comp er.continuous)
  exact ⟨⟨⟨f,g,hi,hj⟩,cf,cg⟩,fun x hv => T.he (enlargeA hr x) hv,h₁⟩
omit [NeZero k] [NeZero q] in
lemma squeeze_with (S : Step C.outgoing D.outgoing a) (ρ : DRound.Rounding) (m : angle r ≃ₜ rounded ρ e r) (hm : ∀ x, x.val ∉ square s → (m x).val = x.val) (he : s < r) (hr : r ≤ S.glue.rounding.radius) :
    ∃ f : Param k q ρ e r → Param k q ρ e r,
      Continuous f ∧ Function.Injective f ∧
      (∀ z, z ∈ range f ↔ (0 ≤ z.2.val.1 ∨ 0 ≤ z.2.val.2)) ∧
      (∀ z t, f (z,m t) = (z, Set.inclusion (angle_sub ρ e r) t)) ∧
      ∃ K : Set (Param k q ρ e r), IsCompact K ∧ ∀ z ∉ K, f z = z := by
  let j := Set.inclusion (angle_sub ρ e r)
  let E := (Homeomorph.refl (Rim k (q+1))).prodCongr m
  let f := (Prod.map id j) ∘ E.symm
  have hj : IsEmbedding j := IsEmbedding.inclusion _
  refine ⟨f,(continuous_id.prodMap hj.continuous).comp E.symm.continuous,
    (IsEmbedding.id.prodMap hj).injective.comp E.symm.injective,?_,?_,?_⟩
  · intro z
    constructor
    · rintro ⟨x,rfl⟩
      exact (E.symm x).2.property.2
    intro hz
    let x : Rim k (q+1) × angle r := (z.1,⟨z.2.val,z.2.property.1,hz⟩)
    exact ⟨E x,by rw [show f (E x) = Prod.map id j (E.symm (E x)) from rfl,
      E.symm_apply_apply]; rfl⟩
  · intro z t
    change Prod.map id j (E.symm (E (z,t))) = _
    rw [E.symm_apply_apply]
    rfl
  let K := {x : Rim k (q+1) × angle r | ‖x.2.val‖ ≤ s}
  have hc : IsCompact K := by
    have hs : angle r ⊆ angle S.glue.rounding.radius :=
      fun _ hx => ⟨square_mono hr hx.1,hx.2⟩
    let i := Prod.map (id : Rim k (q+1) → _) (Set.inclusion hs)
    have hi : IsEmbedding i := IsEmbedding.id.prodMap (IsEmbedding.inclusion _)
    rw [hi.isCompact_iff]
    have heq : i '' K = {x : Rim k (q+1) × angle S.glue.rounding.radius | ‖x.2.val‖ ≤ s} := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩; exact hy
      intro hx
      have ht : ‖x.2.val‖ < r := lt_of_le_of_lt hx he
      rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_lt_iff] at ht
      exact ⟨(x.1,⟨x.2.val,ht,x.2.property.2⟩),hx,rfl⟩
    rw [heq]
    exact compact_square S.glue.rounding (he.trans_le hr)
  refine ⟨E '' K,hc.image E.continuous,fun z hz => ?_⟩
  obtain ⟨x,rfl⟩ := E.surjective z
  have hn : x.2.val ∉ square (s) := by
    intro h
    apply hz
    refine ⟨x,?_,rfl⟩
    change ‖x.2.val‖ ≤ _
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le h.1.le h.2.le
  change Prod.map id j (E.symm (E x)) = _
  rw [E.symm_apply_apply]
  exact Prod.ext rfl (Subtype.ext (hm _ hn).symm)


lemma unsmooth_chart (S : Step C.outgoing D.outgoing a) (p : Prepared S.endMap N) {B : PlaneChart p} {w : B.WidthChoice} (G : UnionSpace w.transition) (c₀ : Collared C)
    (h : Room w r) (he : 4*e.val < r) (hs : s < r)
    (m : angle r ≃ₜ rounded p.r e r) (hm : ∀ x, x.val ∉ square s → (m x).val = x.val)
    (hr : r ≤ S.glue.rounding.radius) :
    ∃ F : region G e ≃ₜ bare S p G c₀,
      (∀ z : region G e, z ∉ range (modelTube G h) → ∀ᶠ y in 𝓝 z, (F y).val = y.val) ∧
      ∀ z t, (F (modelTube G h (decode p h.small (z,m t)))).val =
        (modelTube G h (decode p h.small (z,Set.inclusion (angle_sub p.r e r) t))).val := by
  obtain ⟨f,cf,hf,im,eq,K,hK,fix⟩ := squeeze_with S p.r m hm hs hr
  let E := tubeEquiv p e h.small
  let i := modelTube G h ∘ E.symm
  have hi : IsOpenEmbedding i := (modelTube_open G h).comp E.symm.isOpenEmbedding
  obtain ⟨g,hg,onChart,off⟩ := insert_chart hi cf hf hK fix
  have ir : range i = range (modelTube (e := e) G h) := E.symm.surjective.range_comp _
  rw [ir] at off
  have bare_iff (x : Param k q p.r e r) : (i x).val ∈ bare S p G c₀ ↔ x ∈ range f := by
    change G.chart ⟨(decode p h.small x).val,_⟩ ∈ bare S p G c₀ ↔ _
    rw [bare_chart,im]
    change (0 ≤ (normals ((cutoff p.r).put p.axes (coords x))).1 ∨
      0 ≤ (normals ((cutoff p.r).put p.axes (coords x))).2) ↔ _
    rw [((cutoff p.r).put_facts p.axes (valid_coords h.small x)).2.2.1]
    rfl
  have cover : region G e = bare S p G c₀ ∪ range (Subtype.val ∘ modelTube (e := e) G h) :=
    region_cover S p G c₀ h (by linarith [e.property])
  have rg : range (Subtype.val ∘ g) = bare S p G c₀ := by
    ext z
    constructor
    · rintro ⟨y,rfl⟩
      by_cases hy : y ∈ range i
      · obtain ⟨x,rfl⟩ := hy
        rw [Function.comp_apply,onChart]
        exact (bare_iff _).mpr (mem_range_self _)
      rw [ir] at hy
      rw [Function.comp_apply,off y hy]
      have hm := (Set.ext_iff.mp cover y.val).mp y.property
      exact hm.resolve_right (by rintro ⟨t,ht⟩; exact hy ⟨t,Subtype.ext ht⟩)
    intro hz
    let y : region G e := ⟨z,by rw [cover]; exact .inl hz⟩
    by_cases hy : y ∈ range i
    · obtain ⟨x,hx⟩ := hy
      have he' : (i x).val = z := congrArg Subtype.val hx
      obtain ⟨a,rfl⟩ := (bare_iff x).mp (he' ▸ hz)
      exact ⟨i a,by rw [Function.comp_apply,onChart,he']⟩
    rw [ir] at hy
    exact ⟨y,congrArg Subtype.val (off y hy)⟩
  let H := (IsEmbedding.subtypeVal.comp hg.isEmbedding).toHomeomorph
  have := G.haus
  have idle (z : region G e) (hz : z ∉ range (modelTube G h)) :
      ∀ᶠ y in 𝓝 z, (g y).val = y.val := by
    have hn : z ∈ (i '' K)ᶜ := fun u => hz (ir ▸ image_subset_range _ _ u)
    filter_upwards [(hK.image hi.continuous).isClosed.isOpen_compl.eventually_mem hn] with y hy
    by_cases hy' : y ∈ range i
    · obtain ⟨x,rfl⟩ := hy'
      rw [onChart,fix x (fun a => hy ⟨_,a,rfl⟩)]
    exact congrArg Subtype.val (off _ (ir ▸ hy'))
  refine ⟨H.trans (Homeomorph.setCongr rg),idle,?_⟩
  intro z t
  change (g (i (z,m t))).val = _
  rw [onChart,eq]
  rfl





def rawModel (G : UnionSpace w.transition) (p' : Room w r)
    (z : Rim k (q+1)) (t : angle r) :=
  (modelTube G p' (decode p p'.small (z,Set.inclusion (angle_sub p.r e r) t))).val

lemma align_region (G : UnionSpace w.transition) (c : Collared C)
    (h : Room w r) (he : 4*e.val < r) (hs : s < r) (hr : r ≤ D₀)
    (J : Pushout C.W D.W (C.outgoing.map ∘ a.a))
    (fix : ∀ x, J.old =ᶠ[𝓝 (C.incoming.map x)] S.glue.old)
    (sm : ∀ x ∈ Deep.outside c, matchesAt (charts C.W.smooth) (charts D.W.smooth) J.old x)
    (F : bare S p G c ≃ₜ collarBlock c J)
    (left : ∀ t ht, (F ⟨inward G c.right t,ht⟩).val = J.old (c.right.j t))
    (right : ∀ v hv, (F ⟨handleIn S p G v,hv⟩).val = J.block v)
    (glue : ∀ z t hz, (F ⟨rawModel (e:=e) G h z t,hz⟩).val = T.T.chart (z,T.h (enlargeA hr t))) :
    ∃ R : Relative S p G c e, R.push = J ∧
      (∀ t, inward G c.right t ∉ range (Subtype.val ∘ modelTube (e:=e) G h) →
        R.put ∘ inward G c.right =ᶠ[𝓝 t] J.old ∘ c.right.j) ∧
      (∀ t, handleIn S p G t ∉ range (Subtype.val ∘ modelTube (e:=e) G h) →
        R.put ∘ handleIn S p G =ᶠ[𝓝 t] J.block) ∧
      (∀ x : tube p e r, R.put (modelTube G h x).val = actualTube (p:=p) T.T h.small hr x) := by
  obtain ⟨m,hm,hm'⟩ := restrict_squeeze (p:=p) T he hs hr
  obtain ⟨H,hoff,hon⟩ := unsmooth_chart S p G c h he hs m hm hr
  have hF (t : CollarDom c.right) (ht : inward G c.right t ∈ region G e)
      (hd : c.right.width/2 < t.2.val) :
      (F (H ⟨inward G c.right t,ht⟩)).val = J.old (c.right.j t) := by
    let z : region G e := ⟨inward G c.right t,ht⟩
    have hz : z ∉ range (modelTube G h) := by
      rintro ⟨x,hx⟩
      exact deep_disjoint S p G c h x t hd (congrArg Subtype.val hx.symm)
    have eq : H z = ⟨inward G c.right t,.inl (mem_range_self _)⟩ :=
      Subtype.ext (hoff z hz).self_of_nhds
    exact (congrArg (fun y => (F y).val) eq).trans (left _ _)
  obtain ⟨R,hJ,hR⟩ := relative_of_equiv S p G c J fix sm (H.trans F) hF
  have inc : bare S p G c ⊆ region G e := by
    rw [region_cover S p G c h (by linarith [e.property])]
    exact subset_union_left
  have idle {Z : Type u} [TopologicalSpace Z] {j : Z → G.Z} (hc : Continuous j)
      (hj : ∀ z, j z ∈ bare S p G c) (z : Z)
      (hz : j z ∉ range (Subtype.val ∘ modelTube (e:=e) G h)) :
      ∀ᶠ y in 𝓝 z, R.put (j y) = (F ⟨j y,hj y⟩).val := by
    let f : Z → region G e := fun z => ⟨j z,inc (hj z)⟩
    have hv : f z ∉ range (modelTube G h) :=
      by rintro ⟨x,hx⟩;exact hz ⟨x,congrArg Subtype.val hx⟩
    have cf : Continuous f := hc.subtype_mk _
    filter_upwards [cf.continuousAt.eventually (hoff (f z) hv)] with y hy
    have h' : H (f y) = ⟨j y,hj y⟩ := Subtype.ext hy
    exact (hR (f y)).trans (congrArg (fun y => (F y).val) h')
  have idleHandle {Z : Type} [TopologicalSpace Z] {j : Z → G.Z} (hc : Continuous j)
      (hj : ∀ z, j z ∈ bare S p G c) (z : Z)
      (hz : j z ∉ range (Subtype.val ∘ modelTube (e:=e) G h)) :
      ∀ᶠ y in 𝓝 z, R.put (j y) = (F ⟨j y,hj y⟩).val := by
    let f : Z → region G e := fun z => ⟨j z,inc (hj z)⟩
    have hv : f z ∉ range (modelTube G h) :=
      by rintro ⟨x,hx⟩;exact hz ⟨x,congrArg Subtype.val hx⟩
    have cf : Continuous f := hc.subtype_mk _
    filter_upwards [cf.continuousAt.eventually (hoff (f z) hv)] with y hy
    have h' : H (f y) = ⟨j y,hj y⟩ := Subtype.ext hy
    exact (hR (f y)).trans (congrArg (fun y => (F y).val) h')
  refine ⟨R,hJ,?_,?_,?_⟩
  · intro t ht
    exact (idle (lower_closed S p G c).continuous (fun _ => .inl (mem_range_self _)) t ht).mono
      fun y hy => hy.trans (left _ _)
  · intro t ht
    exact (idleHandle (handle_closed S p G).continuous (fun _ => .inr (mem_range_self _)) t ht).mono
      fun y hy => hy.trans (right _ _)
  intro x
  let a := tubeEquiv p e h.small
  obtain ⟨⟨z,t⟩,hx⟩ := a.symm.surjective x
  obtain ⟨y,rfl⟩ := m.surjective t
  subst x
  refine (hR (modelTube G h (a.symm (z,m y)))).trans ?_
  have hh : (H (modelTube G h (a.symm (z,m y)))).val = rawModel (e:=e) G h z y := hon z y
  have hy := (H (modelTube G h (a.symm (z,m y)))).property
  rw [hh] at hy
  have eq : H (modelTube G h (a.symm (z,m y))) = ⟨_,hy⟩ := Subtype.ext hh
  refine (congrArg (fun v => (F v).val) eq).trans
    ((glue z y hy).trans ?_)
  rw [hm']
  change T.T.chart (z, Set.inclusion (rounded_mono hr) (m y)) = T.T.chart (enlarge hr (a (a.symm (z,m y))))
  rw [a.apply_symm_apply]
  rfl



def Aligned (J : Pushout C.W D.W (C.outgoing.map ∘ a.a))
    (G : UnionSpace w.transition) (c : Collared C) (h : Room w r)
    (e : Width) (hr : r ≤ D₀) : Prop :=
  (∀ v z t, inward G c.right v = rawModel (e:=e) G h z t →
    J.old (c.right.j v) = raw S.glue.rounding (z,enlargeA hr t)) ∧
  (∀ v z t, handleIn S p G v = rawModel (e:=e) G h z t →
    J.block v = raw S.glue.rounding (z,enlargeA hr t))

lemma raw_bare (c : Collared C) (h : Room w r) (z : Rim k (q+1)) (t : angle r) :
    rawModel (e:=e) G h z t ∈ bare S p G c := by
  unfold rawModel modelTube
  rw [bare_chart]
  let v : Param k q p.r e r := (z,Set.inclusion (angle_sub p.r e r) t)
  change 0 ≤ (normals ((cutoff p.r).put p.axes (coords v))).1 ∨
    0 ≤ (normals ((cutoff p.r).put p.axes (coords v))).2
  rw [((cutoff p.r).put_facts p.axes (valid_coords h.small v)).2.2.1]
  exact t.property.2

lemma aligned_value (G : UnionSpace w.transition) (c : Collared C)
    (h : Room w r) (hr : r ≤ D₀)
    (J : Pushout C.W D.W (C.outgoing.map ∘ a.a))
    (al : Aligned (S:=S) J G c h e hr)
    (F : bare S p G c ≃ₜ collarBlock c J)
    (left : ∀ t ht, (F ⟨inward G c.right t,ht⟩).val = J.old (c.right.j t))
    (right : ∀ v hv, (F ⟨handleIn S p G v,hv⟩).val = J.block v)
    (z : Rim k (q+1)) (t : angle r) :
    (F ⟨rawModel (e:=e) G h z t,raw_bare c h z t⟩).val =
      raw S.glue.rounding (z,enlargeA hr t) := by
  rcases raw_bare (e:=e) (G:=G) c h z t with ⟨v,hv⟩|⟨v,hv⟩
  · have hm : inward G c.right v ∈ bare S p G c := .inl (mem_range_self _)
    have h₁ : (⟨_,hm⟩ : bare S p G c) = ⟨_,raw_bare (G:=G) (e:=e) c h z t⟩ := Subtype.ext hv
    exact (congrArg (fun x => (F x).val) h₁.symm).trans ((left v hm).trans (al.1 v z t hv))
  have hm : handleIn S p G v ∈ bare S p G c := .inr (mem_range_self _)
  have h₁ : (⟨_,hm⟩ : bare S p G c) = ⟨_,raw_bare (G:=G) (e:=e) c h z t⟩ := Subtype.ext hv
  exact (congrArg (fun x => (F x).val) h₁.symm).trans ((right v hm).trans (al.2 v z t hv))

lemma away_inner (G : UnionSpace w.transition) (c : Collared C)
    (h : Room w r) (hs : s < r) (hr : r ≤ D₀)
    (J : Pushout C.W D.W (C.outgoing.map ∘ a.a))
    (al : Aligned (S:=S) J G c h e hr)
    (F : bare S p G c ≃ₜ collarBlock c J)
    (left : ∀ t ht, (F ⟨inward G c.right t,ht⟩).val = J.old (c.right.j t))
    (right : ∀ v hv, (F ⟨handleIn S p G v,hv⟩).val = J.block v)
    (x : bare S p G c) (hx : x.val ∉ range (Subtype.val ∘ modelTube (e:=e) G h)) :
    (F x).val ∉ StepCompare.inner S.glue.rounding s := by
  rintro ⟨⟨z,u⟩,hu,he⟩
  have hm : u.val ∈ square r := ⟨hu.1.trans_lt hs,hu.2.trans_lt hs⟩
  let t : angle r := ⟨u.val,hm,u.property.2⟩
  let y : bare S p G c := ⟨rawModel (e:=e) G h z t,raw_bare c h z t⟩
  have hy : (F y).val = (F x).val :=
    (aligned_value G c h hr J al F left right z t).trans he
  have hy' : y = x := F.injective (Subtype.ext hy)
  exact hx ⟨decode p h.small (z,Set.inclusion (angle_sub p.r e r) t),congrArg Subtype.val hy'⟩

lemma modify_comparison (G : UnionSpace w.transition) (c : Collared C) (h : Room w r)
    (he : 4*e.val < r) (hs : s < r) (hr : r ≤ D₀)
    (J : Pushout C.W D.W (C.outgoing.map ∘ a.a))
    (al : Aligned (S:=S) J G c h e hr)
    (fix : ∀ x, T.E ∘ J.old =ᶠ[𝓝 (C.incoming.map x)] S.glue.old)
    (sm : ∀ x ∈ Deep.outside c, matchesAt (charts C.W.smooth) (charts D.W.smooth) (T.E ∘ J.old) x)
    (hfoot : ∀ v : Wall k (q+1), let x := block p.axes (v.1.val,v.2.val)
      ∃ y : B.U, y.val = (x.1,x.2.2) ∧ B.put y = a.a v) :
    ∃ R : Relative S p G c e, R.push = transportPush J T.E ∧
      (∀ t, inward G c.right t ∉ range (Subtype.val ∘ modelTube (e:=e) G h) →
        R.put ∘ inward G c.right =ᶠ[𝓝 t] T.E ∘ J.old ∘ c.right.j) ∧
      (∀ t, handleIn S p G t ∉ range (Subtype.val ∘ modelTube (e:=e) G h) →
        R.put ∘ handleIn S p G =ᶠ[𝓝 t] T.E ∘ J.block) ∧
      (∀ x : tube p e r, R.put (modelTube G h x).val = actualTube (p:=p) T.T h.small hr x) := by
  obtain ⟨F,left,right⟩ := bare_equiv S p G c (transportPush J T.E) hfoot
  refine align_region (p:=p) T G c h he hs hr _ fix sm F left right ?_
  intro z t hz
  rcases raw_bare (e:=e) (G:=G) c h z t with ⟨v,hv⟩|⟨v,hv⟩
  · have hm : inward G c.right v ∈ bare S p G c := .inl (mem_range_self _)
    have h₁ : (⟨_,hm⟩ : bare S p G c) = ⟨_,hz⟩ := Subtype.ext hv
    rw [← h₁,left]
    exact (congrArg T.E (al.1 v z t hv)).trans (T.eq z _)
  have hm : handleIn S p G v ∈ bare S p G c := .inr (mem_range_self _)
  have h₁ : (⟨_,hm⟩ : bare S p G c) = ⟨_,hz⟩ := Subtype.ext hv
  rw [← h₁,right]
  exact (congrArg T.E (al.2 v z t hv)).trans (T.eq z _)



structure Ready (R : Relative S p G c e) (r : ℝ) (h : Room w r) : Prop where
  left : ∀ t : CollarDom c.right, inward G c.right t ∉ range (Subtype.val ∘ modelTube (e:=e) G h) →
    matchesAt (fun s f z => charts C.W.smooth s (c.right.j ∘ f) z) (charts D.W.smooth)
      (R.put ∘ inward G c.right) t
  right : ∀ t : Handle k (q+1), handleIn S p G t ∉ range (Subtype.val ∘ modelTube (e:=e) G h) →
    matchesAt (handlePlots k (q+1)) (charts D.W.smooth) (R.put ∘ handleIn S p G) t
  rim : ∀ t : tube p e r, matchesAt (ambient Subtype.val) (charts D.W.smooth)
    (R.put ∘ Subtype.val ∘ modelTube G h) t

lemma compare_tuned (G : UnionSpace w.transition) (c : Collared C) (h : Room w r)
    (he : 4*e.val < r) (hs : s < r) (hr : r ≤ D₀)
    (J : Pushout C.W D.W (C.outgoing.map ∘ a.a))
    (al : Aligned (S:=S) J G c h e hr)
    (fix : ∀ x, T.E ∘ J.old =ᶠ[𝓝 (C.incoming.map x)] S.glue.old)
    (sm : ∀ x ∈ Deep.outside c, matchesAt (charts C.W.smooth) (charts D.W.smooth) (T.E ∘ J.old) x)
    (hfoot : ∀ v : Wall k (q+1), let x := block p.axes (v.1.val,v.2.val)
      ∃ y : B.U, y.val = (x.1,x.2.2) ∧ B.put y = a.a v)
    (h₁ : ∀ x, matchesAt (charts C.W.smooth) (StepCompare.sectorPlots S.glue.rounding id) J.old x)
    (h₂ : ∀ x, matchesAt (handlePlots k (q+1)) (StepCompare.sectorPlots S.glue.rounding id) J.block x) :
    ∃ R : Relative S p G c e, R.push = transportPush J T.E ∧ Ready R r h ∧
      (∀ t, inward G c.right t ∉ range (Subtype.val ∘ modelTube (e:=e) G h) →
        R.put (inward G c.right t) = T.E (J.old (c.right.j t))) ∧
      (∀ t, handleIn S p G t ∉ range (Subtype.val ∘ modelTube (e:=e) G h) →
        R.put (handleIn S p G t) = T.E (J.block t)) ∧
      (∀ x : tube p e r, R.put (modelTube G h x).val = actualTube (p:=p) T.T h.small hr x) := by
  obtain ⟨R,hJ,hl,hb,ht⟩ := modify_comparison (p:=p) T G c h he hs hr J al fix sm hfoot
  obtain ⟨F,l,b'⟩ := bare_equiv S p G c J hfoot
  refine ⟨R,hJ,⟨?_,?_,?_⟩,fun t h => (hl t h).self_of_nhds,fun t h => (hb t h).self_of_nhds,ht⟩
  · intro t ho m U f z hz
    have ha := away_inner G c h hs hr J al F l b' ⟨_,.inl (mem_range_self t)⟩ ho
    have ha : J.old (c.right.j t) ∉ StepCompare.inner S.glue.rounding s := by
      rw [← l t (.inl (mem_range_self t))];exact ha
    have hw := (h₁ (c.right.j t) m U (c.right.j ∘ f) z (congrArg c.right.j hz)).trans
      (T.smooth _ ha m U (J.old ∘ c.right.j ∘ f) z (congrArg (J.old ∘ c.right.j) hz))
    have hc (h₀ : ContinuousAt f z) :
        (R.put ∘ inward G c.right) ∘ f =ᶠ[𝓝 z] T.E ∘ J.old ∘ c.right.j ∘ f :=
      (show Tendsto f (𝓝 z) (𝓝 t) by rw [←hz];exact h₀).eventually (hl t ho)
    constructor
    · intro hx
      have h₀ := c.right.product.1.isEmbedding.isInducing.continuousAt_iff.mpr hx.1
      exact (DGlue.chartsCongr _ (hc h₀).symm).mp (hw.mp hx)
    intro hx
    have hr' : ∀ x, inward G c.right x ∈ region G e := by
      intro x
      rw [region_cover S p G c h (by linarith [e.property])]
      exact .inl (.inl (mem_range_self _))
    let u : U → region G e := fun z => ⟨_,hr' (f z)⟩
    have hu : ContinuousAt u z := R.emb.isInducing.continuousAt_iff.mpr hx.1
    have h₀ : ContinuousAt f z := (lower_closed S p G c).isEmbedding.isInducing.continuousAt_iff.mpr
      (continuous_subtype_val.continuousAt.comp hu)
    exact hw.mpr ((DGlue.chartsCongr _ (hc h₀)).mp hx)
  · intro t ho m U f z hz
    have ha := away_inner G c h hs hr J al F l b' ⟨_,.inr (mem_range_self t)⟩ ho
    have ha : J.block t ∉ StepCompare.inner S.glue.rounding s := by
      rw [← b' t (.inr (mem_range_self t))];exact ha
    have hw := (h₂ t m U f z hz).trans
      (T.smooth _ ha m U (J.block ∘ f) z (congrArg J.block hz))
    have hc (h₀ : ContinuousAt f z) :
        (R.put ∘ handleIn S p G) ∘ f =ᶠ[𝓝 z] T.E ∘ J.block ∘ f :=
      (show Tendsto f (𝓝 z) (𝓝 t) by rw [←hz];exact h₀).eventually (hb t ho)
    constructor
    · intro hx
      have h₀ := (StepCompare.handle_local k (q+1)).cont hx
      exact (DGlue.chartsCongr _ (hc h₀).symm).mp (hw.mp hx)
    intro hx
    have hr' : ∀ x, handleIn S p G x ∈ region G e := by
      intro x
      rw [region_cover S p G c h (by linarith [e.property])]
      exact .inl (.inr (mem_range_self _))
    let u : U → region G e := fun z => ⟨_,hr' (f z)⟩
    have hu : ContinuousAt u z := R.emb.isInducing.continuousAt_iff.mpr hx.1
    have h₀ : ContinuousAt f z := (handle_closed S p G).isEmbedding.isInducing.continuousAt_iff.mpr
      (continuous_subtype_val.continuousAt.comp hu)
    exact hw.mpr ((DGlue.chartsCongr _ (hc h₀)).mp hx)
  intro t
  rw [show R.put ∘ Subtype.val ∘ modelTube (e:=e) G h = actualTube (p:=p) T.T h.small hr
    from funext ht]
  exact (actual_product T.T h.small hr).2 t

end RegionCorrection


















end Repair
end JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam
