import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCancelUpperBody
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.RegularDomains
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STraceAtlas
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCancelField
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STraceLocal
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SRadialBall

noncomputable section
namespace JointTopology.Cancellation.SignedModel
open HandleData SurgeryData FramedFilling Set Topology
open CancelData (Point H Q Y B)
universe u
variable {d k q : ℕ} [NeZero k] [NeZero q] {A L M : Closed.{u} d}
    {C : Cobordism A L} {D : Cobordism A M} {a : Framing L k (q+1)}
    {N : Framing M (k+1) q} {S : Step C.outgoing D.outgoing a}
    {p : Prepared S.endMap N} (m : SignedModel S p)
open FlowCollar CollarExit TopologicalSpace
open private join closedRel separated from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DGlue
open private countableUnion from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STraceLocal
private def coord (x : m.Z) := m.atlas.decode (m.atlas.e m.i x).val
lemma closed_first : IsClosed m.D₁ := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  let i := if m.atlas.main x then m.i else x
  have hi : x ∈ (m.atlas.e i).source := by
    dsimp [i]
    split
    · next h => rw [m.atlas.same m.i x m.main h]; exact m.atlas.covers x
    · exact m.atlas.covers x
  have c : ContinuousAt (fun z => m.atlas.decode (m.atlas.e i z).val) x :=
    m.atlas.decode.continuous.continuousAt.comp
      (continuous_subtype_val.continuousAt.comp ((m.atlas.e i).continuousAt hi))
  by_cases hm : m.atlas.main x = true
  · have e : i = m.i := ite_eq_left hm
    rw [e] at hi c
    have hc : Continuous (@H k q _ _ p.r p.w) :=
      (Radial.smoothLevel (k := k) (q := q) p.r p.w).continuous.comp
        (show Continuous (fun a : Point k q => (a.2.2,a.1,a.2.1)) by fun_prop)
    have h : H p.r p.w (m.coord x) < 0 :=
      lt_of_not_ge fun h => hx ((m.first x hi).mpr h)
    have ht : ContinuousAt (H p.r p.w ∘ m.coord) x := hc.continuousAt.comp c
    filter_upwards [(m.atlas.e m.i).open_source.mem_nhds hi,ht.eventually (gt_mem_nhds h)]
      with z hz ht'
    exact fun h' => ht'.not_ge ((m.first z hz).mp h')
  · have hf : m.atlas.main i = false := by simp [i,hm]
    have hp : 0 < (m.atlas.decode (m.atlas.e i x).val).2.1 := by
      rw [← m.atlas.height i x hi]
      exact lt_of_not_ge fun h => hx ((m.flat i x hi hf).mpr h)
    filter_upwards [(m.atlas.e i).open_source.mem_nhds hi,c.snd.fst.eventually (lt_mem_nhds hp)]
      with z hz ht
    exact fun h => ht.not_ge ((m.atlas.height i z hz) ▸ (m.flat i z hz hf).mp h)


lemma split_second (z : m.Z) (hz : z ∈ m.D₂) :
    z ∈ m.D₁ ∨ z ∈ added m.D₂ m.h := by
  rcases le_total 0 (m.h z) with h | h
  · exact .inr ⟨hz,h⟩
  · have t : z ∈ below m.D₁ m.h := m.below_eq.symm ▸ (show z ∈ below m.D₂ m.h from ⟨hz,h⟩)
    exact .inl t.1

structure UnionSpace (m : SignedModel S p) where
  Y : Type u
  [top : TopologicalSpace Y]
  [sep : T2Space Y]
  [count : SecondCountableTopology Y]
  [compact : CompactSpace Y]
  old : D.W.X → Y
  extra : added m.D₂ m.h → Y
  left : IsEmbedding old
  right : IsEmbedding extra
  meet : ∀ x z, old x = extra z ↔ z.val ∈ m.D₁ ∧ m.R₁.upper.put z.val = x
  quotient : IsQuotientMap (Sum.elim old extra)

attribute [instance] UnionSpace.top UnionSpace.sep UnionSpace.count UnionSpace.compact

theorem unionSpace : Nonempty (UnionSpace m) := by
  have := D.compact
  have := D.W.smooth.topologicalManifold.hausdorff
  have := D.W.smooth.topologicalManifold.secondCountable
  have := m.S₀.topologicalManifold.hausdorff
  have := m.S₀.topologicalManifold.secondCountable
  have := isCompact_iff_compactSpace.mp m.compact
  let K := added m.D₂ m.h ∩ m.D₁
  have : CompactSpace K := isCompact_iff_compactSpace.mp (m.compact.inter_right m.closed_first)
  let f : K → D.W.X := fun z => m.R₁.upper.put z.val
  let g : K → added m.D₂ m.h := fun z => ⟨z.val,z.property.1⟩
  have cf : Continuous f := continuousOn_iff_continuous_domRestrict.mp
    (m.R₁.upper.cont.mono inter_subset_right)
  have cg : Continuous g := continuous_subtype_val.subtype_mk _
  have hf : Function.Injective f := fun z w h =>
    Subtype.ext (m.R₁.upper.inj z.property.2 w.property.2 h)
  have hg : Function.Injective g := fun _ _ h => Subtype.ext (congrArg (Subtype.val : added m.D₂ m.h → m.Z) h)
  let s := join f g hf hg
  let π := Quotient.mk s
  have hπ : IsQuotientMap π := isQuotientMap_quotient_mk'
  have hc : IsClosed {p : (D.W.X ⊕ added m.D₂ m.h) × (D.W.X ⊕ added m.D₂ m.h) |
      π p.1 = π p.2} := by
    convert closedRel f g cf cg using 1
    ext p
    exact Quotient.eq
  have sep := separated hπ hc
  let i := π ∘ Sum.inl
  let j := π ∘ Sum.inr
  have hi : IsEmbedding i := (hπ.continuous.comp continuous_inl |>.isClosedEmbedding
    (fun _ _ h => Quotient.exact h)).toIsEmbedding
  have hj : IsEmbedding j := (hπ.continuous.comp continuous_inr |>.isClosedEmbedding
    (fun _ _ h => Quotient.exact h)).toIsEmbedding
  have eq : Sum.elim i j = π := by funext x; cases x <;> rfl
  have hq : IsQuotientMap (Sum.elim i j) := eq.symm ▸ hπ
  refine ⟨{ Y := Quotient s, top := inferInstance, sep := sep, count := countableUnion hi hj hq.surjective,
            compact := inferInstance, old := i, extra := j, left := hi, right := hj, meet := ?_, quotient := hq }⟩
  intro x z
  change π (.inl x) = π (.inr z) ↔ _
  rw [Quotient.eq]
  change (∃ w, f w = x ∧ g w = z) ↔ _
  constructor
  · rintro ⟨w,rfl,rfl⟩
    exact ⟨w.property.2,rfl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨⟨z.val,z.property,h⟩,rfl,rfl⟩

variable (J : UnionSpace m)

def unionPut := Function.extend (Subtype.val : added m.D₂ m.h → m.Z) J.extra (J.old ∘ m.R₁.upper.put)

lemma union_block (v : added m.D₂ m.h) : m.unionPut J (v.val) = J.extra v :=
  Subtype.val_injective.extend_apply _ _ _

lemma union_first (x : m.Z) (hx : x ∈ m.D₁) :
    m.unionPut J x = J.old (m.R₁.upper.put x) := by
  by_cases h : x ∈ range (Subtype.val : added m.D₂ m.h → m.Z)
  · obtain ⟨v,rfl⟩ := h
    rw [m.union_block]
    exact ((J.meet _ v).mpr ⟨hx,rfl⟩).symm
  exact Function.extend_apply' _ _ _ h

lemma union_cont : ContinuousOn (m.unionPut J) m.D₂ := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply continuous_iff_isClosed.mpr
  intro s hs
  have e : m.D₂.domRestrict (m.unionPut J) ⁻¹' s =
      (Subtype.val : m.D₂ → m.Z) ⁻¹'
        ((m.D₁ ∩ (J.old ∘ m.R₁.upper.put) ⁻¹' s) ∪ (Subtype.val : added m.D₂ m.h → m.Z) '' (J.extra ⁻¹' s)) := by
    ext z
    change m.unionPut J z.val ∈ s ↔ _ ∨ _
    constructor
    · intro h
      rcases m.split_second _ z.property with hz | ha

      · rw [m.union_first J _ hz] at h
        exact .inl ⟨hz,h⟩
      · rw [m.union_block J ⟨z,ha⟩] at h
        exact .inr ⟨⟨z,ha⟩,h,rfl⟩
    · rintro (⟨hz,h⟩|⟨v,h,hv⟩)
      · rw [m.union_first J _ hz]
        exact h
      · rw [← hv,m.union_block]
        exact h
  rw [e]
  obtain ⟨u,hu,he⟩ := continuousOn_iff_isClosed.mp
    (J.left.continuous.comp_continuousOn m.R₁.upper.cont) s hs
  rw [inter_comm m.D₁,he]
  have := m.S₀.topologicalManifold.hausdorff
  exact ((hu.inter m.closed_first).union (m.compact.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _
    (hs.preimage J.right.continuous))).preimage continuous_subtype_val

lemma union_old_iff {z : m.Z} (hz : z ∈ m.D₂) (x : D.W.X) :
    m.unionPut J z = J.old x ↔ z ∈ m.D₁ ∧ m.R₁.upper.put z = x := by
  constructor
  · intro h
    rcases m.split_second _ hz with h₁ | ha
    · rw [m.union_first J _ h₁] at h
      exact ⟨h₁,J.left.injective h⟩
    · rw [m.union_block J ⟨z,ha⟩] at h
      exact (J.meet _ _).mp h.symm
  · rintro ⟨h₁,rfl⟩
    exact m.union_first J _ h₁

lemma union_block_iff {z : m.Z} (hz : z ∈ m.D₂) (v : added m.D₂ m.h) :
    m.unionPut J z = J.extra v ↔ z = v.val := by
  constructor
  · intro h
    rcases m.split_second _ hz with h₁ | ha
    · rw [m.union_first J _ h₁] at h
      obtain ⟨hu,he⟩ := (J.meet _ _).mp h
      exact (m.R₁.upper.inj hu h₁ he).symm
    · rw [m.union_block J ⟨z,ha⟩] at h
      exact congrArg (Subtype.val : added m.D₂ m.h → m.Z) (J.right.injective h)
  · rintro rfl
    exact m.union_block J v

lemma union_open : IsOpenEmbedding (m.D₂.domRestrict (m.unionPut J)) := by
  refine .of_continuous_injective_isOpenMap
    (continuousOn_iff_continuous_domRestrict.mp (m.union_cont J)) ?_ ?_
  · intro z w h
    change m.unionPut J z.val = m.unionPut J w.val at h
    apply Subtype.ext
    rcases m.split_second _ w.property with hw | ha
    · rw [m.union_first J _ hw] at h
      have r := (m.union_old_iff J z.property _).mp h
      exact m.R₁.upper.inj r.1 hw r.2
    · rw [m.union_block J ⟨w,ha⟩] at h
      exact (m.union_block_iff J z.property _).mp h
  · intro s hs
    rw [← J.quotient.isCoinducing.isOpen_preimage,isOpen_sum_iff]
    let f := m.D₂.domRestrict (m.unionPut J)
    change IsOpen (J.old ⁻¹' (f '' s)) ∧ IsOpen (J.extra ⁻¹' (f '' s))
    let l : m.D₁ → m.D₂ := fun z => ⟨z.val,m.sub z.property⟩
    let r : added m.D₂ m.h → m.D₂ := fun v => ⟨v.val,v.property.1⟩
    have hl : J.old ⁻¹' (f '' s) = m.D₁.domRestrict m.R₁.upper.put '' (l ⁻¹' s) := by
      ext x
      constructor
      · rintro ⟨z,hz,e⟩
        have t := (m.union_old_iff J z.property x).mp e
        exact ⟨⟨_,t.1⟩,hz,t.2⟩
      · rintro ⟨z,hz,rfl⟩
        exact ⟨l z,hz,m.union_first J z.val z.property⟩
    have hr : J.extra ⁻¹' (f '' s) = r ⁻¹' s := by
      ext v
      constructor
      · rintro ⟨z,hz,e⟩
        have t : z = r v := Subtype.ext ((m.union_block_iff J z.property v).mp e)
        exact show r v ∈ s from t ▸ hz
      · exact fun h => ⟨r v,h,m.union_block J v⟩
    rw [hl,hr]
    exact ⟨m.embedding.isOpenMap _ (hs.preimage (show Continuous l from
      continuous_subtype_val.subtype_mk _)),hs.preimage (continuous_subtype_val.subtype_mk _)⟩


lemma union_cover (y : J.Y) : y ∈ range J.old ∨ y ∈ m.unionPut J '' (m.D₂ \ m.D₁) := by
  obtain ⟨x|z,rfl⟩ := J.quotient.surjective y
  · exact .inl ⟨x,rfl⟩
  · by_cases hz : z.val ∈ m.D₁
    · exact .inl ⟨_,(J.meet _ z).mpr ⟨hz,rfl⟩⟩
    · exact .inr ⟨_,⟨z.property.1,hz⟩,m.union_block J z⟩

lemma old_open : IsOpen (J.old '' (range D.outgoing.map)ᶜ) := by
  have := D.W.smooth.topologicalManifold.hausdorff
  have := M.closed.1
  have ho : IsOpen (range D.outgoing.map)ᶜ :=
    (isCompact_range (continuous_subtype_val.comp (continuous_iff_continuousAt.mpr fun x => (D.outgoing.embedding.1 x).1))).isClosed.isOpen_compl
  rw [← J.quotient.isCoinducing.isOpen_preimage,isOpen_sum_iff]
  change IsOpen (J.old ⁻¹' (J.old '' _)) ∧ IsOpen (J.extra ⁻¹' (J.old '' _))
  rw [preimage_image_eq _ J.left.injective]
  refine ⟨ho,?_⟩
  have e : J.extra ⁻¹' (J.old '' (range D.outgoing.map)ᶜ) =
      Subtype.val ⁻¹' interior m.D₁ := by
    ext z
    constructor
    · rintro ⟨x,hx,he⟩
      obtain ⟨hz,rfl⟩ := (J.meet x z).mp he
      by_contra h
      apply hx
      rw [← m.outgoing]
      exact ⟨_,⟨⟨hz,z.property.2⟩,subset_closure hz,h⟩,rfl⟩
    · intro h
      have hz : z.val ∈ m.D₁ := interior_subset h
      refine ⟨_,?_,(J.meet _ z).mpr ⟨hz,rfl⟩⟩
      intro hx
      obtain ⟨w,⟨⟨hw,_⟩,hf⟩,eq⟩ := m.outgoing.symm.subset hx
      exact hf.2 ((m.R₁.upper.inj hw hz eq).symm ▸ (show z.val ∈ interior m.D₁ from h))
  rw [e]
  exact isOpen_interior.preimage continuous_subtype_val

open Absorption SmoothManifolds
open Filter hiding Germ
section Tests
variable {n : ℕ} {V : Type u} [TopologicalSpace V] {b : ModelKind}
  (X : Body.{u} n) (T : Manifold n b V) (f : X.X → V) (x : X.X)

lemma germ_inverse_plots :
    MapData.ManifoldContDiffAt (⊤ : ℕ∞) X.smooth.smoothStructure.val T.smoothStructure.val f x ↔
    ∀ c ∈ X.smooth.smoothStructure.val, x ∈ c.source →
      charts T (modelSet n X.kind) (f ∘ c.symm) (c x) := by
  constructor
  · intro h c hc hx
    have ht := c.map_source hx
    have e : c.symm (c x) = x := c.left_inv hx
    refine ⟨ContinuousAt.comp (f := c.symm) (by rw [e]; exact h.1) (c.symm.continuousAt ht),?_⟩
    intro a ha hax
    rw [Function.comp_apply,e] at hax
    obtain ⟨U,ho,hu,g,hg,he⟩ := h.2 c hc a ha hx hax
    refine ⟨U,ho,hu,g,hg,?_⟩
    have tc : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by simpa only [ContinuousAt,e] using c.symm.continuousAt ht
    filter_upwards [tc.eventually he,c.open_target.eventually_mem ht]
      with y hy hy'
    change g (c (c.symm y)).val = _ at hy
    rwa [c.right_inv hy'] at hy
  · intro h
    have eq (c : ModelChart n X.kind X.X) (hx : x ∈ c.source) :
        (f ∘ c.symm) ∘ c =ᶠ[𝓝 x] f := by
      filter_upwards [c.open_source.eventually_mem hx] with y hy
      exact congrArg f (c.left_inv hy)
    constructor
    · obtain ⟨c,hc,hx⟩ := X.smooth.smoothStructure.property.1.1 x
      exact ((h c hc hx).1.comp (c.continuousAt hx)).congr (eq c hx)
    intro c hc a ha hx hax
    obtain ⟨U,ho,hu,g,hg,he⟩ := (h c hc hx).2 a ha (by rwa [Function.comp_apply,c.left_inv hx])
    refine ⟨U,ho,hu,g,hg,?_⟩
    filter_upwards [(c.continuousAt hx).eventually he,eq c hx] with y hy heq
    exact hy.trans (congrArg (fun z => (a z).val) heq)

lemma plots_congr {l : ℕ} {s : Set (Euclidean l)} {g h : s → V} {t : s}
    (e : g =ᶠ[𝓝 t] h) (hg : charts T s g t) : charts T s h t := by
  refine ⟨hg.1.congr e,?_⟩
  intro c hc ht
  obtain ⟨U,ho,hu,G,hG,hE⟩ := hg.2 c hc (e.eq_of_nhds.symm ▸ ht)
  refine ⟨U,ho,hu,G,hG,?_⟩
  filter_upwards [hE,e] with y hy ey
  exact hy.trans (congrArg (fun z => (c z).val) ey)

lemma germ_matches (W : Body.{u} n) (j : V → W.X)
    (hj : matchesAt (charts T) (charts W.smooth) j (f x)) :
    MapData.ManifoldContDiffAt (⊤ : ℕ∞) X.smooth.smoothStructure.val T.smoothStructure.val f x ↔
      Germ X W (j ∘ f) x := by
  unfold Germ
  rw [germ_inverse_plots,germ_inverse_plots]
  exact forall_congr' fun c => forall_congr' fun _ => forall_congr' fun hx =>
    hj _ _ (f ∘ c.symm) (c x) (congrArg f (c.left_inv hx))
end Tests

def regionOfProduct {Z : Type u} [TopologicalSpace Z] (T : Manifold (d+1) .euclidean Z)
    (R : Set Z) (W : Body.{u} (d+1)) (i : Z → W.X)
    (hi : openProduct (fun s f t => charts T s (Subtype.val ∘ f) t)
      (charts W.smooth) (R.domRestrict i)) : Region T R W where
  put := i
  inj := fun z hz w hw h => congrArg (Subtype.val : R → Z)
    (hi.1.injective (a₁ := ⟨z,hz⟩) (a₂ := ⟨w,hw⟩) h)
  cont := continuousOn_iff_continuous_domRestrict.mpr hi.1.continuous
  test := by
    intro X f x z hz he
    let j := R.domRestrict i
    have compare (g : X.X → R) (eg : f =ᶠ[𝓝 x] j ∘ g) :
        Germ X W f x ↔ InSpace T X (Subtype.val ∘ g) x := by
      unfold Germ InSpace
      rw [germ_inverse_plots,germ_inverse_plots]
      refine forall_congr' fun c => forall_congr' fun _ => forall_congr' fun hx => ?_
      have tc : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
        simpa only [ContinuousAt,c.left_inv hx] using c.symm.continuousAt (c.map_source hx)
      have eq : f ∘ c.symm =ᶠ[𝓝 (c x)] j ∘ g ∘ c.symm := tc.eventually eg
      have h := hi.2 _ _ _ (g ∘ c.symm) (c x) rfl
      exact ⟨fun a => h.mpr (plots_congr W.smooth eq a),
        fun a => plots_congr W.smooth eq.symm (h.mp a)⟩
    constructor
    · intro h
      let : Nonempty R := ⟨⟨z,hz⟩⟩
      let g := Function.invFun j ∘ f
      have hr : f x ∈ range j := ⟨⟨z,hz⟩,he.symm⟩
      have eg : f =ᶠ[𝓝 x] j ∘ g := by
        filter_upwards [h.1.eventually (hi.1.isOpen_range.eventually_mem hr)] with y hy
        exact (Function.invFun_eq hy).symm
      exact ⟨_,(compare g eg).mp h,eg.mono fun y hy => ⟨(g y).property,hy⟩⟩
    · rintro ⟨g,hg,eg⟩
      classical
      let l : X.X → R := fun y => if h : g y ∈ R then ⟨g y,h⟩ else ⟨z,hz⟩
      have el : g =ᶠ[𝓝 x] Subtype.val ∘ l := by
        filter_upwards [eg] with y hy
        simp [l,hy.1]
      apply (compare l (by
        filter_upwards [eg,el] with y hy ey
        exact hy.2.trans (congrArg i ey))).mpr
      unfold InSpace at *
      rw [germ_inverse_plots] at hg ⊢
      intro c hc hx
      have tc : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
        simpa only [ContinuousAt,c.left_inv hx] using c.symm.continuousAt (c.map_source hx)
      exact plots_congr T (tc.eventually el) (hg c hc hx)


/-- The plot condition on the outgoing face follows from the two patch tests.
No extension of a plot across the edge of its domain is assumed. -/
lemma matches_on_face {W : Body.{u} (d+1)} (j : D.W.X → W.X) (u : m.Z → W.X)
    (agree : ∀ z ∈ m.D₁, j (m.R₁.upper.put z) = u z)
    (first : openProduct (fun s f t => charts m.S₀ s (Subtype.val ∘ f) t)
      (charts D.W.smooth) (m.D₁.domRestrict m.R₁.upper.put))
    (second : openProduct (fun s f t => charts m.S₀ s (Subtype.val ∘ f) t)
      (charts W.smooth) (m.D₂.domRestrict u))
    (hj : IsEmbedding j) (x : D.W.X) (hx : x ∈ range D.outgoing.map) :
    matchesAt (charts D.W.smooth) (charts W.smooth) j x := by
  obtain ⟨z,⟨⟨hz,_⟩,_⟩,he⟩ := m.outgoing.symm.subset hx
  let : Nonempty m.D₁ := ⟨⟨z,hz⟩⟩
  let i := m.D₁.domRestrict m.R₁.upper.put
  intro n s f t ht
  let g := Function.invFun i ∘ f
  let l : s → m.D₂ := fun y => ⟨(g y).val,m.sub (g y).property⟩
  have hh : charts D.W.smooth s (i ∘ g) t ↔
      charts W.smooth s (m.D₂.domRestrict u ∘ l) t :=
    (first.2 _ n s g t rfl).symm.trans (second.2 _ n s l t rfl)
  have eg (h : ContinuousAt f t) : f =ᶠ[𝓝 t] i ∘ g := by
    have hr : f t ∈ range i := ⟨⟨z,hz⟩,he.trans ht.symm⟩
    filter_upwards [h.eventually (first.1.isOpen_range.eventually_mem hr)] with y hy
    exact (Function.invFun_eq hy).symm
  have el (h : ContinuousAt f t) : j ∘ f =ᶠ[𝓝 t] m.D₂.domRestrict u ∘ l := by
    filter_upwards [eg h] with y hy
    exact (congrArg j hy).trans (agree _ (g y).property)
  constructor
  · intro h
    exact plots_congr W.smooth (el h.1).symm (hh.mp (plots_congr D.W.smooth (eg h.1) h))
  · intro h
    have hc : ContinuousAt f t := hj.continuousAt_iff.mpr h.1
    exact plots_congr D.W.smooth (eg hc).symm (hh.mpr (plots_congr W.smooth (el hc) h))


/-- Keep the old boundary away from the outgoing face and use the actual
frontier of the second domain on the entire signed patch. -/
def unionBoundary : Set J.Y :=
  J.old '' (boundary D.W.smooth \ range D.outgoing.map) ∪
    m.unionPut J '' (m.D₂ ∩ frontier m.D₂)

lemma unionBoundary_upper (z : m.Z) (hz : z ∈ m.D₂) :
    m.unionPut J z ∈ m.unionBoundary J ↔ z ∈ frontier m.D₂ := by
  constructor
  · rintro (⟨x,⟨hb,hx⟩,e⟩ | ⟨w,⟨hw,hf⟩,e⟩)
    · obtain ⟨h₁,rfl⟩ := (m.union_old_iff J hz x).mp e.symm
      have hf := (m.R₁.upperBoundary z h₁).mp hb
      have hn : m.h z < 0 := lt_of_not_ge fun h => hx
        (m.outgoing.subset ⟨z,⟨⟨h₁,h⟩,hf⟩,rfl⟩)
      have hi := m.atlas.covers z
      have c : ContinuousAt m.h z := by
        have ht : ContinuousAt (fun y => m.atlas.decode (m.atlas.e z y).val) z :=
          m.atlas.decode.continuous.continuousAt.comp
            (continuous_subtype_val.continuousAt.comp ((m.atlas.e z).continuousAt hi))
        apply ht.snd.fst.congr
        filter_upwards [(m.atlas.e z).open_source.eventually_mem hi] with y hy
        exact (m.atlas.height z y hy).symm
      refine ⟨subset_closure hz,fun h => hf.2 (mem_interior_iff_mem_nhds.mpr ?_)⟩
      filter_upwards [mem_interior_iff_mem_nhds.mp h,c.eventually (gt_mem_nhds hn)] with y hy ht
      exact (m.split_second y hy).resolve_right fun ha => ht.not_ge ha.2
    · have he : (⟨w,hw⟩ : m.D₂) = ⟨z,hz⟩ := (m.union_open J).injective e
      have ew : w = z := congrArg (Subtype.val : m.D₂ → m.Z) he
      exact ew ▸ hf
  · exact fun h => Or.inr ⟨_,⟨hz,h⟩,rfl⟩

lemma unionBoundary_old (x : D.W.X) (hx : x ∉ range D.outgoing.map) :
    J.old x ∈ m.unionBoundary J ↔ x ∈ boundary D.W.smooth := by
  constructor
  · rintro (⟨y,⟨hb,_⟩,e⟩ | ⟨z,⟨hz,hf⟩,e⟩)
    · exact J.left.injective e ▸ hb
    · obtain ⟨h₁,rfl⟩ := (m.union_old_iff J hz x).mp e
      exact (m.R₁.upperBoundary z h₁).mpr
        ⟨subset_closure h₁,fun h => hf.2 (interior_mono m.sub h)⟩
  · exact fun hb => Or.inl ⟨x,⟨hb,hx⟩,rfl⟩


open Surgery.TraceCharts.Prepared

section PlotTransfer
variable {n l : ℕ} {s : Set (Euclidean l)} {t : s}
  {U V : Type u} [TopologicalSpace U] [TopologicalSpace V]
  {a b : ModelKind} {R : Manifold n a U} {T : Manifold n b V}

lemma map_plot {f : U → V} {g : s → U}
    (hf : MapData.ManifoldContDiffAt (⊤ : ℕ∞) R.smoothStructure.val
      T.smoothStructure.val f (g t)) (hg : charts R s g t) :
    charts T s (f ∘ g) t := by
  refine ⟨hf.1.comp hg.1, ?_⟩
  intro c hc hct
  obtain ⟨e,he,het⟩ := R.smoothStructure.property.1.1 (g t)
  obtain ⟨W,ho,ht,G,hG,eq⟩ := hg.2 e he het
  obtain ⟨A,ha,hm,F,hF,ef⟩ := hf.2 e he c hc het hct
  have hv : G t.val ∈ A := by
    rw [show G t.val = (e (g t)).val from eq.eq_of_nhds]
    exact hm
  refine ⟨W ∩ G ⁻¹' A,hG.continuousOn.isOpen_inter_preimage ho ha,⟨ht,hv⟩,
    F ∘ G,hF.comp (hG.mono inter_subset_left) (fun _ h => h.2),?_⟩
  filter_upwards [eq,hg.1.eventually ef] with y hy hy'
  exact (congrArg F hy).trans hy'

lemma id_germ (W : Body.{u} n) (x : W.X) : Germ W W id x :=
  DGlue.smoothOfMatches (S := W.smooth) (T := W.smooth) continuous_id
    (fun _ _ _ _ _ _ => Iff.rfl) x

end PlotTransfer

def signedPlots (R : Set m.Z) : Plots R :=
  fun s f t => charts m.S₀ s (Subtype.val ∘ f) t

def signedCover (R : Set m.Z) :=
  TestedCover (d+1) (m.signedPlots R) (Subtype.val ⁻¹' frontier R)

/-- Once the first region has its own manifold charts it can itself serve as
the source body in the germ test. In the other direction use the old body. -/
lemma first_product (h : m.signedCover m.D₁) :
    openProduct (m.signedPlots m.D₁) (charts D.W.smooth)
      (m.D₁.domRestrict m.R₁.upper.put) := by
  have := m.S₀.topologicalManifold.hausdorff
  have := m.S₀.topologicalManifold.secondCountable
  obtain ⟨T,_,ht⟩ := TestedCover.build h
  let X : Body.{u} (d+1) := ⟨m.D₁,.halfSpace,T⟩
  let i := m.D₁.domRestrict m.R₁.upper.put
  have val (x : m.D₁) : InSpace m.S₀ X Subtype.val x := by
    unfold InSpace
    apply (germ_inverse_plots X m.S₀ Subtype.val x).mpr
    intro c hc hx
    exact (ht _ c.symm (c x)).mp
      ((germ_inverse_plots X T id x).mp (id_germ X x) c hc hx)
  have push (x : m.D₁) : Germ X D.W i x :=
    (m.R₁.upper.test X i x x.val x.property rfl).mpr
      ⟨Subtype.val,val x,Eventually.of_forall fun y => ⟨y.property,rfl⟩⟩
  refine ⟨m.embedding,?_⟩
  intro z n s f t _
  constructor
  · exact fun hf => map_plot (R := T) (T := D.W.smooth) (f := i) (push (f t))
      ((ht s f t).mpr hf)
  · intro hf
    obtain ⟨g,hg,eg⟩ := (m.R₁.upper.test D.W id (i (f t)) (f t).val (f t).property rfl).mp
      (id_germ D.W _)
    refine plots_congr m.S₀ (g := g ∘ i ∘ f) ?_ (map_plot (R := D.W.smooth)
      (T := m.S₀) (f := g) (g := i ∘ f) hg hf)
    filter_upwards [hf.1.eventually eg] with y hy
    exact m.R₁.upper.inj hy.1 (f y).property hy.2.symm

abbrev patchMap := m.D₂.domRestrict (m.unionPut J)

def unionPlots : Plots J.Y := fun s f t =>
  (∃ g : s → D.W.X, g t ∉ range D.outgoing.map ∧ charts D.W.smooth s g t ∧
    f =ᶠ[𝓝 t] J.old ∘ g) ∨
  (∃ g : s → m.D₂, m.signedPlots m.D₂ s g t ∧ f =ᶠ[𝓝 t] m.patchMap J ∘ g)

section Overlap
variable {l : ℕ} {s : Set (Euclidean l)} {t : s}

lemma union_congr {f g : s → J.Y} (e : f =ᶠ[𝓝 t] g) (hf : m.unionPlots J s f t) :
    m.unionPlots J s g t := by
  rcases hf with ⟨a,h,b,c⟩|⟨a,h,b⟩
  · exact .inl ⟨a,h,b,e.symm.trans c⟩
  · exact .inr ⟨a,h,e.symm.trans b⟩

lemma union_continuous {f : s → J.Y} (h : m.unionPlots J s f t) : ContinuousAt f t := by
  rcases h with ⟨a,_,b,c⟩|⟨a,h,b⟩
  · exact (J.left.continuous.continuousAt.comp b.1).congr c.symm
  · have ha : ContinuousAt a t := IsInducing.subtypeVal.continuousAt_iff.mpr h.1
    exact ((m.union_open J).continuous.continuousAt.comp ha).congr b.symm

lemma overlap (h : m.signedCover m.D₁) {f : s → D.W.X} {g : s → m.D₂}
    (e : J.old ∘ f =ᶠ[𝓝 t] m.patchMap J ∘ g) :
    charts D.W.smooth s f t ↔ m.signedPlots m.D₂ s g t := by
  classical
  have a : ∀ᶠ y in 𝓝 t, (g y).val ∈ m.D₁ ∧ m.R₁.upper.put (g y).val = f y :=
    e.mono fun y hy => (m.union_old_iff J (g y).property _).mp hy.symm
  let b : s → m.D₁ := fun y =>
    if h : (g y).val ∈ m.D₁ then ⟨(g y).val,h⟩ else ⟨(g t).val,a.self_of_nhds.1⟩
  have eb : Subtype.val ∘ b =ᶠ[𝓝 t] Subtype.val ∘ g := by
    filter_upwards [a] with y hy
    simp [b,hy.1]
  have ef : (m.D₁.domRestrict m.R₁.upper.put) ∘ b =ᶠ[𝓝 t] f := by
    filter_upwards [a,eb] with y hy ey
    exact (congrArg m.R₁.upper.put ey).trans hy.2
  have hs := (m.first_product h).2 _ l s b t rfl
  exact ⟨fun hf => plots_congr m.S₀ eb (hs.mpr (plots_congr D.W.smooth ef.symm hf)),
    fun hg => plots_congr D.W.smooth ef (hs.mp (plots_congr m.S₀ eb.symm hg))⟩

lemma union_old_plots (h : m.signedCover m.D₁) (f : s → D.W.X)
    (hf : f t ∉ range D.outgoing.map) :
    charts D.W.smooth s f t ↔ m.unionPlots J s (J.old ∘ f) t := by
  refine ⟨fun a => .inl ⟨f,hf,a,.rfl⟩,?_⟩
  rintro (⟨g,_,a,e⟩|⟨g,a,e⟩)
  · exact plots_congr D.W.smooth (e.symm.mono fun _ he => J.left.injective he) a
  · exact (m.overlap J h e).mpr a

lemma union_patch_plots (h : m.signedCover m.D₁) (g : s → m.D₂) :
    m.signedPlots m.D₂ s g t ↔ m.unionPlots J s (m.patchMap J ∘ g) t := by
  refine ⟨fun a => .inr ⟨g,a,.rfl⟩,?_⟩
  rintro (⟨f,_,a,e⟩|⟨f,a,e⟩)
  · exact (m.overlap J h e.symm).mp a
  · have ef : f =ᶠ[𝓝 t] g := e.symm.mono fun _ he => (m.union_open J).injective he
    exact plots_congr m.S₀ (ef.mono fun _ he => congrArg Subtype.val he) a
end Overlap

lemma union_marked {X : Type u} [TopologicalSpace X] {P : Plots X}
    {B : Set X} {j : X → J.Y} {U : Set X} (hj : IsEmbedding j)
    (ho : IsOpen (j '' U))
    (hp : ∀ {l} {s : Set (Euclidean l)} (f : s → X) {t : s}, f t ∈ U →
      (P s f t ↔ m.unionPlots J s (j ∘ f) t))
    (hb : ∀ x ∈ U, j x ∈ m.unionBoundary J ↔ x ∈ B)
    {x : X} (hx : x ∈ U) (hc : MarkedAt (d+1) P B x) :
    MarkedAt (d+1) (m.unionPlots J) (m.unionBoundary J) (j x) := by
  let : Nonempty X := ⟨x⟩
  have ou : IsOpen U := by simpa [preimage_image_eq _ hj.injective] using ho.preimage hj.continuous
  have hu : IsOpenEmbedding (U.domRestrict j) :=
    ⟨hj.comp IsEmbedding.subtypeVal,by rwa [range_domRestrict]⟩
  let e : OpenPartialHomeomorph X J.Y := OpenPartialHomeomorph.ofContinuousOpenRestrict
    (hj.injective.injOn.toPartialEquiv j U) hj.continuous.continuousOn hu.isOpenMap ou
  obtain ⟨c,hx',test,face⟩ := hc
  have hs : x ∈ e.source := hx
  refine ⟨e.symm.trans c,⟨e.map_source hs,?_⟩,?_,?_⟩
  · change e.symm (e x) ∈ c.source
    rwa [e.left_inv hs]
  · intro l s f t ht
    have he : f t ∈ e.target := ht.1
    have eq (h : ContinuousAt f t) : f =ᶠ[𝓝 t] j ∘ e.symm ∘ f :=
      (h.eventually (e.open_target.eventually_mem he)).mono fun _ hy => (e.right_inv hy).symm
    have h₁ := hp (e.symm ∘ f) (t := t) (e.map_target he)
    have h₂ := test s (e.symm ∘ f) t ht.2
    constructor
    · intro h
      have cont := m.union_continuous J h
      exact ⟨cont,(h₂.mp (h₁.mpr (m.union_congr J (eq cont) h))).2⟩
    · rintro ⟨h,a⟩
      exact m.union_congr J (eq h).symm (h₁.mp (h₂.mpr ⟨(e.symm.continuousAt he).comp h,a⟩))
  · intro y hy
    have h := (hb _ (e.map_target hy.1)).trans (face _ hy.2)
    rw [show j (e.symm y) = y from e.right_inv hy.1] at h
    exact h

lemma union_tested (h₁ : m.signedCover m.D₁) (h₂ : m.signedCover m.D₂) :
    TestedCover (d+1) (m.unionPlots J) (m.unionBoundary J) := by
  have patch (z : m.D₂) : MarkedAt (d+1) (m.unionPlots J) (m.unionBoundary J)
      (m.patchMap J z) := by
    apply m.union_marked J (P := m.signedPlots m.D₂) (B := Subtype.val ⁻¹' frontier m.D₂)
      (U := univ) (m.union_open J).isEmbedding ((m.union_open J).isOpenMap _ isOpen_univ)
      (fun g _ _ => m.union_patch_plots J h₁ g)
      (fun w _ => m.unionBoundary_upper J _ w.property) (mem_univ z) (h₂ z)
  intro y
  rcases m.union_cover J y with ⟨x,rfl⟩ | ⟨z,hz,rfl⟩
  · by_cases hx : x ∈ range D.outgoing.map
    · obtain ⟨z,⟨⟨hz,_⟩,_⟩,rfl⟩ := m.outgoing.symm.subset hx
      rw [← m.union_first J _ hz]
      exact patch ⟨_,m.sub hz⟩
    obtain ⟨c,hc,ht,hb,_⟩ := DGlue.standard D.W.smooth x
    exact m.union_marked J (P := charts D.W.smooth) J.left (m.old_open J)
      (fun g _ hg => m.union_old_plots J h₁ g hg) (m.unionBoundary_old J) hx ⟨c,hc,ht,hb⟩
  · exact patch ⟨z,hz.1⟩

structure SmoothUnion (J : UnionSpace m) where
  T : Manifold (d+1) .halfSpace J.Y
  bd : boundary T = m.unionBoundary J
  plots : ∀ {l} (s : Set (Euclidean l)) (f : s → J.Y) (x : s),
    charts T s f x ↔ m.unionPlots J s f x

lemma smooth_union (h₁ : m.signedCover m.D₁) (h₂ : m.signedCover m.D₂) :
    Nonempty (SmoothUnion m J) := by
  obtain ⟨T,hb,hp⟩ := (m.union_tested J h₁ h₂).build
  exact ⟨⟨T,hb,hp⟩⟩

variable (G : SmoothUnion m J)

def enlargedBody : Body.{u} (d+1) := ⟨J.Y,.halfSpace,G.T⟩

lemma patch_product (h₁ : m.signedCover m.D₁) :
    openProduct (m.signedPlots m.D₂) (charts G.T) (m.patchMap J) :=
  ⟨m.union_open J,fun _ _ s f t _ =>
    (m.union_patch_plots J h₁ f).trans (G.plots s _ t).symm⟩

lemma old_matches (h₁ : m.signedCover m.D₁) :
    ∀ x, matchesAt (charts D.W.smooth) (charts G.T) J.old x := by
  intro x
  by_cases hx : x ∈ range D.outgoing.map
  · exact m.matches_on_face (W := m.enlargedBody J G) J.old (m.unionPut J)
      (fun z hz => (m.union_first J z hz).symm) (m.first_product h₁)
      (m.patch_product J G h₁) J.left x hx
  intro l s f t ht
  exact (m.union_old_plots J h₁ f (t := t) (ht.symm ▸ hx)).trans (G.plots s _ t).symm

open C3_1 BoundaryOrientationData

lemma incoming_range :
    (Subtype.val : boundary G.T → J.Y) ⁻¹' range (J.old ∘ D.incoming.map) =
      Subtype.val ⁻¹' (J.old '' (range D.outgoing.map)ᶜ) := by
  ext z
  constructor
  · rintro ⟨x,hx⟩
    have hx' := (unused D).symm.subset (mem_range_self (f := D.incoming.map) x)
    exact ⟨_,hx'.2,hx⟩
  · rintro ⟨x,hx,e⟩
    have hb : J.old x ∈ m.unionBoundary J := by rw [e,← G.bd]; exact z.property
    obtain ⟨a,ha⟩ := (unused D).subset ⟨(m.unionBoundary_old J x hx).mp hb,hx⟩
    exact ⟨a,(congrArg J.old ha).trans e⟩

lemma open_param {V : Type u} [TopologicalSpace V] (T : Manifold d .euclidean V)
    (U : Set V) (ho : IsOpen U) :
    ∃ R : Manifold d .euclidean U, Param R T Subtype.val := by
  obtain ⟨R,_,hr,hi⟩ := exists_openSubset_smoothManifold T U ho
  refine ⟨R,paramEmb (DGlue.embeddingOfMatches IsEmbedding.subtypeVal hi ?_)⟩
  intro z n s f x _
  refine ⟨DGlue.smoothPlots hi,fun h => ?_⟩
  obtain ⟨c,hc,hx⟩ := T.smoothStructure.property.1.1 (f x).val
  let u := c.subtypeRestr (s := ⟨U,ho⟩) ⟨f x⟩
  have hu : u ∈ R.smoothStructure.val := by
    rw [hr]
    exact subset_maximalExtension (BoundaryOrientations.openSubsetAtlas_isContDiffAtlas T U ho)
      ⟨⟨f x⟩,c,hc,rfl⟩
  exact (DGlue.testChart R hu s f x (by simpa [u] using hx)).mpr
    ⟨IsInducing.subtypeVal.continuousAt_iff.mpr h.1,h.2 c hc hx⟩


lemma finish_union (h₁ : m.signedCover m.D₁) (G : SmoothUnion m J) :
    ∃ (P : Closed.{u} d) (E : Cobordism A P), Nonempty (Enlarged m E) := by
  let W := m.enlargedBody J G
  let f := J.old ∘ D.incoming.map
  have hm := m.old_matches J G h₁
  have hj := DGlue.embeddingOfMatches J.left (DGlue.smoothOfMatches J.left.continuous hm) hm
  have hp : Param A.smooth W.smooth f := (faceParam D.incoming).comp (paramEmb hj)
  obtain ⟨T,hT,_⟩ := DCollar.full W
  let U : Set (boundary G.T) := (Subtype.val ⁻¹' range f)ᶜ
  have := A.closed.1
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hp.sm x).1
  have ho : IsOpen U := ((isCompact_range cf).isClosed.preimage continuous_subtype_val).isOpen_compl
  have hc : IsClosed U := by
    unfold U f
    rw [m.incoming_range J G]
    exact ((m.old_open J).preimage continuous_subtype_val).isClosed_compl
  have : CompactSpace (boundary G.T) :=
    isCompact_iff_compactSpace.mp (isClosed_intrinsicBoundary G.T).isCompact
  have cu : CompactSpace U := isCompact_iff_compactSpace.mp hc.isCompact
  obtain ⟨R,hR⟩ := open_param T U ho
  let P : Closed.{u} d := ⟨⟨U,.euclidean,R⟩,cu,intrinsicBoundary_euclidean R⟩
  let g : P.X → W.X := fun z => z.val.val
  have hg : Param P.smooth W.smooth g := hR.comp (boundaryParam (W := W) hT)
  have sep : ∀ a b, f a ≠ g b := fun a b e => b.property ⟨a,e⟩
  have cov : boundary W.smooth = range f ∪ range g := by
    ext y
    constructor
    · intro hy
      by_cases h : y ∈ range f
      · exact .inl h
      · exact .inr ⟨⟨⟨y,hy⟩,h⟩,rfl⟩
    · rintro (⟨a,rfl⟩|⟨b,rfl⟩)
      · change J.old (D.incoming.map a) ∈ boundary G.T
        rw [G.bd]
        exact .inl ⟨_,(unused D).symm.subset (mem_range_self a),rfl⟩
      · exact b.val.property
  obtain ⟨F,K,hf,_,hs,hc'⟩ := makeEnds (A := A) (B := P) W f g hp hg sep cov
  let E : Cobordism A P := ⟨W,J.compact,F,K,hs,hc'⟩
  have hu := m.patch_product J G h₁
  let region := regionOfProduct m.S₀ m.D₂ W (m.unionPut J) hu
  refine ⟨P,E,⟨{ j := J.old, inj := J.left.injective, upper := region,
                 boundary_test := ?_, agree := fun z hz => (m.union_first J z hz).symm,
                 meet := ?_, cover := m.union_cover J, test := ?_,
                 incoming := hf.symm, reflect := ?_, embedding := J.left, matches_j := hm,
                 upperProduct := hu, firstProduct := m.first_product h₁ }⟩⟩
  · intro z hz
    change m.unionPut J z ∈ boundary G.T ↔ _
    rw [G.bd]
    exact m.unionBoundary_upper J z hz
  · rintro z hz ⟨x,e⟩
    exact ((m.union_old_iff J hz x).mp e.symm).1
  · intro X v x _
    exact germ_matches X D.W.smooth v x W J.old (hm _)
  · intro x hx h
    apply (m.unionBoundary_old J x hx).mp
    rw [← G.bd]
    exact h

theorem enlarge_of_covers (h₁ : m.signedCover m.D₁) (h₂ : m.signedCover m.D₂) :
    ∃ (P : Closed.{u} d) (E : Cobordism A P), Nonempty (Enlarged m E) := by
  obtain ⟨J⟩ := m.unionSpace
  obtain ⟨G⟩ := m.smooth_union J h₁ h₂
  exact m.finish_union J h₁ G

open SliceData
open scoped ContDiff
set_option maxHeartbeats 600000

lemma cover_of_slices (R : Set m.Z) (hc : IsClosed R)
    (h : HasSliceCharts m.S₀ R (d+1) .halfSpace) : m.signedCover R := by
  have he := intrinsicBoundary_euclidean m.S₀
  obtain ⟨T,ht,_,_⟩ := SliceStructures.slice_structure m.S₀ R he h
  have hb := (RegularDomains.regular_domain_inclusion_topology
    RegularDomains.regular_domain_topology m.S₀ R T he ⟨hc,ht⟩).2
  intro z
  obtain ⟨c,hz,test,face,_⟩ := DGlue.standard T z
  refine ⟨c,hz,?_,?_⟩
  · intro l s f t hx
    exact (paramPlots (paramEmb ht) IsEmbedding.subtypeVal f t).symm.trans (test s f t hx)
  · intro y hy
    rw [mem_preimage,← hb]
    refine Iff.trans ?_ (face y hy)
    constructor
    · rintro ⟨w,hw,e⟩
      have heq : w = y := Subtype.ext e
      exact heq ▸ hw
    · exact fun h => ⟨y,h,rfl⟩

def RegularLevel (F : Point k q → ℝ) : Prop :=
  ContDiff ℝ ∞ F ∧ ∀ y, F y = 0 → fderiv ℝ F y ≠ 0

lemma level_cover (R : Set m.Z) (hc : IsClosed R)
    (h : ∀ x : m.Z, ∃ i : m.Z, x ∈ (m.atlas.e i).source ∧
      ∃ F : Point k q → ℝ, RegularLevel F ∧
        ∀ y ∈ (m.atlas.e i).source, y ∈ R ↔ 0 ≤ F (m.atlas.decode (m.atlas.e i y).val)) :
    m.signedCover R := by
  apply m.cover_of_slices R hc
  refine ⟨le_rfl,?_⟩
  intro x hx
  obtain ⟨i,hi,F,⟨hs,hr⟩,hm⟩ := h x
  let c := m.atlas.e i
  let L := m.atlas.decode
  let G := F ∘ L
  have hg : ContDiff ℝ ∞ G := hs.comp L.contDiff
  have hv := m.atlas.valid i
  have nn : 0 ≤ G (c x).val := (hm x hi).mp hx
  rcases nn.eq_or_lt with hz|hp
  · have hn : fderiv ℝ (fun y => -G y) (c x).val ≠ 0 := by
      have hd := (hs.differentiable (by simp) (L (c x).val)).hasFDerivAt
      have hd' := (hd.comp (c x).val L.hasFDerivAt).neg
      intro eq
      have eq' := hd'.fderiv.symm.trans eq
      apply hr _ hz.symm
      apply ContinuousLinearMap.ext
      intro y
      have h0 := DFunLike.congr_fun (neg_eq_zero.mp eq') (L.symm y)
      simpa using h0
    obtain ⟨A,ha,hA,hI,hl⟩ := RegularDomains.euclidean_defining_coordinate
      (fun y => -G y) univ isOpen_univ hg.neg.contDiffOn (c x).val (mem_univ _) hn
    let b : ModelChart (d+1) .euclidean m.Z :=
      ((InteriorInverse.ambientChart c).trans A).transHomeomorph
        (Homeomorph.Set.univ (Euclidean (d+1))).symm
    have hi' : (c x).val ∈ interior (modelSet (d+1) .euclidean) := by
      change _ ∈ interior (univ : Set (Euclidean (d+1)))
      simp
    refine ⟨.halfSpace,.inr rfl,b,RegularDomains.compatible_changed_chart m.S₀ c hv A hA hI,
      ⟨⟨hi,hi'⟩,ha⟩,?_⟩
    apply RegularDomains.isSliceChart_of_mem_iff b le_rfl (fun _ => Nat.succ_pos _)
    intro y hy
    rw [SliceStructures.coordinateSlice_full]
    change y ∈ R ↔ 0 ≤ A (c y).val (Fin.last d)
    rw [hl (c y).val hy.2,neg_neg]
    exact hm y hy.1.1
  · have ht : ContinuousAt (fun y => G (c y).val) x :=
      hg.continuous.continuousAt.comp (continuous_subtype_val.continuousAt.comp (c.continuousAt hi))
    obtain ⟨U,hu,ho,hu'⟩ := mem_nhds_iff.mp (ht.eventually (lt_mem_nhds hp))
    have hcomp : CompatibleChart m.S₀ c := by
      intro e he y hy he'
      exact ⟨(identitySmooth m.S₀ y).2 c hv e he hy he',
        (identitySmooth m.S₀ y).2 e he c hv he' hy⟩
    refine ⟨.euclidean,.inl rfl,c.restrOpen U ho,
      RegularDomains.compatibleChart_restrOpen m.S₀ c hcomp U ho,⟨hi,hu'⟩,?_⟩
    apply RegularDomains.isSliceChart_of_mem_iff _ le_rfl (by intro h; cases h)
    intro y hy
    rw [SliceStructures.coordinateSlice_full]
    exact ⟨fun _ => mem_univ _,fun _ => (hm y hy.1).mpr (le_of_lt (hu hy.2))⟩

omit [NeZero k] [NeZero q] in
lemma flat_regular : RegularLevel (fun x : Point k q => -x.2.1) := by
  refine ⟨contDiff_snd.fst.neg,?_⟩
  intro y _ eq
  let L : Point k q →L[ℝ] ℝ :=
    -((ContinuousLinearMap.fst ℝ ℝ (HandleData.V q)).comp
      (ContinuousLinearMap.snd ℝ (HandleData.V k) (ℝ × HandleData.V q)))
  have hl : L = 0 := L.hasFDerivAt.fderiv.symm.trans eq
  have h : -(1:ℝ) = 0 := DFunLike.congr_fun hl (0,1,0)
  norm_num at h

lemma second_cover : m.signedCover m.D₂ := by
  have := m.S₀.topologicalManifold.hausdorff
  have hc : IsClosed m.D₂ := by
    have h : m.D₂ = m.D₁ ∪ added m.D₂ m.h :=
      Set.ext fun z => ⟨m.split_second z,fun hz => hz.elim (fun a => m.sub a) And.left⟩
    rw [h]
    exact m.closed_first.union m.compact.isClosed
  apply m.level_cover m.D₂ hc
  intro x
  refine ⟨x,m.atlas.covers x,?_⟩
  cases hh : m.atlas.main x with
  | false =>
    refine ⟨_,flat_regular (k := k) (q := q),fun y hy => ?_⟩
    rw [m.atlas.flat x y hy hh,m.atlas.height x y hy,neg_nonneg]
  | true =>
    have thin : p.w'.val < p.δ.val ^ 2 := by linarith [p.thin,p.w'.property]
    obtain ⟨_,hs,ht⟩ := SCancelField.outward (k := k) (q := q) p.r p.w p.w' p.δ thin
      (20 / p.δ.val ^ 2) le_rfl
    refine ⟨_,⟨hs,?_⟩,fun y hy => (m.atlas.model x y hy hh).trans (ht _).1⟩
    intro y hz eq
    have h := ((ht y).2.2.2 hz).2
    rw [eq] at h
    exact lt_irrefl _ h

open private smoothH max_neg heightD derivP from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCancelField

lemma first_regular (r : DRound.Rounding) (e : CancelData.Width) (he : e.val < 1/4) :
    RegularLevel (H (k := k) (q := q) r e) := by
  have hs := smoothH (k := k) (q := q) r e
  refine ⟨hs,?_⟩
  intro x hz eq
  have hd := (hs.differentiable (by simp) x).hasFDerivAt
  rw [eq] at hd
  by_cases h : Y x ≤ 3 ∧ ‖x.2.2‖ < 1/3
  · let v := (x.1,x.2.1-1)
    let γ : ℝ → Point k q := fun t => (t • x.1,1 + t * (x.2.1-1),x.2.2)
    have hγ : γ 1 = x := by simp [γ]
    have diff : DifferentiableAt ℝ γ 1 := by unfold γ; fun_prop
    have ha : HasFDerivAt (H r e) 0 (γ 1) := hγ.symm ▸ hd
    have zero : deriv (H r e ∘ γ) 1 = 0 := by
      rw [(ha.comp_hasDerivAt 1 diff.hasDerivAt).deriv]
      rfl
    have pos : 0 < deriv (H r e ∘ γ) 1 :=
      ((Radial.basic k q r e he x.2.2 h.2).2.2 (x.1,x.2.1) ⟨h.1,hz.le⟩).2 hz
    exact pos.ne zero.symm
  · have hh : -x.2.1 ≤ 0 := (le_max_left _ _).trans
      (((r e.val e.property).choose_spec.2.2.2.2 _ (CancelData.P x)).1.trans hz.le)
    have hp : -2 * (Y x - 3) * (Y x + 1) - 2 * 100 * ‖x.2.2‖ ^ 2 < 0 := by
      rcases le_or_gt (Y x) 3 with hy|hy
      · have hz' : 1/3 ≤ ‖x.2.2‖ := le_of_not_gt fun h' => h ⟨hy,h'⟩
        nlinarith [sq_nonneg (Y x - 1)]
      · nlinarith [sq_nonneg (Y x - 3),sq_nonneg ‖x.2.2‖]
    obtain ⟨b,hb,hb'⟩ := max_neg r e (heightD 100 x).neg (derivP 100 x) (by linarith) hp
    have h0 := hd.hasLineDerivAt (CancelData.V 100 x)
    unfold HasLineDerivAt at h0
    have : (0 : ℝ) = b := h0.unique hb
    exact hb'.ne this.symm

lemma first_cover : m.signedCover m.D₁ := by
  apply m.level_cover m.D₁ m.closed_first
  intro x
  cases hh : m.atlas.main x with
  | false =>
    refine ⟨x,m.atlas.covers x,_,flat_regular (k := k) (q := q),fun y hy => ?_⟩
    rw [m.flat x y hy hh,m.atlas.height x y hy,neg_nonneg]
  | true =>
    have he : p.w.val < 1/4 := by linarith [p.cut,p.small]
    refine ⟨m.i,?_,_,first_regular p.r p.w he,m.first⟩
    rw [m.atlas.same m.i x m.main hh]
    exact m.atlas.covers x

theorem enlargeBody_conditional : enlargeBodyType.{u} := by
  intro d k q _ _ A L M C D a N _ S _ p m
  exact m.enlarge_of_covers m.first_cover m.second_cover

end JointTopology.Cancellation.SignedModel

section
universe manual_level0
theorem _root_.«JointTopology».«Cancellation».«SignedModel».«enlargeBody» : _root_.«JointTopology».«Cancellation».«SignedModel».«enlargeBodyType».{manual_level0} :=
  @_root_.«JointTopology».«Cancellation».«SignedModel».«enlargeBody_conditional».{manual_level0}
end
