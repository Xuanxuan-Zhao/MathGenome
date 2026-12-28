import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STraceAtlas
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DGlue
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DReorderSignedWall
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SRim
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCollarCompare

noncomputable section
namespace JointTopology.Reorder.Mixed
open HandleData SmoothManifolds Set Filter Topology
universe u

attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact
variable {n k q : ℕ} {W Y : Body.{u} n} {a : Wall k q → W.X}
  {P : Pushout W Y a} (R : Rounding P)
lemma markedOpen : IsOpenEmbedding (marked R) :=
  R.product.1.comp (Homeomorph.isOpenEmbedding _)

lemma markedRange : range (marked R) = range R.chart := by
  unfold marked
  rw [range_comp,Homeomorph.surjective _ |>.range_eq,image_univ]

end JointTopology.Reorder.Mixed


namespace JointTopology.Reorder.Mixed
open HandleData SmoothManifolds Set Filter Topology
universe u
variable {n k q : ℕ} {W Y Z : Body.{u} n} {a : Wall k q → W.X}
  {P : Pushout W Y a} {P' : Pushout W Z a} {R : Rounding P} {S : Rounding P'}

lemma testMarked {d : ℕ} {D : Set (ModelData.Euclidean d)}
    {g : D → Y.X} {p : D} {l : D → Rim k q × angle R.radius}
    (cg : ContinuousAt g p) (hl : marked R ∘ l =ᶠ[𝓝 p] g) :
    straight R D g p ↔ seamPlots k q (angle R.radius) D l p := by
  refine ⟨?_,fun t => ⟨cg,Or.inr ⟨l,hl,t⟩⟩⟩
  rintro ⟨_,⟨h,_⟩|⟨f,hf,U,op,hp,F,c,e⟩⟩
  · exact (h ⟨l p,hl.eq_of_nhds⟩).elim
  refine ⟨U,op,hp,F,c,e.trans ?_⟩
  filter_upwards [hf.trans hl.symm] with x hx
  have eq : f x = l x := (markedOpen R).injective hx
  simp only [Function.comp_apply,eq]

lemma alignedMatches {b : ℝ} (hc : b ≤ S.radius) (H : Y.X ≃ₜ Z.X)
    (ha : Aligned R S H.toEquiv b) (x : Rim k q × angle R.radius)
    (hx : x.2.val ∈ square b) :
    matchesAt (straight R) (straight S) H (marked R x) := by
  intro d D g p hp
  have both (cg : ContinuousAt g p) :
      straight R D g p ↔ straight S D (H ∘ g) p := by
    let : Nonempty (Rim k q × angle R.radius) := ⟨x⟩
    let l := Function.invFun (marked R) ∘ g
    have hl : marked R ∘ l =ᶠ[𝓝 p] g := by
      filter_upwards [cg.eventually ((markedOpen R).isOpen_range.eventually_mem ⟨x,hp.symm⟩)]
        with y hy
      exact Function.invFun_eq hy
    have cl : ContinuousAt l p :=
      (markedOpen R).toIsInducing.continuousAt_iff.mpr (cg.congr hl.symm)
    have el : l p = x := (markedOpen R).injective (hl.eq_of_nhds.trans hp)
    have ev : ∀ᶠ y in 𝓝 p, (l y).2.val ∈ square b := by
      have c := continuous_subtype_val.continuousAt.comp cl.snd
      have o : IsOpen (square b) :=
        (isOpen_lt continuous_fst.abs continuous_const).inter
          (isOpen_lt continuous_snd.abs continuous_const)
      exact c.eventually (o.eventually_mem (show (l p).2.val ∈ square b by rw [el]; exact hx))
    have inc : ∀ t : angle R.radius, t.val ∈ square b → t.val ∈ angle S.radius :=
      fun t h => ⟨⟨h.1.trans_le hc,h.2.trans_le hc⟩,t.property.2⟩
    classical
    let r : D → Rim k q × angle S.radius := fun y =>
      if h : (l y).2.val ∈ square b then ((l y).1,⟨(l y).2.val,inc _ h⟩)
      else (x.1,⟨x.2.val,inc _ hx⟩)
    have hr : marked S ∘ r =ᶠ[𝓝 p] H ∘ g := by
      filter_upwards [ev,hl] with y hy ey
      simp only [Function.comp_apply,r,dite_eq_left hy]
      exact (ha _ _ ⟨hy,(l y).2.property.2⟩ (l y).2.property (inc _ hy)).symm.trans
        (congrArg H ey)
    rw [testMarked cg hl,testMarked (H.continuous.continuousAt.comp cg) hr]
    constructor <;> rintro ⟨U,o,hu,F,c,e⟩ <;>
      refine ⟨U,o,hu,F,c,e.trans ?_⟩ <;>
      filter_upwards [ev] with y hy <;> simp only [Function.comp_apply,r,dite_eq_left hy]
  exact ⟨fun h => (both h.1).mp h,fun h =>
    (both (H.isEmbedding.toIsInducing.continuousAt_iff.mpr h.1)).mpr h⟩

end JointTopology.Reorder.Mixed


namespace JointTopology.Reorder.Mixed
open HandleData SmoothManifolds Set Filter Topology
universe u
variable {n k q : ℕ} {W Y : Body.{u} n} {a : Wall k q → W.X}
  {P : Pushout W Y a} {R : Rounding P}

lemma straightCongrGerm {d : ℕ} {D : Set (ModelData.Euclidean d)}
    {f g : D → Y.X} {p : D} (h : straight R D f p) (e : f =ᶠ[𝓝 p] g) :
    straight R D g p := by
  refine ⟨h.1.congr e,?_⟩
  rcases h.2 with ⟨hx,c⟩|⟨l,hl,t⟩
  · exact Or.inl ⟨e.eq_of_nhds ▸ hx,CollarComparison.charts_congr c e⟩
  exact Or.inr ⟨l,hl.trans e,t⟩

lemma onSide {T : Type*} [TopologicalSpace T] {J : Plots T}
    {B : Set Plane} {i : Rim k q × B → T} {j : T → Y.X}
    (hi : openProduct (seamPlots k q B) J i) (hj : IsEmbedding j)
    (inc : B ⊆ angle R.radius)
    (eq : ∀ x, j (i x) = marked R (x.1,Set.inclusion inc x.2))
    (cont : ∀ {d : ℕ} {D : Set (ModelData.Euclidean d)} {f : D → T} {p : D},
      J D f p → ContinuousAt f p)
    (congr : ∀ {d : ℕ} {D : Set (ModelData.Euclidean d)} {f g : D → T} {p : D},
      J D f p → f =ᶠ[𝓝 p] g → J D g p)
    (x : Rim k q × B) : matchesAt J (straight R) j (i x) := by
  intro d D f p hp
  have both (cf : ContinuousAt f p) : J D f p ↔ straight R D (j ∘ f) p := by
    let : Nonempty (Rim k q × B) := ⟨x⟩
    let l := Function.invFun i ∘ f
    have e : i ∘ l =ᶠ[𝓝 p] f := by
      filter_upwards [cf.eventually (hi.1.isOpen_range.eventually_mem ⟨x,hp.symm⟩)]
        with y hy
      exact Function.invFun_eq hy
    let r : D → Rim k q × angle R.radius := fun y => ((l y).1,Set.inclusion inc (l y).2)
    have hr : marked R ∘ r =ᶠ[𝓝 p] j ∘ f := by
      filter_upwards [e] with y hy
      exact (eq (l y)).symm.trans (congrArg j hy)
    rw [testMarked (hj.continuous.continuousAt.comp cf) hr]
    have m := hi.2 _ d D l p rfl
    exact ⟨fun h => m.mpr (congr h e.symm),fun h => congr (m.mp h) e⟩
  exact ⟨fun h => (both (cont h)).mp h,fun h =>
    (both (hj.toIsInducing.continuousAt_iff.mpr h.1)).mpr h⟩

lemma straightOutside {y : Y.X} (hy : y ∉ range (marked R))
    {d : ℕ} {D : Set (ModelData.Euclidean d)} {f : D → Y.X} {p : D} (hp : f p = y) :
    straight R D f p ↔ charts Y.smooth D f p := by
  subst y
  refine ⟨?_, fun h => ⟨h.1,Or.inl ⟨hy,h⟩⟩⟩
  rintro ⟨_,⟨_,h⟩|⟨l,hl,_⟩⟩
  · exact h
  exact (hy ⟨l p,hl.eq_of_nhds⟩).elim

variable (s : Attachment W Y a)

lemma oldOff {x : W.X} (hx : x ∉ range a) :
    matchesAt (charts W.smooth) (straight s.rounding) s.old x := by
  let R := s.rounding
  by_cases h : s.old x ∈ range (marked R)
  · obtain ⟨⟨z,p⟩,e⟩ := h
    by_cases hu : 0 ≤ p.val.1
    · let l : Rim k q × leftHalf R.radius := (z,⟨p.val,p.property.1,hu⟩)
      have el := s.oldEmb.injective ((R.oldChart l).trans e)
      rw [← el]
      exact onSide R.leftProduct s.oldEmb (fun _ t => ⟨t.1,Or.inl t.2⟩)
        R.oldChart (fun h => h.1) (fun h e => CollarComparison.charts_congr h e) l
    · let r : Rim k q × quadrant R.radius :=
        (z,⟨p.val,p.property.1,(lt_of_not_ge hu).le,p.property.2.resolve_left hu⟩)
      obtain ⟨v,hv,_⟩ := (s.meet _ _).mp (e.symm.trans (R.blockChart r).symm)
      exact (hx ⟨v,hv⟩).elim
  · have hn : s.old x ∉ R.zone := by
      rw [markedRange] at h
      exact fun g => h (image_subset_range _ _ g)
    intro d D f p hp
    exact (s.original x hn hx d D f p hp).trans
      (straightOutside h (congrArg s.old hp)).symm

lemma blockOff {x : Handle k q} (hx : x ∉ range wall) :
    matchesAt (handlePlots k q) (straight s.rounding) s.block x := by
  let R := s.rounding
  by_cases h : s.block x ∈ range (marked R)
  · obtain ⟨⟨z,p⟩,e⟩ := h
    by_cases hu : 0 ≤ p.val.1
    · let l : Rim k q × leftHalf R.radius := (z,⟨p.val,p.property.1,hu⟩)
      obtain ⟨v,_,hv⟩ := (s.meet _ _).mp ((R.oldChart l).trans e)
      exact (hx ⟨v,hv⟩).elim
    · let r : Rim k q × quadrant R.radius :=
        (z,⟨p.val,p.property.1,(lt_of_not_ge hu).le,p.property.2.resolve_left hu⟩)
      have er := s.blockEmb.injective ((R.blockChart r).trans e)
      rw [← er]
      apply onSide R.rightProduct s.blockEmb (fun _ t => ⟨t.1,Or.inr t.2.2⟩) R.blockChart _ _ r
      · rintro d D f p ⟨U,o,hp,F,c,e⟩
        have b : ContinuousAt (fun y => ((f y).1.val,(f y).2.val)) p :=
          ((c.continuousOn.continuousAt (o.mem_nhds hp)).comp continuous_subtype_val.continuousAt).congr e
        exact (IsInducing.subtypeVal.continuousAt_iff.mpr b.fst).prodMk_nhds
          (IsInducing.subtypeVal.continuousAt_iff.mpr b.snd)
      · rintro d D f g p ⟨U,o,hp,F,c,e⟩ eg
        exact ⟨U,o,hp,F,c,e.trans (eg.fun_comp _)⟩
  · have hn : s.block x ∉ R.zone := by
      rw [markedRange] at h
      exact fun g => h (image_subset_range _ _ g)
    intro d D f p hp
    exact (s.added x hn hx d D f p hp).trans
      (straightOutside h (congrArg s.block hp)).symm

end JointTopology.Reorder.Mixed


namespace JointTopology.Reorder.Mixed
open HandleData SmoothManifolds Set Filter Topology
universe u
variable {n k q : ℕ} {W Y Z : Body.{u} n} {a : Wall k q → W.X}
  {P : Pushout W Y a} {P' : Pushout W Z a} {R : Rounding P} {S : Rounding P'}

lemma onSummand {T : Type*} {J : Plots T} {j : T → Y.X} {l : T → Z.X}
    (H : Y.X ≃ₜ Z.X) (F : T → T) (eq : H ∘ j = l ∘ F)
    (ij : Function.Injective j) (x : T) (h : range j ∈ 𝓝 (j x))
    (hj : matchesAt J (straight R) j x) (hl : matchesAt J (straight S) l (F x))
    (hf : matchesAt J J F x) : matchesAt (straight R) (straight S) H (j x) := by
  intro d D g p hp
  have both (cg : ContinuousAt g p) :
      straight R D g p ↔ straight S D (H ∘ g) p := by
    let : Nonempty T := ⟨x⟩
    let f := Function.invFun j ∘ g
    have e : j ∘ f =ᶠ[𝓝 p] g := by
      filter_upwards [cg.eventually (show ∀ᶠ y in 𝓝 (g p), y ∈ range j by rw [hp]; exact h)]
        with y hy
      exact Function.invFun_eq hy
    have ex : f p = x := ij (e.eq_of_nhds.trans hp)
    have m := (hj d D f p ex).symm.trans
      ((hf d D f p ex).trans (hl d D (F ∘ f) p (congrArg F ex)))
    have t : l ∘ F ∘ f =ᶠ[𝓝 p] H ∘ g := by
      rw [← Function.comp_assoc,← eq]
      exact e.fun_comp H
    exact ⟨fun a => straightCongrGerm (m.mp (straightCongrGerm a e.symm)) t,
      fun a => straightCongrGerm (m.mpr (straightCongrGerm a t.symm)) e⟩
  exact ⟨fun h => (both h.1).mp h,fun h =>
    (both (H.isEmbedding.toIsInducing.continuousAt_iff.mpr h.1)).mpr h⟩

attribute [local instance] Surgery.Radial.ballCompact

/-- After matching both pieces only tests crossing the wall need checking. -/
lemma fromWall [CompactSpace W.X] (s : Attachment W Y a) (t : Attachment W Z a)
    (H : Y.X ≃ₜ Z.X) (F : W.X → W.X) (G : Handle k q → Handle k q)
    (eo : H ∘ s.old = t.old ∘ F) (eb : H ∘ s.block = t.block ∘ G)
    (fo : ∀ x, x ∉ range a → F x ∉ range a ∧
      matchesAt (charts W.smooth) (charts W.smooth) F x)
    (gb : ∀ x, x ∉ range wall → G x ∉ range wall ∧
      matchesAt (handlePlots k q) (handlePlots k q) G x)
    (cross : ∀ z, matchesAt (straight s.rounding) (straight t.rounding) H (s.old (a z))) :
    ∀ y, matchesAt (straight s.rounding) (straight t.rounding) H y := by
  let : T2Space Y.X := Y.smooth.topologicalManifold.hausdorff
  intro y
  obtain ⟨x|x,rfl⟩ := s.quotientMap.surjective y
  · change matchesAt _ _ _ (s.old x)
    by_cases h : x ∈ range a
    · obtain ⟨z,rfl⟩ := h
      exact cross z
    apply onSummand H F eo s.oldEmb.injective x _ (oldOff s h)
      (oldOff t (fo x h).1) (fo x h).2
    have hn : s.old x ∉ range s.block := by
      rintro ⟨p,hp⟩
      obtain ⟨z,hz,_⟩ := (s.meet _ _).mp hp.symm
      exact h ⟨z,hz⟩
    filter_upwards [(isCompact_range s.blockEmb.continuous).isClosed.isOpen_compl.eventually_mem hn]
      with y hy
    obtain ⟨w|w,rfl⟩ := s.quotientMap.surjective y
    · exact mem_range_self w
    exact (hy (mem_range_self w)).elim
  · change matchesAt _ _ _ (s.block x)
    by_cases h : x ∈ range wall
    · obtain ⟨z,rfl⟩ := h
      rw [← (s.meet (a z) (wall z)).mpr ⟨z,rfl,rfl⟩]
      exact cross z
    apply onSummand H G eb s.blockEmb.injective x _ (blockOff s h)
      (blockOff t (gb x h).1) (gb x h).2
    have hn : s.block x ∉ range s.old := by
      rintro ⟨p,hp⟩
      obtain ⟨z,_,hz⟩ := (s.meet _ _).mp hp
      exact h ⟨z,hz⟩
    filter_upwards [(isCompact_range s.oldEmb.continuous).isClosed.isOpen_compl.eventually_mem hn]
      with y hy
    obtain ⟨w|w,rfl⟩ := s.quotientMap.surjective y
    · exact (hy (mem_range_self w)).elim
    exact mem_range_self w

end JointTopology.Reorder.Mixed


namespace JointTopology.Reorder.Mixed
open HandleData SmoothManifolds Set Filter Topology
universe u

lemma quotientComparison {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : X → Y} {g : X → Z}
    (hf : IsQuotientMap f) (hg : IsQuotientMap g)
    (e : ∀ x y, f x = f y ↔ g x = g y) :
    ∃ H : Y ≃ₜ Z, ∀ x, H (f x) = g x := by
  obtain ⟨i,hi⟩ := hf.surjective.hasRightInverse
  obtain ⟨j,hj⟩ := hg.surjective.hasRightInverse
  have a : (g ∘ i) ∘ f = g := funext fun x => (e _ _).mp (hi (f x))
  have b : (f ∘ j) ∘ g = f := funext fun x => (e _ _).mpr (hj (g x))
  refine ⟨⟨⟨g ∘ i,f ∘ j,fun y => (congrFun b (i y)).trans (hi y),
    fun z => (congrFun a (j z)).trans (hj z)⟩,?_,?_⟩,fun x => congrFun a x⟩
  · exact hf.continuous_iff.mpr (a.symm ▸ hg.continuous)
  · exact hg.continuous_iff.mpr (b.symm ▸ hf.continuous)

variable {n k q : ℕ} {W Y Z : Body.{u} n} {a : Wall k q → W.X}
    (s : Attachment W Y a) (t : Attachment W Z a)
    (F : W.X ≃ₜ W.X) (G : Handle k q ≃ₜ Handle k q)

lemma descendSides (meet : ∀ x y, s.old x = s.block y ↔ t.old (F x) = t.block (G y)) :
    ∃ H : Y.X ≃ₜ Z.X, H ∘ s.old = t.old ∘ F ∧ H ∘ s.block = t.block ∘ G := by
  have h := t.quotientMap.comp (F.sumCongr G).isQuotientMap
  suffices ∀ x y, Sum.elim s.old s.block x = Sum.elim s.old s.block y ↔
      (Sum.elim t.old t.block ∘ F.sumCongr G) x =
      (Sum.elim t.old t.block ∘ F.sumCongr G) y by
    obtain ⟨H,e⟩ := quotientComparison s.quotientMap h this
    exact ⟨H,funext fun x => e (.inl x),funext fun y => e (.inr y)⟩
  rintro (x|x) (y|y)
  · change s.old x = s.old y ↔ t.old (F x) = t.old (F y)
    rw [s.oldEmb.injective.eq_iff,t.oldEmb.injective.eq_iff,F.injective.eq_iff]
  · exact meet x y
  · exact eq_comm.trans ((meet y x).trans eq_comm)
  · change s.block x = s.block y ↔ t.block (G x) = t.block (G y)
    rw [s.blockEmb.injective.eq_iff,t.blockEmb.injective.eq_iff,G.injective.eq_iff]

variable {b : ℝ}

lemma descendAligned (H : Y.X ≃ₜ Z.X)
    (eo : H ∘ s.old = t.old ∘ F) (eb : H ∘ s.block = t.block ∘ G)
    (left : ∀ (z : Rim k q) (w : Plane), w ∈ square b →
      ∀ (hs : w ∈ leftHalf s.rounding.radius) (ht : w ∈ leftHalf t.rounding.radius),
        F (s.rounding.left (z,⟨w,hs⟩)) = t.rounding.left (z,⟨w,ht⟩))
    (right : ∀ (z : Rim k q) (w : Plane), w ∈ square b →
      ∀ (hs : w ∈ quadrant s.rounding.radius) (ht : w ∈ quadrant t.rounding.radius),
        G (s.rounding.right (z,⟨w,hs⟩)) = t.rounding.right (z,⟨w,ht⟩))
    : Aligned s.rounding t.rounding H.toEquiv b := by
  intro z w hw hs ht
  by_cases h : 0 ≤ w.1
  · have p : w ∈ leftHalf s.rounding.radius := ⟨hs.1,h⟩
    have r : w ∈ leftHalf t.rounding.radius := ⟨ht.1,h⟩
    exact (congrArg H (s.rounding.oldChart (z,⟨w,p⟩)).symm).trans
      ((congrFun eo _).trans ((congrArg t.old (left z w hw.1 p r)).trans
        (t.rounding.oldChart (z,⟨w,r⟩))))
  · have p : w ∈ quadrant s.rounding.radius := ⟨hs.1,le_of_not_ge h,hw.2.resolve_left h⟩
    have r : w ∈ quadrant t.rounding.radius := ⟨ht.1,le_of_not_ge h,hw.2.resolve_left h⟩
    exact (congrArg H (s.rounding.blockChart (z,⟨w,p⟩)).symm).trans
      ((congrFun eb _).trans ((congrArg t.block (right z w hw.1 p r)).trans
        (t.rounding.blockChart (z,⟨w,r⟩))))

end JointTopology.Reorder.Mixed

namespace JointTopology.Reorder.Mixed
open HandleData SmoothManifolds Set Filter Topology
universe u
attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact
variable {n k q : ℕ} {W Y Z : Body.{u} n} {a : Wall k q → W.X}
    (s : Attachment W Y a) (t : Attachment W Z a)
    (F : W.X ≃ₜ W.X) (G : Handle k q ≃ₜ Handle k q)

lemma awaySides (meet : ∀ x y, s.old x = s.block y ↔ t.old (F x) = t.block (G y)) :
    (∀ x, x ∉ range a → F x ∉ range a) ∧
    (∀ y, y ∉ range wall → G y ∉ range wall) := by
  constructor
  · rintro x hx ⟨z,hz⟩
    obtain ⟨y,hy⟩ := G.surjective (wall z)
    obtain ⟨w,hw,_⟩ := (s.meet x y).mp ((meet x y).mpr
      ((t.meet _ _).mpr ⟨z,hz,hy.symm⟩))
    exact hx ⟨w,hw⟩
  · rintro y hy ⟨z,hz⟩
    obtain ⟨x,hx⟩ := F.surjective (a z)
    obtain ⟨w,_,hw⟩ := (s.meet x y).mp ((meet x y).mpr
      ((t.meet _ _).mpr ⟨z,hx.symm,hz⟩))
    exact hy ⟨w,hw⟩

/-- Wall parameters already covered by the common coordinate identification. -/
def alignedPart (b : ℝ) : Set (Wall k q) :=
  (s.old ∘ a) ⁻¹' (marked s.rounding '' {x | x.2.val ∈ square b})

lemma alignedPartOpen (b : ℝ) : IsOpen (alignedPart s b) := by
  have h : IsOpen (square b) :=
    (isOpen_lt continuous_fst.abs continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const)
  exact ((markedOpen s.rounding).isOpenMap _ (h.preimage
    (continuous_subtype_val.comp continuous_snd))).preimage
      (s.oldEmb.continuous.comp s.foot.2.2.1.continuous)

lemma rimAligned {b : ℝ} (hb : 0 < b) (z : Rim k q) : rim z ∈ alignedPart s b := by
  have hr := s.rounding.pos.trans s.rounding.small
  have m : ((0,0) : Plane) ∈ square s.rounding.radius := by simp [square,hr]
  let p : quadrant s.rounding.radius := ⟨(0,0),m,le_rfl,le_rfl⟩
  refine ⟨(z,⟨(0,0),m,Or.inr le_rfl⟩),show ((0,0) : Plane) ∈ square b by
    simp [square,hb],?_⟩
  exact (s.rounding.blockChart (z,p)).symm.trans
    ((congrArg s.block (s.rounding.center (z,p) rfl)).trans
      ((s.meet _ _).mpr ⟨rim z,rfl,rfl⟩).symm)

lemma remainingInterior {b : ℝ} (hb : 0 < b) :
    IsCompact (alignedPart s b)ᶜ ∧ (alignedPart s b)ᶜ ⊆ {z | ‖z.2.val‖ < 1} := by
  refine ⟨(alignedPartOpen s b).isClosed_compl.isCompact,?_⟩
  intro z hz
  exact lt_of_le_of_ne z.2.property (fun e => hz (rimAligned s hb (z.1,⟨z.2.val,e⟩)))

/-- During correction keep the block map and the whole wall map fixed. -/
structure Stage (I : Set W.X) (r : ℝ) where
  oldMap : W.X ≃ₜ W.X
  total : Y.X ≃ₜ Z.X
  oldEq : total ∘ s.old = t.old ∘ oldMap
  blockEq : total ∘ s.block = t.block ∘ G
  oldTests : ∀ x, matchesAt (charts W.smooth) (charts W.smooth) oldMap x
  relative : EqOn oldMap id I
  aligned : Aligned s.rounding t.rounding total.toEquiv r

variable {s t G} {I : Set W.X} {r : ℝ}

def Stage.good (h : Stage s t G I r) : Set (Wall k q) :=
  {z | matchesAt (straight s.rounding) (straight t.rounding) h.total (s.old (a z))}

lemma Stage.meet (h : Stage s t G I r) (x y) :
    s.old x = s.block y ↔ t.old (h.oldMap x) = t.block (G y) := by
  rw [← h.total.injective.eq_iff]
  exact Iff.of_eq (congrArg₂ Eq (congrFun h.oldEq x) (congrFun h.blockEq y))

lemma Stage.nearRim (h : Stage s t G I r) (ht : r ≤ t.rounding.radius) :
    alignedPart s r ⊆ h.good := by
  rintro z ⟨p,hp,ep⟩
  change marked s.rounding p = s.old (a z) at ep
  change matchesAt _ _ _ (s.old (a z))
  rw [← ep]
  exact alignedMatches ht h.total h.aligned p hp

/-- Each step is required to preserve smoothness on the open part of the
previously corrected set. This avoids any finite-order jet assumptions. -/
def LocalStep (s : Attachment W Y a) (t : Attachment W Z a)
    (G : Handle k q ≃ₜ Handle k q) (I : Set W.X) (r : ℝ) (U : Set (Wall k q)) :=
  ∀ h : Stage s t G I r, ∃ h' : Stage s t G I r,
    U ∪ interior h.good ⊆ interior h'.good

lemma finiteCorrection (h : Stage s t G I r)
    (loc : ∀ z ∉ interior h.good, ∃ U ∈ 𝓝 z, LocalStep s t G I r U) :
    ∃ j : Stage s t G I r, ∀ z, z ∈ j.good := by
  classical
  let K := (interior h.good)ᶜ
  have ck : IsCompact K := isOpen_interior.isClosed_compl.isCompact
  choose U hu step using (fun z : K => loc z.val z.property)
  obtain ⟨B,hB⟩ := ck.elim_finite_subcover (fun z => interior (U z))
    (fun _ => isOpen_interior) (fun z hz =>
      mem_iUnion.mpr ⟨⟨z,hz⟩,mem_interior_iff_mem_nhds.mpr (hu ⟨z,hz⟩)⟩)
  suffices ∀ A : Finset K, ∃ j : Stage s t G I r, interior h.good ⊆ interior j.good ∧
      ∀ z ∈ A, U z ⊆ interior j.good by
    obtain ⟨j,inc,cov⟩ := this B
    refine ⟨j,fun z => interior_subset ?_⟩
    by_cases hz : z ∈ interior h.good
    · exact inc hz
    obtain ⟨w,hw⟩ := mem_iUnion.mp (hB hz)
    obtain ⟨hw',hx⟩ := mem_iUnion.mp hw
    exact cov w hw' (interior_subset hx)
  intro A
  induction A using Finset.induction_on with
  | empty => exact ⟨h,Subset.rfl,by simp⟩
  | @insert x A _ ih =>
    obtain ⟨j,inc,cov⟩ := ih
    obtain ⟨l,hl⟩ := step x j
    refine ⟨l,inc.trans (subset_union_right.trans hl),?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact subset_union_left.trans hl
    exact (cov y hy).trans (subset_union_right.trans hl)

def localCorrectionType : Prop :=
  ∀ {d k q : ℕ}, 0 < k → 0 < q →
  ∀ {A L : Closed.{u} d} (C : Cobordism A L)
    {Y Z : Body.{u} (d+1)} {a : Wall k q → C.W.X}
    (s : Attachment C.W Y a) (t : Attachment C.W Z a),
    Disjoint (range C.incoming.map) (range a) →
    ∀ (G : Handle k q ≃ₜ Handle k q) (b : ℝ),
    0 < b → b ≤ s.rounding.radius → b ≤ t.rounding.radius →
    (∀ y, matchesAt (handlePlots k q) (handlePlots k q) G y) →
    Stage s t G (range C.incoming.map) b →
    ∀ z ∉ alignedPart s b, ∃ U ∈ 𝓝 z, LocalStep s t G (range C.incoming.map) (b/2) U

theorem correctWallOfLocal (loc : localCorrectionType.{u}) : correctWallType.{u} := by
  intro d k q hk hq A L C Y Z a s t hi _ _ F G b hb hs ht hf hg fi meet left right
  let := C.compact
  obtain ⟨H,eo,eb⟩ := descendSides s t F G meet
  have al := descendAligned s t F G H eo eb left right
  let start : Stage s t G (range C.incoming.map) b := ⟨F,H,eo,eb,hf,fi,al⟩
  have half := half_le_self hb.le
  let init : Stage s t G (range C.incoming.map) (b/2) :=
    ⟨F,H,eo,eb,hf,fi,fun z p hp => al z p
      ⟨⟨hp.1.1.trans_le half,hp.1.2.trans_le half⟩,hp.2⟩⟩
  have sub : alignedPart s b ⊆ interior init.good :=
    interior_maximal (start.nearRim ht) (alignedPartOpen s b)
  obtain ⟨j,hj⟩ := finiteCorrection init (fun z hz =>
    loc hk hq C s t hi G b hb hs ht hg start z (fun h => hz (sub h)))
  have off := awaySides s t j.oldMap G j.meet
  refine ⟨j.total,b/2,half_pos hb,half.trans hs,half.trans ht,j.aligned,
    fromWall s t j.total j.oldMap G j.oldEq j.blockEq
      (fun x hx => ⟨off.1 x hx,j.oldTests x⟩) (fun y hy => ⟨off.2 y hy,hg y⟩) hj,?_⟩
  intro x hx
  exact (congrFun j.oldEq x).trans (congrArg t.old (j.relative hx))

end JointTopology.Reorder.Mixed

namespace JointTopology.Reorder.Mixed
open HandleData SmoothManifolds Set Filter Topology CollarComparison
universe u
attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact
variable {n k q : ℕ} {W Y Z : Body.{u} n} {a : Wall k q → W.X}
    {s : Attachment W Y a} {t : Attachment W Z a}
    {G : Handle k q ≃ₜ Handle k q} {I : Set W.X} {r : ℝ}

/-- The two restrictions determine a germ at a wall point, since both
inclusions are closed embeddings. -/
lemma jointGerm [CompactSpace W.X] (z : Wall k q) {f g : Y.X → Z.X}
    (old : f ∘ s.old =ᶠ[𝓝 (a z)] g ∘ s.old)
    (block : f ∘ s.block =ᶠ[𝓝 (wall z)] g ∘ s.block) :
    f =ᶠ[𝓝 (s.old (a z))] g := by
  let := Y.smooth.topologicalManifold.hausdorff
  obtain ⟨U,hu,op,hx⟩ := mem_nhds_iff.mp old
  obtain ⟨V,hv,oq,hy⟩ := mem_nhds_iff.mp block
  have a1 : s.old (a z) ∉ s.old '' Uᶜ := by
    rintro ⟨x,h,e⟩
    exact h ((s.oldEmb.injective e).symm ▸ hx)
  have a2 : s.old (a z) ∉ s.block '' Vᶜ := by
    rintro ⟨x,h,e⟩
    have he := e.trans ((s.meet _ _).mpr ⟨z,rfl,rfl⟩)
    exact h ((s.blockEmb.injective he).symm ▸ hy)
  filter_upwards [(op.isClosed_compl.isCompact.image s.oldEmb.continuous).isClosed.isOpen_compl.eventually_mem a1,
    (oq.isClosed_compl.isCompact.image s.blockEmb.continuous).isClosed.isOpen_compl.eventually_mem a2]
    with y ho hb
  obtain ⟨x|x,rfl⟩ := s.quotientMap.surjective y
  · exact hu (show x ∈ U by by_contra h; exact ho ⟨x,h,rfl⟩)
  exact hv (show x ∈ V by by_contra h; exact hb ⟨x,h,rfl⟩)

def Stage.crosses (h : Stage s t G I r) (f : W.X → W.X) (z : Wall k q) :=
  ∃ M : Y.X → Z.X,
    M ∘ s.old =ᶠ[𝓝 (a z)] h.total ∘ s.old ∘ f ∧
    M ∘ s.block =ᶠ[𝓝 (wall z)] h.total ∘ s.block ∧
    ∀ (m : ℕ) (D : Set (ModelData.Euclidean m)) (g : D → Y.X) (v : D),
      g v = s.old (a z) → ContinuousAt g v →
      (straight s.rounding D g v ↔ straight t.rounding D (M ∘ g) v)

lemma Stage.unchanged (h : Stage s t G I r) {z : Wall k q} (hz : z ∈ h.good)
    {f : W.X → W.X} (e : f =ᶠ[𝓝 (a z)] id) : h.crosses f z :=
  ⟨h.total,(e.fun_comp (h.total ∘ s.old)).symm,.rfl,fun m D g v ev _ => hz m D g v ev⟩

def protectedSet (s : Attachment W Y a) (I : Set W.X) (r : ℝ) : Set W.X :=
  closure (range a ∪ I ∪ s.rounding.left '' {p | p.2.val ∈ square r})

lemma Stage.modify [CompactSpace W.X] (h : Stage s t G I r)
    (f : W.X → W.X) (df : IsDiffeomorphism W.smooth W.smooth f)
    (fix : EqOn f id (protectedSet s I r)) :
    ∃ j : Stage s t G I r, {z | h.crosses f z} ⊆ j.good := by
  obtain ⟨cf,g,cg,hl,hr⟩ := df
  let e : W.X ≃ₜ W.X := ⟨⟨f,g,hl,hr⟩,continuous_iff_continuousAt.mpr (fun x => (cf x).1),
    continuous_iff_continuousAt.mpr (fun x => (cg x).1)⟩
  have fw (z) : e (a z) = a z := fix (subset_closure (Or.inl (Or.inl (mem_range_self z))))
  have m (x y) : s.old x = s.block y ↔ t.old ((e.trans h.oldMap) x) = t.block (G y) := by
    rw [Homeomorph.trans_apply,← h.meet,s.meet,s.meet]
    exact exists_congr fun z => and_congr_left' (by rw [← e.injective.eq_iff,fw])
  obtain ⟨H,eo,eb⟩ := descendSides s t (e.trans h.oldMap) G m
  have a1 (x) : H (s.old x) = h.total (s.old (f x)) :=
    (congrFun eo x).trans (congrFun h.oldEq (f x)).symm
  have a2 (x) : H (s.block x) = h.total (s.block x) :=
    (congrFun eb x).trans (congrFun h.blockEq x).symm
  have al : Aligned s.rounding t.rounding H.toEquiv r := by
    intro z w hw hs ht
    refine Eq.trans ?_ (h.aligned z w hw hs ht)
    by_cases u : 0 ≤ w.1
    · let p : Rim k q × leftHalf s.rounding.radius := (z,⟨w,hs.1,u⟩)
      have E : s.old (s.rounding.left p) = marked s.rounding (z,⟨w,hs⟩) :=
        s.rounding.oldChart p
      rw [← E]
      exact (a1 _).trans (congrArg (h.total ∘ s.old)
        (fix (subset_closure (Or.inr ⟨p,hw.1,rfl⟩))))
    · let p : Rim k q × quadrant s.rounding.radius :=
        (z,⟨w,hs.1,le_of_not_ge u,hw.2.resolve_left u⟩)
      have E : s.block (s.rounding.right p) = marked s.rounding (z,⟨w,hs⟩) :=
        s.rounding.blockChart p
      rw [← E]
      exact a2 _
  refine ⟨⟨e.trans h.oldMap,H,eo,eb,?_,?_,al⟩,?_⟩
  · intro x d D l p _
    exact (DGlue.diffeoPlots (f := f) (S := W.smooth) (T := W.smooth)
      ⟨cf,g,cg,hl,hr⟩ l p).trans (h.oldTests _ d D (f ∘ l) p rfl)
  · intro x hx
    have ex : e x = x := fix (subset_closure (Or.inl (Or.inr hx)))
    rw [Homeomorph.trans_apply,ex]
    exact h.relative hx
  · rintro z ⟨M,mo,mb,hm⟩
    have eq : M =ᶠ[𝓝 (s.old (a z))] H := jointGerm (s := s) z
      (mo.trans (Eventually.of_forall fun x => (a1 x).symm))
      (mb.trans (Eventually.of_forall fun x => (a2 x).symm))
    intro d D l p hp
    change straight _ D l p ↔ straight _ D (H ∘ l) p
    have both (cl : ContinuousAt l p) : M ∘ l =ᶠ[𝓝 p] H ∘ l :=
      cl.eventually (hp.symm ▸ eq : M =ᶠ[𝓝 (l p)] H)
    exact ⟨fun v => straightCongrGerm ((hm _ _ _ _ hp v.1).mp v) (both v.1),
      fun v => (hm _ _ _ _ hp (H.isEmbedding.toIsInducing.continuousAt_iff.mpr v.1)).mpr (straightCongrGerm v
        (both (H.isEmbedding.toIsInducing.continuousAt_iff.mpr v.1)).symm)⟩

/-- Only a deformation germ along the fixed set is needed. -/
lemma Stage.extend [CompactSpace W.X] (h : Stage s t G I r)
    (J : ℝ → W.X → W.X) (start : J 0 = id)
    (fixed : ∀ u : unitInterval, EqOn (J u) id (protectedSet s I r))
    (reg : ∀ u : unitInterval, ∀ x ∈ protectedSet s I r,
      ∀ᶠ y in 𝓝 x, RegularAt W J u y) :
    ∃ j : Stage s t G I r, {z | h.crosses (J 1) z} ⊆ j.good := by
  have rel := extendRegular J (show IsCompact (protectedSet s I r) from
    isClosed_closure.isCompact) isOpen_univ (fun _ => subset_univ _)
    (fun u x hx y hy eq => (fixed u hx).symm.trans (eq.trans (fixed u hy))) reg
  rw [start] at rel
  obtain ⟨f,df,_,germ⟩ := rel
  have e (x) (hx : x ∈ protectedSet s I r) : f =ᶠ[𝓝 x] J 1 := germ x hx
  obtain ⟨j,hj⟩ := h.modify f df (fun x hx =>
    (e x hx).eq_of_nhds.trans (fixed 1 hx))
  refine ⟨j,Subset.trans ?_ hj⟩
  rintro z ⟨M,mo,mb,hm⟩
  have hz : a z ∈ protectedSet s I r :=
    subset_closure (Or.inl (Or.inl (mem_range_self z)))
  exact ⟨M,mo.trans ((e _ hz).symm.fun_comp (h.total ∘ s.old)),mb,hm⟩

lemma localStepOfDeformation [CompactSpace W.X] {U : Set (Wall k q)} (ou : IsOpen U)
    (deform : ∀ h : Stage s t G I r, ∃ J : ℝ → W.X → W.X,
      J 0 = id ∧ (∀ u : unitInterval, EqOn (J u) id (protectedSet s I r)) ∧
      (∀ u : unitInterval, ∀ x ∈ protectedSet s I r, ∀ᶠ y in 𝓝 x, RegularAt W J u y) ∧
      ∀ z ∈ U ∪ interior h.good, h.crosses (J 1) z) :
    LocalStep s t G I r U := by
  intro h
  obtain ⟨J,start,fix,reg,cross⟩ := deform h
  obtain ⟨j,hj⟩ := h.extend J start fix reg
  exact ⟨j,interior_maximal (fun z hz => hj (cross z hz)) (ou.union isOpen_interior)⟩

lemma wallNotOpen (s : Attachment W Y a) (z : Wall k q) :
    range s.old ∉ 𝓝 (s.old (a z)) := by
  intro ho
  rw [(s.meet _ _).mpr ⟨z,rfl,rfl⟩] at ho
  let c : unitInterval → Handle k q := fun t =>
    (⟨t.val • z.1.val,by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1,z.1.property,mul_one]
      exact t.property.2⟩,z.2)
  have cc : Continuous c := by unfold c; fun_prop
  have e : c 1 = wall z := Prod.ext (Subtype.ext (one_smul _ _)) rfl
  rw [← e] at ho
  have ev : ∀ᶠ t in 𝓝 (1 : unitInterval), t = 1 := by
    filter_upwards [(s.blockEmb.continuous.comp cc).continuousAt ho] with t ht
    obtain ⟨x,hx⟩ := ht
    obtain ⟨v,_,hv⟩ := (s.meet _ _).mp hx
    have eq := congrArg (fun p : Handle k q => ‖p.1.val‖) hv
    change ‖v.1.val‖ = ‖t.val • z.1.val‖ at eq
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1,
      z.1.property,mul_one,v.1.property] at eq
    exact Subtype.ext eq.symm
  rw [nhds_subtype_eq_comap] at ev
  obtain ⟨D,hD,sub⟩ := Filter.mem_comap.mp ev
  have hd : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ D := mem_nhdsWithin_of_mem_nhds hD
  obtain ⟨t,ht,hp,hl⟩ := (hd.and (((show ∀ᶠ x in 𝓝 (1:ℝ), 0 < x from Ioi_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).and (show ∀ᶠ x in 𝓝[<] (1:ℝ), x < 1 from self_mem_nhdsWithin))).exists
  exact hl.ne (congrArg Subtype.val (show (⟨t,hp.le,hl.le⟩ : unitInterval) = 1 from sub ht))

lemma wallInMarked (s : Attachment W Y a) (z : Wall k q)
    (hz : ‖z.2.val‖ < 1) (p : Rim k q × angle s.rounding.radius)
    (he : marked s.rounding p = s.old (a z)) :
    p.2.val.1 = 0 ∧ 0 < p.2.val.2 := by
  let R := s.rounding
  have u : p.2.val.1 ≤ 0 := by
    by_contra! h
    let x : Rim k q × leftHalf R.radius := (p.1,⟨p.2.val,p.2.property.1,h.le⟩)
    have eq : R.left x = a z := s.oldEmb.injective ((R.oldChart x).trans he)
    exact h.ne ((R.leftFace x).mp (eq.symm ▸ s.foot.2.1 (mem_range_self z))).symm
  have v : 0 ≤ p.2.val.2 := by
    by_contra! h
    let D := {q : Rim k q × angle R.radius | q.2.val.2 < 0}
    have op : IsOpen D := isOpen_lt (by fun_prop) continuous_const
    apply wallNotOpen s z
    apply mem_of_superset (((markedOpen R).isOpenMap D op).mem_nhds ⟨p,h,he⟩)
    rintro _ ⟨x,hx,rfl⟩
    have g := x.2.property.2.resolve_right (not_le.mpr hx)
    exact ⟨_,R.oldChart (x.1,⟨x.2.val,x.2.property.1,g⟩)⟩
  let x : Rim k q × quadrant R.radius := (p.1,⟨p.2.val,p.2.property.1,u,v⟩)
  have eq : R.right x = wall z := s.blockEmb.injective
    (((R.blockChart x).trans he).trans ((s.meet _ _).mpr ⟨z,rfl,rfl⟩))
  refine ⟨(R.rightWall x).mp ⟨z,eq.symm⟩,v.lt_of_ne ?_⟩
  intro e
  have h := (R.rightFree x).mpr e.symm
  rw [eq] at h
  exact hz.ne h

end JointTopology.Reorder.Mixed

namespace JointTopology.Reorder.Mixed
open HandleData SmoothManifolds Set Filter Topology
universe u
attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact
variable {n k q : ℕ} {W Y : Body.{u} n} {a : Wall k q → W.X}
  {P : Pushout W Y a} (R : Rounding P)

lemma markedTests (p : Rim k q × angle R.radius) :
    matchesAt (seamPlots k q _) (straight R) (marked R) p := by
  intro d D f x _
  have h (c : ContinuousAt f x) := testMarked (R := R) (l := f)
    ((markedOpen R).continuous.continuousAt.comp c) .rfl
  constructor
  · intro ht
    obtain ⟨U,op,hx,F,hF,eq⟩ := ht
    have c : ContinuousAt (fun y => ((f y).1.1.val,(f y).1.2.val,(f y).2.val)) x := ((hF.continuousOn.continuousAt (op.mem_nhds hx)).comp
      continuous_subtype_val.continuousAt).congr eq
    have cf : ContinuousAt f x := by
      exact ((IsInducing.subtypeVal.continuousAt_iff.mpr c.fst).prodMk_nhds
        (IsInducing.subtypeVal.continuousAt_iff.mpr c.snd.fst)).prodMk_nhds
        (IsInducing.subtypeVal.continuousAt_iff.mpr c.snd.snd)
    exact (h cf).mpr ⟨U,op,hx,F,hF,eq⟩
  · intro ht
    exact (h ((markedOpen R).toIsInducing.continuousAt_iff.mpr ht.1)).mp ht

lemma testsOffZone {y : Y.X} (hy : y ∉ closure R.zone)
    {d : ℕ} {D : Set (ModelData.Euclidean d)} (g : D → Y.X) (p : D) (e : g p = y) :
    straight R D g p ↔ charts Y.smooth D g p := by
  subst y
  by_cases m : g p ∈ range (marked R)
  · have both (cg : ContinuousAt g p) :
        straight R D g p ↔ charts Y.smooth D g p := by
      let : Nonempty (Rim k q × angle R.radius) := ⟨m.choose⟩
      let l := Function.invFun (marked R) ∘ g
      have hl : marked R ∘ l =ᶠ[𝓝 p] g := by
        filter_upwards [cg.eventually ((markedOpen R).isOpen_range.eventually_mem m)]
          with x hx
        exact Function.invFun_eq hx
      let r := fun x => ((l x).1,R.change (l x).2)
      have eq : ∀ᶠ x in 𝓝 p, (R.change (l x).2).val = (l x).2.val := by
        filter_upwards [hl,cg.eventually (isClosed_closure.isOpen_compl.eventually_mem hy)]
          with x hx hv
        apply R.fixed
        intro h
        apply hv
        apply subset_closure
        refine ⟨r x,?_,hx⟩
        change (R.change.symm (R.change (l x).2)).val ∈ square R.support
        rwa [Homeomorph.symm_apply_apply]
      have plots : seamPlots k q (angle R.radius) D l p ↔ seamPlots k q R.domain D r p := by
        constructor <;> rintro ⟨U,o,h,F,c,he⟩ <;>
          refine ⟨U,o,h,F,c,he.trans ?_⟩ <;>
          filter_upwards [eq] with x hx <;> simp only [Function.comp_apply,r,hx]
      rw [testMarked cg hl,plots]
      refine (R.product.2 _ d D r p rfl).trans ?_
      exact ⟨fun h => CollarComparison.charts_congr h hl,fun h => CollarComparison.charts_congr h hl.symm⟩
    exact ⟨fun h => (both h.1).mp h,fun h => (both h.1).mpr h⟩
  exact straightOutside m rfl


lemma zoneClosure : closure R.zone ⊆ range (marked R) := by
  let : T2Space Y.X := Y.smooth.topologicalManifold.hausdorff
  let D := (Icc (-R.support) R.support ×ˢ Icc (-R.support) R.support) ∩
    {p : Plane | 0 ≤ p.1 ∨ 0 ≤ p.2}
  have hc : IsCompact D := (isCompact_Icc.prod isCompact_Icc).inter_right
    ((isClosed_le continuous_const continuous_fst).union
      (isClosed_le continuous_const continuous_snd))
  let : CompactSpace D := isCompact_iff_compactSpace.mp hc
  let inc : Rim k q × D → Rim k q × angle R.radius := fun p =>
    (p.1,⟨p.2.val,⟨(abs_le.mpr p.2.property.1.1).trans_lt R.small,
      (abs_le.mpr p.2.property.1.2).trans_lt R.small⟩,p.2.property.2⟩)
  have c := (markedOpen R).continuous.comp (show Continuous inc by unfold inc; fun_prop)
  refine (closure_minimal ?_ (isCompact_range c).isClosed).trans
    (fun y ⟨p,hp⟩ => ⟨inc p,hp⟩)
  rintro _ ⟨⟨z,p⟩,h,rfl⟩
  let w := R.change.symm p
  change w.val ∈ square R.support at h
  have hw : w.val ∈ D :=
    ⟨⟨abs_le.mp h.1.le,abs_le.mp h.2.le⟩,w.property.2⟩
  refine ⟨(z,⟨w.val,hw⟩),?_⟩
  exact congrArg (fun q => R.chart (z,q)) (R.change.apply_symm_apply p)

lemma wallCharts (s : Attachment W Y a) (z : Wall k q) (hz : ‖z.2.val‖ < 1) :
    (∃ p : Rim k q × angle s.rounding.radius, marked s.rounding p = s.old (a z) ∧
      p.2.val.1 = 0 ∧ 0 < p.2.val.2) ∨
    (signedPatch s.toPushout z ∧
      ∀ᶠ y in 𝓝 (s.old (a z)), matchesAt (straight s.rounding) (charts Y.smooth) id y) := by
  by_cases h : s.old (a z) ∈ closure s.rounding.zone
  · obtain ⟨p,hp⟩ := zoneClosure s.rounding h
    exact Or.inl ⟨p,hp,wallInMarked s z hz p hp⟩
  refine Or.inr ⟨s.glue z (fun g => h (subset_closure g)),?_⟩
  filter_upwards [isClosed_closure.isOpen_compl.eventually_mem h] with y hy
  exact fun _ _ g p e => testsOffZone s.rounding hy g p e

end JointTopology.Reorder.Mixed

namespace JointTopology.Reorder.Mixed
open HandleData SmoothManifolds Set Filter Topology
universe u
attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact
variable {d k q : ℕ} {A L : Closed.{u} d} {C : Cobordism A L}
    {Y Z : Body.{u} (d+1)} {a : Wall k q → C.W.X}
    {s : Attachment C.W Y a} {t : Attachment C.W Z a}
    {G : Handle k q ≃ₜ Handle k q} {b : ℝ}

lemma correctionWindow (hi : Disjoint (range C.incoming.map) (range a))
    (hb : 0 < b) (hs : b ≤ s.rounding.radius)
    {z : Wall k q} (hz : z ∉ alignedPart s b) :
    ∃ U : Set C.W.X, IsOpen U ∧ a z ∈ U ∧
      U ∩ protectedSet s (range C.incoming.map) (b/2) ⊆ range a := by
  let := C.W.smooth.topologicalManifold.hausdorff
  let := A.closed.1
  have ci : IsCompact (range C.incoming.map) := isCompact_range
    (continuous_subtype_val.comp (continuous_iff_continuousAt.mpr
      (fun x => (C.incoming.embedding.1 x).1)))
  let R := s.rounding
  let D := (Icc (-(b/2)) (b/2) ×ˢ Icc (-(b/2)) (b/2)) ∩ {p : Plane | 0 ≤ p.1}
  have hc : IsCompact D := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_const continuous_fst)
  let : CompactSpace D := isCompact_iff_compactSpace.mp hc
  have sq (w : D) : w.val ∈ square b :=
    ⟨(abs_le.mpr w.property.1.1).trans_lt (half_lt_self hb),
      (abs_le.mpr w.property.1.2).trans_lt (half_lt_self hb)⟩
  let inc : Rim k q × D → Rim k q × leftHalf R.radius := fun p =>
    (p.1,⟨p.2.val,⟨(sq p.2).1.trans_le hs,(sq p.2).2.trans_le hs⟩,p.2.property.2⟩)
  have c := R.leftProduct.1.continuous.comp (show Continuous inc by unfold inc; fun_prop)
  let B := range C.incoming.map ∪ range (R.left ∘ inc)
  have cb : IsClosed B := (ci.union (isCompact_range c)).isClosed
  refine ⟨Bᶜ,cb.isOpen_compl,?_,?_⟩
  · rintro (hx|⟨p,hp⟩)
    · exact Set.disjoint_left.mp hi hx (mem_range_self z)
    refine hz ⟨(p.1,⟨p.2.val,(inc p).2.property.1,Or.inl p.2.property.2⟩),sq p.2,?_⟩
    exact (R.oldChart (inc p)).symm.trans (congrArg s.old hp)
  · have sub : protectedSet s (range C.incoming.map) (b/2) ⊆ range a ∪ B := by
      apply closure_minimal _ ((isCompact_range s.foot.2.2.1.continuous).isClosed.union cb)
      rintro x ((hx|hx)|⟨p,hp,rfl⟩)
      · exact Or.inl hx
      · exact Or.inr (Or.inl hx)
      change p.2.val ∈ square (b/2) at hp
      exact Or.inr (Or.inr ⟨(p.1,⟨p.2.val,
        ⟨abs_le.mp hp.1.le,abs_le.mp hp.2.le⟩,p.2.property.2⟩),rfl⟩)
    exact fun x hx => (sub hx.2).resolve_right hx.1

lemma targetWall (h : Stage s t G (range C.incoming.map) b) (hb : 0 < b)
    (hs : b ≤ s.rounding.radius) (ht : b ≤ t.rounding.radius)
    {z : Wall k q} (hz : z ∉ alignedPart s b) :
    ∃ w : Wall k q, wall w = G (wall z) ∧ ‖w.2.val‖ < 1 := by
  obtain ⟨w,_,hw⟩ := (t.meet _ _).mp ((h.meet _ _).mp
    ((s.meet _ _).mpr ⟨z,rfl,rfl⟩))
  refine ⟨w,hw,lt_of_le_of_ne w.2.property ?_⟩
  intro he
  let v : Rim k q := (w.1,⟨w.2.val,he⟩)
  have zero (r : ℝ) (hr : b ≤ r) : ((0,0) : Plane) ∈ square r := by
    simp [square,hb.trans_le hr]
  have center {T : Body.{u} (d+1)} (u : Attachment C.W T a) (hu : b ≤ u.rounding.radius) :
      u.block (wall (rim v)) =
      marked u.rounding (v,⟨(0,0),zero _ hu,Or.inr le_rfl⟩) := by
    let p : quadrant u.rounding.radius := ⟨(0,0),zero _ hu,le_rfl,le_rfl⟩
    exact (congrArg u.block (u.rounding.center (v,p) rfl).symm).trans
      (u.rounding.blockChart (v,p))
  have eq : h.total (s.block (wall (rim v))) = t.block (wall w) := by
    rw [center s hs]
    exact (h.aligned v (0,0) ⟨zero _ le_rfl,Or.inr le_rfl⟩ _ ⟨zero _ ht,Or.inr le_rfl⟩).trans
      (center t ht).symm
  have ew := G.injective (t.blockEmb.injective
    (((congrFun h.blockEq (wall (rim v))).symm.trans eq).trans (congrArg t.block hw)))
  apply hz
  exact ⟨(v,⟨(0,0),zero _ hs,Or.inr le_rfl⟩),zero _ le_rfl,
    (center s hs).symm.trans ((congrArg s.block ew).trans
      ((s.meet _ _).mpr ⟨z,rfl,rfl⟩).symm)⟩

end JointTopology.Reorder.Mixed

namespace JointTopology.Reorder.Mixed
open SmoothManifolds Filter Topology CollarComparison
variable {n : ℕ} {p : Euclidean (n+1)}
  {A B : Euclidean (n+1) → Euclidean (n+1)}

lemma negativeNormal (hp : p (Fin.last n) = 0)
    (db : DifferentiableAt ℝ B p) (ib : Function.Bijective (fderiv ℝ B p))
    (face : ∀ᶠ x in 𝓝 p, x (Fin.last n) = 0 → B x (Fin.last n) = 0)
    (neg : ∀ᶠ x in 𝓝 p, x (Fin.last n) ≤ 0 → B x (Fin.last n) ≤ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ v, fderiv ℝ B p v (Fin.last n) = c * v (Fin.last n) := by
  let f := fun x : Euclidean (n+1) => p - x
  have df := (hasFDerivAt_id (𝕜 := ℝ) (0 : Euclidean (n+1))).const_sub p
  have e : f 0 = p := sub_zero _
  have d : HasFDerivAt B (fderiv ℝ B p) (f 0) := by rw [e]; exact db.hasFDerivAt
  have hd : HasFDerivAt (fun x => -B (f x)) (fderiv ℝ B p) 0 := by
    have eq : -((fderiv ℝ B p).comp (-ContinuousLinearMap.id ℝ _)) = fderiv ℝ B p := by
      ext x
      simp
    rw [← eq]
    exact (d.comp _ df).neg
  have cf : Tendsto f (𝓝 0) (𝓝 p) := by simpa [f] using (show Continuous f by unfold f; fun_prop).tendsto 0
  apply BoundaryInverse.normal_derivative_positive _ _ (by rfl) _ hd ib.2
  · filter_upwards [cf.eventually face] with x hx
    intro h; simp [hx (by simp [f,hp,h])]
  · filter_upwards [cf.eventually neg] with x hx
    intro h
    simpa using neg_nonneg.mpr (hx (by simpa [f,hp] using h))

/-- Blending smooth extensions from opposite halves does not lose rank
on the face, even for a spatially varying cutoff. -/
lemma blendInvertible (hp : p (Fin.last n) = 0)
    (da : DifferentiableAt ℝ A p) (ia : Function.Bijective (fderiv ℝ A p))
    (db : DifferentiableAt ℝ B p) (ib : Function.Bijective (fderiv ℝ B p))
    (face : ∀ᶠ x in 𝓝 p, x (Fin.last n) = 0 → A x = B x ∧ A x (Fin.last n) = 0)
    (pos : ∀ᶠ x in 𝓝 p, 0 ≤ x (Fin.last n) → 0 ≤ A x (Fin.last n))
    (neg : ∀ᶠ x in 𝓝 p, x (Fin.last n) ≤ 0 → B x (Fin.last n) ≤ 0)
    {w : Euclidean (n+1) → ℝ} (dw : DifferentiableAt ℝ w p)
    (hw : w p ∈ Set.Icc (0 : ℝ) 1) :
    Function.Bijective (fderiv ℝ (fun x => A x + w x • (B x - A x)) p) := by
  obtain ⟨a,ha,ra⟩ := BoundaryInverse.normal_derivative_positive _ _ hp _ da.hasFDerivAt
    ia.2 (face.mono fun x hx h => (hx h).2) pos
  obtain ⟨b,hb,rb⟩ := negativeNormal hp db ib (face.mono fun x hx h => by
    rw [← (hx h).1]; exact (hx h).2) neg
  have e := (face.self_of_nhds hp).1
  have diff := da.hasFDerivAt.add (dw.hasFDerivAt.smul (db.hasFDerivAt.sub da.hasFDerivAt))
  change Function.Bijective (fderiv ℝ (A + w • (B - A)) p)
  rw [diff.fderiv]
  let L := fderiv ℝ A p + (w p • (fderiv ℝ B p - fderiv ℝ A p) +
    (fderiv ℝ w p).smulRight ((B - A) p))
  have ker (v) (hv : L v = 0) : v = 0 := by
    have form : L v = fderiv ℝ A p v + w p • (fderiv ℝ B p v - fderiv ℝ A p v) := by
      simp [L,e]
    rw [form] at hv
    have z := congrFun hv (Fin.last n)
    simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,ra,rb,Pi.zero_apply] at z
    have hpos : 0 < a + w p * (b-a) := by
      rcases hw.1.eq_or_lt with h|h
      · rwa [← h,zero_mul,add_zero]
      nlinarith [mul_nonneg (sub_nonneg.mpr hw.2) ha.le,mul_pos h hb]
    have hv0 : v (Fin.last n) = 0 := (mul_eq_zero.mp (show
      (a + w p * (b-a)) * v (Fin.last n) = 0 by linarith)).resolve_left hpos.ne'
    have he := face_derivative (db.hasFDerivAt.sub da.hasFDerivAt) hp
      (face.mono fun x hx h => sub_eq_zero.mpr (hx h).1.symm) v hv0
    have he' : fderiv ℝ B p v - fderiv ℝ A p v = 0 := he
    rw [he',smul_zero,add_zero] at hv
    exact ia.1 (hv.trans (map_zero _).symm)
  have inj : Function.Injective L := fun x y h =>
    sub_eq_zero.mp (ker _ (by rw [map_sub,h,sub_self]))
  exact ⟨inj,LinearMap.injective_iff_surjective.mp (show Function.Injective L.toLinearMap from inj)⟩

open HandleData Set
variable {W : Body (n+1)} {J : ℝ → W.X → W.X}

lemma stationaryRegular {x : W.X} (t : ℝ)
    (e : ∀ᶠ y in 𝓝 x, ∀ s, J s y = y) :
    ∀ᶠ y in 𝓝 x, RegularAt W J t y := by
  filter_upwards [eventually_eventually_nhds.mpr e] with y hy
  refine regular_reparam (H := fun _ => id) (m := id) (by rw [map_id]; rfl)
    ⟨univ,univ_mem,injOn_id _⟩ (hy.mono fun _ h s => (h s).symm) ?_
  refine ⟨by rw [map_id]; rfl,⟨univ,univ_mem,injOn_id _⟩,?_⟩
  intro χ _ f hf
  have eq : ∀ᶠ z : ℝ × W.X in 𝓝 (t,y), f z.1 z.2 = id z.2 := by
    filter_upwards [continuousAt_snd.eventually hf] with z hz
    exact hz _
  refine ⟨continuousAt_snd.congr (eq.mono fun _ h => h.symm),(fun _ => id),?_,?_⟩
  · filter_upwards [continuousAt_snd.eventually (eventually_eventually_nhds.mpr hf)]
      with z hz
    exact ⟨hz.self_of_nhds _,manifoldContDiffAt_congr (smoothId W _)
      (hz.mono fun _ h => (h z.1).symm)⟩
  exact eq.mono fun _ h => ⟨h,smoothId W _⟩

/-- In source boundary coordinates the corrected map is obtained by
transporting the interpolation back through the old-side transition A. -/
lemma regularBlend {x : W.X} {j : ModelChart (n+1) W.kind W.X}
    (hj : j ∈ W.smooth.smoothStructure.val) (hk : W.kind = .halfSpace)
    (hx : (j x).val = p) (hp : p (Fin.last n) = 0)
    {t : ℝ} {F : ℝ × Euclidean (n+1) → Euclidean (n+1)}
    (rep : Represents j J F t x)
    (fix : ∀ᶠ y in 𝓝 x, y ∈ boundary W.smooth → ∀ u, J u y = y)
    (da : DifferentiableAt ℝ A p) (ia : Function.Bijective (fderiv ℝ A p))
    (db : DifferentiableAt ℝ B p) (ib : Function.Bijective (fderiv ℝ B p))
    (face : ∀ᶠ y in 𝓝 p, y (Fin.last n) = 0 → A y = B y ∧ A y (Fin.last n) = 0)
    (pos : ∀ᶠ y in 𝓝 p, 0 ≤ y (Fin.last n) → 0 ≤ A y (Fin.last n))
    (neg : ∀ᶠ y in 𝓝 p, y (Fin.last n) ≤ 0 → B y (Fin.last n) ≤ 0)
    {w : Euclidean (n+1) → ℝ} (dw : DifferentiableAt ℝ w p)
    (hw : w p ∈ Icc (0 : ℝ) 1)
    (formula : ∀ᶠ y in 𝓝[ModelData.halfSpaceSet (n+1)] p, A (F (t,y)) = A y + w y • (B y - A y)) :
    ∀ᶠ y in 𝓝 x, RegularAt W J t y := by
  subst p
  have isBd (y) (hy : y ∈ j.source) (he : (j y).val ∈ ModelData.halfSpaceFace (n+1)) :
      y ∈ boundary W.smooth := by
    refine ⟨j,hj,hy,?_⟩
    have eq : BoundaryData.modelFace (n+1) W.kind = ModelData.halfSpaceFace (n+1) := by
      rw [hk]; rfl
    rwa [eq]
  have hm := represents_model rep (show {y | y ∈ boundary W.smooth → ∀ u, J u y = y} ∈ 𝓝 x
    from fix) (fun u _ hy hb => hy hb u) isBd
  have eq : ModelData.modelSet (n+1) W.kind = ModelData.halfSpaceSet (n+1) := by
    rw [hk]; rfl
  simp only [eq] at hm
  have e : F (t,(j x).val) = (j x).val := (hm.self_of_nhds (le_of_eq hp.symm)).2 hp
  let f := fun y => F (t,y)
  have df : DifferentiableAt ℝ f (j x).val :=
    (rep.2.1.comp ((Nice.of_global contDiff_const).pair (Nice.of_global contDiff_id))).diff
  have d := (show DifferentiableAt ℝ A (f (j x).val) by rwa [show f _ = _ from e])
  have bi := blendInvertible hp da ia db ib face pos neg dw hw
  have he : A ∘ f =ᶠ[𝓝[ModelData.halfSpaceSet (n+1)] (j x).val] fun y => A y + w y • (B y - A y) := formula
  have mem : (j x).val ∈ ModelData.halfSpaceSet (n+1) := le_of_eq hp.symm
  have ud : UniqueDiffWithinAt ℝ (ModelData.halfSpaceSet (n+1)) (j x).val := uniqueDiffOn_halfSpaceSet _ _ mem
  have ed := he.fderivWithin_eq_of_mem (𝕜 := ℝ) mem
  have dm : DifferentiableAt ℝ (fun y => A y + w y • (B y - A y)) (j x).val :=
    da.add (dw.smul (db.sub da))
  rw [(d.comp _ df).fderivWithin ud,dm.fderivWithin ud] at ed
  rw [← ed,fderiv_comp _ d df] at bi
  have inj : Function.Injective (fderiv ℝ f (j x).val) :=
    fun _ _ h => bi.1 (congrArg (fderiv ℝ A (f (j x).val)) h)
  have bij : Function.Bijective (fderiv ℝ f (j x).val) :=
    ⟨inj,LinearMap.injective_iff_surjective.mp
      (show Function.Injective (fderiv ℝ f (j x).val).toLinearMap from inj)⟩
  apply regular_near hj rep bij
  simp only [eq]
  exact track_sign rep.2.1 bij hp
    (hm.mono fun z he h0 => by rw [(he (le_of_eq h0.symm)).2 h0]; exact h0)
    (hm.mono fun z he h0 => (he h0).1)


lemma inverseOnHalf {D : Set (Euclidean (n+1))} (mem : p ∈ D)
    (ud : UniqueDiffWithinAt ℝ D p)
    (da : DifferentiableAt ℝ A p) (db : DifferentiableAt ℝ B (A p))
    (e : B ∘ A =ᶠ[𝓝[D] p] id) : Function.Bijective (fderiv ℝ A p) := by
  have ed := e.fderivWithin_eq_of_mem (𝕜 := ℝ) mem
  rw [(db.comp _ da).fderivWithin ud,
    (differentiableAt_id (𝕜 := ℝ)).fderivWithin ud,
    fderiv_id,fderiv_comp _ db da] at ed
  have inj : Function.Injective (fderiv ℝ A p) := by
    intro x y h
    have eq := congrArg (fderiv ℝ B (A p)) h
    change ((fderiv ℝ B (A p)).comp (fderiv ℝ A p)) x =
      ((fderiv ℝ B (A p)).comp (fderiv ℝ A p)) y at eq
    rw [ed] at eq
    exact eq
  exact ⟨inj,LinearMap.injective_iff_surjective.mp
    (show Function.Injective (fderiv ℝ A p).toLinearMap from inj)⟩

end JointTopology.Reorder.Mixed

namespace JointTopology.Reorder.Mixed
open HandleData SmoothManifolds Set Filter Topology CollarComparison
open Surgery.Radial Surgery.TraceCharts Surgery.TraceCharts.Prepared
open scoped ContDiff
universe u
variable {n k q : ℕ}

def radialPoint (p : HandleData.Sphere k × ℝ) : V k := Real.exp p.2 • p.1.val

lemma radialOpen : IsOpenEmbedding (@radialPoint k) := by
  let U := {v : V k | v ≠ 0}
  have norm (p : HandleData.Sphere k × ℝ) : ‖radialPoint p‖ = Real.exp p.2 := by
    rw [radialPoint,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),p.1.property,mul_one]
  have mem (p : HandleData.Sphere k × ℝ) : radialPoint p ∈ U :=
    norm_pos_iff.mp ((norm p).symm ▸ Real.exp_pos _)
  let i : HandleData.Sphere k × ℝ → U := fun p => ⟨radialPoint p,mem p⟩
  let j : U → HandleData.Sphere k × ℝ := fun v =>
    (⟨normalizeV v.val,normalizeV_norm v.property⟩,Real.log ‖v.val‖)
  have nz (v : U) : ‖v.val‖ ≠ 0 := norm_ne_zero_iff.mpr v.property
  have cj : Continuous j := by
    unfold j normalizeV
    exact (((continuous_subtype_val.norm.inv₀ nz).smul continuous_subtype_val).subtype_mk _).prodMk
      (continuous_subtype_val.norm.log nz)
  have l : Function.LeftInverse j i := by
    intro p
    apply Prod.ext
    · apply Subtype.ext
      change ‖radialPoint p‖⁻¹ • radialPoint p = p.1.val
      rw [norm,radialPoint,inv_smul_smul₀ (Real.exp_pos _).ne']
    · exact (congrArg Real.log (norm p)).trans (Real.log_exp _)
  have r : Function.Surjective i := by
    intro v
    refine ⟨j v,Subtype.ext ?_⟩
    change Real.exp (Real.log ‖v.val‖) • (‖v.val‖⁻¹ • v.val) = v.val
    rw [Real.exp_log (norm_pos_iff.mpr v.property),smul_inv_smul₀ (nz v)]
  have em : IsEmbedding i := .of_leftInverse l cj (by unfold i radialPoint; fun_prop)
  have op : IsOpen U := isOpen_ne_fun continuous_id continuous_const
  exact op.isOpenEmbedding_subtypeVal.comp (em.isOpenEmbedding_of_surjective r)

lemma radialPlots {m : ℕ} {s : Set (ModelData.Euclidean m)} {x : s}
    (u : s → HandleData.Sphere k) (r : s → ℝ) :
    Good x (fun y => radialPoint (u y,r y)) ↔
      Good x (fun y => (u y).val) ∧ Good x r := by
  refine (germPolar u (fun y => Real.exp (r y)) (fun _ => Real.exp_pos _)).trans ?_
  refine and_congr_right fun _ => ⟨?_,fun h => germMap h Real.exp (by fun_prop)⟩
  rintro ⟨U,o,h,F,c,e⟩
  have hn : F x.val ≠ 0 :=
    (show F x.val = Real.exp (r x) from e.eq_of_nhds).symm ▸ (Real.exp_pos _).ne'
  let T := U ∩ F ⁻¹' {z | z ≠ 0}
  have ot : IsOpen T := c.continuousOn.isOpen_inter_preimage o
    (isOpen_ne_fun continuous_id continuous_const)
  refine ⟨T,ot,⟨h,hn⟩,fun z => Real.log (F z),
    (c.mono (show T ⊆ U from inter_subset_left)).log (fun _ ht => ht.2),?_⟩
  exact e.mono fun y hy => (congrArg Real.log hy).trans (Real.log_exp _)

def markedDomain (r : ℝ) : Set Plane := square r ∩ {p | 0 < p.2}

lemma markedDomainOpen (r : ℝ) : IsOpen (markedDomain r) :=
  ((isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_lt continuous_snd.abs continuous_const)).inter (isOpen_lt continuous_const continuous_snd)

def doubleRadial {r : ℝ} (p : Rim k q × markedDomain r) : V k × V q :=
  (radialPoint (p.1.1,p.2.val.1),radialPoint (p.1.2,p.2.val.2))

lemma doubleOpen (r : ℝ) : IsOpenEmbedding (@doubleRadial k q r) :=
  (radialOpen.prodMap radialOpen).comp ((Homeomorph.prodProdProdComm _ _ _ _).isOpenEmbedding.comp
    ((Homeomorph.refl (Rim k q)).isOpenEmbedding.prodMap
      (markedDomainOpen r).isOpenEmbedding_subtypeVal))

def singleRadial {U : Set (Wall k q)} {r : ℝ} (p : Band U r) : V k × V q :=
  (radialPoint (p.1.val.1,p.2.val),p.1.val.2.val)

lemma singleOpen {U : Set (Wall k q)} (o : IsOpen U)
    (s : U ⊆ {p | ‖p.2.val‖ < 1}) (r : ℝ) : IsOpenEmbedding (@singleRadial k q U r) := by
  let i : Wall k q → HandleData.Sphere k × V q := Prod.map id Subtype.val
  have ei : IsEmbedding i := IsEmbedding.id.prodMap IsEmbedding.subtypeVal
  have oi : IsOpen (i '' U) := by
    obtain ⟨A,oa,ea⟩ := ei.toIsInducing.isOpen_iff.mp o
    have eq : i '' U = A ∩ {p | ‖p.2‖ < 1} := by
      ext y
      constructor
      · rintro ⟨p,hp,rfl⟩
        exact ⟨show p ∈ i ⁻¹' A by rwa [ea],s hp⟩
      rintro ⟨hy,h⟩
      exact ⟨(y.1,⟨y.2,le_of_lt h⟩),by rw [← ea]; exact hy,rfl⟩
    rw [eq]
    exact oa.inter (isOpen_lt continuous_snd.norm continuous_const)
  have e : IsOpenEmbedding (i ∘ (Subtype.val : U → Wall k q)) :=
    ⟨ei.comp IsEmbedding.subtypeVal,by rw [range_comp,Subtype.range_coe]; exact oi⟩
  let j : ((HandleData.Sphere k × V q) × ℝ) ≃ₜ (HandleData.Sphere k × ℝ) × V q :=
    ⟨⟨fun p => ((p.1.1,p.2),p.1.2),fun p => ((p.1.1,p.2),p.1.2),
      fun _ => rfl,fun _ => rfl⟩,by fun_prop,by fun_prop⟩
  exact (radialOpen.prodMap (Homeomorph.refl _).isOpenEmbedding).comp
    (j.isOpenEmbedding.comp (e.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal))

lemma singlePlot {r : ℝ} {U : Set (Wall k q)} {m : ℕ}
    {D : Set (ModelData.Euclidean m)} (f : D → Band U r) (x : D) :
    bandPlots U r D f x ↔ Good x (singleRadial ∘ f) := by
  change Good x (fun y => ((f y).1.val.1.val,(f y).1.val.2.val,(f y).2.val)) ↔
    Good x (fun y => (radialPoint ((f y).1.val.1,(f y).2.val),(f y).1.val.2.val))
  rw [goodPair,goodPair,goodPair,radialPlots]
  tauto

lemma doublePlot {r : ℝ} {m : ℕ} {D : Set (ModelData.Euclidean m)}
    (f : D → Rim k q × markedDomain r) (x : D) :
    seamPlots k q (markedDomain r) D f x ↔ Good x (doubleRadial ∘ f) := by
  change Good x (fun y => ((f y).1.1.val,(f y).1.2.val,((f y).2.val.1,(f y).2.val.2))) ↔
    Good x (fun y => (radialPoint ((f y).1.1,(f y).2.val.1),
      radialPoint ((f y).1.2,(f y).2.val.2)))
  simp only [goodPair,radialPlots]
  tauto

variable {W Y : Body.{u} n} {a : Wall k q → W.X}
    {s : Attachment W Y a}

/-- A chart on the topological pushout with the straight tests. Only its
germ is specified. The functions have arbitrary values off their patches. -/
structure WallChart (s : Attachment W Y a) (y : Y.X) where
  read : Y.X → ModelData.Euclidean n
  write : ModelData.Euclidean n → Y.X
  left : ∀ᶠ z in 𝓝 y, write (read z) = z
  right : ∀ᶠ z in 𝓝 (read y), read (write z) = z
  forward : ∀ᶠ z in 𝓝 y, ContinuousAt read z
  backward : ∀ᶠ z in 𝓝 (read y), ContinuousAt write z
  tests : ∀ᶠ z in 𝓝 y, ∀ {d : ℕ} (D : Set (ModelData.Euclidean d)) (g : D → Y.X)
    (p : D), g p = z → ContinuousAt g p →
      (straight s.rounding D g p ↔ Good p (read ∘ g))

lemma WallChart.ofPair {T : Type} [TopologicalSpace T] (p : T)
    {j : T → Y.X} {i : T → V k × V q} (hj : IsOpenEmbedding j) (hi : IsOpenEmbedding i)
    (tests : ∀ᶠ z in 𝓝 p, matchesAt (ambient i) (straight s.rounding) j z) :
    Nonempty (WallChart s (j p)) := by
  let e : (V k × V q) ≃L[ℝ] ModelData.Euclidean n :=
    by apply ContinuousLinearEquiv.ofFinrankEq; simpa [V,ModelData.Euclidean,Module.finrank_prod] using s.foot.1
  let l := e ∘ i
  have hl : IsOpenEmbedding l := e.toHomeomorph.isOpenEmbedding.comp hi
  let : Nonempty T := ⟨p⟩
  let r := Function.invFun j
  let b := Function.invFun l
  have rj : Function.LeftInverse r j := Function.leftInverse_invFun hj.injective
  have bl : Function.LeftInverse b l := Function.leftInverse_invFun hl.injective
  have cr (x : T) : ContinuousAt r (j x) := by
    apply hj.toIsInducing.continuousAt_iff.mpr
    apply continuousAt_id.congr
    filter_upwards [hj.isOpen_range.eventually_mem (mem_range_self x)] with y hy
    exact (Function.invFun_eq hy).symm
  have cb (x : T) : ContinuousAt b (l x) := by
    apply hl.toIsInducing.continuousAt_iff.mpr
    apply continuousAt_id.congr
    filter_upwards [hl.isOpen_range.eventually_mem (mem_range_self x)] with y hy
    exact (Function.invFun_eq hy).symm
  refine ⟨l ∘ r,j ∘ b,?_,?_,?_,?_,?_⟩
  · rw [← hj.map_nhds_eq]
    exact eventually_map.mpr (Eventually.of_forall fun x => by simp only [Function.comp_apply,rj _,bl _])
  · rw [Function.comp_apply,rj p,← hl.map_nhds_eq]
    exact eventually_map.mpr (Eventually.of_forall fun x => by simp only [Function.comp_apply,rj _,bl _])
  · rw [← hj.map_nhds_eq]
    exact eventually_map.mpr (Eventually.of_forall fun x => hl.continuous.continuousAt.comp (cr x))
  · rw [Function.comp_apply,rj p,← hl.map_nhds_eq]
    exact eventually_map.mpr (Eventually.of_forall fun x => hj.continuous.continuousAt.comp (cb x))
  rw [← hj.map_nhds_eq]
  apply eventually_map.mpr
  filter_upwards [tests] with x hx
  intro d D g v hv cg
  have eq : j ∘ r ∘ g =ᶠ[𝓝 v] g := by
    filter_upwards [cg.eventually (hj.isOpen_range.eventually_mem ⟨x,hv.symm⟩)] with y hy
    exact Function.invFun_eq hy
  have h := hx d D (r ∘ g) v (by rw [Function.comp_apply,hv,rj x])
  constructor
  · intro t
    have h' : Good v (i ∘ r ∘ g) := h.mpr (straightCongrGerm t eq.symm)
    exact germMap h' e e.contDiff
  · intro t
    have h' := germMap t e.symm e.symm.contDiff
    change Good v (fun y => e.symm (e (i (r (g y))))) at h'
    simp only [ContinuousLinearEquiv.symm_apply_apply] at h'
    exact straightCongrGerm (h.mp h') eq

theorem wallChartExists (s : Attachment W Y a) (z : Wall k q) (hz : ‖z.2.val‖ < 1) :
    Nonempty (WallChart s (s.old (a z))) := by
  rcases wallCharts s z hz with ⟨p,hp,_,hv⟩ | ⟨⟨U,r,ou,zu,hr,sub,j,l,h,hj,_,_,base,gl⟩,agree⟩
  · let R := s.rounding
    have inc : markedDomain R.radius ⊆ angle R.radius :=
      fun _ h => ⟨h.1,Or.inr (le_of_lt h.2)⟩
    let i := Prod.map (id : Rim k q → _) (inclusion inc)
    have oi : IsOpenEmbedding i := IsOpenEmbedding.id.prodMap
      (.inclusion inc ((markedDomainOpen _).preimage continuous_subtype_val))
    let x : Rim k q × markedDomain R.radius := (p.1,⟨p.2.val,p.2.property.1,hv⟩)
    rw [← hp]
    apply WallChart.ofPair (s := s) x ((markedOpen R).comp oi) (doubleOpen _)
    apply Eventually.of_forall
    intro y m D f v _
    exact (doublePlot f v).symm.trans (markedTests R _ m D (i ∘ f) v rfl)
  · let x : Band U r := (⟨z,zu⟩,⟨0,neg_lt_zero.mpr hr,hr⟩)
    let y : U × Ico (0:ℝ) r := (x.1,⟨0,le_rfl,hr⟩)
    have e : j x = s.old (a z) := (gl y x.2 rfl).1.trans (congrArg s.old (base y rfl).1)
    rw [← e] at agree ⊢
    apply WallChart.ofPair (s := s) x hj.1 (singleOpen ou sub r)
    filter_upwards [hj.1.continuous.continuousAt.eventually agree] with w hw
    intro m D f v eh
    exact (singlePlot f v).symm.trans ((hj.2 _ m D f v rfl).trans
      (hw m D (j ∘ f) v (congrArg j eh)).symm)

lemma oldWallTest (s : Attachment W Y a) (z : Wall k q) (hz : ‖z.2.val‖ < 1)
    {m : ℕ} {D : Set (ModelData.Euclidean m)} {f : D → W.X} {p : D}
    (cf : ContinuousAt f p) (ep : f p = a z) :
    charts W.smooth D f p ↔ straight s.rounding D (s.old ∘ f) p := by
  rcases wallCharts s z hz with ⟨w,hw,hu,_⟩ | ⟨⟨U,r,_,zu,hr,_,j,l,h,hj,hl,_,base,gl⟩,agree⟩
  · let R := s.rounding
    let v : Rim k q × leftHalf R.radius := (w.1,⟨w.2.val,w.2.property.1,hu.ge⟩)
    have ev : R.left v = a z := s.oldEmb.injective ((R.oldChart v).trans hw)
    exact onSide R.leftProduct s.oldEmb (fun _ t => ⟨t.1,Or.inl t.2⟩)
      R.oldChart (fun h => h.1) (fun h e => charts_congr h e) v _ D f p (ep.trans ev.symm)
  · let v : U × Ico (0:ℝ) r := (⟨z,zu⟩,⟨0,le_rfl,hr⟩)
    let b : U × Ico (0:ℝ) r → Band U r :=
      fun x => (x.1,⟨x.2.val,(neg_lt_zero.mpr hr).trans_le x.2.property.1,x.2.property.2⟩)
    have eq : j ∘ b = s.old ∘ l := funext fun x => (gl x (b x).2 rfl).1
    have aux : charts W.smooth D f p ↔ charts Y.smooth D (s.old ∘ f) p := by
      let : Nonempty (U × Ico (0:ℝ) r) := ⟨v⟩
      let g := Function.invFun l ∘ f
      have e : l ∘ g =ᶠ[𝓝 p] f := by
        filter_upwards [cf.eventually (hl.1.isOpen_range.eventually_mem
          ⟨v,(base v rfl).1.trans ep.symm⟩)] with x hx
        exact Function.invFun_eq hx
      have E := (hl.2 _ m D g p rfl).symm.trans (hj.2 _ m D (b ∘ g) p rfl)
      rw [← Function.comp_assoc j b g,eq] at E
      exact ⟨fun h => charts_congr (E.mp (charts_congr h e.symm)) (e.fun_comp s.old),
        fun h => charts_congr (E.mpr (charts_congr h (e.fun_comp s.old).symm)) e⟩
    exact aux.trans (agree.self_of_nhds m D (s.old ∘ f) p (congrArg s.old ep)).symm

lemma blockWallTest (s : Attachment W Y a) (z : Wall k q) (hz : ‖z.2.val‖ < 1)
    {m : ℕ} {D : Set (ModelData.Euclidean m)} {f : D → Handle k q} {p : D}
    (cf : ContinuousAt f p) (ep : f p = wall z) :
    handlePlots k q D f p ↔ straight s.rounding D (s.block ∘ f) p := by
  have join := (s.meet _ _).mpr ⟨z,rfl,rfl⟩
  rcases wallCharts s z hz with ⟨w,hw,hu,hv⟩ | ⟨⟨U,r,_,zu,hr,_,j,l,h,hj,_,hh,base,gl⟩,agree⟩
  · let R := s.rounding
    let v : Rim k q × quadrant R.radius := (w.1,⟨w.2.val,w.2.property.1,hu.le,hv.le⟩)
    have ev : R.right v = wall z :=
      s.blockEmb.injective ((R.blockChart v).trans (hw.trans join))
    refine onSide R.rightProduct s.blockEmb (fun _ t => ⟨t.1,Or.inr t.2.2⟩)
      R.blockChart ?_ ?_ v _ D f p (ep.trans ev.symm)
    · intro d S g x t
      have b : ContinuousAt (fun y => ((g y).1.val,(g y).2.val)) x := germContinuous t
      exact (IsInducing.subtypeVal.continuousAt_iff.mpr b.fst).prodMk_nhds
        (IsInducing.subtypeVal.continuousAt_iff.mpr b.snd)
    · intro d S g g' x t e
      exact germChange (e.fun_comp (fun y : Handle k q => (y.1.val,y.2.val))) t
  · let v : U × Ico (0:ℝ) r := (⟨z,zu⟩,⟨0,le_rfl,hr⟩)
    let b : U × Ico (0:ℝ) r → Band U r :=
      fun x => (x.1,⟨-x.2.val,neg_lt_neg x.2.property.2,(neg_nonpos.mpr x.2.property.1).trans_lt hr⟩)
    have eq : j ∘ b = s.block ∘ h := funext fun x =>
      (gl x ⟨x.2.val,(neg_lt_zero.mpr hr).trans_le x.2.property.1,x.2.property.2⟩ rfl).2 _ rfl
    let : Nonempty (U × Ico (0:ℝ) r) := ⟨v⟩
    let g := Function.invFun h ∘ f
    have e : h ∘ g =ᶠ[𝓝 p] f := by
      filter_upwards [cf.eventually (hh.1.isOpen_range.eventually_mem
        ⟨v,(base v rfl).2.trans ep.symm⟩)] with x hx
      exact Function.invFun_eq hx
    have E : handlePlots k q D (h ∘ g) p ↔ charts Y.smooth D (s.block ∘ h ∘ g) p := by
      rw [← Function.comp_assoc s.block h g,← eq]
      refine (hh.2 _ m D g p rfl).symm.trans (Iff.trans ?_ (hj.2 _ m D (b ∘ g) p rfl))
      change Good p (fun y => ((g y).1.val.1.val,(g y).1.val.2.val,(g y).2.val)) ↔
        Good p (fun y => ((g y).1.val.1.val,(g y).1.val.2.val,-(g y).2.val))
      simp only [goodPair]
      exact and_congr_right fun _ => and_congr_right fun _ =>
        ⟨Good.neg,fun t => by simpa only [neg_neg] using t.neg⟩
    have he := e.fun_comp (fun y : Handle k q => (y.1.val,y.2.val))
    refine Iff.trans ?_ (agree.self_of_nhds m D (s.block ∘ f) p
      ((congrArg s.block ep).trans join.symm)).symm
    exact ⟨fun t => charts_congr (E.mp (germChange he.symm t)) (e.fun_comp s.block),
      fun t => germChange he (E.mpr (charts_congr t (e.fun_comp s.block).symm))⟩

end JointTopology.Reorder.Mixed

namespace JointTopology.Reorder.Mixed
open HandleData SmoothManifolds Set Filter Topology CollarComparison
open Surgery.Radial Surgery.TraceCharts Surgery.TraceCharts.Prepared
open scoped ContDiff
universe u
variable {n k q : ℕ} {W Y : Body.{u} n} {a : Wall k q → W.X}
    {s : Attachment W Y a}

lemma goodNice {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} {D : Set (ModelData.Euclidean m)} {g : D → E} {p : D}
    (hg : Good p g) {f : E → F} (h : Nice f (g p)) : Good p (f ∘ g) := by
  obtain ⟨_,ho,hp,hc⟩ := h
  exact ambient_comp (i := id) (f := g) hg ho hp hc

lemma goodExtension {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set (ModelData.Euclidean m)} {g : D → E} {p : D}
    (h : Good p g) : ∃ G, Nice G p.val ∧ G ∘ Subtype.val =ᶠ[𝓝 p] g := by
  obtain ⟨U,o,hp,G,c,e⟩ := h
  exact ⟨G,⟨U,o,hp,c⟩,e⟩

lemma WallChart.recenter {y : Y.X} (c : WallChart s y) :
    ∀ᶠ z in 𝓝 y, ∃ d : WallChart s z, d.read = c.read ∧ d.write = c.write := by
  filter_upwards [eventually_eventually_nhds.mpr c.left,
    eventually_eventually_nhds.mpr c.forward,eventually_eventually_nhds.mpr c.tests,
    c.forward.self_of_nhds.eventually (eventually_eventually_nhds.mpr c.backward),
    c.forward.self_of_nhds.eventually (eventually_eventually_nhds.mpr c.right)]
    with z hl hf ht hb hr
  exact ⟨⟨c.read,c.write,hl,hr,hf,hb,ht⟩,rfl,rfl⟩

lemma WallChart.extend {X : Type*} [TopologicalSpace X] {i : X → Y.X}
    (hi : IsEmbedding i) {x : X} (c : WallChart s (i x))
    {f : X → ModelData.Euclidean n}
    (plot : ∀ (D : Set (ModelData.Euclidean n)) (g : D → X) (p : D),
      g p = x → ContinuousAt g p → straight s.rounding D (i ∘ g) p → Good p (f ∘ g)) :
    ∃ F, Nice F (c.read (i x)) ∧ F ∘ c.read ∘ i =ᶠ[𝓝 x] f := by
  let : Nonempty X := ⟨x⟩
  let D := c.write ⁻¹' range i
  have h := c.left.self_of_nhds
  let p : D := ⟨c.read (i x),x,h.symm⟩
  let g : D → X := fun z => Function.invFun i (c.write z.val)
  have e (z : D) : i (g z) = c.write z.val := Function.invFun_eq z.property
  have ep : g p = x := hi.injective ((e p).trans h)
  have cg : ContinuousAt g p := by
    apply hi.toIsInducing.continuousAt_iff.mpr
    have c0 : ContinuousAt c.write p.val := c.backward.self_of_nhds
    exact (c0.comp (show ContinuousAt (fun z : D => z.val) p from continuousAt_subtype_val)).congr
      (Eventually.of_forall fun z => (e z).symm)
  have test : straight s.rounding D (i ∘ g) p := by
    apply (c.tests.self_of_nhds D (i ∘ g) p (congrArg i ep)
      (hi.continuous.continuousAt.comp cg)).mpr
    refine ⟨univ,isOpen_univ,mem_univ _,id,contDiffOn_id,?_⟩
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      (show ∀ᶠ u in 𝓝 p.val, c.read (c.write u) = u from c.right)] with z hz
    exact hz.symm.trans (congrArg c.read (e z).symm)
  obtain ⟨F,hF,eq⟩ := goodExtension (plot D g p ep cg test)
  refine ⟨F,hF,?_⟩
  
  rw [IsInducing.subtypeVal.nhds_eq_comap] at eq
  obtain ⟨V,hV,hv⟩ := Filter.mem_comap.mp eq
  filter_upwards [hi.continuous.continuousAt.eventually c.left,
    (c.forward.self_of_nhds.comp hi.continuous.continuousAt) hV] with z hz hV'
  let w : D := ⟨c.read (i z),z,hz.symm⟩
  exact (show F w.val = f (g w) from hv hV').trans
    (congrArg f (hi.injective ((e w).trans hz)))

lemma WallChart.change {y : Y.X} (c : WallChart s y)
    {F : ModelData.Euclidean n → ModelData.Euclidean n} (h : Nice F (c.read y))
    (bi : Function.Bijective (fderiv ℝ F (c.read y))) :
    ∃ d : WallChart s y, d.read = F ∘ c.read := by
  obtain ⟨U,o,hU,cF⟩ := h
  obtain ⟨j,hj,rfl,cj⟩ := smoothInverse o cF hU bi.1
  have cf := c.forward.self_of_nhds
  have ct := j.symm.continuousAt (j.map_source hj)
  have ct' : Tendsto j.symm (𝓝 (j (c.read y))) (𝓝 (c.read y)) := by
    simpa only [j.left_inv hj] using ct.tendsto
  refine ⟨⟨j ∘ c.read,c.write ∘ j.symm,?_,?_,?_,?_,?_⟩,rfl⟩
  · filter_upwards [c.left,cf.eventually (j.open_source.eventually_mem hj)] with x e hx
    simp only [Function.comp_apply,j.left_inv hx,e]
  · filter_upwards [ct'.eventually c.right,j.open_target.eventually_mem (j.map_source hj)]
      with x e hx
    simp only [Function.comp_apply,e,j.right_inv hx]
  · filter_upwards [c.forward,cf.eventually (j.open_source.eventually_mem hj)] with z hz hs
    exact (j.continuousAt hs).comp hz
  · filter_upwards [ct'.eventually c.backward,j.open_target.eventually_mem (j.map_source hj)]
      with z hz hs
    exact hz.comp (j.symm.continuousAt hs)
  filter_upwards [c.tests,c.forward,cf.eventually (j.open_source.eventually_mem hj),
    cf.eventually (o.eventually_mem hU)] with z hz cz hs hu
  intro m D g p ep cg
  subst z
  rw [hz _ _ _ rfl cg]
  constructor
  · exact fun t => goodNice t ⟨U,o,hu,cF⟩
  · intro t
    have a := goodNice (f := j.symm) t ⟨_,j.open_target,j.map_source hs,cj⟩
    apply germChange _ a
    filter_upwards [(cz.comp cg).eventually (j.open_source.eventually_mem hs)] with x hx
    exact j.left_inv hx

lemma WallChart.adapt {z : Wall k q} (hz : ‖z.2.val‖ < 1)
    (c : WallChart s (s.old (a z))) {j : ModelChart n W.kind W.X}
    (hj : j ∈ W.smooth.smoothStructure.val) (hx : a z ∈ j.source) :
    ∃ d : WallChart s (s.old (a z)), d.read ∘ s.old =ᶠ[𝓝 (a z)] fun x => (j x).val := by
  obtain ⟨K,hK,ek⟩ := c.extend s.oldEmb (f := fun x => (j x).val)
    (fun D g p ep cg t =>
      ((oldWallTest s z hz cg ep).mpr t).2 j hj (ep.symm ▸ hx))
  have hp := j.map_source hx
  have ej := j.left_inv hx
  have g := chart_symm_identity_plot (R := W.smooth) hj hp
  have t := (oldWallTest s z hz g.1 ej).mp g
  obtain ⟨L,hL,el⟩ := goodExtension
    ((c.tests.self_of_nhds _ _ _ (congrArg s.old ej) t.1).mp t)
  have eL : L (j (a z)).val = c.read (s.old (a z)) :=
    el.eq_of_nhds.trans (congrArg (c.read ∘ s.old) ej)
  have e : K ∘ L =ᶠ[𝓝[ModelData.modelSet n W.kind] (j (a z)).val] id := by
    rw [nhdsWithin_eq_map_subtype_coe (j (a z)).property]
    apply eventually_map.mpr
    have et : Tendsto j.symm (𝓝 (j (a z))) (𝓝 (a z)) := by simpa only [ej] using g.1.tendsto
    filter_upwards [el,et.eventually ek,j.open_target.eventually_mem hp] with w ew ew' ht
    exact (congrArg K ew).trans (ew'.trans (congrArg Subtype.val (j.right_inv ht)))
  have dk := hK.diff
  rw [← eL] at dk
  have ud := uniqueDiffOn_modelSet n W.kind _ (j (a z)).property

  have ed := e.fderivWithin_eq_of_mem (𝕜 := ℝ) (j (a z)).property
  rw [(dk.comp _ hL.diff).fderivWithin ud,(differentiableAt_id (𝕜 := ℝ)).fderivWithin ud,
    fderiv_id,fderiv_comp _ dk hL.diff,eL] at ed
  have sur : Function.Surjective (fderiv ℝ K (c.read (s.old (a z)))) := by
    intro v
    exact ⟨fderiv ℝ L (j (a z)).val v,show ((fderiv ℝ K (c.read (s.old (a z)))).comp (fderiv ℝ L (j (a z)).val)) v = v
      by rw [ed]; rfl⟩
  obtain ⟨d,hd⟩ := c.change hK ⟨LinearMap.injective_iff_surjective.mpr
    (show Function.Surjective (fderiv ℝ K (c.read (s.old (a z)))).toLinearMap from sur),sur⟩
  exact ⟨d,by rw [hd]; exact ek⟩

end JointTopology.Reorder.Mixed

namespace JointTopology.Reorder.Mixed
open HandleData SmoothManifolds Set Filter Topology CollarComparison
open Surgery.Radial Surgery.TraceCharts Surgery.TraceCharts.Prepared
open scoped ContDiff
universe u
attribute [local instance] Surgery.Radial.ballCompact
variable {n k q : ℕ} {W Y Z : Body.{u} (n+1)} {a : Wall k q → W.X}
    {s : Attachment W Y a} {t : Attachment W Z a}

lemma blockComplement (s : Attachment W Y a) (y : Y.X) :
    y ∈ range s.block ↔ range s.old ∉ 𝓝 y := by
  let := Y.smooth.topologicalManifold.hausdorff
  constructor
  · rintro ⟨v,rfl⟩ h
    obtain ⟨x,hx⟩ := mem_of_mem_nhds h
    obtain ⟨z,rfl,_⟩ := (s.meet _ _).mp hx
    rw [← hx] at h
    exact wallNotOpen s z h
  intro h
  by_contra hy
  apply h
  filter_upwards [(isCompact_range s.blockEmb.continuous).isClosed.isOpen_compl.eventually_mem hy]
    with y' hy'
  obtain ⟨v|v,rfl⟩ := s.quotientMap.surjective y'
  · exact mem_range_self v
  exact (hy' (mem_range_self v)).elim

abbrev SpaceAt (n : ℕ) := ModelData.Euclidean (n+1)
def heightAt (v : SpaceAt n) := v (Fin.last n)
lemma heightContinuous : Continuous (@heightAt n) := continuous_apply _

structure SideChart (s : Attachment W Y a) (z : Wall k q) extends WallChart s (s.old (a z)) where
  j : ModelChart (n+1) W.kind W.X
  hj : j ∈ W.smooth.smoothStructure.val
  hx : a z ∈ j.source
  kind : W.kind = .halfSpace
  old : read ∘ s.old =ᶠ[𝓝 (a z)] fun x => (j x).val

variable {z : Wall k q}

lemma sideChartExists (s : Attachment W Y a) (z : Wall k q) (hz : ‖z.2.val‖ < 1) :
    Nonempty (SideChart s z) := by
  obtain ⟨c⟩ := wallChartExists s z hz
  obtain ⟨j,hj,hx,hface⟩ := s.foot.2.1 (mem_range_self z)
  obtain ⟨d,hd⟩ := c.adapt hz hj hx
  have hh : ∀ b, ∀ x ∈ BoundaryData.modelFace (n+1) b, b = ModelKind.halfSpace := by
    rintro (_|_) _ h
    · rfl
    · contradiction
  exact ⟨⟨d,j,hj,hx,hh _ _ hface,hd⟩⟩

namespace SideChart
variable (c : SideChart s z)

abbrev center := c.read (s.old (a z))
lemma centerEq : c.center = (c.j (a z)).val := c.old.eq_of_nhds
include c in
lemma model : ModelData.modelSet (n+1) W.kind = ModelData.halfSpaceSet (n+1) := by
  rw [c.kind]; rfl

lemma sides : ∀ᶠ y in 𝓝 c.center, c.write y ∈ range s.old ↔ 0 ≤ heightAt y := by
  have ar : ∀ᶠ y in 𝓝 (s.old (a z)), y ∈ range s.old → 0 ≤ heightAt (c.read y) := by
    apply eventually_nhdsWithin_iff.mp
    rw [← s.oldEmb.map_nhds_eq]
    apply eventually_map.mpr
    filter_upwards [c.old] with x e
    change c.read (s.old x) = (c.j x).val at e
    rw [e]
    exact (show (c.j x).val ∈ ModelData.halfSpaceSet (n+1) by rw [← c.model]; exact (c.j x).property)
  have inv : Tendsto c.write (𝓝 c.center) (𝓝 (s.old (a z))) := by
    simpa only [c.left.self_of_nhds] using c.backward.self_of_nhds.tendsto
  have b : ∀ᶠ y in 𝓝 c.center, 0 ≤ heightAt y → c.write y ∈ range s.old := by
    apply (eventually_nhdsWithin_iff (s := ModelData.halfSpaceSet (n+1))).mp
    rw [← c.model,c.centerEq,← map_nhds_subtype_val (c.j (a z))]
    apply eventually_map.mpr
    have cj : Tendsto c.j.symm (𝓝 (c.j (a z))) (𝓝 (a z)) := by
      simpa only [c.j.left_inv c.hx] using (c.j.symm.continuousAt (c.j.map_source c.hx)).tendsto
    filter_upwards [cj.eventually c.old,c.j.open_target.eventually_mem (c.j.map_source c.hx),
      cj.eventually (s.oldEmb.continuous.continuousAt.eventually c.left)] with x e hx he
    refine ⟨c.j.symm x,?_⟩
    change c.read (s.old (c.j.symm x)) = (c.j (c.j.symm x)).val at e
    rw [c.j.right_inv hx] at e
    exact he.symm.trans (congrArg c.write e)
  filter_upwards [b,inv.eventually ar,c.right] with y h g e
  exact ⟨fun hy => e ▸ g hy,h⟩

lemma bothSides : ∀ᶠ y in 𝓝 c.center,
    (c.write y ∈ range s.old ↔ 0 ≤ heightAt y) ∧
    (c.write y ∈ range s.block ↔ heightAt y ≤ 0) := by
  have inv : Tendsto c.write (𝓝 c.center) (𝓝 (s.old (a z))) := by
    simpa only [c.left.self_of_nhds] using c.backward.self_of_nhds.tendsto
  filter_upwards [eventually_eventually_nhds.mpr c.sides,c.backward,c.right,
    inv.eventually c.forward,inv.eventually (eventually_eventually_nhds.mpr c.left)]
    with y sy cy ry cr le
  refine ⟨sy.self_of_nhds,?_⟩
  rw [blockComplement,← not_lt]
  apply not_congr
  constructor
  · intro h
    have hm : ModelData.halfSpaceSet (n+1) ∈ 𝓝 y := by
      filter_upwards [sy,cy h] with v hv h'
      exact hv.mp h'
    have hy : 0 ≤ heightAt y := show y ∈ ModelData.halfSpaceSet (n+1) from mem_of_mem_nhds hm
    exact hy.lt_of_ne fun he => (mem_modelFace_iff_not_mem_interior
      (kind := .halfSpace) (n := n+1) ⟨y,hy⟩).mp he.symm (mem_interior_iff_mem_nhds.mpr hm)
  intro h
  have rt : Tendsto c.read (𝓝 (c.write y)) (𝓝 y) := by simpa only [ry] using cr.tendsto
  filter_upwards [le,rt.eventually sy,rt.eventually
    (heightContinuous.continuousAt.eventually (Ioi_mem_nhds h))] with x hx sx px
  rw [← hx]
  exact sx.mpr (le_of_lt px)

lemma zero : heightAt c.center = 0 := by
  have h := c.bothSides.self_of_nhds
  rw [show c.write c.center = _ from c.left.self_of_nhds] at h
  exact le_antisymm (h.2.mp ⟨wall z,((s.meet _ _).mpr ⟨z,rfl,rfl⟩).symm⟩)
    (h.1.mp (mem_range_self _))

end SideChart
end JointTopology.Reorder.Mixed

namespace JointTopology.Reorder.Mixed
open HandleData SmoothManifolds Set Filter Topology CollarComparison
open Surgery.Radial Surgery.TraceCharts Surgery.TraceCharts.Prepared
open scoped ContDiff
universe u
variable {n k q : ℕ} {W Y Z : Body.{u} (n+1)} {a : Wall k q → W.X}
    {s : Attachment W Y a} {t : Attachment W Z a} {z w : Wall k q}
    {G : Handle k q ≃ₜ Handle k q} {I : Set W.X} {r : ℝ}

lemma SideChart.inv (c : SideChart s z) :
    Tendsto c.write (𝓝 c.center) (𝓝 (s.old (a z))) := by
  simpa only [c.left.self_of_nhds] using c.backward.self_of_nhds.tendsto

lemma SideChart.recenter (c : SideChart s z) :
    ∀ᶠ u in 𝓝 z, ∃ d : SideChart s u, d.read = c.read ∧ d.write = c.write ∧ d.j = c.j := by
  have ca := s.foot.2.2.1.continuous
  filter_upwards [(s.oldEmb.continuous.comp ca).continuousAt.eventually c.toWallChart.recenter,
    ca.continuousAt.eventually (eventually_eventually_nhds.mpr c.old),
    ca.continuousAt.eventually (c.j.open_source.eventually_mem c.hx)]
    with u hu he hj
  obtain ⟨d,ed,ew⟩ := hu
  exact ⟨⟨d,c.j,c.hj,hj,c.kind,by rw [ed]; exact he⟩,ed,ew,rfl⟩

lemma Stage.base (h : Stage s t G I r) (e : G (wall z) = wall w) :
    h.total (s.old (a z)) = t.old (a w) := by
  rw [(s.meet _ _).mpr ⟨z,rfl,rfl⟩,(t.meet _ _).mpr ⟨w,rfl,rfl⟩]
  exact (congrFun h.blockEq _).trans (congrArg t.block e)

lemma Stage.baseOld (h : Stage s t G I r) (e : G (wall z) = wall w) :
    h.oldMap (a z) = a w :=
  t.oldEmb.injective ((congrFun h.oldEq _).symm.trans (h.base e))

def TestsSide {X : Type*} [TopologicalSpace X] (P : Plots X)
    (s : Attachment W Y a) (i : X → Y.X) (x : X) :=
  ∀ {m : ℕ} {D : Set (ModelData.Euclidean m)} {f : D → X} {p : D},
    ContinuousAt f p → f p = x → (P D f p ↔ straight s.rounding D (i ∘ f) p)

def Transition (c : SideChart s z) (d : SideChart t w) (H : Y.X ≃ₜ Z.X)
    (L : Set (SpaceAt n)) (A : SpaceAt n → SpaceAt n) :=
  A =ᶠ[𝓝[L] c.center] d.read ∘ H ∘ c.write

lemma extendSide {X : Type*} [TopologicalSpace X] {i : X → Y.X} {j : X → Z.X}
    {x y : X} (hi : IsEmbedding i) (_hj : IsEmbedding j)
    (P : Plots X) (si : TestsSide P s i x) (tj : TestsSide P t j y)
    (c : SideChart s z) (d : SideChart t w)
    (ex : i x = s.old (a z)) (ey : j y = t.old (a w))
    (H : Y.X ≃ₜ Z.X) (F : X ≃ₜ X) (hf : F x = y)
    (eq : H ∘ i = j ∘ F) (sm : ∀ x, matchesAt P P F x)
    {L : Set (SpaceAt n)} (side : ∀ᶠ v in 𝓝 c.center, v ∈ L → c.write v ∈ range i) :
    ∃ A, Nice A c.center ∧ Transition c d H L A := by
  have aux : ∃ A, Nice A c.center ∧ A ∘ c.read ∘ i =ᶠ[𝓝 x] d.read ∘ H ∘ i := by
    have f : ∀ (u : Y.X) (b : WallChart s u), i x = u →
        ∃ A, Nice A (b.read u) ∧ A ∘ b.read ∘ i =ᶠ[𝓝 x] d.read ∘ H ∘ i := by
      rintro _ b rfl
      apply b.extend hi
      intro D g p ep cg ht
      have test := (sm _ _ D g p rfl).mp ((si cg ep).mpr ht)
      have t' := (tj (F.continuous.continuousAt.comp cg)
        ((congrArg F ep).trans hf)).mp test
      have result := (d.tests.self_of_nhds _ _ _ (show (j ∘ F ∘ g) p = t.old (a w)
        from (congrArg j ((congrArg F ep).trans hf)).trans ey) t'.1).mp t'
      rwa [eq]
    exact f _ c.toWallChart ex
  obtain ⟨A,hA,he⟩ := aux
  refine ⟨A,hA,?_⟩
  have e : ∀ᶠ y' in 𝓝 (s.old (a z)), y' ∈ range i → A (c.read y') = d.read (H y') := by
    have g : ∀ᶠ y' in 𝓝 (i x), y' ∈ range i → A (c.read y') = d.read (H y') := by
      apply eventually_nhdsWithin_iff.mp
      rw [← hi.map_nhds_eq]
      exact eventually_map.mpr he
    rwa [ex] at g
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [side,c.inv.eventually e,c.right] with v hv ev rv
  intro h
  exact (congrArg A rv.symm).trans (ev (hv h))

lemma SideChart.transRange (c : SideChart s z) (_d : SideChart t w)
    {H : Y.X ≃ₜ Z.X} (e : H (s.old (a z)) = t.old (a w)) :
    Tendsto (H ∘ c.write) (𝓝 c.center) (𝓝 (t.old (a w))) := by
  have h := (H.continuous.tendsto _).comp c.inv
  rwa [e] at h

lemma transitionInvertible (c : SideChart s z) (d : SideChart t w)
    {H : Y.X ≃ₜ Z.X} (e : H (s.old (a z)) = t.old (a w))
    {L : Set (SpaceAt n)} (m : c.center ∈ L) (u : UniqueDiffWithinAt ℝ L c.center)
    (side : ∀ᶠ v in 𝓝 c.center, v ∈ L → d.read (H (c.write v)) ∈ L)
    {A B : SpaceAt n → SpaceAt n} (ha : Nice A c.center) (hb : Nice B d.center)
    (ea : Transition c d H L A) (eb : Transition d c H.symm L B) :
    Function.Bijective (fderiv ℝ A c.center) := by
  have et := c.transRange d e
  have p : A c.center = d.center := by
    have h : A c.center = d.read (H (c.write c.center)) := ea.eq_of_nhdsWithin m
    rwa [show c.write c.center = _ from c.left.self_of_nhds,e] at h
  have at' : Tendsto A (𝓝[L] c.center) (𝓝[L] d.center) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by rw [← p]; exact ha.diff.continuousAt.continuousWithinAt,?_⟩
    filter_upwards [ea,eventually_nhdsWithin_iff.mpr side] with v ev hv
    exact ev.symm ▸ hv
  refine inverseOnHalf m u ha.diff (by rw [p]; exact hb.diff) ?_
  filter_upwards [ea,at'.eventually eb,(et.eventually d.left).filter_mono nhdsWithin_le_nhds,
    c.right.filter_mono nhdsWithin_le_nhds] with v hv hv' h1 h2
  change B (A v) = v
  change d.write (d.read (H (c.write v))) = H (c.write v) at h1
  rw [hv']
  simp only [Function.comp_apply,hv,h1,Homeomorph.symm_apply_apply,h2]

def positiveSide (n : ℕ) : Set (SpaceAt n) := {v | 0 ≤ heightAt v}
def negativeSide (n : ℕ) : Set (SpaceAt n) := {v | heightAt v ≤ 0}

lemma negativeUnique : UniqueDiffOn ℝ (negativeSide n) := by
  have h : negativeSide n = Set.pi {Fin.last n} (fun _ : Fin (n+1) => Iic (0:ℝ)) := by
    ext v
    simp [negativeSide,heightAt]
  rw [h]
  exact UniqueDiffOn.pi (fun _ _ => uniqueDiffOn_Iic 0)

lemma inverseTests {X : Type*} [TopologicalSpace X] {P : Plots X} (F : X ≃ₜ X)
    (h : ∀ x, matchesAt P P F x) : ∀ x, matchesAt P P F.symm x := by
  intro x m D g p _
  have e := (h _ m D (F.symm ∘ g) p rfl).symm
  rwa [show F ∘ F.symm ∘ g = g from funext fun _ => F.apply_symm_apply _] at e

lemma inverseSum {X : Type*} [TopologicalSpace X] {i : X → Y.X} {j : X → Z.X}
    {H : Y.X ≃ₜ Z.X} {F : X ≃ₜ X} (h : H ∘ i = j ∘ F) : H.symm ∘ j = i ∘ F.symm := by
  ext x
  apply H.injective
  exact (H.apply_symm_apply _).trans ((congrArg j (F.apply_symm_apply x).symm).trans
    (congrFun h _).symm)

lemma Stage.transfer (h : Stage s t G I r) (e : G (wall z) = wall w)
    (c : SideChart s z) (d : SideChart t w) :
    ∀ᶠ v in 𝓝 c.center,
      (0 ≤ heightAt v → 0 ≤ heightAt (d.read (h.total (c.write v)))) ∧
      (heightAt v ≤ 0 → heightAt (d.read (h.total (c.write v))) ≤ 0) := by
  have et := c.transRange d (h.base e)
  filter_upwards [c.bothSides,et.eventually d.left,
    (d.forward.self_of_nhds.tendsto.comp et).eventually d.bothSides] with v hv he hd
  change d.write (d.read (h.total (c.write v))) = h.total (c.write v) at he
  change (d.write (d.read (h.total (c.write v))) ∈ range t.old ↔ _) ∧
    (d.write (d.read (h.total (c.write v))) ∈ range t.block ↔ _) at hd
  rw [he] at hd
  constructor
  · intro hv'
    obtain ⟨x,hx⟩ := hv.1.mpr hv'
    exact hd.1.mp ⟨h.oldMap x,(congrFun h.oldEq _).symm.trans (congrArg h.total hx)⟩
  intro hv'
  obtain ⟨x,hx⟩ := hv.2.mpr hv'
  exact hd.2.mp ⟨G x,(congrFun h.blockEq _).symm.trans (congrArg h.total hx)⟩

lemma oldSideTest (s : Attachment W Y a) (hz : ‖z.2.val‖ < 1) :
    TestsSide (charts W.smooth) s s.old (a z) := fun h e => oldWallTest s z hz h e

lemma blockSideTest (s : Attachment W Y a) (hz : ‖z.2.val‖ < 1) :
    TestsSide (handlePlots k q) s s.block (wall z) := fun h e => blockWallTest s z hz h e

lemma Stage.oldTransition (h : Stage s t G I r) (e : G (wall z) = wall w)
    (hz : ‖z.2.val‖ < 1) (hw : ‖w.2.val‖ < 1) (c : SideChart s z) (d : SideChart t w) :
    ∃ A, Nice A c.center ∧ Transition c d h.total (positiveSide n) A :=
  extendSide s.oldEmb t.oldEmb _ (oldSideTest s hz) (oldSideTest t hw) c d rfl rfl
    h.total h.oldMap (h.baseOld e) h.oldEq h.oldTests (c.sides.mono fun _ a => a.mpr)

lemma Stage.blockTransition (h : Stage s t G I r) (e : G (wall z) = wall w)
    (hg : ∀ x, matchesAt (handlePlots k q) (handlePlots k q) G x)
    (hz : ‖z.2.val‖ < 1) (hw : ‖w.2.val‖ < 1) (c : SideChart s z) (d : SideChart t w) :
    ∃ B, Nice B c.center ∧ Transition c d h.total (negativeSide n) B :=
  extendSide s.blockEmb t.blockEmb _ (blockSideTest s hz) (blockSideTest t hw) c d
    ((s.meet _ _).mpr ⟨z,rfl,rfl⟩).symm ((t.meet _ _).mpr ⟨w,rfl,rfl⟩).symm
    h.total G e h.blockEq hg (c.bothSides.mono fun _ a => a.2.mpr)

structure BlendData (p : SpaceAt n) (A B : SpaceAt n → SpaceAt n) : Prop where
  a : Nice A p
  b : Nice B p
  ia : Function.Bijective (fderiv ℝ A p)
  ib : Function.Bijective (fderiv ℝ B p)
  face : ∀ᶠ y in 𝓝 p, heightAt y = 0 → A y = B y ∧ heightAt (A y) = 0
  pos : ∀ᶠ y in 𝓝 p, 0 ≤ heightAt y → 0 ≤ heightAt (A y)
  neg : ∀ᶠ y in 𝓝 p, heightAt y ≤ 0 → heightAt (B y) ≤ 0

lemma Stage.blendData (h : Stage s t G I r) (e : G (wall z) = wall w)
    (hg : ∀ x, matchesAt (handlePlots k q) (handlePlots k q) G x)
    (hz : ‖z.2.val‖ < 1) (hw : ‖w.2.val‖ < 1) (c : SideChart s z) (d : SideChart t w)
    {A B : SpaceAt n → SpaceAt n}
    (ha : Nice A c.center) (ea : Transition c d h.total (positiveSide n) A)
    (hb : Nice B c.center) (eb : Transition c d h.total (negativeSide n) B) :
    BlendData c.center A B := by
  have tr := h.transfer e c d
  obtain ⟨C,hC,eC⟩ := extendSide t.oldEmb s.oldEmb _ (oldSideTest t hw) (oldSideTest s hz)
    d c rfl rfl h.total.symm h.oldMap.symm (h.oldMap.symm_apply_eq.mpr (h.baseOld e).symm)
    (inverseSum h.oldEq) (inverseTests _ h.oldTests) (L := positiveSide n)
    (d.sides.mono fun _ a => a.mpr)
  obtain ⟨D,hD,eD⟩ := extendSide t.blockEmb s.blockEmb _ (blockSideTest t hw) (blockSideTest s hz)
    d c ((t.meet _ _).mpr ⟨w,rfl,rfl⟩).symm ((s.meet _ _).mpr ⟨z,rfl,rfl⟩).symm
    h.total.symm G.symm (G.symm_apply_eq.mpr e.symm) (inverseSum h.blockEq)
    (inverseTests _ hg) (L := negativeSide n) (d.bothSides.mono fun _ a => a.2.mpr)
  have m : c.center ∈ positiveSide n := c.zero.ge
  have m' : c.center ∈ negativeSide n := c.zero.le
  refine ⟨ha,hb,transitionInvertible c d (h.base e) m (uniqueDiffOn_halfSpaceSet _ _ m)
    (tr.mono fun _ p => p.1) ha hC ea eC,
    transitionInvertible c d (h.base e) m' (negativeUnique _ m')
    (tr.mono fun _ p => p.2) hb hD eb eD,?_,?_,?_⟩
  · filter_upwards [tr,eventually_nhdsWithin_iff.mp ea,eventually_nhdsWithin_iff.mp eb]
      with v hv av bv
    intro g
    rw [av g.ge,bv g.le]
    exact ⟨rfl,le_antisymm (hv.2 g.le) (hv.1 g.ge)⟩
  · filter_upwards [tr,eventually_nhdsWithin_iff.mp ea] with v hv av
    intro g
    rw [av g]
    exact hv.1 g
  · filter_upwards [tr,eventually_nhdsWithin_iff.mp eb] with v hv bv
    intro g
    rw [bv g]
    exact hv.2 g

end JointTopology.Reorder.Mixed

namespace JointTopology.Reorder.Mixed
open HandleData SmoothManifolds Set Filter Topology CollarComparison
open Surgery.Radial Surgery.TraceCharts Surgery.TraceCharts.Prepared
open scoped ContDiff
universe u
variable {n k q : ℕ} {W Y Z : Body.{u} (n+1)} {a : Wall k q → W.X}
    {s : Attachment W Y a} {t : Attachment W Z a} {z w : Wall k q}
    {G : Handle k q ≃ₜ Handle k q} {I : Set W.X} {r : ℝ}

variable {p : SpaceAt n} {A B : SpaceAt n → SpaceAt n}

lemma BlendData.positive (m : BlendData p A B) (hp : heightAt p = 0) :
    ∀ᶠ v in 𝓝 p, 0 ≤ heightAt v → 0 ≤ heightAt (B v) := by
  let f := fun x : SpaceAt n => p - x
  have df := (hasFDerivAt_id (𝕜 := ℝ) (0 : SpaceAt n)).const_sub p
  have e : f 0 = p := sub_zero _
  have d : HasFDerivAt B (fderiv ℝ B p) (f 0) := by rw [e]; exact m.b.diff.hasFDerivAt
  have hd : HasFDerivAt (fun x => -B (f x)) (fderiv ℝ B p) 0 := by
    have eq : -((fderiv ℝ B p).comp (-ContinuousLinearMap.id ℝ _)) = fderiv ℝ B p := by
      ext x
      simp
    rw [← eq]
    exact (d.comp _ df).neg
  have cf : Tendsto f (𝓝 0) (𝓝 p) := by simpa [f] using (show Continuous f by unfold f; fun_prop).tendsto 0
  have nice : Nice (fun x => -B (f x)) 0 := by
    have h' := (show Nice B (f 0) from by rw [e]; exact m.b).comp
      (Nice.of_global (f := f) (by unfold f; fun_prop))
    exact (Nice.of_global (f := fun x : SpaceAt n => -x) (by fun_prop)).comp h'
  obtain ⟨U,o,hu,h⟩ := nice
  have hf : ∀ᶠ x in 𝓝 (0 : SpaceAt n), heightAt x = 0 → heightAt (-B (f x)) = 0 := by
    filter_upwards [cf.eventually m.face] with x hx
    intro g
    obtain ⟨eq,hz⟩ := hx (by simp [f,heightAt] at *; exact sub_eq_zero.mpr (hp.trans g.symm))
    rw [← eq]
    exact (neg_eq_zero.mpr hz)
  have hh : ∀ᶠ x in 𝓝 (0 : SpaceAt n), 0 ≤ heightAt x → 0 ≤ heightAt (-B (f x)) := by
    filter_upwards [cf.eventually m.neg] with x hx
    intro g
    exact neg_nonneg.mpr (hx (show heightAt p - heightAt x ≤ 0 by rw [hp]; exact sub_nonpos.mpr g))
  have sign := BoundaryInverse.normal_sign_near (⊤ : ℕ∞) (by simp)
    _ _ o h 0 hu rfl (hd.fderiv.symm ▸ m.ib.2) hf hh
  have cv : Tendsto f (𝓝 p) (𝓝 0) := by simpa [f] using (show Continuous f by unfold f; fun_prop).tendsto p
  filter_upwards [cv.eventually sign,m.face] with v hv e'
  intro g
  rcases g.eq_or_lt with eq|lt
  · rw [← (e' eq.symm).1,(e' eq.symm).2]
  change 0 ≤ heightAt (-B (f (f v))) ↔ 0 ≤ heightAt (f v) at hv
  rw [show f (f v) = v from sub_sub_cancel _ _] at hv
  by_contra! b
  have h' : 0 ≤ heightAt p - heightAt v := hv.mp (neg_nonneg.mpr b.le)
  linarith

def blend (A B : SpaceAt n → SpaceAt n) (w : SpaceAt n → ℝ) (y : SpaceAt n) :=
  A y + w y • (B y - A y)

lemma BlendData.niceBlend (m : BlendData p A B) {w : SpaceAt n → ℝ} (hw : Nice w p) :
    Nice (blend A B w) p := by
  have h := hw.pair (m.a.pair m.b)
  exact (Nice.of_global (f := fun v : ℝ × SpaceAt n × SpaceAt n =>
    v.2.1 + v.1 • (v.2.2 - v.2.1)) (by fun_prop)).comp h

lemma SideChart.matches (c : SideChart s z) (d : SideChart t w)
    (h : Nice A c.center) (bi : Function.Bijective (fderiv ℝ A c.center))
    (e : A c.center = d.center) :
    ∀ (m : ℕ) (D : Set (ModelData.Euclidean m)) (g : D → Y.X) (v : D),
      g v = s.old (a z) → ContinuousAt g v →
      (straight s.rounding D g v ↔ straight t.rounding D ((d.write ∘ A ∘ c.read) ∘ g) v) := by
  obtain ⟨l,hl⟩ := c.toWallChart.change h bi
  have e' : l.read (s.old (a z)) = d.center := by rw [hl]; exact e
  have ct : Tendsto l.read (𝓝 (s.old (a z))) (𝓝 d.center) := by
    rw [← e']; exact l.forward.self_of_nhds
  let M := d.write ∘ l.read
  have em : M (s.old (a z)) = t.old (a w) := (congrArg d.write e').trans d.left.self_of_nhds
  have cm : ContinuousAt M (s.old (a z)) := by
    rw [ContinuousAt,em]
    exact d.inv.comp ct
  have eq : d.read ∘ M =ᶠ[𝓝 (s.old (a z))] l.read := ct.eventually d.right
  rw [← hl]
  intro m D g v ev
  have both (cg : ContinuousAt g v) :
      straight s.rounding D g v ↔ straight t.rounding D (M ∘ g) v := by
    have cm' := cm
    have et : Tendsto g (𝓝 v) (𝓝 (s.old (a z))) := by rw [← ev]; exact cg
    have ep : (M ∘ g) v = t.old (a w) := (congrArg M ev).trans em
    have co : ContinuousAt (M ∘ g) v := by rw [ContinuousAt,ep,← em]; exact cm.tendsto.comp et
    rw [l.tests.self_of_nhds _ _ _ ev cg,d.tests.self_of_nhds _ _ _ ep co]
    exact ⟨germChange (eq.comp_tendsto et).symm,germChange (eq.comp_tendsto et)⟩
  exact both

end JointTopology.Reorder.Mixed

namespace JointTopology.Reorder.Mixed
open HandleData SmoothManifolds Set Filter Topology CollarComparison
open Surgery.Radial Surgery.TraceCharts Surgery.TraceCharts.Prepared
open scoped ContDiff
universe u
variable {n k q : ℕ} {W Y Z : Body.{u} (n+1)} {a : Wall k q → W.X}
    {s : Attachment W Y a} {t : Attachment W Z a} {z w : Wall k q}
    {G : Handle k q ≃ₜ Handle k q} {I : Set W.X} {r : ℝ}

variable {A B : SpaceAt n → SpaceAt n}

lemma SideChart.readSides (c : SideChart s z) :
    ∀ᶠ y in 𝓝 (s.old (a z)), (y ∈ range s.old ↔ 0 ≤ heightAt (c.read y)) ∧
      (y ∈ range s.block ↔ heightAt (c.read y) ≤ 0) := by
  filter_upwards [c.left,c.forward.self_of_nhds.eventually c.bothSides] with y e h
  rwa [e] at h

lemma SideChart.readOld (c : SideChart s z) :
    ∀ᶠ x in 𝓝 (a z), 0 ≤ heightAt (c.read (s.old x)) := by
  filter_upwards [s.oldEmb.continuous.continuousAt.eventually c.readSides] with x h
  exact h.1.mp (mem_range_self _)

lemma SideChart.readBlock (c : SideChart s z) :
    ∀ᶠ x in 𝓝 (wall z), heightAt (c.read (s.block x)) ≤ 0 := by
  have ct : Tendsto s.block (𝓝 (wall z)) (𝓝 (s.old (a z))) := by
    rw [(s.meet _ _).mpr ⟨z,rfl,rfl⟩]; exact s.blockEmb.continuous.continuousAt
  filter_upwards [ct.eventually c.readSides] with x h
  exact h.2.mp (mem_range_self _)

lemma Transition.onOld {c : SideChart s z} {d : SideChart t w} {H : Y.X ≃ₜ Z.X}
    (ha : Transition c d H (positiveSide n) A) :
    ∀ᶠ x in 𝓝 (a z), A (c.read (s.old x)) = d.read (H (s.old x)) := by
  filter_upwards [c.readOld,s.oldEmb.continuous.continuousAt.eventually c.left,
    (c.forward.self_of_nhds.comp s.oldEmb.continuous.continuousAt).eventually
      (eventually_nhdsWithin_iff.mp ha)] with x hx hl he
  exact (he hx).trans (congrArg (d.read ∘ H) hl)

lemma Transition.onBlock {c : SideChart s z} {d : SideChart t w} {H : Y.X ≃ₜ Z.X}
    (hb : Transition c d H (negativeSide n) B) :
    ∀ᶠ x in 𝓝 (wall z), B (c.read (s.block x)) = d.read (H (s.block x)) := by
  have ct : Tendsto s.block (𝓝 (wall z)) (𝓝 (s.old (a z))) := by
    rw [(s.meet _ _).mpr ⟨z,rfl,rfl⟩]; exact s.blockEmb.continuous.continuousAt
  filter_upwards [c.readBlock,ct.eventually c.left,
    (c.forward.self_of_nhds.tendsto.comp ct).eventually (eventually_nhdsWithin_iff.mp hb)]
    with x hx hl he
  exact (he hx).trans (congrArg (d.read ∘ H) hl)

lemma Stage.chooseOld (h : Stage s t G I r) (e : G (wall z) = wall w)
    (hz : ‖z.2.val‖ < 1) (hw : ‖w.2.val‖ < 1) (c : SideChart s z) (d : SideChart t w) :
    ∃ A, Nice A c.center ∧ Transition c d h.total (positiveSide n) A ∧
      (z ∈ h.good → Transition c d h.total (negativeSide n) A) := by
  by_cases hgood : z ∈ h.good
  · let D := (univ : Set (SpaceAt n))
    let p : D := ⟨c.center,mem_univ _⟩
    let g : D → Y.X := c.write ∘ Subtype.val
    have ep : g p = s.old (a z) := c.left.self_of_nhds
    have cg : ContinuousAt g p := by
      rw [ContinuousAt,ep]
      exact c.inv.comp (show Tendsto (@Subtype.val _ (fun x => x ∈ D)) (𝓝 p)
        (𝓝 p.val) from continuousAt_subtype_val)
    have hs : straight s.rounding D g p := by
      apply (c.tests.self_of_nhds D g p ep cg).mpr
      refine ⟨univ,isOpen_univ,mem_univ _,id,contDiffOn_id,?_⟩
      filter_upwards [continuous_subtype_val.continuousAt.eventually
        (show ∀ᶠ v in 𝓝 p.val, c.read (c.write v) = v from c.right)] with v hv
      exact hv.symm
    have ht := (hgood _ D g p ep).mp hs
    obtain ⟨A,hA,he⟩ := goodExtension ((d.tests.self_of_nhds _ _ _
      ((congrArg h.total ep).trans (h.base e)) ht.1).mp ht)
    have eq : A =ᶠ[𝓝 c.center] d.read ∘ h.total ∘ c.write := by
      rw [← nhdsWithin_univ,← map_nhds_subtype_val p]
      exact eventually_map.mpr he
    exact ⟨A,hA,eq.filter_mono nhdsWithin_le_nhds,fun _ => eq.filter_mono nhdsWithin_le_nhds⟩
  obtain ⟨A,hA,eA⟩ := h.oldTransition e hz hw c d
  exact ⟨A,hA,eA,fun hz => (hgood hz).elim⟩

def interpolate (u v : SpaceAt n) (t : ℝ) := u + t • (v-u)

def amount (χ : W.X → ℝ) (u : ℝ) (x : W.X) := Real.smoothTransition u * χ x

def Stage.adjust (h : Stage s t G I r) (R : Y.X → SpaceAt n)
    (T : Z.X → SpaceAt n) (S : SpaceAt n → Z.X)
    (B : SpaceAt n → SpaceAt n) (χ : W.X → ℝ) (u : ℝ) (x : W.X) : W.X := by
  classical
  let y := S (interpolate (T (h.total (s.old x))) (B (R (s.old x))) (amount (W := W) χ u x))
  exact if amount (W := W) χ u x = 0 then x else
    if e : y ∈ range (h.total ∘ s.old) then e.choose else x

lemma Stage.adjust_zero (h : Stage s t G I r) (R : Y.X → SpaceAt n)
    (T : Z.X → SpaceAt n) (S : SpaceAt n → Z.X)
    (B : SpaceAt n → SpaceAt n) (χ : W.X → ℝ) :
    h.adjust R T S B χ 0 = id := by
  ext x
  simp [Stage.adjust,amount,Real.smoothTransition.zero_of_nonpos (le_refl (0:ℝ))]

lemma Stage.adjust_off (h : Stage s t G I r) (R : Y.X → SpaceAt n)
    (T : Z.X → SpaceAt n) (S : SpaceAt n → Z.X)
    (B : SpaceAt n → SpaceAt n) (χ : W.X → ℝ) {x : W.X} (hx : x ∉ tsupport χ) :
    ∀ᶠ y in 𝓝 x, ∀ u, h.adjust R T S B χ u y = y := by
  filter_upwards [(isClosed_tsupport χ).isOpen_compl.eventually_mem hx] with y hy
  intro u
  have e : χ y = 0 := by by_contra hn; exact hy (subset_closure hn)
  simp [Stage.adjust,amount,e]

def Action (h : Stage s t G I r) (c : SideChart s z) (d : SideChart t w)
    (A B : SpaceAt n → SpaceAt n) (χ : W.X → ℝ) (J : ℝ → W.X → W.X) :=
  ∀ᶠ x in 𝓝 (a z), ∀ u,
    let v := c.read (s.old x)
    let y := interpolate (A v) (B v) (amount (W := W) χ u x)
    h.total (s.old (J u x)) = d.write y ∧ d.read (h.total (s.old (J u x))) = y

lemma Stage.action (h : Stage s t G I r) (e : G (wall z) = wall w)
    (c : SideChart s z) (d : SideChart t w) (m : BlendData c.center A B)
    (ea : Transition c d h.total (positiveSide n) A)
    (χ : W.X → ℝ) (hc : ∀ x, χ x ∈ Icc (0:ℝ) 1) :
    Action h c d A B χ (h.adjust c.read d.read d.write B χ) := by
  have ac : A c.center = d.center :=
    ea.onOld.self_of_nhds.trans (congrArg d.read (h.base e))
  have ab := (m.face.self_of_nhds c.zero).1
  have ev : ∀ᶠ v in 𝓝 c.center, ∀ u ∈ Icc (0:ℝ) 1,
      let y := interpolate (A v) (B v) u
      (d.write y ∈ range t.old ↔ 0 ≤ heightAt y) ∧ d.read (d.write y) = y := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro u _
    let f := fun p : SpaceAt n × ℝ => interpolate (A p.1) (B p.1) p.2
    have cf : ContinuousAt f (c.center,u) := by
      have ca := m.a.diff.continuousAt
      have cb := m.b.diff.continuousAt
      unfold f interpolate
      exact (ca.comp (f := Prod.fst) (x := (c.center,u)) continuousAt_fst).add
        (continuousAt_snd.smul ((cb.comp (f := Prod.fst) (x := (c.center,u)) continuousAt_fst).sub (ca.comp (f := Prod.fst) (x := (c.center,u)) continuousAt_fst)))
    have ef : f (c.center,u) = d.center := by simp [f,interpolate,← ab,ac]
    exact (show Tendsto f (𝓝 (c.center,u)) (𝓝 d.center) by rw [← ef]; exact cf).eventually
      (d.sides.and d.right)
  have ct : Tendsto (c.read ∘ s.old) (𝓝 (a z)) (𝓝 c.center) :=
    c.forward.self_of_nhds.tendsto.comp s.oldEmb.continuous.continuousAt
  have ch : Tendsto (h.total ∘ s.old) (𝓝 (a z)) (𝓝 (t.old (a w))) := by
    rw [← h.base e]
    exact (h.total.continuous.comp s.oldEmb.continuous).continuousAt
  filter_upwards [ct.eventually ev,ct.eventually m.pos,ct.eventually (m.positive c.zero),
    c.readOld,ea.onOld,ch.eventually d.left] with x ex pa pb px ax lx
  intro u
  let l := amount (W := W) χ u x
  let v := c.read (s.old x)
  let y := interpolate (A v) (B v) l
  have hl : l ∈ Icc (0:ℝ) 1 := ⟨mul_nonneg (Real.smoothTransition.nonneg _) (hc x).1,
    (mul_le_of_le_one_left (hc x).1 (Real.smoothTransition.le_one _)).trans (hc x).2⟩
  have hy : 0 ≤ heightAt y := by
    change 0 ≤ heightAt (A v) + l * (heightAt (B v) - heightAt (A v))
    have a1 : 0 ≤ heightAt (A v) := pa px
    have b1 : 0 ≤ heightAt (B v) := pb px
    linarith only [mul_nonneg hl.1 b1,mul_nonneg (sub_nonneg.mpr hl.2) a1]
  have mem : d.write y ∈ range (h.total ∘ s.old) := by
    obtain ⟨b,hb⟩ := (ex l hl).1.mpr hy
    exact ⟨h.oldMap.symm b,(congrFun h.oldEq _).trans
      ((congrArg t.old (h.oldMap.apply_symm_apply b)).trans hb)⟩
  have eq : h.total (s.old (h.adjust c.read d.read d.write B χ u x)) = d.write y := by
    unfold Stage.adjust
    rw [← ax]
    by_cases h0 : l = 0
    · change h.total (s.old (if l = 0 then x else _)) = d.write y
      rw [ite_eq_left h0,show y = A v by simp [y,interpolate,h0],ax]
      exact lx.symm
    · rw [ite_eq_right h0,dite_eq_left mem]
      exact mem.choose_spec
  exact ⟨eq,(congrArg d.read eq).trans (ex l hl).2⟩

variable {c : SideChart s z} {d : SideChart t w} {h : Stage s t G I r}
    {χ : W.X → ℝ} {J : ℝ → W.X → W.X}

lemma Action.fixed (act : Action h c d A B χ J)
    (e : G (wall z) = wall w) (m : BlendData c.center A B)
    (ea : Transition c d h.total (positiveSide n) A) :
    ∀ᶠ x in 𝓝 (a z), x ∈ boundary W.smooth → ∀ u, J u x = x := by
  have ch : Tendsto (h.total ∘ s.old) (𝓝 (a z)) (𝓝 (t.old (a w))) := by
    rw [← h.base e]; exact (h.total.continuous.comp s.oldEmb.continuous).continuousAt
  filter_upwards [act,ea.onOld,ch.eventually d.left,c.old,c.j.open_source.eventually_mem c.hx,
    (c.forward.self_of_nhds.comp s.oldEmb.continuous.continuousAt).eventually m.face]
    with x ax ex lx cx hx fx
  intro bd u
  have zero : heightAt (c.read (s.old x)) = 0 := by
    have h' := (intrinsicBoundary_iff_chart W.smooth c.j c.hj x hx).mp bd
    have eq : modelFace (n+1) W.kind = ModelData.halfSpaceFace (n+1) := by rw [c.kind]; rfl
    rw [eq] at h'
    change c.read (s.old x) = _ at cx
    rw [cx]
    exact h'
  apply s.oldEmb.injective
  apply h.total.injective
  refine (ax u).1.trans ?_
  have ab : A (c.read (s.old x)) = B (c.read (s.old x)) := (fx zero).1
  unfold interpolate
  rw [← ab,sub_self,smul_zero,add_zero,ex]
  exact lx

lemma Action.cross (act : Action h c d A B χ J)
    (e : G (wall z) = wall w) (m : BlendData c.center A B)
    (ea : Transition c d h.total (positiveSide n) A)
    (eb : Transition c d h.total (negativeSide n) B)
    {C : SpaceAt n → ℝ} (nc : Nice C c.center) (hc : C c.center ∈ Icc (0:ℝ) 1)
    (ec : ∀ᶠ x in 𝓝 (a z), C (c.read (s.old x)) = χ x)
    (ok : (∀ᶠ x in 𝓝 c.center, C x = 1) ∨ Transition c d h.total (negativeSide n) A) :
    h.crosses (J 1) z := by
  have ac := ea.onOld.self_of_nhds.trans (congrArg d.read (h.base e))
  have ab := (m.face.self_of_nhds c.zero).1
  have eq : blend A B C c.center = d.center := by
    unfold blend
    rw [← ab,sub_self,smul_zero,add_zero]
    exact ac
  have bi := blendInvertible c.zero m.a.diff m.ia m.b.diff m.ib m.face m.pos m.neg nc.diff hc
  refine ⟨_,?_,?_,c.matches d (m.niceBlend nc) bi eq⟩
  · filter_upwards [act,ec] with x ax cx
    refine Eq.trans ?_ (ax 1).1.symm
    simp only [Function.comp_apply,blend,interpolate,amount,cx,
      Real.smoothTransition.one_of_one_le (le_refl _),one_mul]
  have ct : Tendsto s.block (𝓝 (wall z)) (𝓝 (s.old (a z))) := by
    rw [(s.meet _ _).mpr ⟨z,rfl,rfl⟩]; exact s.blockEmb.continuous.continuousAt
  have ch : Tendsto (h.total ∘ s.block) (𝓝 (wall z)) (𝓝 (t.old (a w))) := by
    rw [← h.base e]; exact (h.total.continuous.tendsto _).comp ct
  have cond : ∀ᶠ x in 𝓝 (wall z), C (c.read (s.block x)) = 1 ∨
      A (c.read (s.block x)) = d.read (h.total (s.block x)) := by
    rcases ok with k|k
    · exact ((c.forward.self_of_nhds.tendsto.comp ct).eventually k).mono fun _ t => Or.inl t
    exact k.onBlock.mono fun _ t => Or.inr t
  filter_upwards [ch.eventually d.left,cond,eb.onBlock] with x lx cx bx
  apply Eq.trans _ lx
  apply congrArg d.write
  simp only [Function.comp_apply,blend,bx]
  rcases cx with cx|cx <;> simp [cx]

lemma Action.plots (act : Action h c d A B χ J)
    (e : G (wall z) = wall w) (m : BlendData c.center A B)
    (ea : Transition c d h.total (positiveSide n) A)
    {C : SpaceAt n → ℝ} (nc : Nice C c.center)
    (ec : ∀ᶠ x in 𝓝 (a z), C (c.read (s.old x)) = χ x)
    {l : ℕ} (D : Set (ModelData.Euclidean l)) (p : D) (u : D → ℝ) (g : D → W.X)
    (ep : g p = a z) (hu : ambient id D u p) (hg : charts W.smooth D g p) :
    charts W.smooth D (fun y => J (u y) (g y)) p := by
  let f := fun y => J (u y) (g y)
  have fp : f p = a z := by
    unfold f
    rw [ep]
    exact (act.fixed e m ea).self_of_nhds (s.foot.2.1 (mem_range_self _)) _
  have ct : Tendsto g (𝓝 p) (𝓝 (a z)) := by rw [← ep]; exact hg.1
  let v := c.read ∘ s.old ∘ g
  have vp : v p = c.center := congrArg (c.read ∘ s.old) ep
  have gv : Good p v := by
    have gj : Good p (fun y => (c.j (g y)).val) := hg.2 c.j c.hj (ep.symm ▸ c.hx)
    exact germChange (ct.eventually c.old.symm) gj
  have ga := goodNice gv (f := A) (by rw [vp]; exact m.a)
  have gb := goodNice gv (f := B) (by rw [vp]; exact m.b)
  have gc := goodNice gv (f := C) (by rw [vp]; exact nc)
  let result := fun y => interpolate (A (v y)) (B (v y)) (amount (W := W) χ (u y) (g y))
  have gr : Good p result := by
    have gu := germMap (f := u) hu Real.smoothTransition Real.smoothTransition.contDiff
    have pair := germPair (germPair ga gb) (germPair gu gc)
    apply germChange _ (germMap pair (fun x => interpolate x.1.1 x.1.2 (x.2.1*x.2.2))
      (by unfold interpolate; fun_prop))
    filter_upwards [ct.eventually ec] with y hy
    simp only [result,v,amount,Function.comp_apply,hy]
  have rp : result p = d.center := by
    have ac : A c.center = d.center := ea.onOld.self_of_nhds.trans (congrArg d.read (h.base e))
    simp [result,vp,interpolate,← (m.face.self_of_nhds c.zero).1,ac]
  have eq : h.total ∘ s.old ∘ f =ᶠ[𝓝 p] d.write ∘ result :=
    (ct.eventually act).mono fun y hy => (hy (u y)).1
  have cf : ContinuousAt f p := by
    apply (h.total.isEmbedding.comp s.oldEmb).toIsInducing.continuousAt_iff.mpr
    exact ((show ContinuousAt d.write (result p) by rw [rp]; exact d.backward.self_of_nhds).comp
      (germContinuous gr)).congr eq.symm
  apply (h.oldTests _ l D f p rfl).mpr
  have et : Tendsto (h.oldMap ∘ f) (𝓝 p) (𝓝 (a w)) := by
    rw [← h.baseOld e,← fp]
    exact h.oldMap.continuous.continuousAt.comp cf
  refine (DGlue.testChart W.smooth d.hj D _ p
    (by rw [Function.comp_apply,fp,h.baseOld e]; exact d.hx)).mpr
    ⟨h.oldMap.continuous.continuousAt.comp cf,?_⟩
  apply germChange _ gr
  filter_upwards [et.eventually d.old,ct.eventually act] with y hy ht
  exact (ht (u y)).2.symm.trans ((congrArg d.read (congrFun h.oldEq (f y))).trans hy)

lemma Action.regular (act : Action h c d A B χ J)
    (e : G (wall z) = wall w) (m : BlendData c.center A B)
    (ea : Transition c d h.total (positiveSide n) A)
    {C : SpaceAt n → ℝ} (nc : Nice C c.center) (hc : C c.center ∈ Icc (0:ℝ) 1)
    (ec : ∀ᶠ x in 𝓝 (a z), C (c.read (s.old x)) = χ x) (u : ℝ) :
    ∀ᶠ y in 𝓝 (a z), RegularAt W J u y := by
  have fix := act.fixed e m ea
  have fx := fix.self_of_nhds (s.foot.2.1 (mem_range_self z)) u
  obtain ⟨F,rep⟩ := represents_of_plots (M := W) (H := J) (t := u) c.hj c.hx
    (by rw [fx]; exact c.hx) (fun D p a' g _ ep => act.plots e m ea nc ec D p a' g ep)
  let l : SpaceAt n → ℝ := fun y => Real.smoothTransition u * C y
  have dl : DifferentiableAt ℝ l c.center := (differentiableAt_const _).mul nc.diff
  have hl : l c.center ∈ Icc (0:ℝ) 1 := ⟨mul_nonneg (Real.smoothTransition.nonneg _) hc.1,
    (mul_le_of_le_one_left hc.1 (Real.smoothTransition.le_one _)).trans hc.2⟩
  refine regularBlend c.hj c.kind c.centerEq.symm c.zero rep fix m.a.diff m.ia m.b.diff m.ib
    m.face m.pos m.neg dl hl ?_
  have eq : ∀ᶠ x in 𝓝 (a z), A (F (u,(c.j x).val)) = blend A B l (c.j x).val := by
    have cj : Tendsto (J u) (𝓝 (a z)) (𝓝 (a z)) := by
      have ht := rep.cont.comp (continuousAt_const.prodMk continuousAt_id)
      simpa only [Function.comp_def,id_eq,fx] using ht.tendsto
    filter_upwards [act,rep.slice,c.old,ec,cj.eventually c.old,cj.eventually ea.onOld]
      with x ax sx ox cx ox' ex
    rw [sx.2,← show c.read (s.old (J u x)) = _ from ox',ex,(ax u).2,
      ← show c.read (s.old x) = _ from ox]
    simp only [interpolate,amount,blend,l,cx]
  rw [← c.model,c.centerEq,← map_nhds_subtype_val (c.j (a z))]
  apply eventually_map.mpr
  have cj : Tendsto c.j.symm (𝓝 (c.j (a z))) (𝓝 (a z)) := by
    simpa only [c.j.left_inv c.hx] using (c.j.symm.continuousAt (c.j.map_source c.hx)).tendsto
  filter_upwards [cj.eventually eq,c.j.open_target.eventually_mem (c.j.map_source c.hx)] with x ex hx
  rw [c.j.right_inv hx] at ex
  exact ex
end JointTopology.Reorder.Mixed

namespace JointTopology.Reorder.Mixed
open HandleData SmoothManifolds Set Filter Topology CollarComparison
open Surgery.Radial Surgery.TraceCharts Surgery.TraceCharts.Prepared
open scoped ContDiff
universe u
variable {n k q : ℕ} {W Y Z : Body.{u} (n+1)} {a : Wall k q → W.X}
    {s : Attachment W Y a} {t : Attachment W Z a} {z w : Wall k q}
    {G : Handle k q ≃ₜ Handle k q} {I : Set W.X} {r : ℝ}

/-- The block germ is shared by all stages. -/
def PreparedPoint (s : Attachment W Y a) (t : Attachment W Z a)
    (G : Handle k q ≃ₜ Handle k q) (R : Y.X → SpaceAt n)
    (T : Z.X → SpaceAt n) (S : SpaceAt n → Z.X)
    (B : SpaceAt n → SpaceAt n) (z : Wall k q) : Prop :=
  ∃ (w : Wall k q) (c : SideChart s z) (d : SideChart t w),
    G (wall z) = wall w ∧ ‖z.2.val‖ < 1 ∧ ‖w.2.val‖ < 1 ∧
    c.read = R ∧ d.read = T ∧ d.write = S ∧ Nice B c.center ∧
    ∀ {I r} (h : Stage s t G I r), Transition c d h.total (negativeSide n) B

lemma prepareNear (h : Stage s t G I r) (e : G (wall z) = wall w)
    (hg : ∀ x, matchesAt (handlePlots k q) (handlePlots k q) G x)
    (hz : ‖z.2.val‖ < 1) (hw : ‖w.2.val‖ < 1) :
    ∃ R T S B, ∀ᶠ v in 𝓝 z, PreparedPoint s t G R T S B v := by
  obtain ⟨c⟩ := sideChartExists s z hz
  obtain ⟨d⟩ := sideChartExists t w hw
  obtain ⟨B,hB,eb⟩ := h.blockTransition e hg hz hw c d
  refine ⟨c.read,d.read,d.write,B,?_⟩
  have base (v : Wall k q) : ∃ u, a u = h.oldMap (a v) ∧ wall u = G (wall v) :=
    (t.meet _ _).mp ((h.meet _ _).mp ((s.meet _ _).mpr ⟨v,rfl,rfl⟩))
  choose b hb he using base
  have emb := s.foot.2.2.1
  have cb : Continuous b := by
    apply emb.toIsInducing.continuous_iff.mpr
    rw [show a ∘ b = h.oldMap ∘ a from funext hb]
    exact h.oldMap.continuous.comp emb.continuous
  have bz : b z = w := emb.injective ((hb z).trans (h.baseOld e))
  have ct : Tendsto b (𝓝 z) (𝓝 w) := by rw [← bz]; exact cb.continuousAt
  have cc : ContinuousAt (c.read ∘ s.old ∘ a) z :=
    c.forward.self_of_nhds.comp (f := s.old ∘ a) (x := z) (s.oldEmb.continuous.comp emb.continuous).continuousAt
  have op : IsOpen {v : Wall k q | ‖v.2.val‖ < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  filter_upwards [op.eventually_mem hz,ct.eventually (op.eventually_mem hw),
    c.recenter,ct.eventually d.recenter,cc.eventually hB.near,
    cc.eventually (eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp eb)),
    cc.eventually (eventually_eventually_nhds.mpr c.bothSides)]
    with v hv hw' hc hd hn he' hs
  obtain ⟨C,cr,cw,_⟩ := hc
  obtain ⟨D,dr,dw,_⟩ := hd
  have ec : C.center = c.read (s.old (a v)) := congrFun cr _
  refine ⟨b v,C,D,(he v).symm,hv,hw',cr,dr,dw,by rw [ec]; exact hn,?_⟩
  intro I' r' j
  apply eventually_nhdsWithin_iff.mpr
  rw [ec]
  filter_upwards [he',hs] with y ey sy
  intro hy
  obtain ⟨x,hx⟩ := sy.2.mpr hy
  have eq : h.total (c.write y) = j.total (c.write y) := by
    rw [← hx]; exact (congrFun h.blockEq x).trans (congrFun j.blockEq x).symm
  exact (ey hy).trans (by simp only [Function.comp_apply,dr,cw,eq])

lemma PreparedPoint.use {R : Y.X → SpaceAt n} {T : Z.X → SpaceAt n} {S : SpaceAt n → Z.X}
    {B : SpaceAt n → SpaceAt n} (ready : PreparedPoint s t G R T S B z)
    (h : Stage s t G I r) (hg : ∀ x, matchesAt (handlePlots k q) (handlePlots k q) G x)
    {χ : W.X → ℝ} (hχ : PartitionData.ScalarSmooth W.smooth.smoothStructure.val χ)
    (bχ : ∀ x, χ x ∈ Icc (0:ℝ) 1) :
    let J := h.adjust R T S B χ
    (∀ u, J u (a z) = a z) ∧
    (∀ u, ∀ᶠ y in 𝓝 (a z), RegularAt W J u y) ∧
    ((χ =ᶠ[𝓝 (a z)] fun _ => 1) ∨ z ∈ h.good → h.crosses (J 1) z) := by
  obtain ⟨w,c,d,e,hz,hw,rfl,rfl,rfl,hB,eb⟩ := ready
  obtain ⟨A,hA,ea,ha⟩ := h.chooseOld e hz hw c d
  have m := h.blendData e hg hz hw c d hA ea hB (eb h)
  have act := h.action e c d m ea χ bχ
  obtain ⟨C,hC,hc⟩ := cutoff_nice (M := W) c.hj hχ c.hx
  rw [← c.centerEq] at hC
  have ec : ∀ᶠ x in 𝓝 (a z), C (c.read (s.old x)) = χ x := by
    filter_upwards [c.old,hc] with x hx ex
    exact (congrArg C hx).trans ex
  have cc : C c.center ∈ Icc (0:ℝ) 1 := by
    rw [show C c.center = χ (a z) from ec.self_of_nhds]
    exact bχ _
  refine ⟨(act.fixed e m ea).self_of_nhds (s.foot.2.1 (mem_range_self _)),
    act.regular e m ea hC cc ec,?_⟩
  rintro (one|good)
  · exact act.cross e m ea (eb h) (C := fun _ => 1) (Nice.of_global contDiff_const)
      ⟨zero_le_one,le_refl _⟩ one.symm (Or.inl (Eventually.of_forall fun _ => rfl))
  exact act.cross e m ea (eb h) hC cc ec (Or.inr (ha good))

theorem localCorrection : localCorrectionType.{u} := by
  intro n k q _ _ A L C Y Z a s t hi G b hb hs ht hg h z hz
  let := C.compact
  obtain ⟨w,ew,hw⟩ := targetWall h hb hs ht hz
  obtain ⟨R,T,S,B,prep⟩ := prepareNear h ew.symm hg ((remainingInterior s hb).2 hz) hw
  obtain ⟨U,oU,hU,hprot⟩ := correctionWindow hi hb hs hz
  have ca := s.foot.2.2.1
  rw [ca.toIsInducing.nhds_eq_comap] at prep
  obtain ⟨D,hD,hsub⟩ := Filter.mem_comap.mp prep
  obtain ⟨V,vD,ov,hv⟩ := mem_nhds_iff.mp hD
  obtain ⟨η,sm,_,sub,F,of',hf,one⟩ := Differential.fixedCutoff C.W.smooth {a z}
    (U ∩ V) isCompact_singleton (oU.inter ov) (singleton_subset_iff.mpr ⟨hU,hv⟩)
  let χ := fun x => (η x).val
  have good (v : Wall k q) (h : a v ∈ tsupport χ) :
      PreparedPoint s t G R T S B v := hsub (vD (sub h).2)
  refine ⟨a ⁻¹' F,ca.continuous.continuousAt (of'.mem_nhds (hf (mem_singleton _))),
    localStepOfDeformation (of'.preimage ca.continuous) ?_⟩
  intro j
  let J := j.adjust R T S B χ
  have away (x) (hx : x ∉ tsupport χ) : ∀ᶠ y in 𝓝 x, ∀ u, J u y = y :=
    j.adjust_off R T S B χ hx
  refine ⟨J,j.adjust_zero R T S B χ,?_,?_,?_⟩
  · intro u x hx
    by_cases h : x ∈ tsupport χ
    · obtain ⟨v,rfl⟩ := hprot ⟨(sub h).1,hx⟩
      exact ((good v h).use j hg sm (fun x => (η x).property)).1 u
    exact (away _ h).self_of_nhds _
  · intro u x hx
    by_cases h : x ∈ tsupport χ
    · obtain ⟨v,rfl⟩ := hprot ⟨(sub h).1,hx⟩
      exact ((good v h).use j hg sm (fun x => (η x).property)).2.1 u
    exact stationaryRegular _ (away _ h)
  intro v hv
  have onF (hx : a v ∈ F) : χ =ᶠ[𝓝 (a v)] fun _ => 1 :=
    (of'.eventually_mem hx).mono fun x h => one x h
  by_cases h : a v ∈ tsupport χ
  · apply ((good v h).use j hg sm (fun x => (η x).property)).2.2
    exact hv.imp onF (fun he => interior_subset he)
  apply j.unchanged _ ((away _ h).mono fun _ h => h 1)
  rcases hv with hF|he
  · have h1 : χ (a v) = 1 := (onF hF).eq_of_nhds
    exact (h (subset_closure (show a v ∈ Function.support χ from h1.trans_ne one_ne_zero))).elim
  exact interior_subset he

theorem correctWall : correctWallType.{u} := correctWallOfLocal localCorrection

end JointTopology.Reorder.Mixed
