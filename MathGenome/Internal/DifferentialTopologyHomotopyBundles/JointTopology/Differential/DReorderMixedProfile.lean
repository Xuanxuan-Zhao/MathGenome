import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DGlue
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DReorderMixedProfile
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DReorderMixedSides
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DReorderSignedWall
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SRim
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCollarCompare

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DReorderMixedSides
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DReorderSignedWall
/-!
# Comparing handle attachments with a common rounding profile

The original angle embeds into each rounded domain. The part that it misses
has the same coordinates on the two sides of the comparison. We extend a
comparison of the pushouts by the identity in those coordinates. Smoothness
near the rim is checked in the rounded product charts themselves. Only the
size of the missing part needs to be controlled by the profile width.
-/

noncomputable section
namespace JointTopology.Reorder.Mixed
open HandleData SmoothManifolds Set Filter Topology
universe u

attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact

/-- Replace an open parametrization by an injection into the same patch. -/
lemma replacePatch {X : Type*} {T : Type*} [TopologicalSpace X] [TopologicalSpace T]
    [T2Space T] {i j : X → T} (hi : IsOpenEmbedding i)
    (cj : Continuous j) (ij : Function.Injective j) (sub : range j ⊆ range i)
    {K : Set X} (ck : IsCompact K) (fix : ∀ x ∉ K, j x = i x) :
    ∃ F : T → T, Continuous F ∧ Function.Injective F ∧ F ∘ i = j ∧
      EqOn F id (range i)ᶜ ∧ range F = (range i)ᶜ ∪ range j := by
  classical
  let F : T → T := fun y => if h : y ∈ range i then j h.choose else y
  have eq : F ∘ i = j := by
    ext x
    simp only [Function.comp_apply,F,dite_eq_left (mem_range_self x)]
    exact congrArg j (hi.injective (mem_range_self (f := i) x).choose_spec)
  have out : EqOn F id (range i)ᶜ := fun y hy => dite_eq_right hy
  have ev (a : X) : F (i a) = j a := congrFun eq a
  have inj : Function.Injective F := by
    intro x y h
    by_cases hx : x ∈ range i
    · obtain ⟨a,rfl⟩ := hx
      rw [ev a] at h
      by_cases hy : y ∈ range i
      · obtain ⟨b,rfl⟩ := hy
        rw [ev b] at h
        exact congrArg i (ij h)
      · rw [out hy,id_eq] at h
        exact (hy (sub ⟨a,h⟩)).elim
    · rw [out hx,id_eq] at h
      by_cases hy : y ∈ range i
      · obtain ⟨b,rfl⟩ := hy
        rw [ev b] at h
        exact (hx (sub ⟨b,h.symm⟩)).elim
      · exact h.trans (out hy)
  refine ⟨F,continuous_iff_continuousAt.mpr ?_,inj,eq,out,?_⟩
  · intro y
    by_cases hy : y ∈ range i
    · obtain ⟨a,rfl⟩ := hy
      have h : ContinuousAt (F ∘ i) a := eq.symm ▸ cj.continuousAt
      unfold ContinuousAt at *
      rw [Filter.tendsto_map'_iff.symm,hi.map_nhds_eq] at h
      exact h
    · apply continuousAt_id.congr
      filter_upwards [(ck.image hi.continuous).isClosed.isOpen_compl.eventually_mem
        (show y ∉ i '' K from fun h => hy (image_subset_range _ _ h))] with z hz
      by_cases h : z ∈ range i
      · obtain ⟨b,rfl⟩ := h
        exact ((congrFun eq b).trans (fix b (fun hb => hz ⟨b,hb,rfl⟩))).symm
      exact (out h).symm
  · ext y
    constructor
    · rintro ⟨z,rfl⟩
      by_cases h : z ∈ range i
      · obtain ⟨a,rfl⟩ := h
        exact Or.inr ⟨a,(congrFun eq a).symm⟩
      · exact Or.inl (show F z ∉ range i by rw [out h]; exact h)
    · rintro (h|⟨x,rfl⟩)
      · exact ⟨y,out h⟩
      exact ⟨i x,congrFun eq x⟩

variable {n k q : ℕ} {W Y : Body.{u} n} {a : Wall k q → W.X}
  {P : Pushout W Y a} (R : Rounding P)

variable {e : ℝ} (Q : RoundCompare.Profile e)
  (hg : R.graph = fun w => -Q.f w)

include hg in
lemma containsAngle : angle R.radius ⊆ R.domain := by
  rintro ⟨x,y⟩ ⟨sq,h⟩
  rw [R.shape,hg]
  refine ⟨sq,?_⟩
  change -Q.f (x-y) ≤ x+y
  have b := (Q.bounds (x-y)).1
  rcases h with h|h
  · change 0 ≤ x at h
    linarith [le_abs_self (x-y)]
  · change 0 ≤ y at h
    linarith [neg_le_abs (x-y)]

def raw (h : angle R.radius ⊆ R.domain) (p : Rim k q × angle R.radius) :=
  R.chart (p.1,Set.inclusion h p.2)

/-- Both parametrizations agree off a compact subset of the angle chart,
even when the support of the marking is larger than the profile width. -/
lemma patchSupport (h : angle R.radius ⊆ R.domain) :
    ∃ K : Set (Rim k q × angle R.radius), IsCompact K ∧
      ∀ p ∉ K, raw R h p = marked R p := by
  let D := (Icc (-R.support) R.support ×ˢ Icc (-R.support) R.support) ∩
    {p : Plane | 0 ≤ p.1 ∨ 0 ≤ p.2}
  have hc : IsCompact D := (isCompact_Icc.prod isCompact_Icc).inter_right
    ((isClosed_le continuous_const continuous_fst).union
      (isClosed_le continuous_const continuous_snd))
  let : CompactSpace D := isCompact_iff_compactSpace.mp hc
  let inc : Rim k q × D → Rim k q × angle R.radius := fun p =>
    (p.1,⟨p.2.val,⟨(abs_le.mpr p.2.property.1.1).trans_lt R.small,
      (abs_le.mpr p.2.property.1.2).trans_lt R.small⟩,p.2.property.2⟩)
  refine ⟨range inc, isCompact_range (show Continuous inc by unfold inc; fun_prop), ?_⟩
  rintro ⟨z,p⟩ hp
  have hn : p.val ∉ square R.support := by
    intro hs
    exact hp ⟨(z,⟨p.val,⟨abs_le.mp hs.1.le,abs_le.mp hs.2.le⟩,p.property.2⟩),rfl⟩
  exact congrArg (fun b => R.chart (z,b)) (Subtype.ext (R.fixed p hn).symm)

lemma unmark (h : angle R.radius ⊆ R.domain) :
    ∃ F : Y.X → Y.X, Continuous F ∧ Function.Injective F ∧
      F ∘ marked R = raw R h ∧ EqOn F id (range (marked R))ᶜ ∧
      range F = (range (marked R))ᶜ ∪ range (raw R h) := by
  let : T2Space Y.X := Y.smooth.topologicalManifold.hausdorff
  obtain ⟨K, hc, hfix⟩ := patchSupport R h
  refine replacePatch (i := marked R) (R.product.1.comp (Homeomorph.isOpenEmbedding _))
    ?_ ?_ ?_ hc hfix
  · exact R.product.1.continuous.comp (continuous_fst.prodMk
      ((continuous_inclusion h).comp continuous_snd))
  · intro p b e
    have E := R.product.1.injective e
    exact Prod.ext (congrArg (fun z : Rim k q × R.domain => z.1) E) (Subtype.ext (congrArg
      (fun z : Rim k q × R.domain => z.2.val) E))
  · rintro _ ⟨p,rfl⟩
    refine ⟨(p.1,R.change.symm (Set.inclusion h p.2)),?_⟩
    change R.chart (p.1,R.change _) = _
    rw [R.change.apply_symm_apply]
    rfl

/-- In the strictly negative quadrant the graph inequality forces both
coordinates to be small, using the exact tails of the profile. -/
private lemma negativeSquare {p : Plane} (hx : p.1 < 0) (hy : p.2 < 0)
    (b : -Q.f (p.1-p.2) ≤ p.1+p.2) : p ∈ square (2*e) := by
  have hw : |p.1-p.2| < e := by
    by_contra! hn
    rw [Q.tail _ hn] at b
    rcases le_total p.1 p.2 with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at b
      linarith
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at b
    linarith
  have := (Q.bounds (p.1-p.2)).2
  unfold square
  simp only [mem_ofPred_eq, abs_of_neg hx, abs_of_neg hy]
  constructor <;> linarith

include hg in
lemma extraSmall {p : R.domain} (hp : p.val ∉ angle R.radius) :
    p.val ∈ square (2*e) := by
  have hs := Set.ext_iff.mp R.shape p.val |>.mp p.property
  simp only [mem_ofPred_eq,hg] at hs
  obtain ⟨sq,b⟩ := hs
  have hx : p.val.1 < 0 := lt_of_not_ge fun h => hp ⟨sq,Or.inl h⟩
  have hy : p.val.2 < 0 := lt_of_not_ge fun h => hp ⟨sq,Or.inr h⟩
  exact negativeSquare Q hx hy b

/-- The complement has a canonical parametrization independent of the marking. -/
def Gap (k q : ℕ) (Q : RoundCompare.Profile e) :=
  Rim k q × {p : Plane // p.1 < 0 ∧ p.2 < 0 ∧ -Q.f (p.1-p.2) ≤ p.1+p.2}

lemma gapBound (p : Gap k q Q) : p.2.val ∈ square (2*e) :=
  negativeSquare Q p.2.property.1 p.2.property.2.1 p.2.property.2.2

variable (hr : 2*e ≤ R.radius)
include hg hr in
lemma gapIn (p : Gap k q Q) : p.2.val ∈ R.domain := by
  rw [R.shape,hg]
  have b := gapBound Q p
  exact ⟨⟨b.1.trans_le hr,b.2.trans_le hr⟩,p.2.property.2.2⟩

def fill (hg : R.graph = fun w => -Q.f w) (hr : 2*e ≤ R.radius)
    (p : Gap k q Q) := R.chart (p.1,⟨p.2.val,gapIn R Q hg hr p⟩)

lemma fillInj : Function.Injective (fill R Q hg hr) := by
  intro x y h
  have E := R.product.1.injective h
  exact Prod.ext (congrArg (fun z : Rim k q × R.domain => z.1) E)
    (Subtype.ext (congrArg (fun z : Rim k q × R.domain => z.2.val) E))

lemma complement (h : angle R.radius ⊆ R.domain) :
    ((range (marked R))ᶜ ∪ range (raw R h))ᶜ = range (fill R Q hg hr) := by
  rw [marked, (Homeomorph.surjective _).range_comp, compl_union, compl_compl]
  ext y
  constructor
  · rintro ⟨⟨⟨z,p⟩,rfl⟩,hn⟩
    have hs := (Set.ext_iff.mp R.shape p.val).mp p.property
    simp only [mem_ofPred_eq,hg] at hs
    have neg : ¬(0 ≤ p.val.1 ∨ 0 ≤ p.val.2) :=
      fun g => hn ⟨(z,⟨p.val,hs.1,g⟩),rfl⟩
    push Not at neg
    exact ⟨(z,⟨p.val,neg.1,neg.2,hs.2⟩),rfl⟩
  · rintro ⟨p,rfl⟩
    refine ⟨⟨_,rfl⟩,?_⟩
    rintro ⟨x,hx⟩
    have E := congrArg (fun z : Rim k q × R.domain => z.2.val)
      (R.product.1.injective hx)
    change x.2.val = p.2.val at E
    have g := x.2.property.2
    rw [E] at g
    exact g.elim (not_le.mpr p.2.property.1) (not_le.mpr p.2.property.2.1)

/-- Use the original underlying pushout as the first summand. The second
summand consists precisely of the new points of the rounded domain. -/
structure Split (R : Rounding P) (Q : RoundCompare.Profile e) where
  code : Y.X ⊕ Gap k q Q ≃ Y.X
  emb : IsEmbedding (code ∘ Sum.inl)
  outside : EqOn (code ∘ Sum.inl) id (range (marked R))ᶜ
  graph : R.graph = fun w => -Q.f w
  width : 2*e ≤ R.radius
  inside : (code ∘ Sum.inl) ∘ marked R = raw R (containsAngle R Q graph)
  extra : code ∘ Sum.inr = fill R Q graph width

include hg hr in
lemma splitExists [CompactSpace Y.X] : Nonempty (Split R Q) := by
  let : T2Space Y.X := Y.smooth.topologicalManifold.hausdorff
  obtain ⟨F,c,i,m,o,r⟩ := unmark R (containsAngle R Q hg)
  have rc : (range F)ᶜ = range (fill R Q hg hr) := by
    rw [r,complement R Q hg hr]
  have away (x y) : F x ≠ fill R Q hg hr y := by
    intro h
    have h' : F x ∈ range (fill R Q hg hr) := ⟨y,h.symm⟩
    rw [← rc] at h'
    exact h' (mem_range_self _)
  have b : Function.Bijective (Sum.elim F (fill R Q hg hr)) := by
    constructor
    · rintro (x|x) (y|y) h
      · exact congrArg Sum.inl (i h)
      · exact (away x y h).elim
      · exact (away y x h.symm).elim
      · exact congrArg Sum.inr (fillInj R Q hg hr h)
    · intro y
      by_cases h : y ∈ range F
      · obtain ⟨x,rfl⟩ := h
        exact ⟨.inl x,rfl⟩
      · obtain ⟨x,rfl⟩ := (show y ∈ range (fill R Q hg hr) by rw [← rc]; exact h)
        exact ⟨.inr x,rfl⟩
  exact ⟨⟨Equiv.ofBijective _ b,(c.isClosedEmbedding i).toIsEmbedding,o,hg,hr,m,rfl⟩⟩

variable {Z : Body.{u} n} {P' : Pushout W Z a} {R Q}
  {S : Rounding P'} (U : Split R Q) (V : Split S Q)

abbrev Split.base (U : Split R Q) : Y.X → Y.X := U.code ∘ Sum.inl

def lift (H : Y.X ≃ Z.X) : Y.X ≃ Z.X :=
  U.code.symm.trans ((Equiv.sumCongr H (Equiv.refl _)).trans V.code)

lemma lift_base (H : Y.X ≃ Z.X) (y : Y.X) :
    lift U V H (U.base y) = V.base (H y) := by
  simp [lift,Split.base]

lemma lift_extra (H : Y.X ≃ Z.X) (p : Gap k q Q) :
    lift U V H (fill R Q U.graph U.width p) = fill S Q V.graph V.width p := by
  rw [← U.extra,← V.extra]
  simp [lift]

def model (Q : RoundCompare.Profile e) (b : ℝ) :=
  {p : Plane | p ∈ square b ∧ -Q.f (p.1-p.2) ≤ p.1+p.2}

include U in
lemma modelSub {b : ℝ} (hb : b ≤ R.radius) : model Q b ⊆ R.domain := by
  rw [R.shape,U.graph]
  exact fun _ h => ⟨⟨h.1.1.trans_le hb,h.1.2.trans_le hb⟩,h.2⟩

def localChart (U : Split R Q) {b : ℝ} (hb : b ≤ R.radius) : Rim k q × model Q b → Y.X :=
  fun p => R.chart (p.1,Set.inclusion (modelSub U hb) p.2)

variable {b : ℝ}

lemma localProduct (hb : b ≤ R.radius) :
    openProduct (seamPlots k q (model Q b)) (charts Y.smooth) (localChart U hb) := by
  constructor
  · have ho : IsOpen ((Subtype.val : R.domain → Plane) ⁻¹' model Q b) := by
      have eq : (Subtype.val : R.domain → Plane) ⁻¹' model Q b = Subtype.val ⁻¹' square b := by
        ext x
        have hx := (Set.ext_iff.mp R.shape x.val).mp x.property
        simp only [mem_ofPred_eq,U.graph] at hx
        exact ⟨fun h => h.1,fun h => ⟨h,hx.2⟩⟩
      rw [eq]
      exact ((isOpen_lt continuous_fst.abs continuous_const).inter
        (isOpen_lt continuous_snd.abs continuous_const)).preimage continuous_subtype_val
    exact R.product.1.comp (IsOpenEmbedding.id.prodMap
      (IsOpenEmbedding.inclusion (modelSub U hb) ho))
  · intro z d D f x hx
    subst z
    exact R.product.2 _ d D (fun t => ((f t).1,Set.inclusion (modelSub U hb) (f t).2)) x rfl

lemma lift_local (hb : b ≤ R.radius) (hc : b ≤ S.radius)
    (H : Y.X ≃ Z.X) (ha : Aligned R S H b) :
    lift U V H ∘ localChart U hb = localChart V hc := by
  ext x
  by_cases h : 0 ≤ x.2.val.1 ∨ 0 ≤ x.2.val.2
  · have sq := x.2.property.1
    let p : Rim k q × angle R.radius :=
      (x.1,⟨x.2.val,⟨sq.1.trans_le hb,sq.2.trans_le hb⟩,h⟩)
    let q' : Rim k q × angle S.radius :=
      (x.1,⟨x.2.val,⟨sq.1.trans_le hc,sq.2.trans_le hc⟩,h⟩)
    have eq : H (marked R p) = marked S q' := ha _ _ ⟨sq,h⟩ _ _
    have eu : U.base (marked R p) = localChart U hb x := congrFun U.inside p
    have ev : V.base (marked S q') = localChart V hc x := congrFun V.inside q'
    rw [Function.comp_apply,← eu,lift_base,eq,ev]
  · push Not at h
    exact lift_extra U V H (x.1,⟨x.2.val,h.1,h.2,x.2.property.2⟩)

lemma awayChart (hb : b ≤ R.radius) (he : 2*e < b) {y : Y.X}
    (hy : y ∉ range (localChart U hb)) : range U.base ∈ 𝓝 y := by
  let : T2Space Y.X := Y.smooth.topologicalManifold.hausdorff
  let D := (Icc (-(2*e)) (2*e) ×ˢ Icc (-(2*e)) (2*e)) ∩
    {p : Plane | -Q.f (p.1-p.2) ≤ p.1+p.2}
  have hc : IsCompact D := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le (Q.smooth.continuous.comp (continuous_fst.sub continuous_snd)).neg
      (continuous_fst.add continuous_snd))
  let : CompactSpace D := isCompact_iff_compactSpace.mp hc
  let inc : Rim k q × D → Rim k q × model Q b := fun x =>
    (x.1,⟨x.2.val,⟨(abs_le.mpr x.2.property.1.1).trans_lt he,
      (abs_le.mpr x.2.property.1.2).trans_lt he⟩,x.2.property.2⟩)
  have c := (localProduct U hb).1.continuous.comp
    (show Continuous inc by unfold inc; fun_prop)
  have hn : y ∉ range (localChart U hb ∘ inc) := by
    rintro ⟨x,hx⟩
    exact hy ⟨inc x,hx⟩
  filter_upwards [(isCompact_range c).isClosed.isOpen_compl.eventually_mem hn] with z hz
  obtain ⟨x|p,rfl⟩ := U.code.surjective z
  · exact ⟨x,rfl⟩
  · have g := gapBound Q p
    apply False.elim
    apply hz
    refine ⟨(p.1,⟨p.2.val,⟨abs_le.mp g.1.le,abs_le.mp g.2.le⟩,p.2.property.2.2⟩),?_⟩
    exact (congrFun U.extra p).symm

/-- Local recognition by a parametrization whose image is a neighborhood. -/
lemma through {X : Type*} [TopologicalSpace X] {j : X → Y.X} {f : Y.X → Z.X}
    (ij : IsEmbedding j) (c : Continuous (f ∘ j)) (x : X)
    (h : range j ∈ 𝓝 (j x))
    (m : ∀ d (D : Set (ModelData.Euclidean d)) (g : D → X) (p : D), g p = x →
      (charts Y.smooth D (j ∘ g) p ↔ charts Z.smooth D ((f ∘ j) ∘ g) p)) :
    ContinuousAt f (j x) ∧ (Continuous f → IsEmbedding f →
      matchesAt (charts Y.smooth) (charts Z.smooth) f (j x)) := by
  constructor
  · have t := c.continuousAt (x := x)
    unfold ContinuousAt at *
    rw [← Filter.tendsto_map'_iff,ij.map_nhds_eq,nhdsWithin_eq_nhds.mpr h] at t
    exact t
  · intro _ ef d D g p hp
    let : Nonempty X := ⟨x⟩
    let l := Function.invFun j ∘ g
    have test (cg : ContinuousAt g p) :
        charts Y.smooth D g p ↔ charts Z.smooth D (f ∘ g) p := by
      have sub : j ∘ l =ᶠ[𝓝 p] g := by
        filter_upwards [cg.eventually (show ∀ᶠ z in 𝓝 (g p), z ∈ range j by rw [hp]; exact h)]
          with z hz
        exact Function.invFun_eq hz
      have t := m d D l p (ij.injective (sub.eq_of_nhds.trans hp))
      exact ⟨fun a => CollarComparison.charts_congr
        (t.mp (CollarComparison.charts_congr a sub.symm)) (sub.fun_comp f),
        fun a => CollarComparison.charts_congr
          (t.mpr (CollarComparison.charts_congr a (sub.fun_comp f).symm)) sub⟩
    exact ⟨fun a => (test a.1).mp a,fun a =>
      (test (ef.toIsInducing.continuousAt_iff.mpr a.1)).mpr a⟩

def RespectsPlots (U : Split R Q) (V : Split S Q) (H : Y.X ≃ₜ Z.X) : Prop :=
  ∀ d (D : Set (ModelData.Euclidean d)) (g : D → Y.X) (p : D),
    charts Y.smooth D (U.base ∘ g) p ↔ charts Z.smooth D (V.base ∘ H ∘ g) p

theorem liftDiffeo [CompactSpace Y.X] (hb : b ≤ R.radius) (hc : b ≤ S.radius)
    (he : 2*e < b) (H : Y.X ≃ₜ Z.X) (ha : Aligned R S H.toEquiv b)
    (hm : RespectsPlots U V H) :
    IsDiffeomorphism Y.smooth Z.smooth (lift U V H.toEquiv) := by
  let F := lift U V H.toEquiv
  have eb : F ∘ U.base = V.base ∘ H := funext (lift_base U V H.toEquiv)
  have el : F ∘ localChart U hb = localChart V hc := lift_local U V hb hc _ ha
  have loc (y : Y.X) : ContinuousAt F y ∧ (Continuous F → IsEmbedding F →
      matchesAt (charts Y.smooth) (charts Z.smooth) F y) := by
    by_cases h : y ∈ range (localChart U hb)
    · obtain ⟨x,rfl⟩ := h
      have i := localProduct U hb
      have j := localProduct V hc
      apply through i.1.toIsEmbedding (by rw [el]; exact j.1.continuous) x
        (i.1.isOpen_range.mem_nhds (mem_range_self x))
      intro d D g p hp
      rw [el]
      exact (i.2 _ d D g p hp).symm.trans (j.2 _ d D g p hp)
    · have t := awayChart U hb he h
      obtain ⟨x,rfl⟩ := mem_of_mem_nhds t
      apply through U.emb (by rw [eb]; exact V.emb.continuous.comp H.continuous) x t
      intro d D g p _
      rw [eb]
      exact hm d D g p
  have c : Continuous F := continuous_iff_continuousAt.mpr fun y => (loc y).1
  let : T2Space Z.X := Z.smooth.topologicalManifold.hausdorff
  have i := (c.isClosedEmbedding F.injective).toIsEmbedding
  have m := fun y => (loc y).2 c i
  have ci : Continuous F.symm := i.toIsInducing.continuous_iff.mpr
    (by rw [show F ∘ F.symm = id from funext F.apply_symm_apply]; exact continuous_id)
  refine ⟨DGlue.smoothOfMatches c m,F.symm,DGlue.smoothOfMatches ci ?_,
    F.symm_apply_apply,F.apply_symm_apply⟩
  intro z d D g p _
  have t := m _ d D (F.symm ∘ g) p rfl
  rw [show F ∘ F.symm ∘ g = g from funext fun x => F.apply_symm_apply (g x)] at t
  exact t.symm

lemma compactTarget [CompactSpace W.X] (P : Pushout W Y a) : CompactSpace Y.X :=
  P.quotientMap.surjective.compactSpace P.quotientMap.continuous

section Relative
variable {d : ℕ} {A L : Closed.{u} d} (C : Cobordism A L)
  {Y Z : Body.{u} (d+1)} {a : Wall k q → C.W.X}
  (s : Attachment C.W Y a) (t : Attachment C.W Z a)

lemma incomingOutside (ha : Disjoint (range C.incoming.map) (range a))
    {x : C.W.X} (hx : x ∈ range C.incoming.map) :
    s.old x ∉ range (marked s.rounding) := by
  let R := s.rounding
  have no (p : Handle k q) (h : s.old x = s.block p) : False := by
    obtain ⟨z,hz,_⟩ := (s.meet _ _).mp h
    exact disjoint_left.mp ha hx ⟨z,hz⟩
  rintro ⟨⟨z,p⟩,hp⟩
  by_cases hu : 0 ≤ p.val.1
  · let l : Rim k q × leftHalf R.radius := (z,⟨p.val,p.property.1,hu⟩)
    have el : R.left l = x := s.oldEmb.injective ((R.oldChart l).trans hp)
    obtain ⟨w,hw⟩ := hx
    have h0 : p.val.1 = 0 := (R.leftFace l).mp (by
      rw [el,← hw]; exact (C.incoming.incl w).property)
    have pos := R.pos.trans R.small
    let I := Ioo (-R.radius) R.radius
    let : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
    let edge : I → Rim k q × leftHalf R.radius := fun r =>
      (z,⟨(0,r.val),⟨by simpa using pos,abs_lt.mpr r.property⟩,le_rfl⟩)
    let edgeB : I → boundary C.W.smooth := fun r =>
      ⟨R.left (edge r),(R.leftFace _).mpr rfl⟩
    have ce : Continuous edgeB :=
      (R.leftProduct.1.continuous.comp (show Continuous edge by unfold edge; fun_prop)).subtype_mk _
    let r : I := ⟨p.val.2,abs_lt.mp p.property.1.2⟩
    have eq : edge r = l := Prod.ext rfl (Subtype.ext (Prod.ext h0.symm rfl))
    have mem : r ∈ edgeB ⁻¹' range C.incoming.incl :=
      ⟨w,Subtype.ext (show C.incoming.map w = R.left (edge r) by rw [eq,el,hw])⟩
    have all := (C.incoming.components.preimage ce).eq_univ ⟨r,mem⟩
    let o : I := ⟨0,neg_lt_zero.mpr pos,pos⟩
    obtain ⟨v,hv⟩ := (show o ∈ edgeB ⁻¹' range C.incoming.incl by rw [all]; trivial)
    let b : Rim k q × quadrant R.radius :=
      (z,⟨(0,0),⟨by simpa using pos,by simpa using pos⟩,le_rfl,le_rfl⟩)
    obtain ⟨u,hu',_⟩ := (s.meet (R.left (edge o)) (R.right b)).mp
      ((R.oldChart _).trans (R.blockChart b).symm)
    exact (disjoint_left.mp ha) (a := R.left (edge o)) ⟨v,congrArg Subtype.val hv⟩ ⟨u,hu'⟩
  · let r : Rim k q × quadrant R.radius :=
      (z,⟨p.val,p.property.1,(lt_of_not_ge hu).le,p.property.2.resolve_left hu⟩)
    exact no _ (hp.symm.trans (R.blockChart r).symm)

theorem relativeLift (U : Split s.rounding Q) (V : Split t.rounding Q)
    (ha : Disjoint (range C.incoming.map) (range a))
    (hb : b ≤ s.rounding.radius) (hc : b ≤ t.rounding.radius)
    (he : 2*e < b) (H : Y.X ≃ₜ Z.X) (hal : Aligned s.rounding t.rounding H.toEquiv b)
    (hm : RespectsPlots U V H) (hi : EqOn (H ∘ s.old) t.old (range C.incoming.map)) :
    ∃ f, IsDiffeomorphism Y.smooth Z.smooth f ∧
      EqOn (f ∘ s.old) t.old (range C.incoming.map) := by
  let : CompactSpace C.W.X := C.compact
  let : CompactSpace Y.X := compactTarget s.toPushout
  refine ⟨_,liftDiffeo U V hb hc he H hal hm,?_⟩
  intro x hx
  have us : U.base (s.old x) = s.old x := U.outside (incomingOutside C s ha hx)
  have vt : V.base (t.old x) = t.old x := V.outside (incomingOutside C t ha hx)
  have eq : H.toEquiv (s.old x) = t.old x := hi hx
  rw [Function.comp_apply,← us,lift_base,eq,vt]

end Relative

lemma fixedAway {y : Y.X} (hy : y ∉ range (marked R)) :
    U.base =ᶠ[𝓝 y] id := by
  let : T2Space Y.X := Y.smooth.topologicalManifold.hausdorff
  obtain ⟨K, hc, hfix⟩ := patchSupport R (containsAngle R Q U.graph)
  have cm : Continuous (marked R) := R.product.1.continuous.comp (Homeomorph.continuous _)
  have hn : y ∉ marked R '' K := fun h => hy (image_subset_range _ _ h)
  filter_upwards [(hc.image cm).isClosed.isOpen_compl.eventually_mem hn] with z hz
  by_cases h : z ∈ range (marked R)
  · obtain ⟨p,rfl⟩ := h
    exact (congrFun U.inside p).trans (hfix p fun hp => hz ⟨p,hp,rfl⟩)
  exact U.outside h

/-- Restricting smooth tests to the embedded pushout recovers precisely
the tests on the original angle and the unchanged exterior. -/
lemma basePlots {d : ℕ} {D : Set (ModelData.Euclidean d)} (g : D → Y.X) (p : D) :
    charts Y.smooth D (U.base ∘ g) p ↔ straight R D g p := by
  have via (l : D → Rim k q × angle R.radius) (hl : marked R ∘ l =ᶠ[𝓝 p] g) :
      charts Y.smooth D (U.base ∘ g) p ↔ seamPlots k q (angle R.radius) D l p := by
    let j := fun x : D => ((l x).1,Set.inclusion (containsAngle R Q U.graph) (l x).2)
    have eq : R.chart ∘ j =ᶠ[𝓝 p] U.base ∘ g := by
      filter_upwards [hl] with x hx
      exact (congrFun U.inside (l x)).symm.trans (congrArg U.base hx)
    have m := R.product.2 _ d D j p rfl
    exact ⟨fun a => m.mpr (CollarComparison.charts_congr a eq.symm),
      fun a => CollarComparison.charts_congr (m.mp a) eq⟩
  constructor
  · intro h
    have cg : ContinuousAt g p := U.emb.toIsInducing.continuousAt_iff.mpr h.1
    refine ⟨cg,?_⟩
    by_cases hx : g p ∈ range (marked R)
    · obtain ⟨x,hx⟩ := hx
      let : Nonempty (Rim k q × angle R.radius) := ⟨x⟩
      let l := Function.invFun (marked R) ∘ g
      have hl : marked R ∘ l =ᶠ[𝓝 p] g := by
        have op : IsOpen (range (marked R)) :=
          (R.product.1.isOpenMap.comp (Homeomorph.isOpenMap _)).isOpen_range
        filter_upwards [cg.eventually (op.eventually_mem ⟨x,hx⟩)] with y hy
        exact Function.invFun_eq hy
      exact Or.inr ⟨l,hl,(via l hl).mp h⟩
    exact Or.inl ⟨hx,CollarComparison.charts_congr h ((fixedAway U hx).comp_tendsto cg)⟩
  · rintro ⟨cg,⟨hx,h⟩|⟨l,hl,t⟩⟩
    · exact CollarComparison.charts_congr h ((fixedAway U hx).symm.comp_tendsto cg)
    exact (via l hl).mpr t

section Congruence
variable {P₂ : Pushout W Y a} {R₂ : Rounding P₂}

def SamePatch (R : Rounding P) (R₂ : Rounding P₂) : Prop :=
  R.radius = R₂.radius ∧
    ∀ (z : Rim k q) (p : Plane) (h : p ∈ angle R.radius) (g : p ∈ angle R₂.radius),
      marked R (z,⟨p,h⟩) = marked R₂ (z,⟨p,g⟩)

lemma sideEq {X T : Type*} {D : ℝ → Set Plane} {r s : ℝ}
    {f : X × D r → T} {g : X × D s → T} (e : r = s) (h : HEq f g)
    (x : X) (p : Plane) (hp : p ∈ D r) (hq : p ∈ D s) :
    f (x,⟨p,hp⟩) = g (x,⟨p,hq⟩) := by
  subst s
  rw [eq_of_heq h]

lemma samePatch (ep : P = P₂) (er : R.radius = R₂.radius)
    (el : HEq R.left R₂.left) (eb : HEq R.right R₂.right) : SamePatch R R₂ := by
  subst P₂
  refine ⟨er,?_⟩
  intro z p h g
  by_cases hu : 0 ≤ p.1
  · exact (R.oldChart (z,⟨p,h.1,hu⟩)).symm.trans
      ((congrArg P.old (sideEq (D := leftHalf) er el z p ⟨h.1,hu⟩ ⟨g.1,hu⟩)).trans
        (R₂.oldChart (z,⟨p,g.1,hu⟩)))
  · have hv := h.2.resolve_left hu
    have hu' := (lt_of_not_ge hu).le
    exact (R.blockChart (z,⟨p,h.1,hu',hv⟩)).symm.trans
      ((congrArg P.block (sideEq (D := quadrant) er eb z p ⟨h.1,hu',hv⟩ ⟨g.1,hu',hv⟩)).trans
        (R₂.blockChart (z,⟨p,g.1,hu',hv⟩)))

lemma straightCongr (hs : SamePatch R R₂) {d : ℕ} {D : Set (ModelData.Euclidean d)}
    (g : D → Y.X) (p : D) : straight R D g p ↔ straight R₂ D g p := by
  let test := fun (r : ℝ) (m : Rim k q × angle r → Y.X) =>
    ContinuousAt g p ∧
      ((g p ∉ range m ∧ charts Y.smooth D g p) ∨
       ∃ l : D → Rim k q × angle r, m ∘ l =ᶠ[𝓝 p] g ∧
         seamPlots k q (angle r) D l p)
  suffices h : ∀ {r s : ℝ} (m : Rim k q × angle r → Y.X) (l : Rim k q × angle s → Y.X),
      r = s → (∀ z t h g, m (z,⟨t,h⟩) = l (z,⟨t,g⟩)) → (test r m ↔ test s l) from
    h _ _ hs.1 hs.2
  intro r s m l e he
  subst s
  rw [show m = l from funext fun x => he x.1 x.2.val _ _]

end Congruence

def StraightGoal : Prop :=
  ∀ {d k q : ℕ}, 0 < k → 0 < q →
  ∀ {A L : Closed.{u} d} (C : Cobordism A L)
    {Y Z : Body.{u} (d+1)} {a : Wall k q → C.W.X}
    (s : Attachment C.W Y a) (t : Attachment C.W Z a),
    Disjoint (range C.incoming.map) (range a) →
    Disjoint (s.old '' range C.incoming.map) s.rounding.zone →
    Disjoint (t.old '' range C.incoming.map) t.rounding.zone →
    StraightComparison C s t

/-- Choose the width after comparing the original charts, before seeing
the common profile or the markings of the normalized attachments. -/
theorem compareProfilesOfStraight (step : StraightGoal.{u}) : compareProfilesType.{u} := by
  intro d k q hk hq A L C Y Z a s t ha hs ht
  obtain ⟨H,b,hb,bs,bt,hal,hm,hi⟩ := step hk hq C s t ha hs ht
  refine ⟨b/2,half_pos hb,?_⟩
  intro e _ he Q u v us vt ur vr ul ub vl vb ug vg
  have hu := samePatch us ur ul ub
  have hv := samePatch vt vr vl vb
  have be : 2*e < b := by linarith
  have bu := bs.trans_eq ur.symm
  have bv := bt.trans_eq vr.symm
  let : CompactSpace C.W.X := C.compact
  let : CompactSpace Y.X := compactTarget s.toPushout
  let : CompactSpace Z.X := compactTarget t.toPushout
  obtain ⟨U⟩ := splitExists u.rounding Q ug (be.le.trans bu)
  obtain ⟨V⟩ := splitExists v.rounding Q vg (be.le.trans bv)
  apply relativeLift C u v U V ha bu bv be H
  · intro z p h pu pv
    have ps : p ∈ angle s.rounding.radius := ur ▸ pu
    have pt : p ∈ angle t.rounding.radius := vr ▸ pv
    rw [hu.2 z p pu ps,hv.2 z p pv pt]
    exact hal z p h ps pt
  · intro l D g p
    rw [basePlots,basePlots,straightCongr hu,straightCongr hv]
    exact hm _ l D g p rfl
  · rw [us,vt]
    exact hi

/-- Align the side charts, correct the signed wall crossings and then
extend the resulting comparison through the common rounded chart. -/
theorem compareProfiles_conditional (sides : alignSidesType.{u})
    (correct : correctWallType.{u}) : compareProfilesType.{u} := by
  apply compareProfilesOfStraight
  intro d k q hk hq A L C Y Z a s t ha hs ht
  obtain ⟨F, G, b, hb, bs, bt, hF, hG, hIn, hMeet, hLeft, hRight⟩ :=
    sides hk hq C s t ha hs ht
  exact correct hk hq C s t ha hs ht F G b hb bs bt hF hG hIn hMeet hLeft hRight

end JointTopology.Reorder.Mixed

universe v8_closure_252f8b8ca870ddeb_u0
theorem _root_.«JointTopology».«Reorder».«Mixed».«compareProfiles» : _root_.«JointTopology».«Reorder».«Mixed».«compareProfilesType».{v8_closure_252f8b8ca870ddeb_u0} :=
  @_root_.«JointTopology».«Reorder».«Mixed».«compareProfiles_conditional».{v8_closure_252f8b8ca870ddeb_u0} (@_root_.«JointTopology».«Reorder».«Mixed».«alignSides».{v8_closure_252f8b8ca870ddeb_u0}) (@_root_.«JointTopology».«Reorder».«Mixed».«correctWall».{v8_closure_252f8b8ca870ddeb_u0})
