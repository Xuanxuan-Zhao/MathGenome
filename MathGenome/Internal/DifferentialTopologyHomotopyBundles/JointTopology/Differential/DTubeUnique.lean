import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DTubeUnique
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DTubeRimAlign
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DTubeSignedSmooth
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTubeGraph
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTubeRimAlign
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTubeSignedSmooth
/-! Comparison of two one-handle attachments with the same framed feet.

The edge collars are extracted from each of the original product charts.
Matching the two summands on the wall makes their maps descend to the pushout.
After correction along the signed wall, the same small transverse change works
in both charts, even if their radii differ. Smoothness is tested in the rounded
charts, and the support of each correction misses the incoming face.
-/

noncomputable section
namespace JointTopology.BallTube
open HandleData SurgeryData Set SmoothManifolds C3_1 Filter Topology
universe u
variable {d : ℕ} {A M N L : Closed.{u} d}
  {D : Cobordism A M} {E : Cobordism A N} {C : Cobordism A L}

lemma mapOutgoing {F : E.W.X → C.W.X}
    (hf : IsDiffeomorphism E.W.smooth C.W.smooth F)
    (hi : F ∘ E.incoming.map = C.incoming.map) :
    ∃ g : N.X → L.X, IsSmooth N.smooth L.smooth g ∧
      F ∘ E.outgoing.map = C.outgoing.map ∘ g := by
  obtain ⟨hf,G,hg,hl,hr⟩ := hf
  let e : MapData.Diffeomorph E.W.smooth.smoothStructure.val C.W.smooth.smoothStructure.val :=
    ⟨⟨F,G,hl,hr⟩,hf,hg⟩
  have lift (x : N.X) : F (E.outgoing.map x) ∈ range C.outgoing.map := by
    rw [← show boundary C.W.smooth \ range C.incoming.map = range C.outgoing.map from
      unused (swap C)]
    refine ⟨(diffeomorph_boundary_iff _ _ e _).mpr (E.outgoing.incl x).property,?_⟩
    rintro ⟨y,hy⟩
    rw [← hi, Function.comp_apply] at hy
    exact disjoint_left.mp E.separate (mem_range_self y) ⟨x,Subtype.ext (hl.injective hy).symm⟩
  choose g eq using lift
  have he : C.outgoing.map ∘ g = F ∘ E.outgoing.map := funext eq
  have h := faceParam C.outgoing
  have := L.closed.1
  have := C.W.smooth.topologicalManifold.hausdorff
  have emb := (continuous_iff_continuousAt.mpr fun x => (h.sm x).1).isClosedEmbedding h.inj
  have hs := compose (faceParam E.outgoing).sm hf
  have hc : Continuous g := emb.isEmbedding.continuous_iff.mpr
    (he.symm ▸ continuous_iff_continuousAt.mpr fun x => (hs x).1)
  refine ⟨g,SubmanifoldRestrictions.lift_through_immersion _ _ _ _ _ h.sm h.imm hc ?_,he.symm⟩
  rw [he]
  exact hs

theorem restrictOutgoing {F : E.W.X → C.W.X}
    (hf : IsDiffeomorphism E.W.smooth C.W.smooth F)
    (hi : F ∘ E.incoming.map = C.incoming.map) :
    ∃ g : N.X → L.X, IsDiffeomorphism N.smooth L.smooth g ∧
      F ∘ E.outgoing.map = C.outgoing.map ∘ g := by
  obtain ⟨g,sg,eg⟩ := mapOutgoing hf hi
  obtain ⟨sf,G,sG,hl,hr⟩ := hf
  have hG : IsDiffeomorphism C.W.smooth E.W.smooth G := ⟨sG,F,sf,hr,hl⟩
  obtain ⟨j,sj,ej⟩ := mapOutgoing hG (by rw [← hi]; exact funext fun _ => hl _)
  refine ⟨g,⟨sg,j,sj,fun x => (faceParam E.outgoing).inj ?_,
    fun x => (faceParam C.outgoing).inj ?_⟩,eg⟩
  · exact (congrFun ej (g x)).symm.trans ((congrArg G (congrFun eg x).symm).trans (hl _))
  · exact (congrFun eg (j x)).symm.trans ((congrArg F (congrFun ej x).symm).trans (hr _))

section Seam
open scoped ContDiff
variable {k q m : ℕ} {U V : Set Plane} {s : Set (ModelData.Euclidean m)}
  {x : s}

lemma pushSeam {F : U → V} (hF : smoothRestriction F)
    {f : s → Rim k q × U} (hf : seamPlots k q U s f x) :
    seamPlots k q V s (fun y => ((f y).1,F (f y).2)) x := by
  obtain ⟨W,ho,hx,g,hg,eg⟩ := hf
  have hc : ContinuousAt (fun y => (f y).2) x := by
    apply tendsto_subtype_rng.mpr
    change ContinuousAt (fun y => (f y).2.val) x
    exact ((hg.continuousOn.continuousAt (ho.mem_nhds hx)).comp
      continuous_subtype_val.continuousAt).snd.snd.congr
        (eg.mono fun y hy => congrArg (fun p => p.2.2) hy)
  obtain ⟨G,hG,eG⟩ := hF (f x).2
  refine ⟨W,ho,hx,fun y => ((g y).1,(g y).2.1,G (g y).2.2),
    hg.fst.prodMk (hg.snd.fst.prodMk (hG.comp_contDiffOn hg.snd.snd)),?_⟩
  filter_upwards [eg,hc.eventually eG] with y hy ey
  change g y.val = ((f y).1.1.val,(f y).1.2.val,(f y).2.val) at hy
  simp only [hy,Function.comp_apply,ey]

lemma seamProduct {F : U ≃ₜ V} (hF : smoothRestriction F) (hG : smoothRestriction F.symm)
    {Y : Body.{u} m} {j : Rim k q × V → Y.X}
    (hj : openProduct (seamPlots k q V) (charts Y.smooth) j) :
    openProduct (seamPlots k q U) (charts Y.smooth) (fun p => j (p.1,F p.2)) := by
  refine ⟨hj.1.comp ((Homeomorph.refl (Rim k q)).prodCongr F).isOpenEmbedding,?_⟩
  intro p n s f x e
  let g := fun y => ((f y).1,F (f y).2)
  refine Iff.trans ?_ (hj.2 (g x) n s g x rfl)
  refine ⟨pushSeam hF, fun h => ?_⟩
  simpa only [g,Homeomorph.symm_apply_apply,Prod.mk.eta] using pushSeam hG h

end Seam

section Incoming
variable {d : ℕ} {A M N : Closed.{u} d} {D : Cobordism A M} {E : Cobordism A N}
  {k q : ℕ} {a : Framing M k q}
  (S : Step D.outgoing E.outgoing a)

lemma leftBoundaryOutgoing (z : Rim k q) (p : leftHalf S.glue.rounding.radius)
    (hp : p.val.1 = 0) : S.glue.rounding.left (z,p) ∈ range D.outgoing.map := by
  let R := S.glue.rounding
  let I := Ioo (-R.radius) R.radius
  have hr := R.pos.trans R.small
  let b : I → leftHalf R.radius := fun v =>
    ⟨(0,v.val),⟨by simpa using hr,abs_lt.mpr v.property⟩,le_rfl⟩
  have cb : Continuous b := (continuous_const.prodMk continuous_subtype_val).subtype_mk _
  let j : I → boundary D.W.smooth := fun v =>
    ⟨R.left (z,b v),(R.leftFace _).mpr rfl⟩
  have cj : Continuous j :=
    (R.leftProduct.1.continuous.comp (continuous_const.prodMk cb)).subtype_mk _
  let o : I := ⟨0,neg_lt_zero.mpr hr,hr⟩
  have eo : j o = D.outgoing.incl (a.a (rim z)) := by
    apply Subtype.ext
    apply S.glue.oldEmb.injective
    change S.glue.old (R.left (z,b o)) = S.glue.old ((D.outgoing.map ∘ a.a) (rim z))
    let c : quadrant R.radius := ⟨(0,0),⟨by simpa using hr,by simpa using hr⟩,le_rfl,le_rfl⟩
    have h := (S.glue.meet _ (wall (rim z))).mpr ⟨rim z,rfl,rfl⟩
    rw [h,← R.center (z,c) rfl,R.oldChart,R.blockChart]
  have : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have all := (D.outgoing.components.preimage cj).eq_univ ⟨o,_,eo.symm⟩
  let v : I := ⟨p.val.2,abs_lt.mp p.property.1.2⟩
  obtain ⟨y,hy⟩ : j v ∈ range D.outgoing.incl := (Set.ext_iff.mp all v).mpr (mem_univ v)
  have ev : b v = p := Subtype.ext (Prod.ext hp.symm rfl)
  refine ⟨y,?_⟩
  rw [← ev]
  exact congrArg Subtype.val hy

end Incoming

section Descent
variable {n k q : ℕ} {W Y Z : Body.{u} n} {a : Wall k q → W.X}

lemma sameFibers (P : Pushout W Y a) (Q : Pushout W Z a) :
    Function.FactorsThrough (Sum.elim Q.old Q.block) (Sum.elim P.old P.block) := by
  rintro (x|p) (y|r) h
  · exact congrArg Q.old (P.oldEmb.injective h)
  · exact (Q.meet x r).mpr ((P.meet x r).mp h)
  · exact ((Q.meet y p).mpr ((P.meet y p).mp h.symm)).symm
  · exact congrArg Q.block (P.blockEmb.injective h)

theorem identifyPushouts (P : Pushout W Y a) (Q : Pushout W Z a) :
    ∃ F : Y.X ≃ₜ Z.X, F ∘ P.old = Q.old ∧ F ∘ P.block = Q.block := by
  let f := Sum.elim P.old P.block
  let g := Sum.elim Q.old Q.block
  let F := g ∘ Function.surjInv P.quotientMap.surjective
  let G := f ∘ Function.surjInv Q.quotientMap.surjective
  have ef : F ∘ f = g := funext fun x => sameFibers P Q
    (Function.rightInverse_surjInv P.quotientMap.surjective (f x))
  have eg : G ∘ g = f := funext fun x => sameFibers Q P
    (Function.rightInverse_surjInv Q.quotientMap.surjective (g x))
  have cf : Continuous F := P.quotientMap.continuous_iff.mpr
    (show Continuous (F ∘ f) from ef.symm ▸ Q.quotientMap.continuous)
  have cg : Continuous G := Q.quotientMap.continuous_iff.mpr
    (show Continuous (G ∘ g) from eg.symm ▸ P.quotientMap.continuous)
  have l : Function.LeftInverse G F := by
    intro y
    obtain ⟨x,rfl⟩ := P.quotientMap.surjective y
    exact (congrArg G (congrFun ef x)).trans (congrFun eg x)
  have r : Function.RightInverse G F := by
    intro z
    obtain ⟨x,rfl⟩ := Q.quotientMap.surjective z
    exact (congrArg F (congrFun eg x)).trans (congrFun ef x)
  exact ⟨⟨⟨F,G,l,r⟩,cf,cg⟩,funext fun x => congrFun ef (.inl x),
    funext fun p => congrFun ef (.inr p)⟩
end Descent

section Reparametrize
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
  {i j : X → Y} {K : Set X}

lemma extendChart (hi : IsOpenEmbedding i) (hj : IsOpenEmbedding j)
    (hK : IsCompact K) (e : EqOn j i Kᶜ) :
    ∃ F : Y → Y, Continuous F ∧ F ∘ i = j ∧ EqOn F id (i '' K)ᶜ := by
  let F := Function.extend i j id
  have f (x) : F (i x) = j x := hi.injective.extend_apply j id x
  have fixed : EqOn F id (i '' K)ᶜ := by
    intro y hy
    by_cases h : y ∈ range i
    · obtain ⟨x,rfl⟩ := h
      exact (f x).trans (e (fun hx => hy ⟨x,hx,rfl⟩))
    exact Function.extend_apply' j id y h
  refine ⟨F,continuous_iff_continuousAt.mpr ?_,funext f,fixed⟩
  intro y
  by_cases h : y ∈ i '' K
  · obtain ⟨x,_,rfl⟩ := h
    apply hi.continuousAt_iff.mp
    rw [show F ∘ i = j from funext f]
    exact hj.continuous.continuousAt
  exact continuousAt_id.congr ((hK.image hi.continuous).isClosed.isOpen_compl
    |>.eventually_mem h |>.mono fun _ hx => (fixed hx).symm)

theorem alignOpen (hi : IsOpenEmbedding i) (hj : IsOpenEmbedding j)
    (hK : IsCompact K) (e : EqOn j i Kᶜ) (r : range i = range j) :
    ∃ F : Y ≃ₜ Y, F ∘ i = j ∧ EqOn F id (i '' K)ᶜ := by
  obtain ⟨F,cf,ef,hf⟩ := extendChart hi hj hK e
  obtain ⟨G,cg,eg,hg⟩ := extendChart hj hi hK e.symm
  have outside (x) (hx : x ∉ range i) : F x = x ∧ G x = x :=
    ⟨hf (fun h => hx (image_subset_range i K h)),
     hg (fun h => hx (r.symm ▸ image_subset_range j K h))⟩
  have l : Function.LeftInverse G F := by
    intro y
    by_cases h : y ∈ range i
    · obtain ⟨x,rfl⟩ := h
      exact (congrArg G (congrFun ef x)).trans (congrFun eg x)
    rw [(outside y h).1,(outside y h).2]
  have u : Function.RightInverse G F := by
    intro y
    by_cases h : y ∈ range i
    · rw [r] at h
      obtain ⟨x,rfl⟩ := h
      exact (congrArg F (congrFun eg x)).trans (congrFun ef x)
    rw [(outside y h).2,(outside y h).1]
  exact ⟨⟨⟨F,G,l,u⟩,cf,cg⟩,ef,hf⟩
end Reparametrize

open private Corners.oldGraph Corners.small from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_2

open private Corners.move Corners.control Corners.inv_move Corners.cont_move
  from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_2

/-- Use one plane map on all squares containing the chosen support. Its
restrictions are homeomorphisms from the reentrant angle onto the profile
domains. Smooth comparison of the original graphs is handled by `rechart`. -/
lemma uniformChange {s e : ℝ} (hs : 0 < s) (he : e ≤ s/4)
    (P : RoundCompare.Profile e) :
    ∃ H : Plane → Plane,
      (∀ p, p ∉ square s → (0 ≤ p.1 ∨ 0 ≤ p.2) → H p = p) ∧
      ∀ r, s < r → ∃ h : angle r ≃ₜ profileDomain r P, ∀ p, (h p).val = H p.val := by
  let a := fun w : ℝ => -|w|
  let b := fun w => -P.f w
  let c := fun w => a w + s/2
  have ca : Continuous a := continuous_id.abs.neg
  have cb : Continuous b := P.smooth.continuous.neg
  have cc : Continuous c := ca.add continuous_const
  have ha (w) : a w < c w := by unfold c; linarith
  have hb (w) : b w < c w := by
    unfold c a b
    linarith [(P.bounds w).1]
  have sm : Corners.small s c a b := by
    intro w
    rcases lt_or_ge |w| e with h|h
    · right
      unfold c a b
      exact ⟨h.trans_le he,by linarith,by linarith [(P.bounds w).2],by linarith [abs_nonneg w]⟩
    exact Or.inl (congrArg Neg.neg (P.tail w h).symm)
  let H : Plane ≃ₜ Plane :=
    ⟨⟨Corners.move c a b,Corners.move c b a,Corners.inv_move ha hb,Corners.inv_move hb ha⟩,
      Corners.cont_move cc ca cb ha,Corners.cont_move cc cb ca hb⟩
  have old (r) : angle r = Corners.rounded a r := Corners.oldGraph false r
  refine ⟨H,fun p hp hd => ?_,fun r hr => ?_⟩
  · let r := max s (max |p.1| |p.2|) + 1
    have hr : s < r := (le_max_left _ _).trans_lt (lt_add_one _)
    have hq : max |p.1| |p.2| < r := (le_max_right _ _).trans_lt (lt_add_one _)
    have ht : p ∈ angle r := ⟨max_lt_iff.mp hq,hd⟩
    exact ((Corners.control hr ha hb sm p (old r ▸ ht)).2 hp).1
  have rev : Corners.small s c b a := by
    intro w
    rcases sm w with h|⟨i,j,l,m⟩
    · exact Or.inl h.symm
    exact Or.inr ⟨i,l,j,m⟩
  have eq : angle r = H ⁻¹' profileDomain r P := by
    rw [old]
    ext p
    refine ⟨fun h => (Corners.control hr ha hb sm p h).1,fun h => ?_⟩
    have hh : H.symm (H p) ∈ Corners.rounded a r := (Corners.control hr hb ha rev (H p) h).1
    rwa [Homeomorph.symm_apply_apply] at hh
  exact ⟨H.sets eq,fun _ => rfl⟩

section Rechart
variable {n k q : ℕ} {W Y : Body.{u} n} {a : Wall k q → W.X} {J : Pushout W Y a}

lemma compactAngle {r t : ℝ} (h : t < r) :
    IsCompact {x : Rim k q × angle r | |x.2.val.1| ≤ t ∧ |x.2.val.2| ≤ t} := by
  have sp (m : ℕ) : CompactSpace (HandleData.Sphere m) := by
    apply isCompact_iff_compactSpace.mp
    simpa [Metric.sphere] using! isCompact_sphere (0 : V m) 1
  have := sp k
  have := sp q
  rw [show {x : Rim k q × angle r | |x.2.val.1| ≤ t ∧ |x.2.val.2| ≤ t} =
      univ ×ˢ {p : angle r | |p.val.1| ≤ t ∧ |p.val.2| ≤ t} by ext; simp]
  apply isCompact_univ.prod
  apply IsEmbedding.subtypeVal.isCompact_iff.mpr
  have he : Subtype.val '' {p : angle r | |p.val.1| ≤ t ∧ |p.val.2| ≤ t} =
      (Icc (-t) t ×ˢ Icc (-t) t) ∩ {p : Plane | 0 ≤ p.1 ∨ 0 ≤ p.2} := by
    ext p
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨abs_le.mp hx.1,abs_le.mp hx.2⟩,x.property.2⟩
    · rintro ⟨⟨hx,hy⟩,hp⟩
      have u := abs_le.mpr hx
      have v := abs_le.mpr hy
      exact ⟨⟨p,⟨u.trans_lt h,v.trans_lt h⟩,hp⟩,⟨u,v⟩,rfl⟩
  rw [he]
  exact (isCompact_Icc.prod isCompact_Icc).inter_right
    ((isClosed_le continuous_const continuous_fst).union (isClosed_le continuous_const continuous_snd))

/-- Compare the original smooth graph with a narrow smooth profile. Extend
the resulting change of parametrization by the identity, with closed support
inside the chart. Only the map between smooth graph domains needs smoothness. -/
theorem rechart (R : Rounding J) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ e : ℝ, 0 < e → e < ε → ∀ P : RoundCompare.Profile e,
    ∀ h : angle R.radius ≃ₜ profileDomain R.radius P,
    (∀ p, p.val ∉ square R.support → (h p).val = p.val) →
    ∃ (F : Y.X ≃ₜ Y.X) (j : Rim k q × profileDomain R.radius P → Y.X),
      openProduct (seamPlots k q _) (charts Y.smooth) j ∧
      (∀ z p, F (sharp R (z,p)) = j (z,h p)) ∧
      closure {x | F x ≠ x} ⊆ range (sharp R) := by
  have := Y.smooth.topologicalManifold.hausdorff
  obtain ⟨ε,hε,hc⟩ := compareGraph R
  refine ⟨ε,hε,fun e he he' P h hh => ?_⟩
  obtain ⟨t,st,tr,G,_,fix,sg,si⟩ := hc e he he' P
  let j := fun x : Rim k q × profileDomain R.radius P => R.chart (x.1,G.symm x.2)
  have pj : openProduct (seamPlots k q _) (charts Y.smooth) j :=
    seamProduct (F := G.symm) si sg R.product
  let b := (Homeomorph.refl (Rim k q)).prodCongr (h.trans G.symm)
  let c := (Homeomorph.refl (Rim k q)).prodCongr R.change
  have pi : IsOpenEmbedding (sharp R) := R.product.1.comp c.isOpenEmbedding
  have pb := R.product.1.comp b.isOpenEmbedding
  let K := {x : Rim k q × angle R.radius | |x.2.val.1| ≤ t ∧ |x.2.val.2| ≤ t}
  have ck : IsCompact K := compactAngle tr
  have eq : EqOn (R.chart ∘ b) (sharp R) Kᶜ := by
    rintro ⟨z,p⟩ hp
    have ht : p.val ∉ square t := fun v => hp ⟨v.1.le,v.2.le⟩
    have hs : p.val ∉ square R.support := fun v => ht ⟨v.1.trans st,v.2.trans st⟩
    have ep : G (R.change p) = h p := Subtype.ext
      ((fix _ (by rwa [R.fixed p hs])).trans ((R.fixed p hs).trans (hh p hs).symm))
    change R.chart (z,G.symm (h p)) = R.chart (z,R.change p)
    rw [← ep, Homeomorph.symm_apply_apply]
  have rg : range (sharp R) = range (R.chart ∘ b) := by
    change range (R.chart ∘ c) = _
    rw [c.surjective.range_comp,b.surjective.range_comp]
  obtain ⟨F,ef,hf⟩ := alignOpen pi pb ck eq rg
  refine ⟨F,j,pj,fun z p => congrFun ef (z,p),?_⟩
  apply Subset.trans _ (image_subset_range (sharp R) K)
  apply closure_minimal _ (ck.image pi.continuous).isClosed
  exact fun x hx => Classical.byContradiction fun h => hx (hf h)

end Rechart

section Supported
variable {k q : ℕ} {a : Framing M k q} (S : Step D.outgoing E.outgoing a)

lemma awaySharp : Disjoint (range (S.glue.old ∘ D.incoming.map))
    (range (sharp S.glue.rounding)) := by
  let R := S.glue.rounding
  rw [disjoint_left]
  rintro _ ⟨x,rfl⟩ ⟨⟨z,p⟩,hp⟩
  have hn : D.incoming.map x ∉ range D.outgoing.map := by
    rintro ⟨y,hy⟩
    exact disjoint_left.mp D.separate (mem_range_self x) ⟨y,Subtype.ext hy⟩
  by_cases h : 0 ≤ p.val.1
  · let v : leftHalf R.radius := ⟨p.val,p.property.1,h⟩
    have e : R.left (z,v) = D.incoming.map x :=
      S.glue.oldEmb.injective ((R.oldChart (z,v)).trans hp)
    apply hn
    rw [← e]
    apply leftBoundaryOutgoing S
    apply (R.leftFace (z,v)).mp
    rw [e]
    exact (D.incoming.incl x).property
  · let v : quadrant R.radius :=
      ⟨p.val,p.property.1,le_of_not_ge h,p.property.2.resolve_left h⟩
    have e : S.glue.old (D.incoming.map x) = S.glue.block (R.right (z,v)) :=
      hp.symm.trans (R.blockChart (z,v)).symm
    obtain ⟨b,hb,_⟩ := (S.glue.meet _ _).mp e
    exact hn ⟨a.a b,hb⟩

end Supported

section Comparison
variable {k q : ℕ} {a : Framing M k q}
  (S : Step D.outgoing E.outgoing a) (B : Step D.outgoing C.outgoing a)

lemma outgoingOfMatches (hs : S.glue.old ∘ D.incoming.map = E.incoming.map)
    (hb : B.glue.old ∘ D.incoming.map = C.incoming.map)
    (F : E.W.X ≃ₜ C.W.X) (h : ∀ y, matchesAt (charts E.W.smooth) (charts C.W.smooth) F y)
    {U : Set D.W.X} (hu : range D.incoming.map ⊆ U) (eq : EqOn (F ∘ S.glue.old) B.glue.old U) :
    IsDiffeomorphism E.W.smooth C.W.smooth F ∧
    ∃ g : N.X → L.X, IsDiffeomorphism N.smooth L.smooth g ∧
      F ∘ E.outgoing.map = C.outgoing.map ∘ g := by
  have inv : ∀ y, matchesAt (charts C.W.smooth) (charts E.W.smooth) F.symm y := by
    intro y m s f x _
    simpa only [Function.comp_def,Homeomorph.apply_symm_apply] using
      (h _ m s (F.symm ∘ f) x rfl).symm
  have hf : IsDiffeomorphism E.W.smooth C.W.smooth F :=
    ⟨DGlue.smoothOfMatches F.continuous h,F.symm,DGlue.smoothOfMatches F.symm.continuous inv,
      F.symm_apply_apply,F.apply_symm_apply⟩
  refine ⟨hf,restrictOutgoing hf ?_⟩
  rw [← hs,← hb]
  exact funext fun x => eq (hu (mem_range_self x))

end Comparison

namespace Sharp
variable {n k q m : ℕ} {W Y Z : Body.{u} n} {a : Wall k q → W.X}
  {J : Pushout W Y a} {K : Pushout W Z a}
  (R : Rounding J) (T : Rounding K)
  {s : Set (ModelData.Euclidean m)} {x : s}

lemma embedding : IsOpenEmbedding (sharp R) :=
  R.product.1.comp ((Homeomorph.refl (Rim k q)).prodCongr R.change).isOpenEmbedding

lemma lift {f : s → Y.X} (hc : ContinuousAt f x) (hx : f x ∈ range (sharp R)) :
    ∃ g : s → Patch k q R.radius, ContinuousAt g x ∧ sharp R ∘ g =ᶠ[𝓝 x] f := by
  have : Nonempty (Patch k q R.radius) := ⟨hx.choose⟩
  let g := Function.invFun (sharp R) ∘ f
  have e : sharp R ∘ g =ᶠ[𝓝 x] f := by
    filter_upwards [hc.eventually ((embedding R).isOpen_range.eventually_mem hx)] with y hy
    exact Function.invFun_eq hy
  exact ⟨g,(embedding R).isInducing.continuousAt_iff.mpr (hc.congr e.symm),e⟩

lemma testAt {f : s → Y.X} (hc : ContinuousAt f x) (H : Plane → Plane)
    {g : s → Patch k q R.radius} (eg : sharp R ∘ g =ᶠ[𝓝 x] f) :
    tests R H s f x ↔ ambient (coord H) s g x := by
  refine ⟨fun h => h.2.2 g eg,fun h => ⟨hc,fun hn => (hn ⟨g x,eg.eq_of_nhds⟩).elim,?_⟩⟩
  intro j ej
  obtain ⟨U,ho,hx,G,hG,eG⟩ := h
  have e : g =ᶠ[𝓝 x] j := (eg.trans ej.symm).mono fun _ h => (embedding R).injective h
  exact ⟨U,ho,hx,G,hG,eG.trans (e.fun_comp (coord H))⟩

lemma exterior {f : s → Y.X} (H : Plane → Plane) (hx : f x ∉ range (sharp R)) :
    tests R H s f x ↔ charts Y.smooth s f x :=
  ⟨fun h => h.2.1 hx,fun h => ⟨h.1,fun _ => h,fun g eg => (hx ⟨g x,eg.eq_of_nhds⟩).elim⟩⟩

lemma ambientCongr {r t : ℝ} {g : s → Patch k q r} {j : s → Patch k q t}
    {H G : Plane → Plane} (e : coord H ∘ g =ᶠ[𝓝 x] coord G ∘ j) :
    ambient (coord H) s g x ↔ ambient (coord G) s j x := by
  constructor <;> rintro ⟨U,ho,hx,F,hF,h⟩
  · exact ⟨U,ho,hx,F,hF,h.trans e⟩
  · exact ⟨U,ho,hx,F,hF,h.trans e.symm⟩

lemma realize {e : ℝ} {P : RoundCompare.Profile e} {H : Plane → Plane}
    {h : angle R.radius ≃ₜ profileDomain R.radius P} (eh : ∀ p, (h p).val = H p.val)
    {F : Y.X ≃ₜ Y.X} {j : Rim k q × profileDomain R.radius P → Y.X}
    (pj : openProduct (seamPlots k q _) (charts Y.smooth) j)
    (eq : ∀ z p, F (sharp R (z,p)) = j (z,h p))
    (cl : closure {y | F y ≠ y} ⊆ range (sharp R)) :
    ∀ y, matchesAt (tests R H) (charts Y.smooth) F y := by
  intro y m s f x _
  change tests R H s f x ↔ charts Y.smooth s (F ∘ f) x
  by_cases hx : f x ∈ range (sharp R)
  · by_cases hc : ContinuousAt f x
    · obtain ⟨g,_,eg⟩ := lift R hc hx
      let b := fun v => ((g v).1,h (g v).2)
      have eb : j ∘ b =ᶠ[𝓝 x] F ∘ f := by
        filter_upwards [eg] with v hv
        exact (eq _ _).symm.trans (congrArg F hv)
      rw [testAt R hc H eg,← DGlue.chartsCongr _ eb]
      refine Iff.trans ?_ (pj.2 _ m s b x rfl)
      change ambient (coord H) s g x ↔ seamPlots k q _ s b x
      have ee : coord H ∘ g = (fun p : Rim k q × profileDomain R.radius P =>
          (p.1.1.val,p.1.2.val,p.2.val)) ∘ b := by
        funext v
        simp only [coord,b,Function.comp_apply,eh]
      unfold seamPlots ambient
      rw [ee]
    refine iff_of_false (fun h => hc h.1) (fun h => hc ?_)
    exact F.isInducing.continuousAt_iff.mpr h.1
  rw [exterior R H hx]
  by_cases hc : ContinuousAt f x
  · apply DGlue.chartsCongr
    filter_upwards [hc.eventually (isClosed_closure.isOpen_compl.eventually_mem
      (show f x ∉ closure {y | F y ≠ y} from mt (@cl _) hx))] with v hv
    exact (not_ne_iff.mp (mt (@subset_closure _ _ {y | F y ≠ y} _) hv)).symm
  exact iff_of_false (fun h => hc h.1) (fun h => hc (F.isInducing.continuousAt_iff.mpr h.1))

def coreRegion (t : ℝ) : Set Y.X :=
  sharp R '' {p | p.2.val ∈ square t}

lemma aligned_symm {F : Y.X ≃ₜ Z.X} {t : ℝ} (h : Aligned R T F t) :
    Aligned T R F.symm t := by
  intro p b hp ez ep
  exact F.symm_apply_eq.mpr (h b p (ep ▸ hp) ez.symm ep.symm).symm

lemma inside {F : Y.X ≃ₜ Z.X} {t : ℝ} (h : Aligned R T F t) (ht : t ≤ T.radius)
    {p : Patch k q R.radius} (hp : p.2.val ∈ square t) :
    ∃ b : Patch k q T.radius, p.1 = b.1 ∧ p.2.val = b.2.val ∧ F (sharp R p) = sharp T b := by
  let b : Patch k q T.radius := (p.1,⟨p.2.val,
    ⟨hp.1.trans_le ht,hp.2.trans_le ht⟩,p.2.property.2⟩)
  exact ⟨b,rfl,rfl,h p b hp rfl rfl⟩

lemma outside {H : Plane → Plane} {t b : ℝ} (hb : b < t)
    (fix : ∀ p, p ∉ square b → (0 ≤ p.1 ∨ 0 ≤ p.2) → H p = p)
    {f : s → Y.X} (hc : ContinuousAt f x) (hx : f x ∉ coreRegion R t) :
    tests R H s f x ↔ tests R id s f x := by
  by_cases h : f x ∈ range (sharp R)
  · obtain ⟨g,cg,eg⟩ := lift R hc h
    rw [testAt R hc H eg,testAt R hc id eg]
    apply ambientCongr
    have hn : (g x).2.val ∉ square t := fun v => hx ⟨g x,v,eg.eq_of_nhds⟩
    have cp : ContinuousAt (fun y => (g y).2.val) x := continuous_subtype_val.continuousAt.comp cg.snd
    have hm : b < max |(g x).2.val.1| |(g x).2.val.2| :=
      hb.trans_le (le_of_not_gt fun h => hn (max_lt_iff.mp h))
    filter_upwards [((cp.fst.abs.max cp.snd.abs).eventually (lt_mem_nhds hm))] with y hy
    have hp : (g y).2.val ∉ square b := fun v => (max_lt v.1 v.2).not_ge (le_of_lt hy)
    simp only [Function.comp_apply,coord,fix _ hp (g y).2.property.2,id_eq]
  rw [exterior R _ h,exterior R _ h]

lemma transport {H : Plane → Plane} {t b : ℝ} (hb : b < t)
    (hr : t ≤ R.radius) (ht : t ≤ T.radius)
    (fix : ∀ p, p ∉ square b → (0 ≤ p.1 ∨ 0 ≤ p.2) → H p = p)
    {F : Y.X ≃ₜ Z.X} (h : Aligned R T F t)
    (sm : ∀ y, matchesAt (tests R id) (tests T id) F y) :
    ∀ y, matchesAt (tests R H) (tests T H) F y := by
  intro y m s f x _
  change tests R H s f x ↔ tests T H s (F ∘ f) x
  by_cases hc : ContinuousAt f x
  · have cf := F.continuous.continuousAt.comp hc
    by_cases hx : f x ∈ coreRegion R t
    · obtain ⟨p,hp,ep⟩ := hx
      obtain ⟨g,cg,eg⟩ := lift R hc ⟨p,ep⟩
      have ex : g x = p := (embedding R).injective (eg.eq_of_nhds.trans ep.symm)
      have hv : (g x).2.val ∈ square t := ex.symm ▸ hp
      obtain ⟨w,_,_,ew⟩ := inside R T h ht hv
      obtain ⟨j,_,ej⟩ := lift T cf ⟨w,ew.symm.trans (congrArg F eg.eq_of_nhds)⟩
      rw [testAt R hc H eg,testAt T cf H ej]
      apply ambientCongr
      have cp : ContinuousAt (fun y => (g y).2.val) x := continuous_subtype_val.continuousAt.comp cg.snd
      have ho : IsOpen (square t) := (isOpen_lt continuous_fst.abs continuous_const).inter
        (isOpen_lt continuous_snd.abs continuous_const)
      filter_upwards [cp.eventually (ho.eventually_mem hv),eg,ej] with y hy ey ez
      obtain ⟨v,e₁,e₂,ev⟩ := inside R T h ht hy
      have e : j y = v := (embedding T).injective
        (ez.trans ((congrArg F ey.symm).trans ev))
      simp only [Function.comp_apply,coord,e,e₁,e₂]
    have hy : (F ∘ f) x ∉ coreRegion T t := by
      rintro ⟨p,hp,ep⟩
      obtain ⟨v,_,ev,eq⟩ := inside T R (aligned_symm R T h) hr hp
      apply hx
      refine ⟨v,show v.2.val ∈ square t from ev ▸ (show p.2.val ∈ square t from hp),eq.symm.trans ?_⟩
      exact F.symm_apply_eq.mpr ep
    rw [outside R hb fix hc hx,outside T hb fix cf hy]
    exact sm _ m s f x rfl
  exact iff_of_false (fun h => hc h.1) (fun h => hc (F.isInducing.continuousAt_iff.mpr h.1))

/-- Convert a comparison of the two sharp atlases into a comparison of
the rounded bodies. The two correcting maps have closed support in the
respective product charts. -/
theorem roundAligned {F : Y.X ≃ₜ Z.X} {t : ℝ} (ht : 0 < t)
    (hr : t ≤ R.radius) (hu : t ≤ T.radius) (h : Aligned R T F t)
    (sm : ∀ y, matchesAt (tests R id) (tests T id) F y) :
    ∃ (L : Y.X ≃ₜ Y.X) (M : Z.X ≃ₜ Z.X),
      closure {y | L y ≠ y} ⊆ range (sharp R) ∧
      closure {z | M z ≠ z} ⊆ range (sharp T) ∧
      ∀ y, matchesAt (charts Y.smooth) (charts Z.smooth)
        (L.symm.trans (F.trans M)) y := by
  obtain ⟨b,hb,hbt⟩ := exists_between (lt_min ht (lt_min R.pos T.pos))
  obtain ⟨bt,bs⟩ := lt_min_iff.mp hbt
  obtain ⟨br,bu⟩ := lt_min_iff.mp bs
  obtain ⟨r,pr,cr⟩ := rechart R
  obtain ⟨u,pu,cu⟩ := rechart T
  obtain ⟨e,he,he'⟩ := exists_between (lt_min (show 0 < b/4 by positivity) (lt_min pr pu))
  obtain ⟨eb,es⟩ := lt_min_iff.mp he'
  obtain ⟨er,eu⟩ := lt_min_iff.mp es
  obtain ⟨f,hf,_,w,_⟩ := DRound.exists_rounding e he
  let P : RoundCompare.Profile e :=
    ⟨f,hf,fun x => ⟨(w x).1,(w x).2.1⟩,fun x => (w x).2.2.1,fun x => (w x).2.2.2⟩
  obtain ⟨H,fix,hh⟩ := uniformChange hb eb.le P
  obtain ⟨i,ei⟩ := hh _ (bt.trans_le hr)
  obtain ⟨j,ej⟩ := hh _ (bt.trans_le hu)
  obtain ⟨L,l,pl,el,cl⟩ := cr e he er P i (fun p hp => (ei p).trans
    (fix _ (fun hh => hp ⟨hh.1.trans br,hh.2.trans br⟩) p.property.2))
  obtain ⟨M,m,pm,em,cm⟩ := cu e he eu P j (fun p hp => (ej p).trans
    (fix _ (fun hh => hp ⟨hh.1.trans bu,hh.2.trans bu⟩) p.property.2))
  have ml := realize R ei pl el cl
  have mm := realize T ej pm em cm
  have mf := transport R T bt hr hu fix h sm
  refine ⟨L,M,cl,cm,?_⟩
  intro y d s g x _
  let a := L.symm ∘ g
  have ea : L ∘ a = g := funext fun _ => L.apply_symm_apply _
  have e₁ : tests R H s a x ↔ charts Y.smooth s (L ∘ a) x := ml _ d s a x rfl
  rw [ea] at e₁
  exact e₁.symm.trans ((mf _ d s a x rfl).trans (mm _ d s (F ∘ a) x rfl))

section Relative
variable {d : ℕ} {A M N L : Closed.{u} d}
  {D : Cobordism A M} {E : Cobordism A N} {C : Cobordism A L}
  {a : Framing M k q}
  (S : Step D.outgoing E.outgoing a) (B : Step D.outgoing C.outgoing a)

lemma protectedGerm {U : E.W.X ≃ₜ E.W.X}
    (hc : closure {y | U y ≠ y} ⊆ range (sharp S.glue.rounding)) :
    ∃ V : Set D.W.X, IsOpen V ∧ range D.incoming.map ⊆ V ∧
      ∀ x ∈ V, U (S.glue.old x) = S.glue.old x := by
  refine ⟨S.glue.old ⁻¹' (closure {y | U y ≠ y})ᶜ,
    isClosed_closure.isOpen_compl.preimage S.glue.oldEmb.continuous,?_,?_⟩
  · rintro _ ⟨x,rfl⟩ hx
    exact disjoint_left.mp (awaySharp S) (mem_range_self x) (hc hx)
  exact fun x hx => Classical.byContradiction fun hn => hx (subset_closure hn)

theorem compareAligned (hs : S.glue.old ∘ D.incoming.map = E.incoming.map)
    (hb : B.glue.old ∘ D.incoming.map = C.incoming.map)
    (F : E.W.X ≃ₜ C.W.X) {t : ℝ} (ht : 0 < t)
    (hr : t ≤ S.glue.rounding.radius) (hu : t ≤ B.glue.rounding.radius)
    (h : Aligned S.glue.rounding B.glue.rounding F t)
    (sm : ∀ y, matchesAt (tests S.glue.rounding id) (tests B.glue.rounding id) F y)
    {U : Set D.W.X} (ho : IsOpen U) (hi : range D.incoming.map ⊆ U)
    (eq : EqOn (F ∘ S.glue.old) B.glue.old U) :
    ∃ (G : E.W.X → C.W.X) (g : N.X → L.X),
      IsDiffeomorphism E.W.smooth C.W.smooth G ∧
      IsDiffeomorphism N.smooth L.smooth g ∧
      G ∘ E.outgoing.map = C.outgoing.map ∘ g ∧
      ∃ V : Set D.W.X, IsOpen V ∧ range D.incoming.map ⊆ V ∧
        EqOn (G ∘ S.glue.old) B.glue.old V := by
  obtain ⟨l,r,cl,cr,hg⟩ := roundAligned _ _ ht hr hu h sm
  obtain ⟨V,ov,hv,ev⟩ := protectedGerm S cl
  obtain ⟨W,ow,hw,ew⟩ := protectedGerm B cr
  let G := l.symm.trans (F.trans r)
  have sub := subset_inter hi (subset_inter hv hw)
  have e : EqOn (G ∘ S.glue.old) B.glue.old (U ∩ (V ∩ W)) := by
    rintro x ⟨hx,hy,hz⟩
    change r (F (l.symm (S.glue.old x))) = _
    rw [l.symm_apply_eq.mpr (ev x hy).symm,show F (S.glue.old x) = _ from eq hx,ew x hz]
  obtain ⟨dg,g,dg',eg⟩ := outgoingOfMatches S B hs hb G hg sub e
  exact ⟨G,g,dg,dg',eg,_,ho.inter (ov.inter ow),sub,e⟩

end Relative

lemma leftRange (p : Patch k q R.radius) :
    sharp R p ∈ range J.old ↔ 0 ≤ p.2.val.1 := by
  constructor
  · rintro ⟨x,hx⟩
    by_contra hn
    let v : quadrant R.radius := ⟨p.2.val,p.2.property.1,le_of_not_ge hn,
      p.2.property.2.resolve_left hn⟩
    have e : J.old x = J.block (R.right (p.1,v)) := hx.trans (R.blockChart (p.1,v)).symm
    obtain ⟨z,_,hz⟩ := (J.meet _ _).mp e
    exact hn (le_of_eq ((R.rightWall (p.1,v)).mp ⟨z,hz⟩).symm)
  intro h
  let v : leftHalf R.radius := ⟨p.2.val,p.2.property.1,h⟩
  exact ⟨R.left (p.1,v),R.oldChart _⟩

lemma rightRange (p : Patch k q R.radius) :
    sharp R p ∈ range J.block ↔ p.2.val.1 ≤ 0 ∧ 0 ≤ p.2.val.2 := by
  constructor
  · rintro ⟨b,hb⟩
    let D := {v : Patch k q R.radius | v.2.val.1 ≤ 0 ∧ 0 ≤ v.2.val.2}
    have cp : Continuous (fun v : Patch k q R.radius => v.2.val) :=
      continuous_subtype_val.comp continuous_snd
    have cd : IsClosed D := (isClosed_le cp.fst continuous_const).inter
      (isClosed_le continuous_const cp.snd)
    by_contra hn
    have op := (embedding R).isOpenMap _ cd.isOpen_compl
    let j : unitInterval → Handle k q := fun t =>
      (⟨t.val • b.1.val,by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1]
        exact (mul_le_of_le_one_right t.property.1 b.1.property).trans t.property.2⟩,b.2)
    have cj : Continuous j :=
      ((continuous_subtype_val.smul continuous_const).subtype_mk _).prodMk continuous_const
    have ej : j 1 = b := Prod.ext (Subtype.ext (one_smul ℝ _)) rfl
    have hv : ∀ᶠ t in 𝓝 (1 : unitInterval), J.block (j t) ∈ sharp R '' Dᶜ :=
      (J.blockEmb.continuous.comp cj).continuousAt.eventually
        (op.eventually_mem ⟨p,hn,by simp only [Function.comp_apply,ej,hb]⟩)
    have : NeBot (𝓝[<] (1 : unitInterval)) :=
      nhdsLT_neBot_of_exists_lt ⟨0,zero_lt_one⟩
    obtain ⟨t,⟨v,hd,ev⟩,ht⟩ := ((hv.filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin (s := Iio (1 : unitInterval)))).exists
    have hu : 0 ≤ v.2.val.1 := by
      by_contra h
      exact hd ⟨le_of_not_ge h,v.2.property.2.resolve_left h⟩
    obtain ⟨x,hx⟩ := (leftRange R v).mpr hu
    obtain ⟨z,_,hz⟩ := (J.meet _ _).mp (hx.trans ev)
    have h1 : ‖(j t).1.val‖ = 1 := by rw [← hz]; exact z.1.property
    change ‖t.val • b.1.val‖ = 1 at h1
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1] at h1
    exact (show t.val < 1 from ht).not_ge
      (h1 ▸ mul_le_of_le_one_right t.property.1 b.1.property)
  rintro ⟨hu,hv⟩
  let v : quadrant R.radius := ⟨p.2.val,p.2.property.1,hu,hv⟩
  exact ⟨R.right (p.1,v),R.blockChart _⟩

lemma wallRange (p : Patch k q R.radius) :
    sharp R p ∈ range (J.old ∘ a) ↔ p.2.val.1 = 0 ∧ 0 ≤ p.2.val.2 := by
  have h : sharp R p ∈ range (J.old ∘ a) ↔
      sharp R p ∈ range J.old ∧ sharp R p ∈ range J.block := by
    constructor
    · rintro ⟨z,hz⟩
      exact ⟨⟨a z,hz⟩,⟨wall z,((J.meet _ _).mpr ⟨z,rfl,rfl⟩).symm.trans hz⟩⟩
    rintro ⟨⟨x,hx⟩,⟨b,hb⟩⟩
    obtain ⟨z,rfl,_⟩ := (J.meet _ _).mp (hx.trans hb.symm)
    exact ⟨z,hx⟩
  rw [h,leftRange,rightRange,← and_assoc]
  exact and_congr ⟨fun h => le_antisymm h.2 h.1,fun h => ⟨h.ge,h.le⟩⟩ Iff.rfl

abbrev Edge (k q : ℕ) (r : ℝ) := Rim k q × Ico (0:ℝ) r

def edgePoint (p : Edge k q R.radius) : Patch k q R.radius :=
  (p.1,⟨(0,p.2.val),⟨by simpa using R.pos.trans R.small,by
    change |p.2.val| < R.radius
    rw [abs_of_nonneg p.2.property.1]
    exact p.2.property.2⟩,Or.inl le_rfl⟩)

lemma edgeEmbedding : IsEmbedding (edgePoint R) := by
  let f : Ico (0:ℝ) R.radius → angle R.radius := fun t =>
    ⟨(0,t.val),⟨by simpa using R.pos.trans R.small,by
      change |t.val| < R.radius
      rw [abs_of_nonneg t.property.1]
      exact t.property.2⟩,Or.inl le_rfl⟩
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.of_comp_iff.mp
    ((isEmbedding_prodMkRight (0:ℝ)).comp IsEmbedding.subtypeVal)
  exact IsEmbedding.id.prodMap hf

def edgePlots (k q : ℕ) (r : ℝ) : Plots (Edge k q r) :=
  ambient (fun p => (p.1.1.val,p.1.2.val,p.2.val))

/-- Every rim chart determines an actual collar of the disk boundary in
the parameter wall. The base is the given parametrization of the rim. -/
theorem edgeCollar (ha : framed W a) :
    ∃ i : Edge k q R.radius → Wall k q,
      openProduct (edgePlots k q R.radius) (wallPlots k q) i ∧
      (∀ p, p.2.val = 0 → i p = rim p.1) ∧
      (∀ p, J.old (a (i p)) = sharp R (edgePoint R p)) ∧
      range i = (J.old ∘ a) ⁻¹' range (sharp R) := by
  have e := J.oldEmb.comp ha.2.2.1
  have ex (p : Edge k q R.radius) : sharp R (edgePoint R p) ∈ range (J.old ∘ a) :=
    (wallRange R _).mpr ⟨rfl,p.2.property.1⟩
  choose i ei using ex
  have emb : IsEmbedding i := e.of_comp_iff.mp (by
    rw [show (J.old ∘ a) ∘ i = sharp R ∘ edgePoint R from funext ei]
    exact (embedding R).isEmbedding.comp (edgeEmbedding R))
  have rg : range i = (J.old ∘ a) ⁻¹' range (sharp R) := by
    ext z
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨_,(ei p).symm⟩
    rintro ⟨p,hp⟩
    obtain ⟨hu,hv⟩ := (wallRange R p).mp ⟨z,hp.symm⟩
    let v : Edge k q R.radius :=
      (p.1,⟨p.2.val.2,hv,(le_abs_self _).trans_lt p.2.property.1.2⟩)
    have ep : edgePoint R v = p := Prod.ext rfl (Subtype.ext (Prod.ext hu.symm rfl))
    exact ⟨v,e.injective ((ei v).trans ((congrArg (sharp R) ep).trans hp))⟩
  refine ⟨i,⟨⟨emb,by rw [rg]; exact (embedding R).isOpen_range.preimage e.continuous⟩,?_⟩,
    ?_,ei,rg⟩
  · let j : Edge k q R.radius → Rim k q × leftHalf R.radius :=
      fun p => (p.1,⟨(edgePoint R p).2.val,(edgePoint R p).2.property.1,le_rfl⟩)
    have ej : R.left ∘ j = a ∘ i := funext fun p => J.oldEmb.injective
      ((R.oldChart (j p)).trans (ei p).symm)
    intro p m s g x _
    have u := R.leftProduct.2 _ m s (j ∘ g) x rfl
    have v := ha.2.2.2 _ m s (i ∘ g) x rfl
    have ee : R.left ∘ j ∘ g = a ∘ i ∘ g := congrArg (fun f => f ∘ g) ej
    rw [ee] at u
    refine Iff.trans ?_ (u.trans v.symm)
    constructor <;> rintro ⟨U,ho,hx,G,hG,h⟩
    · refine ⟨U,ho,hx,fun y => ((G y).1,(G y).2.1,(0:ℝ),(G y).2.2),
        hG.fst.prodMk (hG.snd.fst.prodMk (contDiffOn_const.prodMk hG.snd.snd)),?_⟩
      exact h.mono fun _ hy => congrArg (fun b => (b.1,b.2.1,(0:ℝ),b.2.2)) hy
    exact ⟨U,ho,hx,fun y => ((G y).1,(G y).2.1,(G y).2.2.2),
      hG.fst.prodMk (hG.snd.fst.prodMk hG.snd.snd.snd),
      h.mono fun _ hy => congrArg (fun b => (b.1,b.2.1,b.2.2.2)) hy⟩
  · intro p hp
    let v : quadrant R.radius :=
      ⟨(edgePoint R p).2.val,(edgePoint R p).2.property.1,le_rfl,p.2.property.1⟩
    have hv : R.right (p.1,v) = wall (rim p.1) := R.center _ (Prod.ext rfl hp)
    apply e.injective
    exact (ei p).trans ((R.blockChart (p.1,v)).symm.trans
      ((congrArg J.block hv).trans ((J.meet _ _).mpr ⟨_,rfl,rfl⟩).symm))

section Sides
variable (P : Attachment W Y a) (Q : Attachment W Z a)
variable (l : W.X ≃ₜ W.X) (r : Handle k q ≃ₜ Handle k q)

/-- A change on the two pieces descends as soon as it respects the
identifications on the entire attaching wall, in both directions. -/
theorem descend (h : ∀ x p, P.old x = P.block p ↔ Q.old (l x) = Q.block (r p)) :
    ∃ F : Y.X ≃ₜ Z.X, F ∘ P.old = Q.old ∘ l ∧ F ∘ P.block = Q.block ∘ r := by
  let B : Pushout W Z a := {
    old := Q.old ∘ l
    block := Q.block ∘ r
    oldEmb := Q.oldEmb.comp l.isEmbedding
    blockEmb := Q.blockEmb.comp r.isEmbedding
    meet := fun x p => (h x p).symm.trans (P.meet x p)
    quotientMap := by
      convert Q.quotientMap.comp (l.sumCongr r).isQuotientMap using 1
      funext z
      cases z <;> rfl }
  exact identifyPushouts P.toPushout B

end Sides

section Alignment
variable {P : Attachment W Y a} {Q : Attachment W Z a}
  {l : W.X ≃ₜ W.X} {r : Handle k q ≃ₜ Handle k q}

lemma wallFibers (φ : Wall k q ≃ₜ Wall k q)
    (hl : ∀ z, l (a z) = a (φ z)) (hr : ∀ z, r (wall z) = wall (φ z)) :
    ∀ x p, P.old x = P.block p ↔ Q.old (l x) = Q.block (r p) := by
  intro x p
  rw [P.meet,Q.meet]
  constructor
  · rintro ⟨z,rfl,rfl⟩
    exact ⟨φ z,(hl z).symm,(hr z).symm⟩
  rintro ⟨z,hx,hp⟩
  obtain ⟨w,rfl⟩ := φ.surjective z
  exact ⟨w,l.injective ((hl w).trans hx),r.injective ((hr w).trans hp)⟩

end Alignment

end Sharp

/-- Uniqueness relative to the incoming germ, conditional on rim alignment
and correction in signed wall coordinates. -/
theorem uniqueStep_conditional
    (align : alignRimPiecesType.{u}) (smoothWall : smoothSignedWallType.{u}) :
    uniqueStepType.{u} := by
  intro d hd A M N L D E C a S B hs hb
  obtain ⟨i, pi, bi, ei, _⟩ := Sharp.edgeCollar S.glue.rounding S.glue.foot
  obtain ⟨j, pj, bj, ej, _⟩ := Sharp.edgeCollar B.glue.rounding B.glue.foot
  obtain ⟨φ, l, r, hφ, hl, hr, el, er, hfix, t, ht, htmin, left, right⟩ :=
    align hd S B hs hb i j pi bi ei pj bj ej
  obtain ⟨F, old, block⟩ :=
    Sharp.descend S.glue B.glue l r (Sharp.wallFibers φ el er)
  obtain ⟨G, s, hpos, hst, hplots, hagree, U, hopen, hsub, heq⟩ :=
    smoothWall hd S B hs hb φ l r hφ hl hr el er hfix t ht htmin left right F old block
  obtain ⟨hR, hT⟩ := le_min_iff.mp (hst.trans htmin)
  exact Sharp.compareAligned S B hs hb G hpos hR hT hagree hplots hopen hsub heq

end JointTopology.BallTube

universe v8_closure_1bf6d91534955131_u0
theorem _root_.«JointTopology».«BallTube».«uniqueStep» : _root_.«JointTopology».«BallTube».«uniqueStepType».{v8_closure_1bf6d91534955131_u0} :=
  @_root_.«JointTopology».«BallTube».«uniqueStep_conditional».{v8_closure_1bf6d91534955131_u0} (@_root_.«JointTopology».«BallTube».«alignRimPieces».{v8_closure_1bf6d91534955131_u0}) (@_root_.«JointTopology».«BallTube».«smoothSignedWall».{v8_closure_1bf6d91534955131_u0})
