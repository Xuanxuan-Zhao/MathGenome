import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BAssociated
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BPrincipal
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BOperations
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BPull

namespace JointTopology.Bundles.Associated
open Specs.Geo0702.Core.Principal
universe u

theorem coordinates : Expected.coordinates.{u} := by
  intro G X P F _ _ _ _ _ B R c x g v
  exact (API.associatedRelation B R.rep (c.section x) g v).symm

theorem charts : Expected.charts.{u} := by
  intro G X P F _ _ _ _ _ B R
  let chart (c : PrincipalChart B.proj B.action) :
      LocalChart (associatedProj B R.rep) F :=
    { baseSet := c.baseSet
      isOpen_baseSet := c.isOpen_baseSet
      trivialization := associatedChart B R c
      over_base := by
        intro p
        obtain ⟨z, rfl⟩ := (associatedChart B R c).symm.surjective p
        rw [Homeomorph.apply_symm_apply]
        exact (c.section_proj z.1).symm }
  let A : OrdinaryBundle F X (AssociatedTotal B R.rep) :=
    { proj := associatedProj B R.rep
      continuous_proj := continuous_associatedProj B R.rep
      index := fun _ => PUnit.unit
      charts := fun _ => chart '' B.charts
      constant_index := by intros; exact Subsingleton.elim _ _
      covers := by
        intro x
        obtain ⟨c,h,hx⟩ := B.covers x
        exact ⟨chart c, ⟨c,h,rfl⟩, hx⟩ }
  exact ⟨A,rfl,fun c h => ⟨chart c,⟨c,h,rfl⟩,rfl,fun _ _ => rfl⟩⟩

private theorem localInverse {P Q : Type u} [TopologicalSpace P] [TopologicalSpace Q]
    (a : P → Q) (ha : Continuous a) (hi : Function.Injective a)
    (hs : ∀ q, ∃ U : Set Q, IsOpen U ∧ q ∈ U ∧
      ∃ s : C(U,P), ∀ z : U, a (s z) = z.val) :
    ∃ e : P ≃ₜ Q, ∀ p, e p = a p := by
  have sur : Function.Surjective a := by
    intro q
    obtain ⟨U,_,h,s,k⟩ := hs q
    exact ⟨_,k ⟨q,h⟩⟩
  let e := Equiv.ofBijective a ⟨hi,sur⟩
  refine ⟨⟨e,ha,?_⟩,fun _ => rfl⟩
  apply continuous_iff_continuousAt.mpr
  intro q
  obtain ⟨U,ho,h,s,k⟩ := hs q
  have he : U.domRestrict e.symm = s := by
    funext z
    exact hi ((e.apply_symm_apply z.val).trans (k z).symm)
  have hc : ContinuousOn e.symm U := continuousOn_iff_continuous_domRestrict.mpr
    (he.symm ▸ s.continuous)
  exact (hc q h).continuousAt (ho.mem_nhds h)

variable {G X P Q Z : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace Z]

theorem division (B : PrincipalBundle G X P) (p q : Z → P)
    (hp : Continuous p) (hq : Continuous q) (h : ∀ z, B.proj (p z) = B.proj (q z)) :
    ∃ g : C(Z,G), ∀ z, B.action.act (p z) (g z) = q z := by
  let _ := B.group_topology
  choose g hg using fun z => (API.uniqueAction B _ _ (h z)).exists
  refine ⟨⟨g,?_⟩,hg⟩
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨c,_,hz⟩ := B.covers (B.proj (p z))
  let U := (B.proj ∘ p) ⁻¹' c.baseSet
  have ho : IsOpen U := c.isOpen_baseSet.preimage (B.continuous_proj.comp hp)
  let a : U → B.proj ⁻¹' c.baseSet := fun w => ⟨p w.val,w.property⟩
  let b : U → B.proj ⁻¹' c.baseSet := fun w =>
    ⟨q w.val,show B.proj (q w.val) ∈ c.baseSet from (h w.val) ▸
      (show B.proj (p w.val) ∈ c.baseSet from w.property)⟩
  have ha : Continuous a := (hp.comp continuous_subtype_val).subtype_mk _
  have hb : Continuous b := (hq.comp continuous_subtype_val).subtype_mk _
  have he : U.domRestrict g = fun w =>
      (c.trivialization (a w)).2⁻¹ * (c.trivialization (b w)).2 := by
    funext w
    have hm : B.proj (B.action.act (a w).val (g w.val)) ∈ c.baseSet := by
      rw [B.proj_act]; exact (a w).property
    have eq : b w = ⟨B.action.act (a w).val (g w.val),hm⟩ := Subtype.ext (hg w.val).symm
    rw [eq,c.equivariant,inv_mul_cancel_left]
    rfl
  have hc : ContinuousOn g U := by
    rw [continuousOn_iff_continuous_domRestrict,he]
    exact (c.trivialization.continuous.comp ha).snd.inv.mul
      (c.trivialization.continuous.comp hb).snd
  exact (hc z hz).continuousAt (ho.mem_nhds hz)

theorem iso : Expected.iso.{u} := by
  intro G X P Q _ _ _ _ _ B D a
  have over (p : P) : D.proj (a.toFun p) = B.proj p := a.over_base p
  have hi : Function.Injective a.toFun := by
    intro p q eq
    have h : B.proj p = B.proj q := by rw [← over, ← over, eq]
    obtain ⟨g,hg,_⟩ := API.uniqueAction B _ _ h
    have hg1 : g = 1 := (API.uniqueAction D (a.toFun p) (a.toFun p) rfl).unique
      (by rw [← a.equivariant,hg,eq]) (D.action.act_one _)
    rw [hg1,B.action.act_one] at hg
    exact hg
  suffices ∃ e : P ≃ₜ Q, ∀ p, e p = a.toFun p by
    obtain ⟨e,he⟩ := this
    exact ⟨⟨e,fun p => by rw [he,over],fun p g => by rw [he,he,a.equivariant]⟩,he⟩
  apply localInverse a.toFun a.toFun.continuous hi
  intro q
  obtain ⟨c,_,hq⟩ := B.covers (D.proj q)
  let U := D.proj ⁻¹' c.baseSet
  let x : U → c.baseSet := fun z => ⟨D.proj z.val,z.property⟩
  have hx : Continuous x := (D.continuous_proj.comp continuous_subtype_val).subtype_mk _
  have hs : Continuous (fun z => c.section (x z)) :=
    continuous_subtype_val.comp (c.trivialization.symm.continuous.comp
      (hx.prodMk continuous_const))
  obtain ⟨g,hg⟩ := division D _ _ (a.toFun.continuous.comp hs) continuous_subtype_val
    (fun z => (over _).trans (c.section_proj (x z)))
  refine ⟨U,c.isOpen_baseSet.preimage D.continuous_proj,hq,
    ⟨fun z => B.action.act (c.section (x z)) (g z),
      B.continuous_action.comp (hs.prodMk g.continuous)⟩,?_⟩
  intro z
  exact (a.equivariant _ _).trans (hg z)

theorem sections : Expected.sections.{u} := by
  intro G X P _ _ _ _ B
  have trivial (s : PrincipalSection B) : ∃ e : (X × G) ≃ₜ P,
      ∀ x g, e (x,g) = B.action.act (s.toFun x) g := by
    obtain ⟨g,hg⟩ := division B (s.toFun ∘ B.proj) id
      (s.continuous_toFun.comp B.continuous_proj) continuous_id (fun p => s.right_inv _)
    let a : X × G → P := fun z => B.action.act (s.toFun z.1) z.2
    have ha : Continuous a := B.continuous_action.comp
      ((s.continuous_toFun.comp continuous_fst).prodMk continuous_snd)
    have left : Function.LeftInverse (fun p => (B.proj p,g p)) a := by
      rintro ⟨x,t⟩
      have h : B.proj (a (x,t)) = x := (B.proj_act _ _).trans (s.right_inv _)
      refine Prod.ext h ?_
      have k := hg (a (x,t))
      change B.action.act (s.toFun (B.proj (a (x,t)))) (g (a (x,t))) = a (x,t) at k
      rw [h] at k
      exact (API.uniqueAction B (s.toFun x) (a (x,t)) ((s.right_inv x).trans h.symm)).unique k rfl
    exact ⟨⟨⟨a,fun p => (B.proj p,g p),left,hg⟩,ha,
      B.continuous_proj.prodMk g.continuous⟩,fun _ _ => rfl⟩
  refine ⟨trivial,?_,?_⟩
  · rintro ⟨s⟩
    obtain ⟨e,he⟩ := trivial s
    exact ⟨e,fun x g => by rw [he,B.proj_act,s.right_inv],
      fun x g h => by rw [he,he,B.action.act_mul]⟩
  · rintro ⟨e,he,_⟩
    exact ⟨⟨fun x => e (x,1),fun x => he x 1,
      e.continuous.comp (continuous_id.prodMk continuous_const)⟩⟩

theorem changeBase : Expected.changeBase.{u} := by
  intro G X Y P F _ _ _ _ _ _ B R f
  let D := pullback B f f.continuous
  let T := BundlePullbackTotal (associatedProj B R.rep) f
  let lift : PullbackTotal B f × F → T := fun z =>
    ⟨(z.1.val.1,associatedMk B R.rep z.1.val.2 z.2),z.1.property⟩
  have hl : Continuous lift := by
    have hp : Continuous (fun z : PullbackTotal B f × F => z.1.val) :=
      continuous_subtype_val.comp continuous_fst
    exact (hp.fst.prodMk (continuous_quotient_mk'.comp
      (hp.snd.prodMk continuous_snd))).subtype_mk _
  have well : ∀ a b, (associatedSetoid D R.rep).r a b → lift a = lift b := by
    rintro a b ⟨g,h,k⟩
    apply Subtype.ext
    apply Prod.ext
    · exact (congrArg (fun p : PullbackTotal B f => p.val.1) h).symm
    · exact Quotient.sound ⟨g,congrArg (fun p : PullbackTotal B f => p.val.2) h,k⟩
  let l : AssociatedTotal D R.rep → T := Quotient.lift lift well
  have hc : Continuous l := hl.quotient_lift well
  have hi : Function.Injective l := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b eq
    have pair : (a.1.val.1,associatedMk B R.rep a.1.val.2 a.2) =
        (b.1.val.1,associatedMk B R.rep b.1.val.2 b.2) := congrArg Subtype.val eq
    obtain ⟨g,h,k⟩ := Quotient.exact (congrArg Prod.snd pair)
    have hy : b.1.val.1 = a.1.val.1 := (congrArg Prod.fst pair).symm
    exact Quotient.sound ⟨g,Subtype.ext (Prod.ext hy h),k⟩
  suffices ∃ e : AssociatedTotal D R.rep ≃ₜ T, ∀ p, e p = l p by
    obtain ⟨e,he⟩ := this
    exact ⟨e,fun p v => congrArg Subtype.val (he (associatedMk D R.rep p v))⟩
  apply localInverse l hc hi
  intro t
  obtain ⟨c,_,ht⟩ := B.covers (associatedProj B R.rep t.val.2)
  let U : Set T := (fun z : T => associatedProj B R.rep z.val.2) ⁻¹' c.baseSet
  have hs : Continuous (fun z : T => z.val.2) := continuous_subtype_val.snd
  refine ⟨U,c.isOpen_baseSet.preimage ((continuous_associatedProj B R.rep).comp hs),ht,?_⟩
  let old : U → associatedProj B R.rep ⁻¹' c.baseSet := fun z =>
    ⟨z.val.val.2,z.property⟩
  let w := associatedChart B R c ∘ old
  have hw : Continuous w := (associatedChart B R c).continuous.comp
    ((hs.comp continuous_subtype_val).subtype_mk _)
  have back (z : U) : associatedMk B R.rep (c.section (w z).1) (w z).2 = z.val.val.2 :=
    congrArg Subtype.val ((associatedChart B R c).symm_apply_apply (old z))
  let p : U → PullbackTotal B f := fun z =>
    ⟨(z.val.val.1,c.section (w z).1),z.val.property.trans
      (congrArg (associatedProj B R.rep) (back z).symm)⟩
  have hp : Continuous p := by
    have hy : Continuous (fun z : U => z.val.val.1) :=
      (continuous_subtype_val.comp continuous_subtype_val).fst
    have hsec : Continuous (fun z : U => c.section (w z).1) :=
      continuous_subtype_val.comp (c.trivialization.symm.continuous.comp
        (hw.fst.prodMk continuous_const))
    exact (hy.prodMk hsec).subtype_mk _
  exact ⟨⟨fun z => associatedMk D R.rep (p z) (w z).2,
    continuous_quotient_mk'.comp (hp.prodMk hw.snd)⟩,
    fun z => Subtype.ext (Prod.ext rfl (back z))⟩

end JointTopology.Bundles.Associated
