import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BTwist
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BMarked
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BChange

noncomputable section
namespace JointTopology.Bundles.Marked
open Specs.Geo0702.Core.Principal Set
universe u
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

variable {H G X P Y Z T K : Type u} [Group H] [Group G] [Group K]
  [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace P]
  [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace T] [TopologicalSpace K]
  {φ : H →* G} {B : PrincipalBundle G X P}

private def Local (p : Z → X) := ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
  ∃ s : C(U,Z), ∀ z, p (s z) = z.val

private lemma sections (A : PrincipalBundle K X Z) : Local A.proj := by
  intro x
  obtain ⟨c,_,hx⟩ := A.covers x
  exact ⟨_,c.isOpen_baseSet,hx,⟨c.section,continuous_subtype_val.comp
    (c.trivialization.symm.continuous.comp (continuous_id.prodMk continuous_const))⟩,
    c.section_proj⟩

private lemma localCont {p : Z → X} (hs : Local p) (f : X → Y)
    (hf : Continuous (f ∘ p)) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨U,ho,hx,s,e⟩ := hs x
  suffices ContinuousOn f U from (this x hx).continuousAt (ho.mem_nhds hx)
  rw [continuousOn_iff_continuous_domRestrict]
  exact (hf.comp s.continuous).congr (fun z => congrArg f (e z))

private lemma liftLocal {p : Z → X} (hs : Local p) (g : C(Y,X)) :
    Local (fun z : FiberProductTotal g p => z.val.1) := by
  intro y
  obtain ⟨U,ho,hx,s,e⟩ := hs (g y)
  let t : (g ⁻¹' U) → U := fun z => ⟨g z.val,z.property⟩
  have ht : Continuous t := (g.continuous.comp continuous_subtype_val).subtype_mk _
  exact ⟨_,ho.preimage g.continuous,hx,
    ⟨fun z => ⟨(z.val,s (t z)),(e (t z)).symm⟩,
      (continuous_subtype_val.prodMk (s.continuous.comp ht)).subtype_mk _⟩,fun _ => rfl⟩

private lemma descend {p : Z → X} (hs : Local p) (f : C(Z,Y))
    (h : ∀ z w, p z = p w → f z = f w) :
    ∃ g : C(X,Y), ∀ z, g (p z) = f z := by
  have sur : Function.Surjective p := by
    intro x
    obtain ⟨_,_,hx,s,e⟩ := hs x
    exact ⟨_,e ⟨x,hx⟩⟩
  choose t ht using sur
  have eq (z : Z) : f (t (p z)) = f z := h _ _ (ht _)
  exact ⟨⟨fun x => f (t x),localCont hs _ (f.continuous.congr fun z => (eq z).symm)⟩,eq⟩

private lemma cancelAct (A : PrincipalBundle K X Z) (z : Z) :
    Function.Injective (A.action.act z) := by
  intro a b h
  exact (API.uniqueAction A z _ (A.proj_act z b).symm).unique h rfl

/- A local section into representatives gives an origin in every nearby fibre.
   The continuous division function on representatives descends to the chart
   coordinate by restricting the quotient map over that open set. -/
private lemma present [IsTopologicalGroup K] (m : Z → T) (hm : Topology.IsQuotientMap m)
    (p : T → X) (hp : Continuous p) (A : RightAction K T)
    (ha : ∀ t k, p (A.act t k) = p t)
    (hc : Continuous (fun z : Z × K => A.act (m z.1) z.2))
    (hs : Local (p ∘ m))
    (hd : ∀ {W : Type u} [TopologicalSpace W] (s t : W → Z), Continuous s → Continuous t →
      (∀ w, p (m (s w)) = p (m (t w))) →
      ∃ g : C(W,K), ∀ w, ∀ a, A.act (m (s w)) a = m (t w) ↔ g w = a) :
    ∃ D : PrincipalBundle K X T, D.proj = p ∧ D.action = A := by
  have div (z : Z) (t : T) (h : p (m z) = p t) : ∃! k, A.act (m z) k = t := by
    obtain ⟨w,rfl⟩ := hm.surjective t
    obtain ⟨g,e⟩ := hd (fun _ : Z => z) (fun _ => w) continuous_const continuous_const (fun _ => h)
    exact ⟨g z,(e z _).mpr rfl,fun a ha' => ((e z a).mp ha').symm⟩
  have charts (x : X) : ∃ d : PrincipalChart p A, x ∈ d.baseSet := by
    obtain ⟨U,ho,hx,s,es⟩ := hs x
    let V := p ⁻¹' U
    let b : V → U := fun z => ⟨p z.val,z.property⟩
    have hb : Continuous b := (hp.comp continuous_subtype_val).subtype_mk _
    choose k hk hu using fun z : V => div (s (b z)) z.val (es (b z))
    have ck : Continuous k := by
      have hm' := hm.restrictPreimage_isOpen (ho.preimage hp)
      apply hm'.continuous_iff.mpr
      let r := V.restrictPreimage m
      obtain ⟨g,e⟩ := hd (fun w => s (b (r w))) Subtype.val
        (s.continuous.comp (hb.comp hm'.continuous)) continuous_subtype_val
        (fun w => es (b (r w)))
      exact g.continuous.congr fun w => (e w _).mp (hk (r w))
    let i : U × K → V := fun z => ⟨A.act (m (s z.1)) z.2,by
      change p _ ∈ U
      rw [ha,show p (m (s z.1)) = z.1.val from es _]
      exact z.1.property⟩
    have bi (z : U × K) : b (i z) = z.1 := Subtype.ext ((ha _ _).trans (es _))
    have ki (z : U × K) : k (i z) = z.2 := (hu (i z) z.2 (by rw [bi])).symm
    let e : V ≃ₜ U × K :=
      { toFun := fun z => (b z,k z)
        invFun := i
        left_inv := fun z => Subtype.ext (hk z)
        right_inv := fun z => Prod.ext (bi z) (ki z)
        continuous_toFun := hb.prodMk ck
        continuous_invFun := (hc.comp ((s.continuous.comp continuous_fst).prodMk
          continuous_snd)).subtype_mk _ }
    refine ⟨⟨U,ho,e,fun _ => rfl,?_⟩,hx⟩
    intro z a h
    let w : V := ⟨_,h⟩
    have bw : b w = b z := Subtype.ext (ha _ _)
    exact (hu w (k z * a) (by dsimp only; rw [bw,← A.act_mul,hk])).symm
  have ca : Continuous (fun z : T × K => A.act z.1 z.2) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    obtain ⟨d,hz⟩ := charts (p z.1)
    let U : Set (T × K) := (p ∘ Prod.fst) ⁻¹' d.baseSet
    have ho : IsOpen U := d.isOpen_baseSet.preimage (hp.comp continuous_fst)
    let t : U → d.baseSet × K := fun w => d.trivialization ⟨w.val.1,w.property⟩
    have ht : Continuous t := d.trivialization.continuous.comp
      (continuous_subtype_val.fst.subtype_mk _)
    suffices ContinuousOn (fun w : T × K => A.act w.1 w.2) U from
      (this z hz).continuousAt (ho.mem_nhds hz)
    rw [continuousOn_iff_continuous_domRestrict]
    apply (continuous_subtype_val.comp (d.trivialization.symm.continuous.comp
      (ht.fst.prodMk (ht.snd.mul continuous_subtype_val.snd)))).congr
    intro w
    have hw : p (A.act w.val.1 w.val.2) ∈ d.baseSet := by rw [ha]; exact w.property
    let v : p ⁻¹' d.baseSet := ⟨_,hw⟩
    symm
    apply congrArg Subtype.val (show v = _ from d.trivialization.injective ?_)
    simp only [Function.comp_apply,Homeomorph.apply_symm_apply]
    exact Prod.ext (Subtype.ext ((d.over_base v).trans
      ((ha _ _).trans (d.over_base ⟨w.val.1,w.property⟩).symm)))
      (d.equivariant ⟨w.val.1,w.property⟩ _ hw)
  exact ⟨⟨inferInstance,p,hp,A,ca,ha,univ,fun x =>
    (charts x).imp fun _ h => ⟨trivial,h⟩⟩,rfl,rfl⟩

private lemma refineLocal {p : T → X} {q : Z → Y} (h : Local q)
    (x : X) (U : Set X) (ho : IsOpen U) (hx : x ∈ U) (g : C(U,Y))
    (f : C(FiberProductTotal g q,T)) (e : ∀ z, p (f z) = z.val.1.val) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ s : C(V,T), ∀ z, p (s z) = z.val := by
  obtain ⟨W,hw,hy,s,hs⟩ := liftLocal h g ⟨x,hx⟩
  let V := Subtype.val '' W
  have hv : IsOpen V := ho.isOpenMap_subtype_val W hw
  let i : V → W := fun z => ⟨z.property.choose,z.property.choose_spec.1⟩
  have ei (z : V) : (i z).val.val = z.val := z.property.choose_spec.2
  have hi : Continuous i := continuous_induced_rng.mpr
    (continuous_induced_rng.mpr (continuous_subtype_val.congr fun z => (ei z).symm))
  exact ⟨V,hv,⟨_,hy,rfl⟩,⟨_,f.continuous.comp (s.continuous.comp hi)⟩,
    fun z => (e _).trans ((congrArg Subtype.val (hs (i z))).trans (ei z))⟩

variable (Q R : Lift φ B)
private lemma mp (q : Q.source.total) : B.proj (mark Q q) = Q.source.bundle.proj q :=
  (Q.marking.over_base _).trans (Q.extended.proj _ _)

private lemma mc : Continuous (mark Q) :=
  Q.marking.toHomeomorph.continuous.comp
    (continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const))

private lemma ma (q : Q.source.total) (h : H) :
    mark Q (Q.source.bundle.action.act q h) = B.action.act (mark Q q) (φ h) := by
  obtain ⟨a,ha,ea⟩ := Change.unitMap _ _ Q.extended
  unfold mark
  rw [← ha,ea,Q.marking.equivariant,ha]

private lemma mg (q : Q.source.total) (g : G) :
    Q.marking.toHomeomorph (Change.mk Q.source.bundle φ q g) = B.action.act (mark Q q) g := by
  unfold mark
  rw [← Q.marking.equivariant,Q.extended.act,one_mul]

private lemma mkern (q : Q.source.total) (a : φ.ker) :
    mark Q (Q.source.bundle.action.act q a.val) = mark Q q := by
  rw [ma,show φ a.val = 1 from a.property,B.action.act_one]

private lemma ms (Cen : Central φ) : Local (mark Q) := by
  intro p
  obtain ⟨V,hv,hp,s,hs⟩ := sections Q.source.bundle (B.proj p)
  let U := B.proj ⁻¹' V
  let t : U → Q.source.total := fun z => s ⟨B.proj z.val,z.property⟩
  have ht : Continuous t := s.continuous.comp
    ((B.continuous_proj.comp continuous_subtype_val).subtype_mk _)
  obtain ⟨g,hg⟩ := Associated.division B _ _ ((mc Q).comp ht) continuous_subtype_val
    (fun z => (mp Q _).trans (hs ⟨_,z.property⟩))
  refine refineLocal (p := mark Q) Cen.localSections p U (hv.preimage B.continuous_proj)
    hp g ⟨fun z => Q.source.bundle.action.act (t z.val.1) z.val.2,
    Q.source.bundle.continuous_action.comp
      ((ht.comp continuous_subtype_val.fst).prodMk continuous_subtype_val.snd)⟩ ?_
  intro z
  exact (ma Q _ _).trans ((congrArg (B.action.act _) z.property.symm).trans (hg _))

private lemma same (z : Matched Q R) :
    Q.source.bundle.proj z.val.1 = R.source.bundle.proj z.val.2 :=
  (mp Q _).symm.trans ((congrArg B.proj z.property).trans (mp R _))

private lemma diagEq (z w : Matched Q R) :
    pair Q R z = pair Q R w ↔ diagonal Q R z w := by
  let S : Setoid (Matched Q R) :=
    { r := diagonal Q R
      iseqv := by
        constructor
        · exact fun t => ⟨1,(Q.source.bundle.action.act_one _).symm,
            (R.source.bundle.action.act_one _).symm⟩
        · rintro t u ⟨a,h,k⟩
          exact ⟨a⁻¹,by rw [h,Q.source.bundle.action.act_mul,mul_inv_cancel,
            Q.source.bundle.action.act_one],by rw [k,R.source.bundle.action.act_mul,
            mul_inv_cancel,R.source.bundle.action.act_one]⟩
        · rintro t u v ⟨a,h,k⟩ ⟨b,l,m⟩
          exact ⟨a*b,by rw [l,h,Q.source.bundle.action.act_mul],
            by rw [m,k,R.source.bundle.action.act_mul]⟩ }
  exact ⟨fun h => @Quotient.exact _ S z w h,Quot.sound⟩

private def shift (z : Matched Q R) (a : φ.ker) : Matched Q R :=
  ⟨(z.val.1,R.source.bundle.action.act z.val.2 a.val),z.property.trans (mkern R _ a).symm⟩

private def diffAction (c : Central φ) : RightAction φ.ker (Diff Q R) where
  act := Quot.lift (fun z a => pair Q R (shift Q R z a)) (by
    rintro z w ⟨h,hq,hr⟩
    funext a
    apply Quot.sound
    refine ⟨h,hq,?_⟩
    dsimp only [shift]
    rw [hr,R.source.bundle.action.act_mul,R.source.bundle.action.act_mul,c.commute])
  act_one := by
    rintro ⟨z⟩
    exact congrArg (pair Q R) (Subtype.ext (Prod.ext rfl (R.source.bundle.action.act_one _)))
  act_mul := by
    rintro ⟨z⟩ a b
    exact congrArg (pair Q R) (Subtype.ext (Prod.ext rfl (R.source.bundle.action.act_mul _ _ _)))

private theorem makeDiff (c : Central φ) : Nonempty (Difference Q R) := by
  let _ := Q.source.bundle.group_topology
  let p : Diff Q R → X := Quot.lift (fun z => Q.source.bundle.proj z.val.1) (by
    rintro z w ⟨h,e,_⟩
    rw [e,Q.source.bundle.proj_act])
  have hp : Continuous p := continuous_quot_lift _
    (Q.source.bundle.continuous_proj.comp continuous_subtype_val.fst)
  suffices ∃ D : PrincipalBundle φ.ker X (Diff Q R), D.proj = p ∧ D.action = diffAction Q R c by
    obtain ⟨D,h,k⟩ := this
    exact ⟨D,fun z => by rw [h]; rfl,fun z a => ⟨(shift Q R z a).property,by rw [k]; rfl⟩⟩
  apply present (pair Q R) isQuotientMap_quot_mk p hp (diffAction Q R c)
  · rintro ⟨z⟩ a; rfl
  · exact continuous_quot_mk.comp (((continuous_subtype_val.comp continuous_fst).fst.prodMk
      (R.source.bundle.continuous_action.comp
        ((continuous_subtype_val.comp continuous_fst).snd.prodMk
          (continuous_subtype_val.comp continuous_snd)))).subtype_mk _)
  · intro x
    obtain ⟨U,ho,hx,s,e⟩ := sections Q.source.bundle x
    exact refineLocal (p := p ∘ pair Q R) (ms R c) x U ho hx
      ⟨_,(mc Q).comp s.continuous⟩
      ⟨fun z => ⟨(s z.val.1,z.val.2),z.property⟩,
        ((s.continuous.comp continuous_subtype_val.fst).prodMk continuous_subtype_val.snd).subtype_mk _⟩
      (fun z => e z.val.1)
  · intro W _ s t hs ht h
    obtain ⟨g,hg⟩ := Associated.division Q.source.bundle _ _
      (continuous_subtype_val.comp hs).fst (continuous_subtype_val.comp ht).fst h
    obtain ⟨k,hk⟩ := Associated.division R.source.bundle _ _
      (R.source.bundle.continuous_action.comp
        ((continuous_subtype_val.comp hs).snd.prodMk g.continuous))
      (continuous_subtype_val.comp ht).snd
      (fun w => (R.source.bundle.proj_act _ _).trans
        ((same Q R _).symm.trans ((h w).trans (same Q R _))))
    dsimp only [Function.comp_apply] at hg hk
    have ker (w : W) : k w ∈ φ.ker := by
      apply cancelAct B (mark R (R.source.bundle.action.act (s w).val.2 (g w)))
      rw [← ma,hk,B.action.act_one,ma,← (s w).property,← ma,hg,(t w).property]
    refine ⟨⟨fun w => ⟨k w,ker w⟩,k.continuous.subtype_mk _⟩,?_⟩
    intro w a
    change pair Q R (shift Q R (s w) a) = pair Q R (t w) ↔ (⟨k w,ker w⟩ : φ.ker) = a
    rw [diagEq]
    constructor
    · rintro ⟨b,hb,eb⟩
      have eg : g w = b := cancelAct Q.source.bundle _ ((hg w).trans hb)
      apply Subtype.ext
      apply cancelAct R.source.bundle (R.source.bundle.action.act (s w).val.2 (g w))
      dsimp only [shift] at eb ⊢
      rw [hk,eb,eg,R.source.bundle.action.act_mul,R.source.bundle.action.act_mul,c.commute]
    · rintro rfl
      refine ⟨g w,(hg w).symm,?_⟩
      dsimp only [shift]
      rw [← hk,R.source.bundle.action.act_mul,R.source.bundle.action.act_mul,
        show k w * g w = g w * k w from c.commute ⟨_,ker w⟩ _]

variable (L : PrincipalObject φ.ker X)

private def move (z : TwistPairs Q L.bundle) (a : H) : TwistPairs Q L.bundle :=
  ⟨(Q.source.bundle.action.act z.val.1 a,z.val.2),
    (Q.source.bundle.proj_act _ _).trans z.property⟩

private def turn (z : TwistPairs Q L.bundle) (a : φ.ker) : TwistPairs Q L.bundle :=
  ⟨(z.val.1,L.bundle.action.act z.val.2 a),z.property.trans (L.bundle.proj_act _ _).symm⟩

private def twistAction (c : Central φ) : RightAction H (TwistTotal Q L.bundle) where
  act := Quot.lift (fun z a => twistMk Q L.bundle (move Q L z a)) (by
    rintro z w ⟨a,hq,hr⟩
    funext h
    apply Quot.sound
    refine ⟨a,?_,hr⟩
    dsimp only [move]
    rw [hq,Q.source.bundle.action.act_mul,Q.source.bundle.action.act_mul,c.commute])
  act_one := by
    rintro ⟨z⟩
    exact congrArg (twistMk Q L.bundle) (Subtype.ext (Prod.ext (Q.source.bundle.action.act_one _) rfl))
  act_mul := by
    rintro ⟨z⟩ a b
    exact congrArg (twistMk Q L.bundle)
      (Subtype.ext (Prod.ext (Q.source.bundle.action.act_mul _ _ _) rfl))

private lemma twistEq (c : Central φ) (z w : TwistPairs Q L.bundle) :
    twistMk Q L.bundle z = twistMk Q L.bundle w ↔ TwistRel Q L.bundle z w := by
  let S : Setoid (TwistPairs Q L.bundle) :=
    { r := TwistRel Q L.bundle
      iseqv := by
        constructor
        · exact fun t => ⟨1,(Q.source.bundle.action.act_one _).symm,
            (L.bundle.action.act_one _).symm⟩
        · rintro t u ⟨a,h,k⟩
          refine ⟨a⁻¹,?_,?_⟩
          · rw [h,Q.source.bundle.action.act_mul,Subgroup.coe_inv,mul_inv_cancel,
              Q.source.bundle.action.act_one]
          · rw [k,L.bundle.action.act_mul,mul_inv_cancel,L.bundle.action.act_one]
        · rintro t u v ⟨a,h,k⟩ ⟨b,l,m⟩
          exact ⟨a*b,by rw [h,l,Q.source.bundle.action.act_mul,Subgroup.coe_mul,c.commute a],
            by rw [m,k,L.bundle.action.act_mul]⟩ }
  exact ⟨fun h => @Quotient.exact _ S z w h,Quot.sound⟩

private theorem makeTwist (c : Central φ) : ∃ R, Nonempty (TwistIso Q L.bundle R) := by
  let _ := Q.source.bundle.group_topology
  let _ := B.group_topology
  let p : TwistTotal Q L.bundle → X := Quot.lift (fun z => Q.source.bundle.proj z.val.1) (by
    rintro z w ⟨h,e,_⟩
    rw [e,Q.source.bundle.proj_act])
  have hp : Continuous p := continuous_quot_lift _
    (Q.source.bundle.continuous_proj.comp continuous_subtype_val.fst)
  have ex : ∃ D : PrincipalBundle H X (TwistTotal Q L.bundle),
      D.proj = p ∧ D.action = twistAction Q L c := by
    apply present (twistMk Q L.bundle) isQuotientMap_quot_mk p hp (twistAction Q L c)
    · rintro ⟨z⟩ a; exact Q.source.bundle.proj_act _ _
    · exact continuous_quot_mk.comp (((Q.source.bundle.continuous_action.comp
        ((continuous_subtype_val.comp continuous_fst).fst.prodMk continuous_snd)).prodMk
        (continuous_subtype_val.comp continuous_fst).snd).subtype_mk _)
    · intro x
      obtain ⟨U,ho,hx,s,e⟩ := sections Q.source.bundle x
      exact refineLocal (p := p ∘ twistMk Q L.bundle) (sections L.bundle) x U ho hx
        ⟨_,Q.source.bundle.continuous_proj.comp s.continuous⟩
        ⟨fun z => ⟨(s z.val.1,z.val.2),z.property⟩,
          ((s.continuous.comp continuous_subtype_val.fst).prodMk continuous_subtype_val.snd).subtype_mk _⟩
        (fun z => e z.val.1)
    · intro W _ s t hs ht h
      obtain ⟨g,hg⟩ := Associated.division Q.source.bundle _ _
        (continuous_subtype_val.comp hs).fst (continuous_subtype_val.comp ht).fst h
      obtain ⟨k,hk⟩ := Associated.division L.bundle _ _
        (continuous_subtype_val.comp hs).snd (continuous_subtype_val.comp ht).snd
        (fun w => (s w).property.symm.trans ((h w).trans (t w).property))
      dsimp only [Function.comp_apply] at hg hk
      refine ⟨⟨fun w => g w * (k w).val,g.continuous.mul
        (continuous_subtype_val.comp k.continuous)⟩,?_⟩
      intro w a
      change twistMk Q L.bundle (move Q L (s w) a) = twistMk Q L.bundle (t w) ↔
        g w * (k w).val = a
      rw [twistEq Q L c]
      constructor
      · rintro ⟨b,hb,eb⟩
        have eg : k w = b := cancelAct L.bundle _ ((hk w).trans eb)
        apply cancelAct Q.source.bundle (s w).val.1
        rw [← Q.source.bundle.action.act_mul,hg,eg]
        exact hb.symm
      · rintro rfl
        refine ⟨k w,?_,(hk _).symm⟩
        dsimp only [move]
        rw [← Q.source.bundle.action.act_mul,hg]
  obtain ⟨D,h,k⟩ := ex
  let f : TwistTotal Q L.bundle → P := Quot.lift (fun z => mark Q z.val.1) (by
    rintro z w ⟨a,e,_⟩
    rw [e,mkern])
  have cf : Continuous f := continuous_quot_lift _ ((mc Q).comp continuous_subtype_val.fst)
  obtain ⟨A⟩ := Change.extension D φ Q.continuous
  obtain ⟨i,hi⟩ := Change.compareIso D φ A B ⟨f,cf⟩ (by
    rintro ⟨z⟩; rw [h]; exact mp Q _) (by
    rintro ⟨z⟩ a; rw [k]; exact ma Q _ _)
  let R' : Lift φ B := ⟨Q.continuous,⟨_,D⟩,A,i⟩
  refine ⟨R',⟨Homeomorph.refl _,?_,?_,?_⟩⟩
  · intro z
    exact congrFun h (twistMk Q L.bundle z)
  · intro z a
    exact congrArg (fun b : RightAction H (TwistTotal Q L.bundle) =>
      b.act (twistMk Q L.bundle z) a) k
  · intro z g
    exact (hi _ _).trans (mg Q _ _).symm

private lemma allq (A : PrincipalBundle K X Z) (x : X) : ∃ z, A.proj z = x := by
  obtain ⟨_,_,hx,s,e⟩ := sections A x
  exact ⟨_,e ⟨_,hx⟩⟩

private def evalT (e : TwistIso Q L.bundle R) (z : TwistPairs Q L.bundle) :=
  e.identify (twistMk Q L.bundle z)

private lemma evalC (e : TwistIso Q L.bundle R) : Continuous (evalT Q R L e) :=
  e.identify.continuous.comp continuous_quot_mk

private lemma evalM (e : TwistIso Q L.bundle R) (z : TwistPairs Q L.bundle) :
    mark R (evalT Q R L e z) = mark Q z.val.1 := e.commutes z 1

private lemma evalA (e : TwistIso Q L.bundle R) (z : TwistPairs Q L.bundle) (a : φ.ker) :
    evalT Q R L e (turn Q L z a) =
      R.source.bundle.action.act (evalT Q R L e z) a.val :=
  (congrArg e.identify (twistMk_balance Q L.bundle _ _ z.property a).symm).trans
    (e.equivariant z _).symm

private def recordPair (D : Difference Q R) (z : Matched Q R) :
    TwistPairs Q D.bundle :=
  ⟨(z.val.1,pair Q R z),(D.proj z).symm⟩

/- Construct the inverse first. The assignment r ↦ [q,[q,r]] descends
   along the projection from matched pairs, which has local sections. -/
private lemma extendTwist (D : Difference Q R) (c : Central φ) :
    ∃ e : TwistIso Q D.bundle R, ∀ z, e.identify (twistMk Q D.bundle (recordPair Q R D z)) =
      z.val.2 := by
  let M : PrincipalObject φ.ker X := ⟨_,D.bundle⟩
  obtain ⟨S,⟨e⟩⟩ := makeTwist Q M c
  let f : C(Matched Q R,S.source.total) :=
    ⟨fun z => evalT Q S M e (recordPair Q R D z),(evalC Q S M e).comp
      ((continuous_subtype_val.fst.prodMk continuous_quot_mk).subtype_mk _)⟩
  have hs : Local (fun z : Matched Q R => z.val.2) := by
    intro r
    obtain ⟨U,ho,hr,s,k⟩ := liftLocal (ms Q c) ⟨mark R,mc R⟩ r
    exact ⟨U,ho,hr,⟨fun z => ⟨(s z).val.swap,(s z).property.symm⟩,
      (continuous_swap.comp (continuous_subtype_val.comp s.continuous)).subtype_mk _⟩,k⟩
  have agree (z w : Matched Q R) (h : z.val.2 = w.val.2) : f z = f w := by
    have hq := z.property.trans ((congrArg (mark R) h).trans w.property.symm)
    obtain ⟨g,hg,_⟩ := API.uniqueAction Q.source.bundle _ _
      ((mp Q _).symm.trans ((congrArg B.proj hq).trans (mp Q _)))
    have kg : g ∈ φ.ker := by
      apply cancelAct B (mark Q z.val.1)
      rw [← ma,hg,B.action.act_one,hq]
    let a : φ.ker := ⟨g,kg⟩
    obtain ⟨_,ha⟩ := D.act w a
    have hd : D.bundle.action.act (pair Q R w) a = pair Q R z := by
      rw [ha,diagEq]
      refine ⟨g⁻¹,?_,?_⟩
      · dsimp only
        rw [← hg,Q.source.bundle.action.act_mul,mul_inv_cancel,Q.source.bundle.action.act_one]
      · dsimp only [a]
        rw [h,R.source.bundle.action.act_mul,mul_inv_cancel,R.source.bundle.action.act_one]
    symm
    exact congrArg e.identify (Quot.sound (r := TwistRel Q D.bundle) ⟨a,hg.symm,hd.symm⟩)
  obtain ⟨b,hb⟩ := descend hs f agree
  have rep (r : R.source.total) : ∃ z : Matched Q R, z.val.2 = r := by
    obtain ⟨_,_,hr,s,k⟩ := hs r
    exact ⟨_,k ⟨r,hr⟩⟩
  have ob (r : R.source.total) : S.source.bundle.proj (b r) = R.source.bundle.proj r := by
    obtain ⟨z,rfl⟩ := rep r
    rw [hb]
    exact (e.over_base _).trans (same Q R z)
  have eb (r : R.source.total) (g : H) :
      b (R.source.bundle.action.act r g) = S.source.bundle.action.act (b r) g := by
    obtain ⟨z,rfl⟩ := rep r
    let w : Matched Q R := ⟨(Q.source.bundle.action.act z.val.1 g,
      R.source.bundle.action.act z.val.2 g),by dsimp; rw [ma,ma,z.property]⟩
    have hw : pair Q R z = pair Q R w := Quot.sound ⟨g,rfl,rfl⟩
    rw [hb z]
    have eq : recordPair Q R D w = move Q M (recordPair Q R D z) g :=
      Subtype.ext (Prod.ext rfl hw.symm)
    exact (hb w).trans ((congrArg (evalT Q S M e) eq).trans (e.equivariant _ _).symm)
  obtain ⟨i,hi⟩ := Associated.iso _ _ ⟨b,ob,eb⟩
  have mi (r : R.source.total) : mark S (i.toHomeomorph r) = mark R r := by
    obtain ⟨z,rfl⟩ := rep r
    rw [hi]
    change mark S (b _) = _
    rw [hb]
    exact (evalM Q S M e _).trans z.property
  let j := e.identify.trans i.toHomeomorph.symm
  have ij (t) : i.toHomeomorph (j t) = e.identify t := i.toHomeomorph.apply_symm_apply _
  refine ⟨⟨j,?_,?_,?_⟩,?_⟩
  · intro z
    rw [← i.over_base,ij]; exact e.over_base z
  · intro z g
    apply i.toHomeomorph.injective
    rw [i.equivariant,ij,ij]; exact e.equivariant z g
  · intro z g
    rw [mg,← mi,ij,mg]
    exact congrArg (fun y => B.action.act y g) (evalM Q S M e z)
  · intro z
    apply i.toHomeomorph.injective
    exact (ij _).trans ((hb z).symm.trans (hi _).symm)

theorem difference : Expected.difference.{u} := by
  intro H G X P _ _ _ _ _ _ φ B c Q R
  obtain ⟨D⟩ := makeDiff Q R c
  obtain ⟨e,h⟩ := extendTwist Q R D c
  exact ⟨D,e,fun z _ => h z⟩

private lemma recoverIso (e : TwistIso Q L.bundle R) (D : Difference Q R) :
    ∃ i : PrincipalIso L.bundle D.bundle, ∀ z : TwistPairs Q L.bundle, ∃ h,
      i.toHomeomorph z.val.2 = pair Q R ⟨(z.val.1,e.identify (twistMk Q L.bundle z)),h⟩ := by
  let f : C(TwistPairs Q L.bundle,Diff Q R) := ⟨fun z =>
    pair Q R ⟨(z.val.1,evalT Q R L e z),(evalM Q R L e z).symm⟩,
    continuous_quot_mk.comp ((continuous_subtype_val.fst.prodMk (evalC Q R L e)).subtype_mk _)⟩
  have hs : Local (fun z : TwistPairs Q L.bundle => z.val.2) := by
    intro l
    obtain ⟨U,ho,hr,s,k⟩ := liftLocal (sections Q.source.bundle)
      ⟨_,L.bundle.continuous_proj⟩ l
    exact ⟨U,ho,hr,⟨fun z => ⟨(s z).val.swap,(s z).property.symm⟩,
      (continuous_swap.comp (continuous_subtype_val.comp s.continuous)).subtype_mk _⟩,k⟩
  have agree (z w : TwistPairs Q L.bundle) (h : z.val.2 = w.val.2) : f z = f w := by
    obtain ⟨g,hg,_⟩ := API.uniqueAction Q.source.bundle _ _
      (z.property.trans ((congrArg L.bundle.proj h).trans w.property.symm))
    apply Quot.sound
    refine ⟨g,hg.symm,?_⟩
    exact (congrArg (evalT Q R L e) (show w = move Q L z g from
      Subtype.ext (Prod.ext hg.symm h.symm))).trans (e.equivariant z g).symm
  obtain ⟨b,hb⟩ := descend hs f agree
  have rep (l : L.total) : ∃ z : TwistPairs Q L.bundle, z.val.2 = l := by
    obtain ⟨_,_,hr,s,k⟩ := hs l
    exact ⟨_,k ⟨l,hr⟩⟩
  have ob (l : L.total) : D.bundle.proj (b l) = L.bundle.proj l := by
    obtain ⟨z,rfl⟩ := rep l
    rw [hb]
    exact (D.proj _).trans z.property
  have eb (l : L.total) (a : φ.ker) :
      b (L.bundle.action.act l a) = D.bundle.action.act (b l) a := by
    obtain ⟨z,rfl⟩ := rep l
    rw [hb z]
    obtain ⟨ha0,ha⟩ := D.act ⟨(z.val.1,evalT Q R L e z),(evalM Q R L e z).symm⟩ a
    refine (hb (turn Q L z a)).trans (Eq.trans ?_ ha.symm)
    exact congrArg (pair Q R) (Subtype.ext (Prod.ext rfl (evalA Q R L e z a)))
  obtain ⟨i,hi⟩ := Associated.iso _ _ ⟨b,ob,eb⟩
  exact ⟨i,fun z => ⟨(evalM Q R L e z).symm,(hi _).trans (hb z)⟩⟩

theorem recover : Expected.recover.{u} := by
  intro H G X P _ _ _ _ _ _ φ B c Q L
  exact ⟨makeTwist Q L c,fun R => recoverIso Q R L⟩

variable (M N : PrincipalObject φ.ker X) (S : Lift φ B)

private def reflIso (A : PrincipalBundle K X Y) : PrincipalIso A A :=
  ⟨Homeomorph.refl _,fun _ => rfl,fun _ _ => rfl⟩

private def invIso {A : PrincipalBundle K X Y} {D : PrincipalBundle K X Z}
    (i : PrincipalIso A D) : PrincipalIso D A where
  toHomeomorph := i.toHomeomorph.symm
  over_base z := by rw [← i.over_base,Homeomorph.apply_symm_apply]
  equivariant z k := by
    apply i.toHomeomorph.injective
    rw [Homeomorph.apply_symm_apply,i.equivariant,Homeomorph.apply_symm_apply]

private def thenIso {A : PrincipalBundle K X Y} {D : PrincipalBundle K X Z}
    {E : PrincipalBundle K X T} (i : PrincipalIso A D) (j : PrincipalIso D E) :
    PrincipalIso A E :=
  ⟨i.toHomeomorph.trans j.toHomeomorph,fun _ => (j.over_base _).trans (i.over_base _),
    fun _ _ => (congrArg j.toHomeomorph (i.equivariant _ _)).trans (j.equivariant _ _)⟩

private lemma pcEq (h : pc L = pc M) : Nonempty (PrincipalIso L.bundle M.bundle) := by
  let r : Setoid (PrincipalObject φ.ker X) :=
    { r := fun A D => Nonempty (PrincipalIso A.bundle D.bundle)
      iseqv := ⟨fun _ => ⟨reflIso _⟩,fun ⟨i⟩ => ⟨invIso i⟩,
        fun ⟨i⟩ ⟨j⟩ => ⟨thenIso i j⟩⟩ }
  exact @Quotient.exact _ r L M h

private def reflLift : LiftIso Q Q := ⟨reflIso _,fun _ _ => rfl⟩

private lemma clsEq (h : cls Q = cls R) : Nonempty (LiftIso Q R) := by
  let r : Setoid (Lift φ B) :=
    { r := fun A D => Nonempty (LiftIso A D)
      iseqv := by
        constructor
        · exact fun A => ⟨reflLift A⟩
        · rintro A D ⟨i⟩
          refine ⟨invIso i.iso,?_⟩
          intro z g
          exact (i.commutes _ _).symm.trans (by
            dsimp [invIso]; rw [Homeomorph.apply_symm_apply])
        · rintro A D E ⟨i⟩ ⟨j⟩
          exact ⟨thenIso i.iso j.iso,fun _ _ =>
            (j.commutes _ _).trans (i.commutes _ _)⟩ }
  exact @Quotient.exact _ r Q R h

private lemma changeResult (e : TwistIso Q L.bundle R) (h : cls R = cls S) :
    Nonempty (TwistIso Q L.bundle S) := by
  obtain ⟨i⟩ := clsEq R S h
  exact ⟨e.identify.trans i.iso.toHomeomorph,
    fun z => (i.iso.over_base _).trans (e.over_base z),
    fun z g => (i.iso.equivariant _ _).symm.trans
      (congrArg i.iso.toHomeomorph (e.equivariant z g)),
    fun z g => (i.commutes _ _).trans (e.commutes z g)⟩

private lemma compareTwists {Q' : Lift φ B} (i : LiftIso Q Q')
    (j : PrincipalIso L.bundle M.bundle) (e : TwistIso Q L.bundle R)
    (d : TwistIso Q' M.bundle S) : cls R = cls S := by
  let t : TwistPairs Q L.bundle → TwistPairs Q' M.bundle := fun z =>
    ⟨(i.iso.toHomeomorph z.val.1,j.toHomeomorph z.val.2),
      (i.iso.over_base _).trans (z.property.trans (j.over_base _).symm)⟩
  have ct : Continuous t :=
    ((i.iso.toHomeomorph.continuous.comp continuous_subtype_val.fst).prodMk
      (j.toHomeomorph.continuous.comp continuous_subtype_val.snd)).subtype_mk _
  have rel (z w) (h : TwistRel Q L.bundle z w) :
      twistMk Q' M.bundle (t z) = twistMk Q' M.bundle (t w) := by
    obtain ⟨a,u,v⟩ := h
    exact Quot.sound ⟨a,(congrArg i.iso.toHomeomorph u).trans (i.iso.equivariant _ _),
      (congrArg j.toHomeomorph v).trans (j.equivariant _ _)⟩
  let f : C(R.source.total,S.source.total) :=
    ⟨d.identify ∘ Quot.lift (fun z => twistMk Q' M.bundle (t z)) rel ∘ e.identify.symm,
      d.identify.continuous.comp ((continuous_quot_lift rel (continuous_quot_mk.comp ct)).comp
        e.identify.symm.continuous)⟩
  have fe (z) : f (evalT Q R L e z) = evalT Q' S M d (t z) := by
    dsimp [f,evalT]
    rw [Homeomorph.symm_apply_apply]; rfl
  have sur (r) : ∃ z, evalT Q R L e z = r := by
    obtain ⟨⟨z⟩,h⟩ := e.identify.surjective r
    exact ⟨z,h⟩
  have ob (r) : S.source.bundle.proj (f r) = R.source.bundle.proj r := by
    obtain ⟨z,rfl⟩ := sur r
    rw [fe]
    exact (d.over_base _).trans ((i.iso.over_base _).trans (e.over_base _).symm)
  have eb (r g) : f (R.source.bundle.action.act r g) = S.source.bundle.action.act (f r) g := by
    obtain ⟨z,rfl⟩ := sur r
    rw [fe]
    have eq : t (move Q L z g) = move Q' M (t z) g :=
      Subtype.ext (Prod.ext (i.iso.equivariant _ _) rfl)
    exact (congrArg f (e.equivariant z g)).trans ((fe _).trans
      ((congrArg (evalT Q' S M d) eq).trans (d.equivariant _ _).symm))
  obtain ⟨a,ha⟩ := Associated.iso _ _ ⟨f,ob,eb⟩
  apply Quot.sound
  refine ⟨a,?_⟩
  intro r g
  obtain ⟨z,rfl⟩ := sur r
  have hh : a.toHomeomorph (evalT Q R L e z) = _ := (ha _).trans (fe z)
  rw [hh]
  exact (d.commutes _ _).trans ((i.commutes _ _).trans (e.commutes _ _).symm)

private lemma actionExists (c : Central φ) (B : PrincipalBundle G X P) :
    ∃ F : PrincipalClasses φ.ker X → LiftClasses φ B → LiftClasses φ B,
      ∀ (Q R : Lift φ B) (L : PrincipalObject φ.ker X),
        Nonempty (TwistIso Q L.bundle R) ↔ F (pc L) (cls Q) = cls R := by
  choose t ht using fun (A : PrincipalObject φ.ker X) (U : Lift φ B) => makeTwist U A c
  have eq (A D : PrincipalObject φ.ker X) (U V : Lift φ B) (j : PrincipalIso A.bundle D.bundle)
      (i : LiftIso U V) : cls (t A U) = cls (t D V) :=
    compareTwists U _ A D _ i j (ht _ _).some (ht _ _).some
  let f (A : PrincipalObject φ.ker X) : LiftClasses φ B → LiftClasses φ B :=
    Quot.lift (fun U => cls (t A U)) (fun U V ⟨i⟩ => eq A A U V (reflIso _) i)
  have hf (A D : PrincipalObject φ.ker X) (h : Nonempty (PrincipalIso A.bundle D.bundle)) :
      f A = f D := by
    funext x
    obtain ⟨U⟩ := x
    exact eq A D U U h.some (reflLift _)
  refine ⟨Quot.lift f hf,?_⟩
  intro U V A
  constructor
  · rintro ⟨e⟩
    exact compareTwists U _ A A V (reflLift _) (reflIso _) (ht A U).some e
  · exact changeResult U _ A V (ht A U).some

private abbrev Both := FiberProductTotal L.bundle.proj M.bundle.proj

private def leftT (z : Both L M) (a : φ.ker) : Both L M :=
  ⟨(L.bundle.action.act z.val.1 a,z.val.2),(L.bundle.proj_act _ _).trans z.property⟩

private def rightT (z : Both L M) (a : φ.ker) : Both L M :=
  ⟨(z.val.1,M.bundle.action.act z.val.2 a),z.property.trans (M.bundle.proj_act _ _).symm⟩

private lemma tensorSwap (h : Tensor L M N) : Tensor M L N := by
  obtain ⟨f,hf,ef⟩ := h
  let t : Both M L → Both L M := fun z => ⟨z.val.swap,z.property.symm⟩
  exact ⟨⟨f ∘ t,f.continuous.comp ((continuous_swap.comp continuous_subtype_val).subtype_mk _)⟩,
    fun z => (hf _).trans z.property.symm,fun z a => ⟨(ef (t z) a).2,(ef (t z) a).1⟩⟩

private lemma tensorSame (D : PrincipalObject φ.ker X) (h : Tensor L M N)
    (e : pc N = pc D) : Tensor L M D := by
  obtain ⟨i⟩ := pcEq N D e
  obtain ⟨f,hf,ef⟩ := h
  exact ⟨⟨i.toHomeomorph ∘ f,i.toHomeomorph.continuous.comp f.continuous⟩,
    fun z => (i.over_base _).trans (hf _),fun z a =>
    ⟨(congrArg i.toHomeomorph (ef z a).1).trans (i.equivariant _ _),
      (congrArg i.toHomeomorph (ef z a).2).trans (i.equivariant _ _)⟩⟩

private lemma tensorUnique (D : PrincipalObject φ.ker X) (h : Tensor L M N)
    (k : Tensor L M D) : pc N = pc D := by
  obtain ⟨f,hf,ef⟩ := h
  obtain ⟨g,hg,eg⟩ := k
  have hs : Local (fun z : Both L M => L.bundle.proj z.val.1) := by
    intro x
    obtain ⟨U,ho,hx,s,e⟩ := sections L.bundle x
    exact refineLocal (p := fun z : Both L M => L.bundle.proj z.val.1) (sections M.bundle)
      x U ho hx ⟨_,L.bundle.continuous_proj.comp s.continuous⟩
      ⟨fun z => ⟨(s z.val.1,z.val.2),z.property⟩,
        ((s.continuous.comp continuous_subtype_val.fst).prodMk continuous_subtype_val.snd).subtype_mk _⟩
      (fun z => e z.val.1)
  have loc : Local f := by
    intro n
    obtain ⟨U,ho,hx,s,e⟩ := hs (N.bundle.proj n)
    let V := N.bundle.proj ⁻¹' U
    let t : V → Both L M := fun z => s ⟨N.bundle.proj z.val,z.property⟩
    have ht : Continuous t := s.continuous.comp
      ((N.bundle.continuous_proj.comp continuous_subtype_val).subtype_mk _)
    obtain ⟨a,ha⟩ := Associated.division N.bundle _ _ (f.continuous.comp ht)
      continuous_subtype_val (fun z => (hf _).trans (e ⟨_,z.property⟩))
    exact ⟨V,ho.preimage N.bundle.continuous_proj,hx,
      ⟨fun z => rightT L M (t z) (a z),((continuous_subtype_val.comp ht).fst.prodMk
        (M.bundle.continuous_action.comp
          ((continuous_subtype_val.comp ht).snd.prodMk a.continuous))).subtype_mk _⟩,
      fun z => (ef _ _).2.trans (ha z)⟩
  have agree (z w) (eq : f z = f w) : g z = g w := by
    have h₁ := (hf z).symm.trans ((congrArg N.bundle.proj eq).trans (hf w))
    obtain ⟨a,ha,_⟩ := API.uniqueAction L.bundle _ _ h₁
    obtain ⟨b,hb,_⟩ := API.uniqueAction M.bundle _ _
      (z.property.symm.trans (h₁.trans w.property))
    have wz : w = rightT L M (leftT L M z a) b := Subtype.ext (Prod.ext ha.symm hb.symm)
    have ab : a*b = 1 := by
      apply cancelAct N.bundle (f z)
      rw [N.bundle.action.act_one,← N.bundle.action.act_mul]
      exact (congrArg (fun x => N.bundle.action.act x b) (ef z a).1.symm).trans
        ((ef (leftT L M z a) b).2.symm.trans ((congrArg f wz.symm).trans eq.symm))
    rw [wz]
    exact (show g z = D.bundle.action.act (D.bundle.action.act (g z) a) b by
      rw [D.bundle.action.act_mul,ab,D.bundle.action.act_one]).trans
      ((congrArg (fun x => D.bundle.action.act x b) (eg z a).1.symm).trans
        (eg (leftT L M z a) b).2.symm)
  obtain ⟨d,hd⟩ := descend loc g agree
  have sur (n) : ∃ z, f z = n := by
    obtain ⟨_,_,hx,s,e⟩ := loc n
    exact ⟨_,e ⟨_,hx⟩⟩
  have ob (n) : D.bundle.proj (d n) = N.bundle.proj n := by
    obtain ⟨z,rfl⟩ := sur n
    rw [hd,hg,hf]
  have eb (n a) : d (N.bundle.action.act n a) = D.bundle.action.act (d n) a := by
    obtain ⟨z,rfl⟩ := sur n
    rw [hd,← (ef z a).2,hd,(eg z a).2]
  obtain ⟨i,_⟩ := Associated.iso _ _ ⟨d,ob,eb⟩
  exact Quot.sound ⟨i⟩

/- Evaluate both twists successively at q, then take the diagonal class
   of q and the result. This removes dependence on the choice of q. -/
private lemma composePair (e : TwistIso Q L.bundle R) (d : TwistIso R M.bundle S)
    (D : Difference Q S) : Tensor L M (⟨_,D.bundle⟩ : PrincipalObject φ.ker X) := by
  let p : C(Both L M,X) := ⟨fun z => L.bundle.proj z.val.1,
    L.bundle.continuous_proj.comp continuous_subtype_val.fst⟩
  let W := FiberProductTotal p Q.source.bundle.proj
  let u : W → TwistPairs Q L.bundle := fun z =>
    ⟨(z.val.2,z.val.1.val.1),z.property.symm⟩
  let v : W → TwistPairs R M.bundle := fun z =>
    ⟨(evalT Q R L e (u z),z.val.1.val.2),
      (e.over_base _).trans (z.property.symm.trans z.val.1.property)⟩
  let w : W → Matched Q S := fun z =>
    ⟨(z.val.2,evalT R S M d (v z)),
      ((evalM R S M d _).trans (evalM Q R L e _)).symm⟩
  have cu : Continuous u := (continuous_subtype_val.snd.prodMk
    (continuous_subtype_val.comp continuous_subtype_val.fst).fst).subtype_mk _
  have cv : Continuous v := (((evalC Q R L e).comp cu).prodMk
    (continuous_subtype_val.comp continuous_subtype_val.fst).snd).subtype_mk _
  let f : C(W,Diff Q S) := ⟨fun z => pair Q S (w z),continuous_quot_mk.comp
    ((continuous_subtype_val.snd.prodMk ((evalC R S M d).comp cv)).subtype_mk _)⟩
  have agree (z t : W) (h : z.val.1 = t.val.1) : f z = f t := by
    obtain ⟨g,hg,_⟩ := API.uniqueAction Q.source.bundle _ _
      (z.property.symm.trans ((congrArg p h).trans t.property))
    have eu : u t = move Q L (u z) g := Subtype.ext (Prod.ext hg.symm
      (congrArg (fun x : Both L M => x.val.1) h.symm))
    have ev : v t = move R M (v z) g := Subtype.ext (Prod.ext
      ((congrArg (evalT Q R L e) eu).trans (e.equivariant _ _).symm)
      (congrArg (fun x : Both L M => x.val.2) h.symm))
    exact Quot.sound ⟨g,hg.symm,((congrArg (evalT R S M d) ev).trans
      (d.equivariant _ _).symm)⟩
  obtain ⟨b,hb⟩ := descend (liftLocal (sections Q.source.bundle) p) f agree
  refine ⟨b,?_,?_⟩
  · intro z
    obtain ⟨q,hq⟩ := allq Q.source.bundle (p z)
    let t : W := ⟨(z,q),hq.symm⟩
    exact (congrArg D.bundle.proj (hb t)).trans ((D.proj (w t)).trans hq)
  · intro z a
    obtain ⟨q,hq⟩ := allq Q.source.bundle (p z)
    let t : W := ⟨(z,q),hq.symm⟩
    let l : W := ⟨(leftT L M z a,q),(L.bundle.proj_act _ _).trans hq.symm⟩
    let r : W := ⟨(rightT L M z a,q),hq.symm⟩
    have ev : v l = move R M (v t) a.val :=
      Subtype.ext (Prod.ext (evalA Q R L e (u t) a) rfl)
    obtain ⟨_,ha⟩ := D.act (w t) a
    have eq : D.bundle.action.act (b z) a = pair Q S (shift Q S (w t) a) :=
      (congrArg (fun x => D.bundle.action.act x a) (hb t)).trans ha
    constructor
    · refine (hb l).trans (Eq.trans ?_ eq.symm)
      exact congrArg (pair Q S) (Subtype.ext (Prod.ext rfl
        ((congrArg (evalT R S M d) ev).trans (d.equivariant _ _).symm)))
    · refine (hb r).trans (Eq.trans ?_ eq.symm)
      exact congrArg (pair Q S) (Subtype.ext (Prod.ext rfl (evalA R S M d (v t) a)))

/- Choose a base lift to read off the product of two translations.
   The composition hypothesis makes that product independent of the origin. -/
private lemma groupOfTransport {A U : Type (u+1)} (F : A → U → U) (o : U)
    (uniq : ∀ x y, ∃! a, F a x = y)
    (comp : ∀ a b d x y, F d x = F b (F a x) → F d y = F b (F a y))
    (swap : ∀ a b x, F b (F a x) = F a (F b x)) :
    ∃ _ : CommGroup A, ∃ _ : MulAction A U,
      IsTorsor A U ∧ (∀ a b d, a * b = d ↔ F d o = F b (F a o)) ∧
      ∀ a x, a • x = F a x := by
  choose δ hδ using fun x y => (uniq x y).exists
  have inj (x) : Function.Injective (fun a => F a x) := fun a b h =>
    (uniq x (F b x)).unique h rfl
  let one := δ o o
  let mul := fun a b => δ o (F b (F a o))
  let inv := fun a => δ (F a o) o
  have ho : F one o = o := hδ _ _
  have unit (x) : F one x = x := by
    obtain ⟨a,rfl,_⟩ := uniq o x
    rw [swap,ho]
  have hm (a b x) : F (mul a b) x = F b (F a x) := comp a b _ o x (hδ _ _)
  have comm (a b) : mul a b = mul b a := inj o
    ((hm a b o).trans ((swap a b o).trans (hm b a o).symm))
  let C : CommGroup A :=
    { one := one
      mul := mul
      inv := inv
      mul_assoc := by
        intro a b d
        apply inj o
        change F (mul (mul a b) d) o = F (mul a (mul b d)) o
        rw [hm,hm,hm,hm]
      one_mul := fun a => inj o ((hm one a o).trans (congrArg (F a) ho))
      mul_one := fun a => inj o ((hm a one o).trans (unit _))
      inv_mul_cancel := fun a => (comm (inv a) a).trans
        (inj o ((hm a (inv a) o).trans ((hδ (F a o) o).trans ho.symm)))
      mul_comm := comm }
  let _ := C
  let act : MulAction A U :=
    { smul := F
      one_smul := unit
      mul_smul := fun a b x => (hm a b x).trans (swap a b x) }
  refine ⟨C,act,⟨⟨o⟩,uniq⟩,?_,fun _ _ => rfl⟩
  intro a b d
  exact ⟨fun h => h ▸ hm a b o,fun h => inj o ((hm a b o).trans h.symm)⟩

theorem torsor : Expected.torsor.{u} := by
  intro H G X P _ _ _ _ _ _ φ B c ne
  obtain ⟨O⟩ := ne
  obtain ⟨F,hF⟩ := actionExists c B
  have uniq (x y : LiftClasses φ B) : ∃! a, F a x = y := by
    obtain ⟨Q⟩ := x
    obtain ⟨R⟩ := y
    obtain ⟨D,e,_⟩ := difference c Q R
    let A : PrincipalObject φ.ker X := ⟨_,D.bundle⟩
    refine ⟨pc A,(hF Q R A).mp ⟨e⟩,?_⟩
    rintro ⟨L⟩ h
    obtain ⟨d⟩ := (hF Q R L).mpr h
    obtain ⟨i,_⟩ := recoverIso Q R L d D
    exact Quot.sound ⟨i⟩
  have product (L M N : PrincipalObject φ.ker X) (x : LiftClasses φ B) :
      Tensor L M N ↔ F (pc N) x = F (pc M) (F (pc L) x) := by
    obtain ⟨Q⟩ := x
    obtain ⟨R,⟨e⟩⟩ := makeTwist Q L c
    obtain ⟨S,⟨d⟩⟩ := makeTwist R M c
    obtain ⟨D,t,_⟩ := difference c Q S
    let A : PrincipalObject φ.ker X := ⟨_,D.bundle⟩
    have ht : Tensor L M A := composePair Q R L M S e d D
    change Tensor L M N ↔ F (pc N) (cls Q) = F (pc M) (F (pc L) (cls Q))
    rw [(hF Q R L).mp ⟨e⟩,(hF R S M).mp ⟨d⟩]
    have ha := (hF Q S A).mp ⟨t⟩
    constructor
    · intro h
      rw [tensorUnique L M N A h ht,ha]
    · intro h
      exact tensorSame L M A N ht ((uniq _ _).unique ha h)
  have comp : ∀ a b d x y, F d x = F b (F a x) → F d y = F b (F a y) := by
    rintro ⟨L⟩ ⟨M⟩ ⟨N⟩ x y h
    exact (product L M N y).mp ((product L M N x).mpr h)
  have swap : ∀ a b x, F b (F a x) = F a (F b x) := by
    rintro ⟨L⟩ ⟨M⟩ x
    obtain ⟨⟨N⟩,h,_⟩ := uniq x (F (pc M) (F (pc L) x))
    exact h.symm.trans ((product M L N x).mp (tensorSwap L M N ((product L M N x).mpr h)))
  obtain ⟨C,A,t,m,s⟩ := groupOfTransport F (cls O) uniq comp swap
  refine ⟨C,A,t,fun L M N => (product L M N (cls O)).trans (m _ _ _).symm,?_⟩
  intro Q R L
  rw [s]
  exact hF Q R L

end JointTopology.Bundles.Marked
