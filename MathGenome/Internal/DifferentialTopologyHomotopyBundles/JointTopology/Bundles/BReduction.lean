import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BReduction
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BCoset
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BChange
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.Bundles.Reduction
open Specs.Geo0702.Core.Principal
open private localInverse from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BAssociated
universe u
variable {G X P : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [TopologicalSpace P] (B : PrincipalBundle G X P) (H : Subgroup G)

local notation "π" => Quotient.mk (orbits B H)

private theorem restrictedOfLifts (s : Sections B H)
    (lifts : ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ a : C(U,P), ∀ y : U, π (a y) = s.val y.val) :
    let Q := {p : P | π p = s.val (B.proj p)}
    ∃ D : PrincipalBundle H X Q, Restricted B H Q D := by
  let _ := B.group_topology
  let Q := {p : P | π p = s.val (B.proj p)}
  let f : Q → X := fun q => B.proj q.val
  have cf : Continuous f := B.continuous_proj.comp continuous_subtype_val
  have closed (q : Q) (h : H) : B.action.act q.val h.val ∈ Q := by
    change π _ = s.val _
    rw [B.proj_act]
    exact (Quotient.sound (s := orbits B H) (a := q.val) ⟨h,rfl⟩).symm.trans q.property
  let A : RightAction H Q :=
    ⟨fun q h => ⟨_,closed q h⟩, fun q => Subtype.ext (B.action.act_one _),
      fun q h k => Subtype.ext (B.action.act_mul _ _ _)⟩
  refine ⟨⟨inferInstance,f,cf,A,?_,fun q h => B.proj_act _ _,Set.univ,?_⟩,
    fun _ => rfl,fun _ _ => rfl⟩
  · exact (B.continuous_action.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  intro x
  obtain ⟨U,ho,hx,a,ha⟩ := lifts x
  have pa (y : U) : B.proj (a y) = y.val :=
    (congrArg (proj B H) (ha y)).trans (s.property _)
  let W := f ⁻¹' U
  let b : W → U := fun z => ⟨f z.val,z.property⟩
  have cb : Continuous b := (cf.comp continuous_subtype_val).subtype_mk _
  obtain ⟨g,hg⟩ := Associated.division B (fun z => a (b z)) (fun z => z.val.val)
    (a.continuous.comp cb) (continuous_subtype_val.comp continuous_subtype_val)
    (fun z => pa (b z))
  have mem (z : W) : g z ∈ H := by
    have eq : π (a (b z)) = π z.val.val := (ha _).trans z.val.property.symm
    obtain ⟨h,hh⟩ := Quotient.exact eq
    exact ((API.uniqueAction B _ _ (pa (b z))).unique (hg z) hh).symm ▸ h.property
  let k : W → H := fun z => ⟨g z,mem z⟩
  let back : U × H → W := fun t =>
    ⟨⟨B.action.act (a t.1) t.2.val, by
      change π _ = s.val _
      rw [B.proj_act,pa]
      exact (Quotient.sound (s := orbits B H) (a := a t.1) ⟨t.2,rfl⟩).symm.trans (ha _)⟩,
      by change B.proj (B.action.act _ _) ∈ U; rw [B.proj_act,pa]; exact t.1.property⟩
  have bk (t : U × H) : b (back t) = t.1 :=
    Subtype.ext ((B.proj_act _ _).trans (pa _))
  have uniq (z : W) (h : H) (e : B.action.act (a (b z)) h.val = z.val.val) :
      k z = h := Subtype.ext ((API.uniqueAction B _ _ (pa (b z))).unique (hg z) e)
  let T : W ≃ₜ U × H :=
    { toFun := fun z => (b z,k z)
      invFun := back
      left_inv := fun z => Subtype.ext (Subtype.ext (hg z))
      right_inv := fun t => Prod.ext (bk t) (uniq _ _ (by rw [bk]))
      continuous_toFun := cb.prodMk (g.continuous.subtype_mk _)
      continuous_invFun := ((B.continuous_action.comp ((a.continuous.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _).subtype_mk _ }
  refine ⟨⟨U,ho,T,fun _ => rfl,?_⟩,trivial,hx⟩
  intro z h hm
  let w : W := ⟨A.act z.val h,hm⟩
  have bw : b w = b z := Subtype.ext (B.proj_act _ _)
  apply uniq w (k z * h)
  rw [bw, Subgroup.coe_mul, ← B.action.act_mul]
  change B.action.act (B.action.act _ (g z)) _ = _
  rw [hg]

private theorem fromSubset (Q : Set P) (D : PrincipalBundle H X Q)
    (hD : Restricted B H Q D) :
    ∃ s : Sections B H, ∀ p, p ∈ Q ↔ π p = s.val (B.proj p) := by
  have sur : Function.Surjective D.proj := by
    intro x
    obtain ⟨c,_,hx⟩ := D.covers x
    exact ⟨_,c.section_proj ⟨x,hx⟩⟩
  choose a ha using sur
  let s : X → Space B H := fun x => π (a x).val
  have eq (q : Q) : π q.val = s (D.proj q) := by
    obtain ⟨h,hh,_⟩ := API.uniqueAction D q _ (ha (D.proj q)).symm
    exact Quotient.sound ⟨h, (hD.2 q h).symm.trans (congrArg Subtype.val hh)⟩
  have cs : Continuous s := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨c,_,hx⟩ := D.covers x
    have e : c.baseSet.domRestrict s = fun z => π (c.section z).val := by
      funext z
      rw [eq,c.section_proj]; rfl
    have hc : ContinuousOn s c.baseSet := by
      rw [continuousOn_iff_continuous_domRestrict,e]
      exact continuous_quotient_mk'.comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp (c.trivialization.symm.continuous.comp
          (continuous_id.prodMk continuous_const))))
    exact (hc x hx).continuousAt (c.isOpen_baseSet.mem_nhds hx)
  refine ⟨⟨⟨s,cs⟩,fun x => (hD.1 _).symm.trans (ha x)⟩,fun p => ?_⟩
  change p ∈ Q ↔ π p = s (B.proj p)
  constructor
  · intro hp
    exact (eq ⟨p,hp⟩).trans (congrArg s (hD.1 _))
  intro hp
  obtain ⟨h,hh⟩ := Quotient.exact hp.symm
  exact ((hD.2 _ h).trans hh) ▸ (D.action.act (a (B.proj p)) h).property

private theorem correspondence
    (lift : ∀ s : Sections B H, ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ a : C(U,P), ∀ y : U, π (a y) = s.val y.val) :
    ∃ E : Sections B H ≃ Subbundles B H,
      (∀ s p, p ∈ (E s).val ↔ π p = s.val (B.proj p)) ∧
      ∀ Q (q : Q.val), (E.symm Q).val (B.proj q.val) = π q.val := by
  let F : Sections B H → Subbundles B H := fun s =>
    ⟨_,restrictedOfLifts B H s (lift s)⟩
  have hi : Function.Injective F := by
    intro s t h
    apply Subtype.ext
    ext x
    obtain ⟨U,_,hx,a,ha⟩ := lift s x
    let p := a ⟨x,hx⟩
    have hp : π p = s.val x := ha _
    have ep : B.proj p = x := (congrArg (proj B H) hp).trans (s.property x)
    have m : p ∈ (F s).val := hp.trans (congrArg s.val ep.symm)
    rw [h] at m
    exact hp.symm.trans (Eq.trans (show π p = t.val (B.proj p) from m) (congrArg t.val ep))
  have hs : Function.Surjective F := by
    rintro ⟨Q,D,hD⟩
    obtain ⟨s,h⟩ := fromSubset B H Q D hD
    exact ⟨s,Subtype.ext (Set.ext fun p => (h p).symm)⟩
  let E := Equiv.ofBijective F ⟨hi,hs⟩
  refine ⟨E,fun _ _ => Iff.rfl,fun Q q => Eq.symm ?_⟩
  change q.val ∈ (E (E.symm Q)).val
  rw [E.apply_symm_apply]
  exact q.property

private theorem associatedLifts
    (D : PrincipalBundle H (G ⧸ H) G) (hd : D.proj = QuotientGroup.mk)
    (R : ContinuousRepresentation G (G ⧸ H)) (hr : ∀ g v, R.rep g v = g • v) :
    ∀ z : AssociatedTotal B R.rep, ∃ U : Set (AssociatedTotal B R.rep), IsOpen U ∧ z ∈ U ∧
      ∃ a : C(U,P), ∀ y : U, associatedMk B R.rep (a y) (QuotientGroup.mk 1) = y.val := by
  intro z
  obtain ⟨c,_,hz⟩ := B.covers (associatedProj B R.rep z)
  let W := associatedProj B R.rep ⁻¹' c.baseSet
  have ow : IsOpen W := c.isOpen_baseSet.preimage (continuous_associatedProj B R.rep)
  let T := associatedChart B R c
  obtain ⟨d,_,h⟩ := D.covers (T ⟨z,hz⟩).2
  let V := (fun w : W => (T w).2) ⁻¹' d.baseSet
  let U := Subtype.val '' V
  have ou : IsOpen U := ow.isOpenMap_subtype_val V (d.isOpen_baseSet.preimage T.continuous.snd)
  have sub (y : U) : y.val ∈ W := by
    obtain ⟨w,_,hw⟩ := y.property
    exact hw ▸ w.property
  let i : U → W := fun y => ⟨y.val,sub y⟩
  have ci : Continuous i := continuous_subtype_val.subtype_mk _
  have mem (y : U) : (T (i y)).2 ∈ d.baseSet := by
    obtain ⟨w,hw,e⟩ := y.property
    have eq : i y = w := Subtype.ext e.symm
    rw [eq]
    exact hw
  let v : U → d.baseSet := fun y => ⟨_,mem y⟩
  have cv : Continuous v := (T.continuous.comp ci).snd.subtype_mk _
  have cc : Continuous (fun y => c.section (T (i y)).1) :=
    continuous_subtype_val.comp (c.trivialization.symm.continuous.comp
      ((T.continuous.comp ci).fst.prodMk continuous_const))
  have cd : Continuous (fun y => d.section (v y)) :=
    continuous_subtype_val.comp (d.trivialization.symm.continuous.comp
      (cv.prodMk continuous_const))
  refine ⟨U,ou,⟨⟨z,hz⟩,h,rfl⟩,
    ⟨fun y => B.action.act (c.section (T (i y)).1) (d.section (v y)),
      B.continuous_action.comp (cc.prodMk cd)⟩,?_⟩
  intro y
  have ev : R.rep (d.section (v y)) (QuotientGroup.mk 1) = (T (i y)).2 := by
    rw [hr]
    change QuotientGroup.mk (d.section (v y) * 1) = _
    rw [mul_one,← hd,d.section_proj]
  refine (Associated.coordinates B R c (T (i y)).1 (d.section (v y))
    (QuotientGroup.mk 1)).symm.trans ?_
  rw [ev]
  exact congrArg Subtype.val (T.symm_apply_apply (i y))

private theorem identify
    (D : PrincipalBundle H (G ⧸ H) G) (hd : D.proj = QuotientGroup.mk)
    (R : ContinuousRepresentation G (G ⧸ H)) (hr : ∀ g v, R.rep g v = g • v) :
    ∃ e : Space B H ≃ₜ AssociatedTotal B R.rep,
      ∀ p, e (π p) = associatedMk B R.rep p (QuotientGroup.mk 1) := by
  let a : P → AssociatedTotal B R.rep := fun p => associatedMk B R.rep p (QuotientGroup.mk 1)
  have ca : Continuous a := continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const)
  have rel (p q : P) : a p = a q ↔ (orbits B H).r p q := by
    have eq (g : G) : R.rep g⁻¹ (QuotientGroup.mk 1) = QuotientGroup.mk g⁻¹ := by
      rw [hr]
      change QuotientGroup.mk (g⁻¹ * 1) = _
      rw [mul_one]
    constructor
    · intro e
      obtain ⟨g,hg,hv⟩ := Quotient.exact e
      change (QuotientGroup.mk 1 : G ⧸ H) = R.rep g⁻¹ (QuotientGroup.mk 1) at hv
      rw [eq] at hv
      have hm : g⁻¹ ∈ H := by simpa using (QuotientGroup.eq.mp hv)
      exact ⟨⟨g,(H.inv_mem_iff).mp hm⟩,hg.symm⟩
    · rintro ⟨h,rfl⟩
      refine Quotient.sound ⟨h.val,rfl,?_⟩
      exact (QuotientGroup.eq.mpr (by simp)).trans (eq h.val).symm
  let m : Space B H → AssociatedTotal B R.rep := Quotient.lift a (fun p q => (rel p q).mpr)
  have cm : Continuous m := ca.quotient_lift _
  have hi : Function.Injective m := by
    intro x y
    induction x using Quotient.inductionOn with
    | h p =>
      induction y using Quotient.inductionOn with
      | h q => exact fun h => Quotient.sound ((rel p q).mp h)
  have loc : ∀ z, ∃ U, IsOpen U ∧ z ∈ U ∧ ∃ s : C(U,Space B H), ∀ y : U, m (s y) = y.val := by
    intro z
    obtain ⟨U,o,h,b,k⟩ := associatedLifts B H D hd R hr z
    exact ⟨U,o,h,⟨fun y => π (b y),continuous_quotient_mk'.comp b.continuous⟩,k⟩
  obtain ⟨e,he⟩ := localInverse m cm hi loc
  exact ⟨e,fun p => he (π p)⟩

/-- TOP-06, Reductions and homotopy lifts, section correspondence.
The subset remembers its embedding in P, hence the marking on extension. -/
theorem reduction : reductionType.{u} := by
  intro n G X P _ _ _ _ S L B H hH
  let _ := B.group_topology
  obtain ⟨_,_,⟨D,hd,_⟩,_⟩ := BCoset.cosetBundle S L H hH
  let R : ContinuousRepresentation G (G ⧸ H) :=
    ⟨MulAction.toPermHom G (G ⧸ H),continuous_smul⟩
  have hr : ∀ g v, R.rep g v = g • v := fun _ _ => rfl
  obtain ⟨e,he⟩ := identify B H D hd R hr
  refine ⟨⟨R,e,hr,he,?_⟩,correspondence B H ?_,?_⟩
  · intro z
    induction z using Quotient.inductionOn with
    | h p => rw [he]; rfl
  · intro s x
    let f := e ∘ s.val
    have cf : Continuous f := e.continuous.comp s.val.continuous
    obtain ⟨U,ho,hx,a,ha⟩ := associatedLifts B H D hd R hr (f x)
    let i : (f ⁻¹' U) → U := fun y => ⟨f y.val,y.property⟩
    have ci : Continuous i := (cf.comp continuous_subtype_val).subtype_mk _
    refine ⟨_,ho.preimage cf,hx,⟨a ∘ i,a.continuous.comp ci⟩,fun y => e.injective ?_⟩
    exact (he _).trans (ha (i y))
  · intro Q C hC
    obtain ⟨A⟩ := Change.extension C H.subtype continuous_subtype_val
    exact ⟨A,Change.compareIso C H.subtype A B ⟨Subtype.val,continuous_subtype_val⟩
      (fun q => (hC.1 q).symm) hC.2⟩

end JointTopology.Bundles.Reduction
