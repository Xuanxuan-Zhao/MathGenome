import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BJoint
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C4_11
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BBockstein
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C4_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_12
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_12
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BTwist
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.Bundles.C4_11
open Geo0702 Geo0702.SpinCoverSpec Geo0702.SpinCSpec Geo0702.Bockstein.Spec
open Specs.Geo0702.Core.Principal P202.Cellular P202Specs.CupProduct Characteristic Marked
open Frames FrameEquivalence
open private metric framesOf linkIso from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BLineClass
open private mp ma mc pcEq from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BTwist
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option linter.unusedSectionVars false
variable {G H X P T : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [TopologicalSpace X] [TopologicalSpace P] [TopologicalSpace T]

private def relabel [IsTopologicalGroup H] (B : Specs.Geo0702.Core.Principal.PrincipalBundle G X P)
    (e : H ≃ₜ* G) : Specs.Geo0702.Core.Principal.PrincipalBundle H X P where
  group_topology := inferInstance
  proj := B.proj
  continuous_proj := B.continuous_proj
  action := ⟨fun p h => B.action.act p (e h), by simp [B.action.act_one],
    fun p g h => by rw [B.action.act_mul,map_mul]⟩
  continuous_action := B.continuous_action.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd))
  proj_act p g := B.proj_act p _
  charts := Set.univ
  covers x := by
    obtain ⟨c,_,hx⟩ := B.covers x
    refine ⟨⟨c.baseSet,c.isOpen_baseSet,c.trivialization.trans
      ((Homeomorph.refl _).prodCongr e.symm.toHomeomorph),c.over_base,?_⟩,Set.mem_univ _,hx⟩
    intro p g h
    change e.symm (c.trivialization ⟨B.action.act p.val (e g),h⟩).2 =
      e.symm (c.trivialization p).2 * g
    rw [c.equivariant p, map_mul, e.symm_apply_apply]

abbrev U := isometryGroup ℂ 1

private def u : U ≃ₜ* Circle :=
  let h := LineSpaces.complexStructureGroup
  ⟨h.choose,h.choose_spec.1,h.choose_spec.2.1⟩

private lemma scalar (g : U) (v : Std ℂ 1) : g.val v 0 = (u g : ℂ) * v 0 := by
  have h : (u g : ℂ) = g.val 1 0 := LineSpaces.complexStructureGroup.choose_spec.2.2 g
  have hv : v 0 • (1 : Std ℂ 1) = v := by ext i; fin_cases i; simp
  rw [h, mul_comm, ← hv, map_smul]
  simp

private def coord : ℂ ≃ₗ[ℂ] Std ℂ 1 where
  toFun z _ := z
  invFun v := v 0
  left_inv _ := rfl
  right_inv v := by ext i; fin_cases i; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def toLine {B : Specs.Geo0702.Core.Principal.PrincipalBundle U X P} {W : VBundle ℂ X} {m : W.Metric}
    (L : Link U.subtype B W (some m)) : BJoint.LineFrames (relabel B u.symm) W m where
  rank := L.rank
  ev p z := L.ev p (coord z)
  cont := L.cont.comp (continuous_fst.prodMk (continuous_pi fun _ => continuous_snd))
  act p z v := by
    change L.ev (B.action.act p (u.symm z)) _ = _
    rw [L.act]
    congr 1
    ext i
    fin_cases i
    exact (scalar (u.symm z) (coord v)).trans (by rw [u.apply_symm_apply]; rfl)
  linear x p h := by
    obtain ⟨a,ha,k⟩ := L.linear x p h
    refine ⟨coord.trans a,fun v => ha _,fun v w => (k (coord v) (coord w)).trans ?_⟩
    simp [standardForm,pairing,coord]

local instance : IsTopologicalGroup U := u.toHomeomorph.isInducing.isTopologicalGroup u

private lemma reduction {X : TopCat.{0}} (a : Geo0702.Bockstein.Spec.H ℤ X 2) (b : Geo0702.Bockstein.Spec.H (ZMod 2) X 2)
    (h : ∀ f, ProjectiveFormula.Rep (n := 2) a f →
      ProjectiveFormula.Rep (n := 2) b (fun s => (f s : ZMod 2))) :
    rho₂ X a = b := by
  obtain ⟨c,hc⟩ := (ModuleCat.epi_iff_surjective ((Cochains ℤ X).homologyπ 2)).mp
    inferInstance a
  obtain ⟨d,hd,k⟩ := h (fun s => cocycleValue ℤ X 2 c (Finsupp.single s 1)) ⟨c,hc,fun _ => rfl⟩
  have r : ReductionGraph X a b := ⟨c,d,hc,hd,k⟩
  have un := Geo0702.Bockstein.reductionGraph X a
  unfold rho₂ graphValue
  rw [dite_eq_left un]
  exact un.unique un.exists.choose_spec r

private lemma modTwo {X : TopCat.{0}} (a b : Geo0702.Bockstein.Spec.H (ZMod 2) X 2) :
    a + b = 0 ↔ b = a := by
  have h : a + a = 0 := by
    calc
      _ = ((1 : ZMod 2) + 1) • a := by rw [add_smul,one_smul]
      _ = 0 := by rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]
  exact ⟨fun k => add_left_cancel (k.trans h.symm),fun k => k ▸ h⟩

private lemma lineOf (B : Specs.Geo0702.Core.Principal.PrincipalBundle Circle X P) :
    ∃ (W : VBundle ℂ X) (m : W.Metric), Nonempty (BJoint.LineFrames B W m) := by
  obtain ⟨W,m,hm,⟨L⟩⟩ := (((frameEquivalence ℂ).1 1).2).1 (relabel B u)
  cases m with
  | none => contradiction
  | some m =>
    let F := toLine L
    refine ⟨W,m,⟨F.rank,F.ev,F.cont,?_,F.linear⟩⟩
    intro p z v
    have h := F.act p z v
    change F.ev (B.action.act p (u (u.symm z))) v = _ at h
    rwa [u.apply_symm_apply] at h

private lemma lineClass [CWStructure X] (μ : NaturalCohomologyRing.{0,0} ℤ) :
    (∀ d : LineClass.H ℤ 2 X, ∃ (W : VBundle ℂ X) (_ : W.rank = 1), chern μ W 1 = d) ∧
    ∀ (V W : VBundle ℂ X), V.rank = 1 → W.rank = 1 →
      (chern μ V 1 = chern μ W 1 ↔ Nonempty (V.Iso W)) := by
  obtain ⟨E,h,_,c,_⟩ := Characteristic.complexLine
  constructor
  · intro d
    obtain ⟨W,k,r⟩ := c.2.1 d
    exact ⟨W,k,((h W k).2.1 μ).trans r⟩
  · intro V W k l
    rw [(h V k).2.1 μ,(h W l).2.1 μ]
    exact (c.2.2 V k).1 W l

private lemma circleOf [CWStructure X] (W : VBundle ℂ X) (k : W.rank = 1) :
    ∃ (D : PrincipalObject Circle X) (m : W.Metric),
      Nonempty (BJoint.LineFrames D.bundle W m) := by
  obtain ⟨m⟩ := metric W
  obtain ⟨T,t,B,⟨L⟩⟩ := framesOf W m 1 k
  exact ⟨⟨T,relabel B u.symm⟩,m,⟨toLine L⟩⟩

private lemma classifyKernel [CWStructure X] [IsTopologicalGroup G]
    (μ : NaturalCohomologyRing.{0,0} ℤ) (e : G ≃ₜ* U)
    (eff : ∀ L M : PrincipalObject G X, pc L = pc M → Nonempty (Specs.Geo0702.Core.Principal.PrincipalIso L.bundle M.bundle)) :
    Nonempty (LineClass.H ℤ 2 X ≃ PrincipalClasses G X) := by
  choose W k hk using (lineClass (X := X) μ).1
  let m := fun d => (metric (W d)).some
  choose T t B L using fun d => framesOf (W d) (m d) 1 (k d)
  let A (d : LineClass.H ℤ 2 X) : PrincipalObject G X := ⟨T d,relabel (B d) e⟩
  refine ⟨Equiv.ofBijective (fun d => pc (A d)) ⟨?_,?_⟩⟩
  · intro a b h
    obtain ⟨i⟩ := eff (A a) (A b) h
    have j : Specs.Geo0702.Core.Principal.PrincipalIso (B a) (B b) := by
      refine ⟨i.toHomeomorph,i.over_base,?_⟩
      intro p g
      obtain ⟨g,rfl⟩ := e.surjective g
      exact i.equivariant p g
    exact (hk a).symm.trans ((((lineClass μ).2 _ _ (k a) (k b)).mpr
      ((linkIso rfl rfl (L a).some (L b).some).mpr ⟨j⟩)).trans (hk b))
  · rintro ⟨D⟩
    obtain ⟨V,l,hl,⟨J⟩⟩ := (((frameEquivalence ℂ).1 1).2).1 (relabel D.bundle e.symm)
    let d := chern μ V 1
    have iso := ((lineClass μ).2 _ _ (k d) J.rank).mp (hk d)
    obtain ⟨i⟩ := (linkIso rfl hl (L d).some J).mp iso
    refine ⟨d,Quot.sound (show Nonempty (Specs.Geo0702.Core.Principal.PrincipalIso (A d).bundle D.bundle) from
      ⟨⟨i.toHomeomorph,i.over_base,?_⟩⟩)⟩
    intro p g
    have h := i.equivariant p (e g)
    change _ = D.bundle.action.act _ (e.symm (e g)) at h
    rw [e.symm_apply_apply] at h
    exact h

private lemma transport {A : Type} {S : Type 1} [AddCommGroup A] (e : S ≃ A) :
    ∃ _ : AddAction A S, IsAddTorsor A S := by
  let act : AddAction A S :=
    { vadd := fun a s => e.symm (a + e s)
      zero_vadd := fun s => by change e.symm (0 + e s) = s; simp
      add_vadd := fun a b s => by
        change e.symm (a + b + e s) = e.symm (a + e (e.symm (b + e s)))
        simp [add_assoc] }
  refine ⟨act,⟨e.symm 0⟩,?_⟩
  intro x y
  refine ⟨e y - e x,?_,?_⟩
  · change e.symm (_ + e x) = y
    simp
  · intro a h
    exact eq_sub_iff_add_eq.mpr (e.symm_apply_eq.mp h)

variable {n : ℕ} {hn : 2 ≤ n} {e : SpinActionSpec.SO n ≃* MatrixGroup.SO n}
  {B : Specs.Geo0702.Core.Principal.PrincipalBundle (MatrixGroup.SO n) X P}

private lemma central (hn : 2 ≤ n) (he : IsFrameEquiv e) :
    Central (frameMap hn e) ∧ Nonempty ((frameMap hn e).ker ≃ₜ* U) := by
  obtain ⟨_,_,_,ck,_,_,_,hc⟩ := C4_8.spinDoubleCovers
  obtain ⟨_,inj,ct,emb,ker,comm⟩ := ck n hn
  have hk (c : SpinC n) : c ∈ (frameMap hn e).ker ↔ ∃ z, circle n z = c := by
    change e (projection n hn c) = 1 ↔ _
    rw [← ker, ← map_one e, e.injective.eq_iff]
  constructor
  · constructor
    · rintro ⟨c,h⟩ a
      obtain ⟨z,rfl⟩ := (hk c).mp h
      exact comm z a
    · intro g
      obtain ⟨cov,sur,_⟩ := (hc n hn).2.2 e he
      obtain ⟨q,hq⟩ := sur (g,1)
      obtain ⟨f,hf,eq⟩ := cov.isLocalHomeomorph q
      let i : MatrixGroup.SO n → MatrixGroup.SO n × Circle := fun x => (x,1)
      have ci : Continuous i := continuous_id.prodMk continuous_const
      refine ⟨i ⁻¹' f.target,f.open_target.preimage ci,?_,⟨fun x => f.symm (i x.val),
        f.continuousOn_symm.comp_continuous (ci.comp continuous_subtype_val) (fun x => x.property)⟩,?_⟩
      · change (g,(1 : Circle)) ∈ f.target
        rw [← hq,eq]
        exact f.map_source hf
      · intro x
        exact congrArg Prod.fst ((congrFun eq (f.symm (i x.val))).trans (f.right_inv x.property))
  · let j : Circle →* (frameMap hn e).ker :=
      (circle n).codRestrict _ (fun z => (hk _).mpr ⟨z,rfl⟩)
    let a := MulEquiv.ofBijective j ⟨fun _ _ h => inj (congrArg Subtype.val h), by
      rintro ⟨c,h⟩
      obtain ⟨z,rfl⟩ := (hk c).mp h
      exact ⟨z,rfl⟩⟩
    let b : Circle ≃ₜ* (frameMap hn e).ker :=
      ⟨a,ct.subtype_mk _,emb.isInducing.continuous_iff.mpr
        (continuous_subtype_val.congr fun x => congrArg Subtype.val (a.apply_symm_apply x).symm)⟩
    exact ⟨b.symm.trans u.symm⟩

private lemma spinTorsor [CWStructure X] (μ : NaturalCohomologyRing.{0,0} ℤ)
    (he : IsFrameEquiv e) (ne : Nonempty (Lift (frameMap hn e) B)) :
    ∃ _ : AddAction (LineClass.H ℤ 2 X) (LiftClasses (frameMap hn e) B),
      IsAddTorsor (LineClass.H ℤ 2 X) (LiftClasses (frameMap hn e) B) := by
  obtain ⟨c,⟨i⟩⟩ := central hn he
  let _ := ne.some.source.bundle.group_topology
  obtain ⟨a⟩ := classifyKernel (X := X) μ i (fun L M h => pcEq (φ := frameMap hn e) L M h)
  obtain ⟨g,act,t,_⟩ := Marked.torsor c ne
  let x := t.1.some
  let f := fun k : PrincipalClasses (frameMap hn e).ker X => k • x
  have bij : Function.Bijective f := by
    refine ⟨fun k l h => (t.2 x (f l)).unique h rfl,fun y => (t.2 x y).exists⟩
  exact transport (a.trans (Equiv.ofBijective f bij)).symm

private abbrev pairBundle {D : Specs.Geo0702.Core.Principal.PrincipalBundle Circle X T} (A : Change.Pair B D) :=
  Specs.Geo0702.Core.Principal.pullback A.bundle (fun x => (x,x)) (continuous_id.prodMk continuous_id)

private lemma jointOf (he : IsFrameEquiv e) (Q : Lift (frameMap hn e) B)
    (D : Change.Extension Q.source.bundle (determinant n)) (A : Change.Pair B D.bundle) :
    Nonempty (Lift (matrixJoint hn e) (pairBundle A)) := by
  have ct := (((C4_8.spinDoubleCovers.2.2.2.2.2.2.2 n hn).2.2 e he).1).continuous
  let _ := A.bundle.group_topology
  obtain ⟨E⟩ := Change.extension Q.source.bundle (matrixJoint hn e) ct
  obtain ⟨d,hd,k⟩ := Change.unitMap _ _ D
  let F := Q.source.bundle
  let a : C(Q.source.total,Specs.Geo0702.Core.Principal.PullbackTotal A.bundle (fun x => (x,x))) :=
    ⟨fun q => ⟨(F.proj q,mark Q q,d q),by
      rw [A.proj,hd,D.proj,mp]⟩,
      (F.continuous_proj.prodMk ((mc Q).prodMk d.continuous)).subtype_mk (fun q => by rw [A.proj,hd,D.proj,mp])⟩
  obtain ⟨i,_⟩ := Change.compareIso F _ E (pairBundle A) a (fun q => rfl) (by
    intro q g
    apply Subtype.ext
    apply Prod.ext (F.proj_act q g)
    change (mark Q (F.action.act q g),d (F.action.act q g)) =
      A.bundle.action.act (mark Q q,d q) (matrixJoint hn e g)
    rw [A.act]
    exact Prod.ext (ma Q q g) (k q g))
  exact ⟨⟨ct,Q.source,E,i⟩⟩

private lemma forgetLine {D : Specs.Geo0702.Core.Principal.PrincipalBundle Circle X T} (A : Change.Pair B D)
    (Q : Lift (matrixJoint hn e) (pairBundle A)) {W : VBundle ℂ X} {l : W.Metric}
    (L : BJoint.LineFrames D W l) :
    ∃ R : Lift (frameMap hn e) B, DetLine R W := by
  let _ := B.group_topology
  have ct : Continuous (frameMap hn e) := Q.continuous.fst
  have cd : Continuous (determinant n) := Q.continuous.snd
  let F := Q.source.bundle
  obtain ⟨E⟩ := Change.extension F _ ct
  obtain ⟨K⟩ := Change.extension F _ cd
  let p : C(Q.source.total,P × T) :=
    ⟨fun q => (mark Q q).val.2,(continuous_subtype_val.comp (mc Q)).snd⟩
  have base (q) : (B.proj (p q).1,D.proj (p q).2) = (F.proj q,F.proj q) := by
    rw [← A.proj]
    exact (mark Q q).property.symm.trans (congrArg (fun x => (x,x)) (mp Q q))
  have act (q g) : p (F.action.act q g) =
      (B.action.act (p q).1 (frameMap hn e g),D.action.act (p q).2 (determinant n g)) := by
    exact (congrArg (fun z => z.val.2) (ma Q q g)).trans (A.act _ _)
  obtain ⟨i,_⟩ := Change.compareIso F _ E B ⟨fun q => (p q).1,p.continuous.fst⟩
    (fun q => congrArg Prod.fst (base q)) (fun q g => congrArg Prod.fst (act q g))
  obtain ⟨j,_⟩ := Change.compareIso F _ K D ⟨fun q => (p q).2,p.continuous.snd⟩
    (fun q => congrArg Prod.snd (base q)) (fun q g => congrArg Prod.snd (act q g))
  refine ⟨⟨ct,Q.source,E,i⟩,K,l,⟨L.rank,fun q => L.ev (j.toHomeomorph q),
    L.cont.comp ((j.toHomeomorph.continuous.comp continuous_fst).prodMk continuous_snd),?_,?_⟩⟩
  · intro q z v
    rw [j.equivariant,L.act]
  · intro x q h
    exact L.linear x _ ((j.over_base q).trans h)

theorem spinC_conditional (ob : BJoint.obstructionType) : spinCType := by
  intro μ ν n hn e he X P _ _ _ B V m pos
  have crit {T : Type} [TopologicalSpace T] {D : Specs.Geo0702.Core.Principal.PrincipalBundle Circle X T}
      {W : VBundle ℂ X} {l : W.Metric} (L : BJoint.LineFrames D W l) (A : Change.Pair B D) :
      Nonempty (Lift (matrixJoint hn e) (pairBundle A)) ↔
        rho₂ (TopCat.of X) (chern μ W 1) = sw ν V 2 := by
    obtain ⟨r,h⟩ := ob μ ν n hn e he B D V W m l pos L A
    exact h.trans ((modTwo _ _).trans (by rw [reduction _ _ r]))
  have det (Q : Lift (frameMap hn e) B) : (∃ W, DetLine Q W) ∧
      ∀ W, DetLine Q W → rho₂ (TopCat.of X) (chern μ W 1) = sw ν V 2 := by
    constructor
    · have ct := ((C4_8.spinDoubleCovers.2.2.2.2.2.2.2 n hn).2.2 e he).1.continuous
      obtain ⟨D⟩ := Change.extension Q.source.bundle (determinant n) ct.snd
      obtain ⟨W,l,L⟩ := lineOf D.bundle
      exact ⟨W,D,l,L⟩
    · rintro W ⟨D,l,⟨L⟩⟩
      obtain ⟨A⟩ := Change.product B D.bundle
      exact (crit L A).mp (jointOf he Q D A)
  have realize (d : LineClass.H ℤ 2 X) (hd : rho₂ (TopCat.of X) d = sw ν V 2) :
      ∃ (Q : Lift (frameMap hn e) B) (W : VBundle ℂ X), DetLine Q W ∧ chern μ W 1 = d := by
    obtain ⟨W,k,rfl⟩ := (lineClass μ).1 d
    obtain ⟨D,l,⟨L⟩⟩ := circleOf W k
    obtain ⟨A⟩ := Change.product B D.bundle
    obtain ⟨Q⟩ := (crit L A).mpr hd
    obtain ⟨R,h⟩ := forgetLine A Q L
    exact ⟨R,W,h,rfl⟩
  have iffLift : Nonempty (Lift (frameMap hn e) B) ↔
      ∃ d : LineClass.H ℤ 2 X, rho₂ (TopCat.of X) d = sw ν V 2 := by
    constructor
    · rintro ⟨Q⟩
      obtain ⟨W,h⟩ := (det Q).1
      exact ⟨_,(det Q).2 W h⟩
    · rintro ⟨d,h⟩
      obtain ⟨Q,_⟩ := realize d h
      exact ⟨Q⟩
  exact ⟨iffLift.trans ((BBockstein.exactness (TopCat.of X)).2 _).symm,iffLift,
    spinTorsor μ he,det,realize⟩

end JointTopology.Bundles.C4_11

theorem _root_.«JointTopology».«Bundles».«C4_11».«spinC» : _root_.«JointTopology».«Bundles».«C4_11».«spinCType» :=
  @_root_.«JointTopology».«Bundles».«C4_11».«spinC_conditional» (@_root_.«JointTopology».«Bundles».«BJoint».«obstruction»)
