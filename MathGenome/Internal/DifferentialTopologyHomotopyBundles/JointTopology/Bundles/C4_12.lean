import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C4_11
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C4_12
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C4_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BTwist
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_12
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_12
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.Bundles.C4_12
open Geo0702 Geo0702.SpinCoverSpec Geo0702.SpinCSpec Geo0702.Bockstein.Spec
open Specs.Geo0702.Core.Principal P202.Cellular P202Specs.CupProduct Characteristic Marked C4_11
open Frames FrameEquivalence
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option linter.unusedSectionVars false
open private present sections cancelAct evalA move pcEq from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BTwist
open private framesOf metric linkIso from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BLineClass

variable {G K X P Y : Type} [Group G] [Group K] [TopologicalSpace G] [TopologicalSpace K]
  [TopologicalSpace X] [TopologicalSpace P] [TopologicalSpace Y]

/-- Change the group coordinates on the same total space. Continuous division
  and local sections provide principal charts after the change. -/
private lemma renameGroup [IsTopologicalGroup K] (A : Specs.Geo0702.Core.Principal.PrincipalBundle G X P)
    (u : K ≃* G) (hu : Continuous u) (hv : Continuous u.symm) :
    ∃ D : Specs.Geo0702.Core.Principal.PrincipalBundle K X P, D.proj = A.proj ∧
      ∀ p g, D.action.act p g = A.action.act p (u g) := by
  let r : Specs.Geo0702.Core.Principal.RightAction K P := {
    act := fun p g => A.action.act p (u g)
    act_one := fun p => by rw [map_one,A.action.act_one]
    act_mul := fun p g h => by rw [map_mul,A.action.act_mul] }
  have aux : ∃ D : Specs.Geo0702.Core.Principal.PrincipalBundle K X P, D.proj = A.proj ∧ D.action = r := by
    apply present id (Homeomorph.refl P).isQuotientMap A.proj A.continuous_proj r
    · exact fun p g => A.proj_act p _
    · exact A.continuous_action.comp (continuous_fst.prodMk (hu.comp continuous_snd))
    · exact sections A
    intro W _ s t hs ht h
    obtain ⟨g,hg⟩ := Associated.division A s t hs ht h
    refine ⟨⟨_,hv.comp g.continuous⟩,fun w a => ?_⟩
    change A.action.act (s w) (u a) = t w ↔ u.symm (g w) = a
    rw [← hg w,(cancelAct A _).eq_iff, u.symm_apply_eq, eq_comm]
  obtain ⟨D,p,d⟩ := aux
  exact ⟨D,p,fun _ _ => by rw [d]⟩

variable {n : ℕ} {hn : 2 ≤ n} {e : SpinActionSpec.SO n ≃* MatrixGroup.SO n}
  {B : Specs.Geo0702.Core.Principal.PrincipalBundle (MatrixGroup.SO n) X P}
  {k : (frameMap hn e).ker ≃* Circle}
  {M N : PrincipalObject (frameMap hn e).ker X} {L W : VBundle ℂ X}

private lemma rankOf (h : FramesOf k M L) : L.rank = 1 := by
  obtain ⟨_,_,_,_,_,_,⟨f⟩⟩ := h
  exact f.rank

private lemma framesExist [CWStructure X] (hk : Continuous k) (hi : Continuous k.symm)
    (L : VBundle ℂ X) (r : L.rank = 1) :
    ∃ M : PrincipalObject (frameMap hn e).ker X, FramesOf k M L := by
  obtain ⟨u,hu,hv,he⟩ := LineSpaces.complexStructureGroup
  obtain ⟨m⟩ := metric L
  obtain ⟨T,t,A,f⟩ := framesOf L m 1 r
  let homeo : (frameMap hn e).ker ≃ₜ Circle := ⟨k.toEquiv,hk,hi⟩
  let _ : IsTopologicalGroup (frameMap hn e).ker :=
    Topology.IsInducing.isTopologicalGroup k homeo.isInducing
  obtain ⟨D,p,d⟩ := renameGroup A (k.trans u.symm) (hv.comp hk) (hi.comp hu)
  refine ⟨⟨T,D⟩,u,he,A,m,p.symm,?_,f⟩
  intro q g
  simpa using (d q (k.symm (u g))).symm

private lemma lineExists (hk : Continuous k) (hi : Continuous k.symm)
    (M : PrincipalObject (frameMap hn e).ker X) : ∃ L, FramesOf k M L := by
  obtain ⟨u,hu,hv,he⟩ := LineSpaces.complexStructureGroup
  let _ := model_group (orthoModel ℂ 1)
  obtain ⟨D,p,d⟩ := renameGroup M.bundle (u.trans k.symm) (hi.comp hu) (hv.comp hk)
  obtain ⟨L,_|m,h,f⟩ := ((frameEquivalence ℂ).1 1).2.1 D
  · contradiction
  exact ⟨L,u,he,D,m,p,d,f⟩

private lemma sameClass (h : FramesOf k M L) (j : FramesOf k N W) :
    pc M = pc N ↔ Nonempty (L.Iso W) := by
  obtain ⟨u,hu,A,m,p,a,⟨f⟩⟩ := h
  obtain ⟨v,hv,D,l,q,b,⟨g⟩⟩ := j
  have uv : u = v := DFunLike.ext _ _ fun z => Circle.ext ((hu z).trans (hv z).symm)
  subst v
  rw [linkIso rfl rfl f g]
  constructor
  · intro eq
    obtain ⟨i⟩ := pcEq M N eq
    refine ⟨⟨i.toHomeomorph,fun z => by rw [p,q,i.over_base],fun z t => ?_⟩⟩
    rw [a,b,i.equivariant]
  · rintro ⟨i⟩
    apply Quot.sound
    refine ⟨⟨i.toHomeomorph,fun z => by rw [← p,← q,i.over_base],fun z t => ?_⟩⟩
    have eq := i.equivariant z (u.symm (k t))
    rwa [a,b,u.apply_symm_apply,k.symm_apply_apply] at eq


/-- A family of linear frames on a principal bundle, transforming by χ.
  A metric is unnecessary for comparing the resulting underlying lines. -/
private def Weight (A : Specs.Geo0702.Core.Principal.PrincipalBundle G X P) (χ : G →* Circle) (L : VBundle ℂ X) : Prop :=
  L.rank = 1 ∧ ∃ f : P → ℂ → L.Total, Continuous (Function.uncurry f) ∧
    (∀ p g v, f (A.action.act p g) v = f p ((χ g : ℂ) * v)) ∧
    ∀ x p, A.proj p = x → ∃ a : ℂ ≃ₗ[ℂ] L.E x, ∀ v, f p v = ⟨x,a v⟩

private lemma scalarAct (u : isometryGroup ℂ 1 ≃* Circle)
    (hu : ∀ g, (u g : ℂ) = g.val 1 0) (g : isometryGroup ℂ 1) (v : Std ℂ 1) :
    g.val v 0 = (u g : ℂ) * v 0 := by
  have eq : v 0 • (1 : Std ℂ 1) = v := by ext i; fin_cases i; simp
  rw [hu,mul_comm,← congrArg (fun t => g.val t 0) eq,map_smul]
  rfl

private lemma weightUnique {A : Specs.Geo0702.Core.Principal.PrincipalBundle G X P} {χ : G →* Circle}
    (h : Weight A χ L) (j : Weight A χ W) : Nonempty (L.Iso W) := by
  obtain ⟨u,_,_,hu⟩ := LineSpaces.complexStructureGroup
  let ρ := (isometryGroup ℂ 1).subtype.comp (u.symm.toMonoidHom.comp χ)
  have make {V : VBundle ℂ X} (w : Weight A χ V) : Nonempty (Link ρ A V none) := by
    obtain ⟨r,f,c,a,b⟩ := w
    refine ⟨⟨r,fun p v => f p (v 0),c.comp (continuous_fst.prodMk
      ((continuous_apply 0).comp continuous_snd)),?_,?_⟩⟩
    · intro p g v
      rw [a]
      change _ = f p ((u.symm (χ g)).val v 0)
      rw [scalarAct u hu,u.apply_symm_apply]
    · intro x p hp
      obtain ⟨d,hd⟩ := b x p hp
      exact ⟨(LinearEquiv.funUnique (Fin 1) ℂ ℂ).trans d,fun v => hd (v 0),fun _ _ => rfl⟩
  obtain ⟨f⟩ := make h
  obtain ⟨g⟩ := make j
  obtain ⟨i,_⟩ := f.toVector g rfl ⟨Homeomorph.refl _,fun _ => rfl,fun _ _ => rfl⟩
  exact ⟨i.toIso⟩

private lemma frameWeight (h : FramesOf k M L) : Weight M.bundle k.toMonoidHom L := by
  obtain ⟨u,hu,A,m,p,a,⟨f⟩⟩ := h
  let d := (LinearEquiv.funUnique (Fin 1) ℂ ℂ).symm
  refine ⟨f.rank,fun q v => f.ev q (d v),f.cont.comp (continuous_fst.prodMk
    (d.toContinuousLinearEquiv.continuous.comp continuous_snd)),?_,?_⟩
  · intro q g v
    have eq := f.act q (u.symm (k g)) (d v)
    rw [a,u.apply_symm_apply,k.symm_apply_apply] at eq
    refine eq.trans (congrArg (f.ev q) ?_)
    ext i
    fin_cases i
    exact (scalarAct u hu (u.symm (k g)) (d v)).trans (by rw [u.apply_symm_apply]; rfl)
  · intro x q hq
    obtain ⟨b,hb,_⟩ := f.linear x q (by rw [p]; exact hq)
    exact ⟨d.trans b,fun v => hb (d v)⟩

private lemma detWeight {Q : Lift (frameMap hn e) B} (h : DetLine Q L) :
    Weight Q.source.bundle (determinant n) L := by
  obtain ⟨D,m,⟨f⟩⟩ := h
  obtain ⟨a,ha,ea⟩ := Change.unitMap _ _ D
  refine ⟨f.rank,fun q => f.ev (a q),f.cont.comp ((a.continuous.comp continuous_fst).prodMk
    continuous_snd),fun q g v => by dsimp only; rw [ea,f.act],?_⟩
  intro x q hq
  obtain ⟨b,hb,_⟩ := f.linear x (a q) (by rw [ha,D.proj,hq])
  exact ⟨b,hb⟩


open scoped TensorProduct
private def tensorBasis (x : X) (a : ℂ ≃ₗ[ℂ] L.E x) (b : ℂ ≃ₗ[ℂ] W.E x) :=
  (TensorProduct.lid ℂ ℂ).symm.trans
    ((TensorProduct.congr a b).trans (L.tensorEquiv W x))

/-- The tensor frame sends t to a(1) ⊗ b(t). In the Hom model this takes a
  functional l to b(l(a(1)) t), so joint continuity follows by evaluation. -/
private lemma weightTensor {A : Specs.Geo0702.Core.Principal.PrincipalBundle G X P} {χ ψ : G →* Circle}
    (h : Weight A χ L) (j : Weight A ψ W) :
    Weight A (χ * ψ) (L.tensor W) := by
  obtain ⟨r,f,c,u,hf⟩ := h
  obtain ⟨s,g,d,v,hg⟩ := j
  choose a ha using fun p => hf _ p rfl
  choose b hb using fun p => hg _ p rfl
  let F := fun p t => (⟨A.proj p,tensorBasis (L := L) (W := W) _ (a p) (b p) t⟩ :
    (L.tensor W).Total)
  have eq (p : P) (x : X) (hp : A.proj p = x) (l : ℂ ≃ₗ[ℂ] L.E x)
      (m : ℂ ≃ₗ[ℂ] W.E x) (hl : ∀ t, f p t = ⟨x,l t⟩) (hm : ∀ t, g p t = ⟨x,m t⟩)
      (t : ℂ) : F p t = ⟨x,L.tensorEquiv W x (l 1 ⊗ₜ[ℂ] m t)⟩ := by
    subst x
    have al : a p = l := LinearEquiv.ext fun z =>
      (Bundle.TotalSpace.mk_inj.mp ((ha p z).symm.trans (hl z)))
    have bm : b p = m := LinearEquiv.ext fun z =>
      (Bundle.TotalSpace.mk_inj.mp ((hb p z).symm.trans (hm z)))
    subst l; subst m; rfl
  refine ⟨LineClass.homRank _ _ (LineClass.homRank _ _ r LineClass.scalarRank) s,F,?_,?_,?_⟩
  · let base := fun z : P × ℂ => A.proj z.1
    apply LineClass.continuousHom L.dual W base (A.continuous_proj.comp continuous_fst)
      (fun z => tensorBasis (L := L) (W := W) _ (a z.1) (b z.1) z.2)
    intro z l hl
    have hc : Continuous (fun t : P × ℂ => (⟨base t,a t.1 1⟩ : L.Total)) :=
      (c.comp (continuous_fst.prodMk continuous_const)).congr fun t => ha t.1 1
    have he := ContinuousAt.clm_bundle_apply (𝕜 := ℂ) (F₁ := L.F) (F₂ := ℂ)
      (E₁ := L.E) (E₂ := Bundle.Trivial X ℂ) (b := base) (ϕ := l)
      (v := fun t => a t.1 1) hl (hc.continuousAt (x := z))
    have ht := ((Bundle.Trivial.homeomorphProd X ℂ).continuous.continuousAt.comp he).snd
    apply (d.continuousAt.comp (continuousAt_fst.prodMk (ht.mul continuousAt_snd))).congr
    filter_upwards with t
    change g t.1 ((show L.E (base t) →L[ℂ] ℂ from l t) (a t.1 1) * t.2) =
      (⟨base t, (show L.E (base t) →L[ℂ] ℂ from l t) (a t.1 1) • b t.1 t.2⟩ : W.Total)
    rw [hb,← smul_eq_mul,map_smul]
  · intro p y t
    let z : ℂ := χ y
    let w : ℂ := ψ y
    let α := LinearEquiv.smulOfUnit (M := ℂ) (Units.mk0 z (Circle.coe_ne_zero _))
    let β := LinearEquiv.smulOfUnit (M := ℂ) (Units.mk0 w (Circle.coe_ne_zero _))
    rw [eq _ _ (A.proj_act p y) (α.trans (a p)) (β.trans (b p))
      (fun i => (u p y i).trans (ha p _)) (fun i => (v p y i).trans (hb p _))]
    change (⟨A.proj p,L.tensorEquiv W _ (a p (z * 1) ⊗ₜ[ℂ] b p (w * t))⟩ :
      (L.tensor W).Total) = ⟨_,L.tensorEquiv W _ (a p 1 ⊗ₜ[ℂ] b p (((χ * ψ) y : ℂ) * t))⟩
    rw [MonoidHom.mul_apply,Circle.coe_mul,mul_assoc]
    change (⟨_,L.tensorEquiv W _ (a p (z • (1 : ℂ)) ⊗ₜ[ℂ] b p (w * t))⟩ :
      (L.tensor W).Total) = ⟨_,L.tensorEquiv W _ (a p 1 ⊗ₜ[ℂ] b p (z • (w * t)))⟩
    rw [map_smul,map_smul,TensorProduct.smul_tmul]
  · rintro _ p rfl
    exact ⟨tensorBasis (L := L) (W := W) _ (a p) (b p),fun _ => rfl⟩


/-- Use the product of the two right actions on the fiber product. -/
private lemma pairBundle (A : Specs.Geo0702.Core.Principal.PrincipalBundle G X P) (D : Specs.Geo0702.Core.Principal.PrincipalBundle K X Y) :
    ∃ T : Specs.Geo0702.Core.Principal.PrincipalBundle (G × K) X (FiberProductTotal A.proj D.proj),
      (∀ z, T.proj z = A.proj z.val.1) ∧
      ∀ z g, (T.action.act z g).val = (A.action.act z.val.1 g.1,D.action.act z.val.2 g.2) := by
  let _ := A.group_topology
  let _ := D.group_topology
  let Z := FiberProductTotal A.proj D.proj
  let p := fun z : Z => A.proj z.val.1
  let r : Specs.Geo0702.Core.Principal.RightAction (G × K) Z := {
    act := fun z g => ⟨(A.action.act z.val.1 g.1,D.action.act z.val.2 g.2),
      (A.proj_act _ _).trans (z.property.trans (D.proj_act _ _).symm)⟩
    act_one := fun z => Subtype.ext (Prod.ext (A.action.act_one _) (D.action.act_one _))
    act_mul := fun z g h => Subtype.ext (Prod.ext (A.action.act_mul _ _ _) (D.action.act_mul _ _ _)) }
  have aux : ∃ T : Specs.Geo0702.Core.Principal.PrincipalBundle (G × K) X Z, T.proj = p ∧ T.action = r := by
    apply present id (Homeomorph.refl Z).isQuotientMap p
      (A.continuous_proj.comp continuous_subtype_val.fst) r
    · exact fun z g => A.proj_act _ _
    · exact ((A.continuous_action.comp (((continuous_subtype_val.comp continuous_fst).fst).prodMk
        continuous_snd.fst)).prodMk (D.continuous_action.comp
          ((continuous_subtype_val.comp continuous_fst).snd.prodMk continuous_snd.snd))).subtype_mk _
    · intro x
      obtain ⟨U,hu,hx,s,hs⟩ := sections A x
      obtain ⟨V,hv,hy,t,ht⟩ := sections D x
      let i : ↥(U ∩ V : Set X) → U := fun z => ⟨z.val,z.property.1⟩
      let j : ↥(U ∩ V : Set X) → V := fun z => ⟨z.val,z.property.2⟩
      refine ⟨U ∩ V,hu.inter hv,⟨hx,hy⟩,⟨fun z => ⟨(s (i z),t (j z)),
        (hs (i z)).trans (ht (j z)).symm⟩,?_⟩,fun z => hs (i z)⟩
      exact ((s.continuous.comp (continuous_subtype_val.subtype_mk _)).prodMk
        (t.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _
    intro W _ s t hs ht h
    obtain ⟨a,ha⟩ := Associated.division A _ _ (continuous_subtype_val.comp hs).fst
      (continuous_subtype_val.comp ht).fst h
    obtain ⟨b,hb⟩ := Associated.division D _ _ (continuous_subtype_val.comp hs).snd
      (continuous_subtype_val.comp ht).snd
      (fun w => (s w).property.symm.trans ((h w).trans (t w).property))
    refine ⟨⟨_,a.continuous.prodMk b.continuous⟩,fun w g => ?_⟩
    constructor
    · intro eq
      exact Prod.ext (cancelAct A _ ((ha w).trans (congrArg (fun z : Z => z.val.1) eq).symm))
        (cancelAct D _ ((hb w).trans (congrArg (fun z : Z => z.val.2) eq).symm))
    · rintro rfl
      exact Subtype.ext (Prod.ext (ha w) (hb w))
  obtain ⟨T,hp,hr⟩ := aux
  exact ⟨T,fun _ => congrFun hp _,fun _ _ => by rw [hr]⟩

private lemma along {A : Specs.Geo0702.Core.Principal.PrincipalBundle G X P} {D : Specs.Geo0702.Core.Principal.PrincipalBundle K X Y}
    {χ : K →* Circle} (h : Weight D χ L) (ψ : G →* Circle) (f : C(P,Y))
    (hf : ∀ p, D.proj (f p) = A.proj p)
    (hg : ∀ p g, ∃ a, f (A.action.act p g) = D.action.act (f p) a ∧ χ a = ψ g) :
    Weight A ψ L := by
  obtain ⟨r,l,c,a,b⟩ := h
  refine ⟨r,fun p => l (f p),c.comp ((f.continuous.comp continuous_fst).prodMk continuous_snd),
    ?_,fun x p hp => b x _ ((hf p).trans hp)⟩
  intro p g v
  obtain ⟨t,e₁,e₂⟩ := hg p g
  dsimp only
  rw [e₁,a,e₂]

private lemma addLines {T : PrincipalObject (frameMap hn e).ker X} {U : VBundle ℂ X}
    (h : FramesOf k M L) (j : FramesOf k N W) (l : FramesOf k T U)
    (t : Tensor M N T) : Nonempty (U.Iso (L.tensor W)) := by
  obtain ⟨A,p,a⟩ := pairBundle M.bundle N.bundle
  have h₁ := along (A := A) (frameWeight h) (k.toMonoidHom.comp (MonoidHom.fst _ _))
    ⟨_,continuous_subtype_val.fst⟩ (fun z => (p z).symm)
    (fun z g => ⟨g.1,congrArg Prod.fst (a z g),rfl⟩)
  have h₂ := along (A := A) (frameWeight j) (k.toMonoidHom.comp (MonoidHom.snd _ _))
    ⟨_,continuous_subtype_val.snd⟩ (fun z => z.property.symm.trans (p z).symm)
    (fun z g => ⟨g.2,congrArg Prod.snd (a z g),rfl⟩)
  obtain ⟨f,hf,ef⟩ := t
  refine weightUnique (along (frameWeight l) _ f (fun z => (hf z).trans (p z).symm) ?_)
    (weightTensor h₁ h₂)
  intro z g
  refine ⟨g.1 * g.2,?_,map_mul k _ _⟩
  let y : FiberProductTotal M.bundle.proj N.bundle.proj :=
    ⟨(M.bundle.action.act z.val.1 g.1,z.val.2),(M.bundle.proj_act _ _).trans z.property⟩
  rw [← T.bundle.action.act_mul,← (ef z g.1).1,← (ef y g.2).2]
  exact congrArg f (Subtype.ext (a z g))


/-- Restrict local inverses of the joint cover along g ↦ (g,1). -/
private lemma kernelData (covers : C4_8.spinDoubleCoversType) (hn : 2 ≤ n)
    (he : IsFrameEquiv e) :
    Central (frameMap hn e) ∧ ∃ k : (frameMap hn e).ker ≃* Circle,
      Continuous k ∧ Continuous k.symm ∧
      ∀ z, (k.symm z).val = circle n z ∧ determinant n (circle n z) = z ^ 2 := by
  obtain ⟨_,_,rep,ker,_,_,_,cov⟩ := covers
  obtain ⟨_,inj,cc,emb,rng,com⟩ := ker n hn
  obtain ⟨cover,sur,_⟩ := (cov n hn).2.2 e he
  have im (c : SpinC n) : frameMap hn e c = 1 ↔ ∃ z, circle n z = c := by
    change e (projection n hn c) = 1 ↔ _
    rw [← map_one e,e.injective.eq_iff,rng]
  constructor
  · constructor
    · intro a h
      obtain ⟨z,hz⟩ := (im a.val).mp a.property
      rw [← hz,com]
    intro g
    let i := fun t : MatrixGroup.SO n => (t,(1 : Circle))
    have ci : Continuous i := continuous_id.prodMk continuous_const
    obtain ⟨c,hc⟩ := sur (i g)
    let f := cover.isLocalHomeomorph
    let a := f.localInverseAt c
    have hg : i g ∈ a.source := hc ▸ f.apply_self_mem_localInverseAt_source
    refine ⟨i ⁻¹' a.source,a.open_source.preimage ci,hg,
      ⟨fun t => a (i t.val),a.continuousOn.comp_continuous (ci.comp continuous_subtype_val)
        (fun t => t.property)⟩,fun t => ?_⟩
    exact congrArg Prod.fst (f.apply_localInverseAt_of_mem t.property)
  let j : Circle →* (frameMap hn e).ker := (circle n).codRestrict _ fun z =>
    (im _).mpr ⟨z,rfl⟩
  have bj : Function.Bijective j := by
    refine ⟨fun _ _ h => inj (congrArg Subtype.val h),fun a => ?_⟩
    obtain ⟨z,hz⟩ := (im a.val).mp a.property
    exact ⟨z,Subtype.ext hz⟩
  let k := (MulEquiv.ofBijective j bj).symm
  refine ⟨k,emb.continuous_iff.mpr ?_,cc.subtype_mk _,fun z => ⟨rfl,(rep n hn 1 z).2⟩⟩
  exact continuous_subtype_val.congr (fun t => (congrArg Subtype.val (k.symm_apply_apply t)).symm)

private lemma twistEquiv (hk : ∀ z, (k.symm z).val = circle n z ∧
    determinant n (circle n z) = z ^ 2) (Q R : Lift (frameMap hn e) B)
    (M : PrincipalObject (frameMap hn e).ker X) :
    Nonempty (TwistIso Q M.bundle R) ↔ ExtensionTwist k Q R M := by
  refine ⟨fun ⟨i⟩ => ⟨i,?_⟩,fun ⟨i,_⟩ => ⟨i⟩⟩
  intro p a z
  rw [← R.source.bundle.action.act_mul,i.equivariant,← (hk z).1]
  exact evalA Q R M i (move Q M p a) (k.symm z)

private lemma detProduct (hk : ∀ z, (k.symm z).val = circle n z ∧
    determinant n (circle n z) = z ^ 2) {Q R : Lift (frameMap hn e) B}
    (h : FramesOf k M L) (i : ExtensionTwist k Q R M)
    {D F : VBundle ℂ X} (hd : DetLine Q D) (hf : DetLine R F) :
    Nonempty (F.Iso (D.tensor (L.tensor L))) := by
  obtain ⟨A,p,a⟩ := pairBundle Q.source.bundle M.bundle
  have h₁ := along (A := A) (detWeight hd) ((determinant n).comp (MonoidHom.fst _ _))
    ⟨_,continuous_subtype_val.fst⟩ (fun z => (p z).symm)
    (fun z g => ⟨g.1,congrArg Prod.fst (a z g),rfl⟩)
  have h₂ := along (A := A) (frameWeight h) (k.toMonoidHom.comp (MonoidHom.snd _ _))
    ⟨_,continuous_subtype_val.snd⟩ (fun z => z.property.symm.trans (p z).symm)
    (fun z g => ⟨g.2,congrArg Prod.snd (a z g),rfl⟩)
  obtain ⟨j,ej⟩ := i
  let f : C(TwistPairs Q M.bundle,R.source.total) :=
    ⟨fun z => j.identify (twistMk Q M.bundle z), j.identify.continuous.comp continuous_quot_mk⟩
  refine weightUnique (along (A := A) (detWeight hf) _ f
    (fun z => (j.over_base z).trans (p z).symm) ?_) (weightTensor h₁ (weightTensor h₂ h₂))
  intro z g
  refine ⟨g.1 * circle n (k g.2),?_,?_⟩
  · refine Eq.trans (congrArg f (Subtype.ext ?_)) (ej z g.1 (k g.2))
    exact (a z g).trans (by simp)
  · rw [map_mul,(hk _).2,pow_two]
    rfl


variable [CWStructure X] (μ : NaturalCohomologyRing.{0,0} ℤ)

private abbrev c₁ (L : VBundle ℂ X) : H X := chern μ L 1

private lemma lineLaws (lines : Characteristic.complexLineType) :
    (∀ a : H X, ∃ L : VBundle ℂ X, L.rank = 1 ∧ c₁ μ L = a) ∧
    ∀ L W : VBundle ℂ X, L.rank = 1 → W.rank = 1 →
      (c₁ μ L = c₁ μ W ↔ Nonempty (L.Iso W)) ∧
      (L.tensor W).rank = 1 ∧ c₁ μ (L.tensor W) = c₁ μ L + c₁ μ W := by
  obtain ⟨E,h,_,c,_⟩ := lines
  constructor
  · intro a
    obtain ⟨L,r,e⟩ := c.2.1 a
    exact ⟨L,r,((h L r).2.1 μ).trans e⟩
  intro L W l w
  obtain ⟨r,t⟩ := (h L l).2.2.2.2 W w
  unfold c₁
  rw [(h L l).2.1 μ,(h W w).2.1 μ,(h _ r).2.1 μ]
  exact ⟨(c.2.2 L l).1 W w,r,t⟩

/-- Identify the group from the marked twist theorem with H² using c₁.
  The pairing in Marked.Tensor checks the group law on representatives. -/
private lemma lineIndex (hk : Continuous k) (hi : Continuous k.symm)
    [CommGroup (PrincipalClasses (frameMap hn e).ker X)]
    (mul : ∀ M N T : PrincipalObject (frameMap hn e).ker X, Tensor M N T ↔ pc M * pc N = pc T) :
    ∃ f : H X ≃ PrincipalClasses (frameMap hn e).ker X,
      (∀ a b, f (a + b) = f a * f b) ∧
      ∀ M L, FramesOf k M L → f (c₁ μ L) = pc M := by
  obtain ⟨sur,laws⟩ := lineLaws (X := X) μ Characteristic.complexLine
  choose V r v using sur
  choose D d using fun a => framesExist hk hi _ (r a)
  let f := fun a => pc (D a)
  have spec (M : PrincipalObject (frameMap hn e).ker X) L (h : FramesOf k M L) :
      f (c₁ μ L) = pc M :=
    (sameClass (d _) h).mpr ((laws _ _ (r _) (rankOf h)).1.mp (v _))
  have bij : Function.Bijective f := by
    constructor
    · intro a b eq
      exact (v a).symm.trans (((laws _ _ (r a) (r b)).1.mpr
        ((sameClass (d a) (d b)).mp eq)).trans (v b))
    · rintro ⟨M⟩
      obtain ⟨L,h⟩ := lineExists hk hi M
      exact ⟨_,spec _ _ h⟩
  refine ⟨Equiv.ofBijective f bij,?_,spec⟩
  intro a b
  obtain ⟨⟨T⟩,ht⟩ := (show ∃ x, x = pc (D a) * pc (D b) from ⟨_,rfl⟩)
  obtain ⟨U,h⟩ := lineExists hk hi T
  have iso := addLines (d a) (d b) h ((mul _ _ _).mpr ht.symm)
  obtain ⟨_,rt,ct⟩ := laws _ _ (r a) (r b)
  have val := ((laws _ _ (rankOf h) rt).1.mpr iso).trans ct
  rw [v,v] at val
  change f (a + b) = pc (D a) * pc (D b)
  rw [← val,spec _ _ h]
  exact ht

private lemma transport {G S : Type 1} [CommGroup G] [MulAction G S]
    (t : IsTorsor G S) (f : H X ≃ G) (m : ∀ a b, f (a+b) = f a * f b) :
    ∃ _ : AddAction (H X) S, IsAddTorsor (H X) S ∧ ∀ (a : H X) (x : S), a +ᵥ x = f a • x := by
  have z : f 0 = 1 := mul_right_cancel (show f 0 * f 0 = 1 * f 0 from
    (by rw [← m,zero_add,one_mul]))
  let _ : AddAction (H X) S := {
    vadd := fun a x => f a • x
    zero_vadd := fun x => by change f 0 • x = x; rw [z,one_smul]
    add_vadd := fun a b x => by change f (a+b) • x = f a • f b • x; rw [m,mul_smul] }
  refine ⟨inferInstance,⟨t.1,fun x y => ?_⟩,fun _ _ => rfl⟩
  obtain ⟨g,h,u⟩ := t.2 x y
  exact ⟨f.symm g,show f (f.symm g) • x = y by rw [f.apply_symm_apply,h],
    fun a ha => f.injective ((u _ ha).trans (f.apply_symm_apply g).symm)⟩


/-- A class has representatives with the prescribed determinant class.
  The shift formula tests transport using any such representatives. -/
private lemma restrictAction [AddAction (H X) (LiftClasses (frameMap hn e) B)]
    (t : IsAddTorsor (H X) (LiftClasses (frameMap hn e) B))
    (existsD : ∀ Q : Lift (frameMap hn e) B, ∃ W, DetLine Q W)
    (shift : ∀ (a : H X) (Q R : Lift (frameMap hn e) B), a +ᵥ cls Q = cls R →
      ∀ D F, DetLine Q D → DetLine R F → c₁ μ F = c₁ μ D + (a + a))
    (d : H X) (realized : ∃ Q : Lift (frameMap hn e) B, ∃ W, DetLine Q W ∧ c₁ μ W = d) :
    ∃ _ : AddAction (twoTorsion X) (fiber μ hn e B d),
      IsAddTorsor (twoTorsion X) (fiber μ hn e B d) ∧
      ∀ a : twoTorsion X, ∀ x : fiber μ hn e B d, (a +ᵥ x).val = a.val +ᵥ x.val := by
  have stable (a : twoTorsion X) (x : fiber μ hn e B d) :
      ∃ Q W, cls Q = a.val +ᵥ x.val ∧ DetLine Q W ∧ chern μ W 1 = d := by
    obtain ⟨Q,D,q,hD,v⟩ := x.property
    obtain ⟨R,r⟩ := (show ∃ R, cls R = a.val +ᵥ x.val by
      generalize a.val +ᵥ x.val = y
      obtain ⟨R⟩ := y
      exact ⟨R,rfl⟩)
    obtain ⟨F,hF⟩ := existsD R
    refine ⟨R,F,r,hF,?_⟩
    have w := shift a.val Q R (by rw [q,r]) D F hD hF
    change c₁ μ D = d at v
    rw [v,show a.val + a.val = 0 from a.property,add_zero] at w
    exact w
  let _ : AddAction (twoTorsion X) (fiber μ hn e B d) := {
    vadd := fun a x => ⟨_,stable a x⟩
    zero_vadd := fun x => Subtype.ext (zero_vadd (H X) x.val)
    add_vadd := fun a b x => Subtype.ext (add_vadd a.val b.val x.val) }
  obtain ⟨Q,D,hD,v⟩ := realized
  refine ⟨inferInstance,⟨⟨⟨cls Q,Q,D,rfl,hD,v⟩⟩,?_⟩,fun _ _ => rfl⟩
  intro x y
  obtain ⟨a,h,u⟩ := t.2 x.val y.val
  obtain ⟨R,F,r,hF,w⟩ := x.property
  obtain ⟨S,J,s,hJ,z⟩ := y.property
  have eq := shift a R S (by rw [r,s,h]) F J hF hJ
  change c₁ μ F = d at w
  change c₁ μ J = d at z
  rw [w,z] at eq
  have ha : a + a = 0 := add_left_cancel (eq.symm.trans (add_zero d).symm)
  exact ⟨⟨a,ha⟩,Subtype.ext h,fun b hb => Subtype.ext (u b.val (congrArg Subtype.val hb))⟩


private lemma detClass (hk : ∀ z, (k.symm z).val = circle n z ∧
    determinant n (circle n z) = z ^ 2) {Q R : Lift (frameMap hn e) B}
    (h : FramesOf k M L) (i : ExtensionTwist k Q R M)
    (D F : VBundle ℂ X) (hd : DetLine Q D) (hf : DetLine R F) :
    Nonempty (F.Iso (D.tensor (L.tensor L))) ∧
    c₁ μ F = c₁ μ D + (2 : ℤ) • c₁ μ L := by
  have iso := detProduct hk h i hd hf
  obtain ⟨_,laws⟩ := lineLaws (X := X) μ Characteristic.complexLine
  obtain ⟨_,r,t⟩ := laws L L (rankOf h) (rankOf h)
  obtain ⟨_,s,u⟩ := laws D _ (detWeight hd).1 r
  refine ⟨iso,((laws F _ (detWeight hf).1 s).1.mpr iso).trans ?_⟩
  rw [u,t,two_zsmul]

theorem determinantTwist_conditional : spinCType → determinantTwistType := by
  intro spin μ ν n hn e he X _P _ _ _ B V m pos
  obtain ⟨_,_,_,det,realize⟩ := spin μ ν n hn e he B V m pos
  refine ⟨realize,fun ne => ?_⟩
  obtain ⟨central,k,hk,hi,formula⟩ := kernelData C4_8.spinDoubleCovers hn he
  obtain ⟨group,action,t,mul,act⟩ := Marked.torsor central ne
  obtain ⟨f,add,spec⟩ := lineIndex (X := X) μ hk hi mul
  obtain ⟨action',tors,compat⟩ := transport t f add
  have twists (Q R : Lift (frameMap hn e) B) M L (h : FramesOf k M L) :
      c₁ μ L +ᵥ cls Q = cls R ↔ ExtensionTwist k Q R M := by
    rw [compat,spec _ _ h,← act,twistEquiv formula]
  refine ⟨k,hk,hi,formula,framesExist hk hi,action',tors,
    fun Q R M L h => ⟨twists Q R M L h,fun i => detClass μ formula h i⟩,?_⟩
  intro d hd
  refine restrictAction μ tors (fun Q => (det Q).1) ?_ d (realize d hd)
  intro a Q R ha D F hD hF
  obtain ⟨L,r,v⟩ := (lineLaws (X := X) μ Characteristic.complexLine).1 a
  obtain ⟨M,h⟩ := framesExist hk hi L r
  have i := (twists Q R M L h).mp (by rw [v,ha])
  have eq := (detClass μ formula h i D F hD hF).2
  rwa [v,two_zsmul] at eq

end JointTopology.Bundles.C4_12


theorem _root_.«JointTopology».«Bundles».«C4_12».«determinantTwist» : _root_.«JointTopology».«Bundles».«C4_12».«determinantTwistType» :=
  @_root_.«JointTopology».«Bundles».«C4_12».«determinantTwist_conditional» (@_root_.«JointTopology».«Bundles».«C4_11».«spinC»)
