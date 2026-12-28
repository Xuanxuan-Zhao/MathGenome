import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BHModel
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BReduction
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BClassify
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BNumerable
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BDisjoint
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.Bundles.BHModel
open Specs.Geo0702.Core.Principal Reduction Classification Set unitInterval
open private EG.local_eq from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BJoinChart
universe u
variable {G X P : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [TopologicalSpace P]

section
variable {Y Z Q W : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace Q] [TopologicalSpace W]
  {B : PrincipalBundle G X P} {D : PrincipalBundle G Y Q} {V : PrincipalBundle G Z W}
  {f : C(X,Y)} {g : C(Y,Z)}

private def compose (b : PrincipalMap D V g) (a : PrincipalMap B D f) :
    PrincipalMap B V (g.comp f) where
  toFun := b.toFun.comp a.toFun
  over_base p := (b.over_base _).trans (congrArg g (a.over_base p))
  equivariant p h := (congrArg b.toFun (a.equivariant p h)).trans (b.equivariant _ _)

private def identityMap (A : PrincipalBundle G X P) :
    PrincipalMap A A (ContinuousMap.id X) :=
  ⟨ContinuousMap.id _,fun _ => rfl,fun _ _ => rfl⟩

private theorem realizes (a : PrincipalMap B D f) :
    Nonempty (PrincipalIso B (pullback D f f.continuous)) := by
  let b : C(P,PullbackTotal D f) :=
    ⟨fun p => ⟨(B.proj p,a.toFun p),(a.over_base p).symm⟩,
      (B.continuous_proj.prodMk a.toFun.continuous).subtype_mk _⟩
  exact ⟨(Associated.iso B (pullback D f f.continuous)
    ⟨b,fun _ => rfl,fun p h => Subtype.ext (Prod.ext (B.proj_act _ _) (a.equivariant p h))⟩).choose⟩
end

private theorem uniqueRestricted (H : Subgroup G) {Y : Type u} [TopologicalSpace Y]
    (D : PrincipalBundle H Y (EG G))
    (hd : ∀ p h, D.action.act p h = (EG.action G).act p h.val)
    (B : PrincipalBundle H X P) (f g : C(X,Y)) (a : PrincipalMap B D f)
    (b : PrincipalMap B D g) : f.Homotopic g := by
  obtain ⟨K⟩ := API.equivariantJoinHomotopy G H Subtype.val P B.action.act a.toFun b.toFun
    (fun p h => (a.equivariant p h).trans (hd _ _))
    (fun p h => (b.equivariant p h).trans (hd _ _))
  let k : C(I × P,Y) := ⟨fun z => D.proj (K z),D.continuous_proj.comp K.continuous⟩
  obtain ⟨l,hl⟩ := descend B k (by
    intro t p h
    have e : K (t,B.action.act p h) = D.action.act (K (t,p)) h :=
      (K.prop' t p h).trans (hd _ _).symm
    change D.proj (K _) = D.proj (K _)
    rw [e,D.proj_act])
  have endpoint (t : I) (m : C(X,Y)) (c : PrincipalMap B D m)
      (e : ∀ p, K (t,p) = c.toFun p) (x : X) : l (t,x) = m x := by
    obtain ⟨p,rfl⟩ := surj B x
    exact (hl t p).trans ((congrArg D.proj (e p)).trans (c.over_base p))
  exact ⟨⟨l,endpoint 0 f a K.apply_zero,endpoint 1 g b K.apply_one⟩⟩

/-- The join inclusion and a classifying map in the opposite direction compare
    both pullback classifications and the two maps into BG. -/
theorem model : modelType.{u} := by
  intro G _ _ _ H U hp hu D dp da num sep φ
  let := U.group_topology
  obtain ⟨_,_,_,_,_,_,_,V,vp,va,vn⟩ := joinChart H
  have act (p : EG G) (h : H) : D.action.act p h = (EG.action G).act p h.val := by
    rw [da,hu]
  have equiv (p : EG H) (h : H) :
      EG.map φ (V.action.act p h) = D.action.act (EG.map φ p) h := by
    rw [va,EG.map_act,act]
    rfl
  let k : C(Unit × EG H,Space U H) := ⟨fun z => D.proj (EG.map φ z.2),
    D.continuous_proj.comp ((EG.map φ).continuous.comp continuous_snd)⟩
  obtain ⟨l,hl⟩ := descend V k (by
    intro t p h
    change D.proj (EG.map φ _) = D.proj (EG.map φ _)
    rw [equiv,D.proj_act])
  let i : C(BG H,Space U H) :=
    ⟨fun x => l ((),x),l.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let a : PrincipalMap V D i := ⟨EG.map φ,fun p => (hl () p).symm,equiv⟩
  have inc (p : EG H) : i (EG.proj p) = D.proj (EG.map φ p) := by
    rw [← vp]
    exact hl () p
  let r : C(Space U H,BG G) := ⟨proj U H,U.continuous_proj.quotient_lift _⟩
  have over (p : EG G) : r (D.proj p) = U.proj p := by rw [dp]; rfl
  have comm : r.comp i = BG.map φ := by
    ext x
    obtain ⟨p,rfl⟩ := surj V x
    change r (i (V.proj p)) = _
    rw [vp,inc,over,hp]
    rfl
  have classify := classification H V vp va vn
  obtain ⟨j,b,_⟩ := (classify (Space U H)).2.2.1 D num
  have ji := uniqueBase V V va (j.comp i) (ContinuousMap.id _) (compose b a) (identityMap V)
  have ij := uniqueRestricted H D act D (i.comp j) (ContinuousMap.id _) (compose a b) (identityMap D)
  refine ⟨r,i,j,rfl,inc,comm,ji,ij,?_,?_⟩
  · rw [← comm]
    exact (ContinuousMap.Homotopic.refl r).comp ij
  intro X _ _
  refine ⟨?_,fun Y _ _ f g => ⟨(Pull.principalSuccessive D f g).choose⟩,
    fun f => Change.pull D f num,?_,?_,?_⟩
  · intro W wp wa f
    let c : PrincipalMap W D i := ⟨EG.map φ,by
      intro p
      rw [wp,inc],by
      intro p h
      rw [wa,EG.map_act,act]
      rfl⟩
    exact realizes (compose c (Pull.principalProjection W f))
  · intro f g
    refine ⟨pullHomotopic D num f g,?_⟩
    rintro ⟨e⟩
    refine uniqueRestricted H D act (pullback D f f.continuous) f g
      (Pull.principalProjection D f) ?_
    exact ⟨⟨fun z => (e.toHomeomorph z).val.2,
      (continuous_subtype_val.comp e.toHomeomorph.continuous).snd⟩,
      fun z => (e.toHomeomorph z).property.symm.trans (congrArg g (e.over_base z)),
      fun z h => congrArg (fun w : PullbackTotal D g => w.val.2) (e.equivariant z h)⟩
  · intro P _ B hn
    obtain ⟨f,c,_⟩ := (classify X).2.2.1 B hn
    exact ⟨i.comp f,compose a c,realizes (compose a c)⟩
  · intro P _ B f c A
    exact Change.identify B H.subtype A U (r.comp f) c.toFun
      (fun p => (over _).symm.trans (congrArg r (c.over_base p)))
      (fun p h => (c.equivariant p h).trans (da _ _))

section
variable (B : PrincipalBundle G X P) (H : Subgroup G)
local notation "π" => Quotient.mk (orbits B H)

private def restrictAction : RightAction H P :=
  ⟨fun p h => B.action.act p h.val, B.action.act_one,fun p h k => B.action.act_mul p h.val k.val⟩

private theorem orbitAct (p : P) (h : H) : π ((restrictAction B H).act p h) = π p :=
  (Quotient.sound (s := orbits B H) (a := p) ⟨h,rfl⟩).symm

private theorem liftChart (W : Set (Space B H)) (ho : IsOpen W)
    (s : C(W,P)) (hs : ∀ z : W, π (s z) = z.val) :
    ∃ c : PrincipalChart (π) (restrictAction B H), c.baseSet = W := by
  let Y := π ⁻¹' W
  let b : Y → W := fun p => ⟨π p.val,p.property⟩
  have cb : Continuous b := (continuous_quotient_mk'.comp continuous_subtype_val).subtype_mk _
  have eq (p : Y) : π (s (b p)) = π p.val := hs _
  have same (p : Y) : B.proj (s (b p)) = B.proj p.val := congrArg (proj B H) (eq p)
  obtain ⟨g,hg⟩ := Associated.division B (s ∘ b) Subtype.val
    (s.continuous.comp cb) continuous_subtype_val same
  have mem (p : Y) : g p ∈ H := by
    obtain ⟨h,e⟩ := Quotient.exact (eq p)
    exact ((API.uniqueAction B _ _ (same p)).unique (hg p) e).symm ▸ h.property
  let k : Y → H := fun p => ⟨g p,mem p⟩
  have unique (p : Y) (h : H) (e : B.action.act (s (b p)) h.val = p.val) : k p = h :=
    Subtype.ext ((API.uniqueAction B _ _ (same p)).unique (hg p) e)
  let inv : W × H → Y := fun z => ⟨B.action.act (s z.1) z.2.val,by
    change π ((restrictAction B H).act (s z.1) z.2) ∈ W
    rw [orbitAct,hs]
    exact z.1.property⟩
  have bi (z : W × H) : b (inv z) = z.1 :=
    Subtype.ext ((orbitAct B H _ _).trans (hs _))
  let T : Y ≃ₜ W × H :=
    { toFun := fun p => (b p,k p)
      invFun := inv
      left_inv := fun p => Subtype.ext (hg p)
      right_inv := fun z => Prod.ext (bi z) (unique _ _ (by rw [bi]))
      continuous_toFun := cb.prodMk (g.continuous.subtype_mk _)
      continuous_invFun := (B.continuous_action.comp ((s.continuous.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _ }
  refine ⟨⟨W,ho,T,fun _ => rfl,?_⟩,rfl⟩
  intro p h hm
  let q : Y := ⟨(restrictAction B H).act p.val h,hm⟩
  have bq : b q = b p := Subtype.ext (orbitAct B H _ _)
  apply unique q (k p * h)
  rw [bq,Subgroup.coe_mul,← B.action.act_mul]
  exact congrArg (fun x => B.action.act x h.val) (hg p)

variable (R : ContinuousRepresentation G (G ⧸ H))
  (e : Space B H ≃ₜ AssociatedTotal B R.rep)
  (he : ∀ z, associatedProj B R.rep (e z) = proj B H z)

private def patchEquiv (c : PrincipalChart B.proj B.action)
    (h : ∀ z, associatedProj B R.rep (e z) = proj B H z) :
    (proj B H ⁻¹' c.baseSet) ≃ₜ (c.baseSet × (G ⧸ H)) :=
  (e.sets (t := associatedProj B R.rep ⁻¹' c.baseSet) (by
    ext z
    simp only [mem_preimage,h])).trans (associatedChart B R c)

include he in
private theorem ordinary (hn : NumerablePrincipal B) :
    ∃ A : OrdinaryBundle (G ⧸ H) X (Space B H), A.proj = proj B H ∧ NumerableBundle A := by
  have cp : Continuous (proj B H) := B.continuous_proj.quotient_lift _
  let chart (c : PrincipalChart B.proj B.action) : LocalChart (proj B H) (G ⧸ H) :=
    { baseSet := c.baseSet
      isOpen_baseSet := c.isOpen_baseSet
      trivialization := patchEquiv B H R e c he
      over_base := by
        intro p
        let z : associatedProj B R.rep ⁻¹' c.baseSet := ⟨e p.val,by
          rw [mem_preimage,he]; exact p.property⟩
        suffices ((associatedChart B R c) z).1.val = associatedProj B R.rep z.val from
          this.trans (he _)
        generalize z = w
        obtain ⟨v,rfl⟩ := (associatedChart B R c).symm.surjective w
        rw [Homeomorph.apply_symm_apply]
        exact (c.section_proj _).symm }
  let A : OrdinaryBundle (G ⧸ H) X (Space B H) :=
    ⟨proj B H,cp,fun _ => PUnit.unit,fun _ => univ,by intros; exact Subsingleton.elim _ _,by
      intro x
      obtain ⟨c,_,h⟩ := B.covers x
      exact ⟨chart c,trivial,h⟩⟩
  obtain ⟨ι,U,n,c⟩ := hn
  refine ⟨A,rfl,ι,U,n,fun i => ?_⟩
  obtain ⟨d,hd⟩ := c i
  exact ⟨PUnit.unit,chart d,hd,fun _ _ => rfl⟩

private theorem separated {F Y : Type u} [TopologicalSpace F] [TopologicalSpace Y]
    [T2Space X] [T2Space F] (A : OrdinaryBundle F X Y) : T2Space Y := by
  apply t2Space_iff_disjoint_nhds.mpr
  intro x y hn
  by_contra h
  have eq : A.proj x = A.proj y := Classical.byContradiction fun ne =>
    h (A.continuous_proj.continuousAt.tendsto.disjoint (disjoint_nhds_nhds.mpr ne)
      A.continuous_proj.continuousAt.tendsto)
  obtain ⟨c,_,hx⟩ := A.covers (A.proj x)
  have hy : A.proj y ∈ c.baseSet := eq ▸ hx
  exact hn (congrArg Subtype.val (c.trivialization.injective
    (EG.local_eq (c.isOpen_baseSet.preimage A.continuous_proj)
      c.trivialization.continuous ⟨x,hx⟩ ⟨y,hy⟩ h)))

/-- Multiply a partition on the base by partitions on the open patches. -/
private theorem refineCover {Y : Type u} [TopologicalSpace Y] {ι κ : Type u}
    (U : ι → Set Y) (V : ∀ i, κ → Set (U i))
    (h : NumerableCover U) (k : ∀ i, NumerableCover (V i)) :
    NumerableCover (fun a : Σ _ : ι, κ => Subtype.val '' V a.1 a.2) := by
  obtain ⟨o,c,ρ,hρ⟩ := h
  choose part hpart using fun i => (k i).2.2
  obtain ⟨weights,hweights,_⟩ := chartPartition ρ o hρ V part hpart
  refine ⟨fun a => (o _).isOpenMap_subtype_val _ ((k _).1 _),?_,weights,hweights⟩
  intro y
  obtain ⟨i,hi⟩ := c y
  obtain ⟨j,hj⟩ := (k i).2.1 ⟨y,hi⟩
  exact ⟨⟨i,j⟩,⟨y,hi⟩,hj,rfl⟩

variable (D : PrincipalBundle H (G ⧸ H) G)
  (hd : D.proj = QuotientGroup.mk)
  (hr : ∀ g v, R.rep g v = g • v)
  (heqMk : ∀ p, e (Quotient.mk (orbits B H) p) = associatedMk B R.rep p (QuotientGroup.mk 1))

include hd hr he heqMk in
private theorem productChart (c : PrincipalChart B.proj B.action)
    (d : PrincipalChart D.proj D.action) :
    let T := patchEquiv B H R e c he
    let V := (fun z => (T z).2) ⁻¹' d.baseSet
    let W := Subtype.val '' V
    IsOpen W → ∃ a : PrincipalChart (π) (restrictAction B H), a.baseSet = W := by
  intro T V W ho
  have sub (y : W) : y.val ∈ proj B H ⁻¹' c.baseSet := by
    obtain ⟨w,_,hw⟩ := y.property
    exact hw ▸ w.property
  let i : W → (proj B H ⁻¹' c.baseSet) := fun y => ⟨y.val,sub y⟩
  have ci : Continuous i := continuous_subtype_val.subtype_mk _
  have mem (y : W) : (T (i y)).2 ∈ d.baseSet := by
    obtain ⟨w,hw,h⟩ := y.property
    have eq : i y = w := Subtype.ext h.symm
    rw [eq]
    exact hw
  let v : W → d.baseSet := fun y => ⟨_,mem y⟩
  have cv : Continuous v := (T.continuous.comp ci).snd.subtype_mk _
  have cc : Continuous (fun y => c.section (T (i y)).1) :=
    continuous_subtype_val.comp (c.trivialization.symm.continuous.comp
      ((T.continuous.comp ci).fst.prodMk continuous_const))
  have cd : Continuous (fun y => d.section (v y)) :=
    continuous_subtype_val.comp (d.trivialization.symm.continuous.comp
      (cv.prodMk continuous_const))
  refine liftChart B H W ho
    ⟨fun y => B.action.act (c.section (T (i y)).1) (d.section (v y)),
      B.continuous_action.comp (cc.prodMk cd)⟩ ?_
  intro y
  apply e.injective
  rw [heqMk]
  have ev : R.rep (d.section (v y)) (QuotientGroup.mk 1) = (T (i y)).2 := by
    rw [hr]
    change QuotientGroup.mk (d.section (v y) * 1) = _
    rw [mul_one,← hd,d.section_proj]
  refine (Associated.coordinates B R c (T (i y)).1 (d.section (v y))
    (QuotientGroup.mk 1)).symm.trans ?_
  rw [ev]
  exact congrArg Subtype.val ((associatedChart B R c).symm_apply_apply
    ⟨e y.val,by rw [mem_preimage,he]; exact sub y⟩)

include hd hr he heqMk in
private theorem principal (hn : NumerablePrincipal B) (dn : NumerablePrincipal D) :
    ∃ A : PrincipalBundle H (Space B H) P, A.proj = π ∧
      (∀ p h, A.action.act p h = B.action.act p h.val) ∧ NumerablePrincipal A := by
  obtain ⟨ι,U,nu,cu⟩ := hn
  obtain ⟨κ,Z,nz,dz⟩ := dn
  choose c hc using cu
  choose d hd' using dz
  have nc : NumerableCover (fun i => (c i).baseSet) := by simp_rw [hc]; exact nu
  have nd : NumerableCover (fun j => (d j).baseSet) := by simp_rw [hd']; exact nz
  let Y := fun i => proj B H ⁻¹' (c i).baseSet
  let T := fun i => patchEquiv B H R e (c i) he
  let V := fun i j => (fun z => (T i z).2) ⁻¹' (d j).baseSet
  have n := refineCover Y V (pullNumerable nc (proj B H) (B.continuous_proj.quotient_lift _))
    (fun i => pullNumerable nd _ (T i).continuous.snd)
  have charts (a : Σ _ : ι, κ) : ∃ t : PrincipalChart (π) (restrictAction B H),
      t.baseSet = Subtype.val '' V a.1 a.2 :=
    productChart B H R e he D hd hr heqMk (c a.1) (d a.2) (n.1 a)
  refine ⟨⟨D.group_topology,π,continuous_quotient_mk',restrictAction B H,?_,
    orbitAct B H,univ,?_⟩,rfl,fun _ _ => rfl,_,_,n,charts⟩
  · exact B.continuous_action.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))
  · intro z
    obtain ⟨a,ha⟩ := n.2.1 z
    obtain ⟨t,ht⟩ := charts a
    exact ⟨t,trivial,ht.symm ▸ ha⟩
end

private theorem cosetNumerable {K Y Q : Type u} [Group K] [TopologicalSpace K]
    [TopologicalSpace Y] [TopologicalSpace Q] [T2Space Y] [ParacompactSpace Y]
    (D : PrincipalBundle K Y Q) : NumerablePrincipal D := by
  choose c _ hc using D.covers
  exact ⟨Y,fun y => (c y).baseSet,paracompactNumerable _ (fun y => (c y).isOpen_baseSet)
    (fun y => ⟨y,hc y⟩),fun y => ⟨c y,rfl⟩⟩

open SmoothManifolds.ModelData

/-- Numerability for the two stages of the Milnor quotient by a closed subgroup. -/
theorem geometry : geometryType.{u} := by
  intro n G _ _ S L H hH U _ _ hn
  let := U.group_topology
  have ht := (BLieAtlas.fromGenome (ContinuousLinearEquiv.refl ℝ (Euclidean n)) S L).1
  have hb := BG.hausdorff (G := G)
  obtain ⟨qT,qC,⟨D,hd,_⟩,M,_,d,_⟩ := BCoset.cosetBundle S L H hH
  have lc := ChartedSpace.locallyCompactSpace M (G ⧸ H)
  obtain ⟨⟨R,e,hr,hm,he⟩,_⟩ := reduction S L U H hH
  obtain ⟨A,ha,na⟩ := ordinary U H R e he hn
  exact ⟨separated A,⟨A,ha,na⟩,principal U H R e he D hd hr hm hn (cosetNumerable D)⟩

end JointTopology.Bundles.BHModel
