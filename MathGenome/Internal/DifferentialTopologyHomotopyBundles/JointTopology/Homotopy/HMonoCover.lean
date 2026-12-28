import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCGMaps
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HMonoCover
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BPrincipal
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCellCover

noncomputable section
universe u
namespace JointTopology.Homotopy.HMonoCover
open P202.Cellular P202Specs.Topology SubgroupCover HCover.Spec
open Specs.Geo0702.Core.Principal Bundles Topology P202.Topology
open Spec Set
variable {X Y G : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [Group G] [TopologicalSpace G] [DiscreteTopology G] {b : X} {c : Y}

theorem cov (B : Marked G b) : IsCoveringMap B.bundle.proj := by
  intro x
  obtain ⟨i,_,hi⟩ := B.bundle.covers x
  exact IsEvenlyCovered.to_isEvenlyCovered_preimage (I := G)
    ⟨inferInstance,i.baseSet,hi,i.isOpen_baseSet,i.isOpen_baseSet.preimage
      B.bundle.continuous_proj,i.trivialization,i.over_base⟩

omit [DiscreteTopology G] in
theorem free (B : Marked G b) (x : B.total) :
    Function.Injective (B.bundle.action.act x) := by
  intro g h e
  exact (API.uniqueAction B.bundle x _ (B.bundle.proj_act x h).symm).unique e rfl

theorem naturality : Spec.naturality.{u} := by
  intro X Y G _ _ _ _ _ b c B D ρ σ h k f F e
  ext a
  obtain ⟨a,rfl⟩ := loopClass_surjective a
  rw [MonoidHom.comp_apply, inducedFormula]
  obtain ⟨l,hl,pl,el⟩ := h a
  obtain ⟨m,hm,pm,em⟩ := k ((a.map f.map.continuous).cast f.point.symm f.point.symm)
  have H := (cov D).eq_of_comp_eq (F.toFun.continuous.comp l.continuous) m.continuous
    (funext fun t => (F.over_base _).trans ((congrArg f.map (pl t)).trans (pm t).symm))
    0 (by simp [hl,e,hm])
  have he := congrFun H 1
  simp only [Function.comp_apply,el,F.equivariant,e,em] at he
  exact inv_injective (free D _ he)

structure Lift (B : Marked G b) where
  f : C(Total b,B.total)
  start : f (basepoint ⊥) = B.mark
  over : ∀ x, B.bundle.proj (f x) = endpoint ⊥ x

variable [CWStructure X] [ConnectedSpace X]

theorem getLift (B : Marked G b) : Nonempty (Lift B) := by
  obtain ⟨hl,hp,hs⟩ := HCellCover.localConditions X
  obtain ⟨hu,hsc,_⟩ := HCover.universalCover.{u,u} X hs b
  have := CoveringClassification.connectedCoverLocallyPathConnected _ _ _ hu
  obtain ⟨f,⟨e,h⟩,_⟩ := (cov B).existsUnique_continuousMap_lifts
    (A := Total b) ⟨endpoint ⊥,(covering_to_library hu).continuous⟩ (basepoint ⊥) B.mark B.point
  exact ⟨f,e,congrFun h⟩

omit [DiscreteTopology G] in
theorem Lift.path {B : Marked G b} (L : Lift B) {z : X} (a : Path b z) :
    ∃ l : C(unitInterval,B.total), l 0 = B.mark ∧
      (∀ t, B.bundle.proj (l t) = a t) ∧ l 1 = L.f (SubgroupCover.mk ⊥ a) := by
  obtain ⟨hl,_,hs⟩ := HCellCover.localConditions X
  obtain ⟨hc,h0,h1,hp⟩ := SubgroupCoverConstruction.prefixLift X hs b z ⊥ a
  exact ⟨L.f.comp ⟨_,hc⟩,(congrArg L.f h0).trans L.start,
    fun t => (L.over _).trans (hp t),congrArg L.f h1⟩

omit [CWStructure X] [ConnectedSpace X] in
theorem baseLoop (a : Path b b) :
    prepend (loopClass a) (basepoint ⊥) = SubgroupCover.mk ⊥ a := by
  change prepend _ (mkClass ⊥ (Path.Homotopic.Quotient.refl b)) = _
  rw [HCover.prependClass]
  exact congrArg (mkClass ⊥) (Path.Homotopic.Quotient.trans_refl _)

theorem Lift.transport {B : Marked G b} (L : Lift B) (a : Pi1 X b) (g : G)
    (h : L.f (prepend a (basepoint ⊥)) = B.bundle.action.act B.mark g) (x : Total b) :
    L.f (prepend a x) = B.bundle.action.act (L.f x) g := by
  obtain ⟨hl,hp,hs⟩ := HCellCover.localConditions X
  have := (HCover.universalCover.{u,u} X hs b).2.1
  exact congrFun ((cov B).eq_of_comp_eq (L.f.continuous.comp (HCover.continuous_prepend a))
    (B.bundle.continuous_action.comp (L.f.continuous.prodMk (continuous_const (y := g))))
    (funext fun y => (L.over _).trans ((B.bundle.proj_act _ g).trans (L.over y)).symm)
    (basepoint ⊥) (by simpa only [Function.comp_apply,L.start] using h)) x

theorem existsRep (B : Marked G b) : ∃ ρ, Represents B ρ := by
  obtain ⟨L⟩ := getLift B
  have H (a : Pi1 X b) := (API.uniqueAction B.bundle B.mark (L.f (prepend a (basepoint ⊥)))
    (B.point.trans (L.over (prepend a (basepoint ⊥))).symm)).exists
  choose r hr using H
  have one : r 1 = 1 := free B _ (by rw [hr,HCover.action.1,L.start,B.bundle.action.act_one])
  have mul (a d : Pi1 X b) : r (a*d) = r d * r a := by
    apply free B B.mark
    rw [hr,HCover.action.2.1,L.transport a _ (hr a).symm,← hr,B.bundle.action.act_mul]
  let ρ : Pi1 X b →* G := { toFun := fun a => (r a)⁻¹,
                             map_one' := by simp [one],
                             map_mul' := by intros; simp [mul] }
  refine ⟨ρ,fun a => ?_⟩
  obtain ⟨l,h,p,e⟩ := L.path a
  refine ⟨l,h,p,e.trans ?_⟩
  change _ = B.bundle.action.act B.mark ((r _)⁻¹)⁻¹
  rw [inv_inv,hr,baseLoop]

theorem Lift.rule {B : Marked G b} (L : Lift B) {ρ} (h : Represents B ρ)
    (a : Pi1 X b) (x : Total b) :
    L.f (prepend a x) = B.bundle.action.act (L.f x) (ρ a)⁻¹ := by
  apply L.transport
  obtain ⟨a,rfl⟩ := loopClass_surjective a
  obtain ⟨l,hl,pl,el⟩ := L.path a
  obtain ⟨m,hm,pm,em⟩ := h a
  rw [baseLoop,← el,← em]
  exact congrFun ((cov B).eq_of_comp_eq l.continuous m.continuous
    (funext fun t => (pl t).trans (pm t).symm) 0 (hl.trans hm.symm)) 1

section Orbit
variable (ρ : Pi1 X b →* G)

def orbit : Setoid (Total b × G) where
  r x y := ∃ a : Pi1 X b, y = (prepend a x.1, ρ a * x.2)
  iseqv := by
    constructor
    · intro x
      refine ⟨1,?_⟩
      rw [HCover.action.1,map_one,one_mul]
    · rintro x _ ⟨a,rfl⟩
      refine ⟨a⁻¹,?_⟩
      dsimp
      rw [← HCover.action.2.1,inv_mul_cancel,HCover.action.1,map_inv,inv_mul_cancel_left]
    · rintro x _ _ ⟨a,rfl⟩ ⟨d,rfl⟩
      refine ⟨d*a,?_⟩
      dsimp
      rw [HCover.action.2.1,map_mul,mul_assoc]

abbrev Space := Quotient (orbit ρ)
def qmap : Total b × G → Space ρ := Quotient.mk _
omit [TopologicalSpace G] [DiscreteTopology G] [CWStructure X] [ConnectedSpace X] in
theorem qeq (x y : Total b × G) : qmap ρ x = qmap ρ y ↔
    ∃ a : Pi1 X b, y = (prepend a x.1, ρ a * x.2) :=
  ⟨Quotient.exact,fun h => Quotient.sound (s := orbit ρ) h⟩

omit [DiscreteTopology G] [CWStructure X] [ConnectedSpace X] in
theorem quotientMap : IsQuotientMap (qmap ρ) := isQuotientMap_quotient_mk'

omit [CWStructure X] [ConnectedSpace X] in
theorem openQ : IsOpenMap (qmap ρ) := by
  intro U hU
  apply (quotientMap ρ).isOpen_preimage.mp
  let T (a : Pi1 X b) (x : Total b × G) := (prepend a x.1,ρ a * x.2)
  have e : qmap ρ ⁻¹' (qmap ρ '' U) = ⋃ a, T a ⁻¹' U := by
    ext x
    simp only [mem_preimage,mem_image,mem_iUnion]
    constructor
    · rintro ⟨y,hy,h⟩
      obtain ⟨a,rfl⟩ := (qeq ρ x y).mp h.symm
      exact ⟨a,hy⟩
    · rintro ⟨a,ha⟩
      exact ⟨_,ha,((qeq ρ _ _).mpr ⟨a,rfl⟩).symm⟩
  rw [e]
  exact isOpen_iUnion fun a => hU.preimage (((HCover.continuous_prepend a).comp
    continuous_fst).prodMk ((continuous_of_discreteTopology (f := fun g => ρ a * g)).comp
      continuous_snd))

def proj : Space ρ → X := Quotient.lift (fun x => endpoint ⊥ x.1) (by
  rintro x _ ⟨a,rfl⟩
  rfl)

def act (h : G) : Space ρ → Space ρ :=
  Quotient.lift (fun x => qmap ρ (x.1,x.2*h)) (by
    rintro x _ ⟨a,rfl⟩
    apply (qeq ρ _ _).mpr
    exact ⟨a,Prod.ext rfl (mul_assoc _ _ _)⟩)

def action : RightAction G (Space ρ) where
  act x h := act ρ h x
  act_one := by
    rintro ⟨x⟩
    exact congrArg (qmap ρ) (Prod.ext rfl (mul_one _))
  act_mul := by
    rintro ⟨x⟩ g h
    exact congrArg (qmap ρ) (Prod.ext rfl (mul_assoc _ _ _))

theorem chartAt (x : X) :
    ∃ i : PrincipalChart (proj ρ) (action ρ), x ∈ i.baseSet := by
  have hp := (HCellCover.deckOrbit b).1
  have hl := (covering_to_library hp).isLocalHomeomorph
  obtain ⟨y,rfl⟩ := hp.1 x
  let e := hl.localInverseAt y
  let U := e.source
  let s : U → Total b := fun z => e z
  have hs : Continuous s := continuousOn_iff_continuous_domRestrict.mp e.continuousOn
  have ps (z : U) : endpoint ⊥ (s z) = z.val := hl.apply_localInverseAt_of_mem z.property
  have os : IsOpenMap s := (hl.isOpenEmbedding_of_comp
    (show IsOpenEmbedding (endpoint ⊥ ∘ s) by
      rw [show endpoint ⊥ ∘ s = Subtype.val from funext ps]
      exact e.open_source.isOpenEmbedding_subtypeVal) hs).isOpenMap
  let f : U × G → ↥(proj ρ ⁻¹' U) := fun z =>
    ⟨qmap ρ (s z.1,z.2),show endpoint ⊥ (s z.1) ∈ U by rw [ps]; exact z.1.property⟩
  have pf (z : U × G) : proj ρ (f z).val = z.1 := ps _
  have inj : Function.Injective f := by
    rintro ⟨z,g⟩ ⟨w,h⟩ H
    have ez : z = w := Subtype.ext ((pf (z,g)).symm.trans
      ((congrArg (fun v : ↥(proj ρ ⁻¹' U) => proj ρ v.val) H).trans (pf (w,h))))
    subst w
    obtain ⟨a,ha⟩ := (qeq ρ (s z,g) (s z,h)).mp (congrArg Subtype.val H)
    have ea : a = 1 := (HCover.simplyTransitive (s z) (s z) rfl).unique
      (congrArg Prod.fst ha.symm) (HCover.action.1 _)
    have eh : h = ρ a * g := congrArg Prod.snd ha
    rw [ea,map_one,one_mul] at eh
    rw [eh]
  have sur : Function.Surjective f := by
    rintro ⟨⟨⟨t,g⟩⟩,ht⟩
    let z : U := ⟨endpoint ⊥ t,ht⟩
    obtain ⟨a,ha,_⟩ := HCover.simplyTransitive (s z) t (ps z)
    refine ⟨(z,(ρ a)⁻¹*g),Subtype.ext ((qeq ρ (s z,_) (t,g)).mpr ⟨a,?_⟩)⟩
    exact Prod.ext ha.symm (mul_inv_cancel_left _ _).symm
  have cf : Continuous f := ((quotientMap ρ).continuous.comp
    ((hs.comp continuous_fst).prodMk continuous_snd)).subtype_mk _
  have of' : IsOpenMap f :=
    ((openQ ρ).comp (os.prodMap IsOpenMap.id)).subtype_mk _
  let H := (Equiv.ofBijective f ⟨inj,sur⟩).toHomeomorphOfContinuousOpen cf of'
  refine ⟨⟨U,e.open_source,H.symm,?_,?_⟩,hl.apply_self_mem_localInverseAt_source⟩
  · intro v
    obtain ⟨z,rfl⟩ := H.surjective v
    rw [H.symm_apply_apply]
    exact (pf z).symm
  · intro v g h
    obtain ⟨z,rfl⟩ := H.surjective v
    change (H.symm (H (z.1,z.2*g))).2 = _
    rw [H.symm_apply_apply,H.symm_apply_apply]

theorem modelExists : ∃ (B : Marked G b) (q : Total b × G → B.total), Model ρ B q := by
  have cp : Continuous (proj ρ) := (quotientMap ρ).continuous_iff.mpr
    ((covering_to_library (HCellCover.deckOrbit b).1).continuous.comp continuous_fst)
  have ca : Continuous (fun z : Space ρ × G => (action ρ).act z.1 z.2) := by
    apply continuous_prod_of_discrete_right.mpr
    intro h
    apply (quotientMap ρ).continuous_iff.mpr
    exact (quotientMap ρ).continuous.comp (continuous_fst.prodMk
      ((continuous_of_discreteTopology (f := fun g => g*h)).comp continuous_snd))
  let B : PrincipalBundle G X (Space ρ) :=
    ⟨inferInstance,proj ρ,cp,action ρ,ca,by rintro ⟨x⟩ g; rfl,
      univ,fun x => by obtain ⟨i,h⟩ := chartAt ρ x; exact ⟨i,trivial,h⟩⟩
  exact ⟨⟨⟨Space ρ,B⟩,qmap ρ (basepoint ⊥,1),rfl⟩,qmap ρ,quotientMap ρ,
    qeq ρ,fun _ _ => rfl,fun _ _ _ => rfl,rfl⟩

end Orbit

variable {B D : Marked G b} {ρ σ : Pi1 X b →* G} {q : Total b × G → B.total}

omit [DiscreteTopology G] in
theorem modelRep (m : Model ρ B q) : Represents B ρ := by
  obtain ⟨hq,eq,p,r,e⟩ := m
  let L : Lift B := ⟨⟨fun x => q (x,1),hq.continuous.comp
    (continuous_id.prodMk continuous_const)⟩,e,fun x => p x 1⟩
  intro a
  obtain ⟨l,h,u,v⟩ := L.path a
  refine ⟨l,h,u,v.trans ?_⟩
  change q (SubgroupCover.mk ⊥ a,1) = _
  rw [← e,r,one_mul]
  apply Eq.symm
  exact (eq _ _).mpr ⟨loopClass a,Prod.ext (baseLoop a).symm (mul_inv_cancel _).symm⟩

omit [CWStructure X] [ConnectedSpace X] in
theorem isoOfMap (F : C(B.total,D.total)) (p : ∀ x, D.bundle.proj (F x) = B.bundle.proj x)
    (r : ∀ x g, F (B.bundle.action.act x g) = D.bundle.action.act (F x) g) :
    ∃ i : PrincipalIso B.bundle D.bundle, ∀ x, i.toHomeomorph x = F x := by
  have inj : Function.Injective F := by
    intro x y e
    obtain ⟨g,h,_⟩ := API.uniqueAction B.bundle x y
      ((p x).symm.trans ((congrArg D.bundle.proj e).trans (p y)))
    have hg : g = 1 := free D (F x) (by rw [← r,h,← e,D.bundle.action.act_one])
    rw [hg,B.bundle.action.act_one] at h
    exact h
  have sur : Function.Surjective F := by
    intro y
    obtain ⟨i,_,hi⟩ := B.bundle.covers (D.bundle.proj y)
    let x := i.section ⟨_,hi⟩
    obtain ⟨g,h,_⟩ := API.uniqueAction D.bundle (F x) y ((p x).trans (i.section_proj _))
    exact ⟨_,(r x g).trans h⟩
  have hl : IsLocalHomeomorph (D.bundle.proj ∘ F) := by
    rw [show D.bundle.proj ∘ F = B.bundle.proj from funext p]
    exact (cov B).isLocalHomeomorph
  exact ⟨⟨(hl.of_comp (cov D).isLocalHomeomorph F.continuous).toHomeomorphOfBijective
    ⟨inj,sur⟩,p,r⟩,fun _ => rfl⟩

theorem realization : Spec.realization.{u} := by
  intro X G _ _ _ _ _ _ b ρ
  obtain ⟨B,q,m⟩ := modelExists ρ
  refine ⟨B,q,m,modelRep m,?_⟩
  intro D h
  obtain ⟨L⟩ := getLift D
  obtain ⟨hq,eq,p,r,e⟩ := m
  let A : C(Total b × G,D.total) :=
    ⟨fun z => D.bundle.action.act (L.f z.1) z.2,
      D.bundle.continuous_action.comp
        ((L.f.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  have fac : Function.FactorsThrough A q := by
    intro x y H
    obtain ⟨a,rfl⟩ := (eq x y).mp H
    change D.bundle.action.act (L.f x.1) x.2 =
      D.bundle.action.act (L.f (prepend a x.1)) (ρ a * x.2)
    rw [L.rule h,D.bundle.action.act_mul,inv_mul_cancel_left]
  let Q : C(Total b × G,B.total) := ⟨q,hq.continuous⟩
  let F := IsQuotientMap.lift (f := Q) hq A fac
  have H (x : Total b) (g : G) : F (q (x,g)) = D.bundle.action.act (L.f x) g :=
    DFunLike.congr_fun (IsQuotientMap.lift_comp (f := Q) hq A fac) (x,g)
  have P (y) : D.bundle.proj (F y) = B.bundle.proj y := by
    obtain ⟨⟨x,g⟩,rfl⟩ := hq.surjective y
    rw [H,D.bundle.proj_act,L.over,p]
  have R (y) (g) : F (B.bundle.action.act y g) = D.bundle.action.act (F y) g := by
    obtain ⟨⟨x,k⟩,rfl⟩ := hq.surjective y
    rw [r,H,H,D.bundle.action.act_mul]
  obtain ⟨i,hi⟩ := isoOfMap (B := B) (D := D) F P R
  refine ⟨i,by rw [hi,← e,H,L.start,D.bundle.action.act_one],?_⟩
  intro z a g l hl pl
  obtain ⟨t,ht,pt,et⟩ := L.path a
  have ht' : t 1 = l 1 := congrFun ((cov D).eq_of_comp_eq t.continuous l.continuous
    (funext fun s => (pt s).trans (pl s).symm) 0 (ht.trans hl.symm)) 1
  rw [hi,H,← et,ht']

omit [CWStructure X] [ConnectedSpace X] in
theorem sameRep (h : Represents B ρ) (k : Represents D σ) (e : Same B D) : ρ = σ := by
  obtain ⟨i,hi⟩ := e
  have H := naturality B D ρ σ h k (.id b)
    ⟨⟨i.toHomeomorph,i.toHomeomorph.continuous⟩,i.over_base,i.equivariant⟩ hi
  rw [P202.Topology.induced_id,MonoidHom.comp_id] at H
  exact H

omit [CWStructure X] [ConnectedSpace X] in
theorem changeMark (h : Represents B ρ) (g : G) (k : Represents (move B g) σ)
    (a : Pi1 X b) : σ a = g⁻¹ * ρ a * g := by
  obtain ⟨a,rfl⟩ := loopClass_surjective a
  obtain ⟨l,hl,pl,el⟩ := h a
  obtain ⟨m,hm,pm,em⟩ := k a
  let t : C(unitInterval,B.total) := ⟨fun s => B.bundle.action.act (l s) g,
    B.bundle.continuous_action.comp (l.continuous.prodMk continuous_const)⟩
  have H : t 1 = m 1 := congrFun ((cov B).eq_of_comp_eq t.continuous m.continuous
    (funext fun s => (B.bundle.proj_act _ _).trans ((pl s).trans (pm s).symm))
    0 ((congrArg (fun x => B.bundle.action.act x g) hl).trans hm.symm)) 1
  rw [em] at H
  change B.bundle.action.act (l 1) g =
    B.bundle.action.act (B.bundle.action.act B.mark g) (σ (loopClass a))⁻¹ at H
  rw [el,B.bundle.action.act_mul,B.bundle.action.act_mul] at H
  have he := free B _ H
  apply inv_injective
  rw [mul_inv_rev,mul_inv_rev,inv_inv,he,inv_mul_cancel_left]

theorem classification : Spec.classification.{u} := by
  intro X G _ _ _ _ _ _ b
  refine ⟨?_,?_,fun _ _ _ h g k => changeMark h g k⟩
  · intro B
    obtain ⟨ρ,h⟩ := existsRep B
    exact ⟨ρ,h,fun _ k => sameRep k h ⟨⟨Homeomorph.refl _,fun _ => rfl,fun _ _ => rfl⟩,rfl⟩⟩
  intro B D ρ σ h k
  refine ⟨sameRep h k,?_⟩
  rintro rfl
  obtain ⟨A,q,_,_,H⟩ := realization ρ
  obtain ⟨i,hi,_⟩ := H B h
  obtain ⟨j,hj,_⟩ := H D k
  refine ⟨⟨i.toHomeomorph.symm.trans j.toHomeomorph,?_,?_⟩,?_⟩
  · intro x
    obtain ⟨x,rfl⟩ := i.toHomeomorph.surjective x
    rw [Homeomorph.trans_apply,Homeomorph.symm_apply_apply,j.over_base,i.over_base]
  · intro x g
    obtain ⟨x,rfl⟩ := i.toHomeomorph.surjective x
    rw [← i.equivariant,Homeomorph.trans_apply,Homeomorph.trans_apply,
      Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply,j.equivariant]
  · change j.toHomeomorph (i.toHomeomorph.symm B.mark) = D.mark
    rw [← hi,Homeomorph.symm_apply_apply,hj]

/- The ordinary cover and product topologies already satisfy the
compact generation convention, including for the quotient model. -/
omit [CWStructure X] [ConnectedSpace X] in
theorem generatedCW (Z : Type u) [TopologicalSpace Z] [CWStructure Z] :
    CompactlyGeneratedSpace Z := by
  have : T2Space Z := CWStructure.hausdorff
  apply compactlyGeneratedSpace_of_isClosed_of_t2
  intro S h
  apply (CWStructure.weak_topology S).mpr
  intro n c
  let f := characteristic Z n c
  have H := (h (range f) (isCompact_range f.continuous)).preimage f.continuous
  rwa [preimage_inter,preimage_range,inter_univ] at H

omit [ConnectedSpace X] in
theorem generatedCover {E : Type u} [TopologicalSpace E] (p : E → X) (h : Covering p) :
    CompactlyGeneratedSpace E := by
  obtain ⟨_,s,_,_⟩ := HCellCover.liftedStructure p h
  exact generatedCW E

theorem generatedProducts (B : Marked G b) :
    CompactlyGeneratedSpace (Total b × G) ∧ CompactlyGeneratedSpace B.total ∧
      CompactlyGeneratedSpace (B.total × G) := by
  have hu : CompactlyGeneratedSpace (Total b) := generatedCover _ (HCellCover.deckOrbit b).1
  have hb : CompactlyGeneratedSpace B.total := by
    apply generatedCover B.bundle.proj
    apply (coveringBridge _ _ _).mpr
    refine ⟨cov B,fun x => ?_⟩
    obtain ⟨i,_,hi⟩ := B.bundle.covers x
    exact ⟨_,i.section_proj ⟨x,hi⟩⟩
  exact ⟨HCGMaps.generatedProduct _ _,hb,HCGMaps.generatedProduct _ _⟩

end JointTopology.Homotopy.HMonoCover
