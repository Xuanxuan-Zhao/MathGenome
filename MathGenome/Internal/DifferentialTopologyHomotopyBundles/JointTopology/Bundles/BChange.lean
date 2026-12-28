import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BChange
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BAssociated
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BNumerable
noncomputable section
namespace JointTopology.Bundles.Change
open Specs.Geo0702.Core.Principal Set
universe u
variable {G H K X Y P Q : Type u} [Group G] [Group H] [Group K]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P] [TopologicalSpace Q]

variable (B : PrincipalBundle G X P) (φ : G →* H)

def right : RightAction H (Total B φ) where
  act := Quotient.lift (fun z : P × H => fun k => mk B φ z.1 (z.2*k)) (by
    rintro ⟨p,h⟩ ⟨q,j⟩ ⟨g,hp,hj⟩
    change j = φ g⁻¹ * h at hj
    funext k
    exact Quotient.sound ⟨g,hp,show j*k = φ g⁻¹*(h*k) by rw [hj,mul_assoc]⟩)
  act_one := by
    rintro ⟨p,h⟩
    change mk B φ p (h*1) = _
    rw [mul_one]; rfl
  act_mul := by
    rintro ⟨p,h⟩ k l
    change mk B φ p (h*k*l) = mk B φ p (h*(k*l))
    rw [mul_assoc]

variable [IsTopologicalGroup H] (hφ : Continuous φ)
include hφ in
def repOf : ContinuousRepresentation G H :=
  ⟨left φ, (hφ.comp continuous_fst).mul continuous_snd⟩

def inducedChart (hφ : Continuous φ) (c : PrincipalChart B.proj B.action) :
    PrincipalChart (associatedProj B (left φ)) (right B φ) where
  baseSet := c.baseSet
  isOpen_baseSet := c.isOpen_baseSet
  trivialization := associatedChart B (repOf φ hφ) c
  over_base := by
    intro p
    obtain ⟨z,rfl⟩ := (associatedChart B (repOf φ hφ) c).symm.surjective p
    exact (congrArg (fun w : c.baseSet × H => w.1.val)
      ((associatedChart B (repOf φ hφ) c).apply_symm_apply z)).trans (c.section_proj z.1).symm
  equivariant := by
    intro p k
    let e := associatedChart B (repOf φ hφ) c
    obtain ⟨z,rfl⟩ := e.symm.surjective p
    intro h
    have he : (⟨(right B φ).act (e.symm z).val k,h⟩ :
        associatedProj B (left φ) ⁻¹' c.baseSet) = e.symm (z.1,z.2*k) := Subtype.ext rfl
    change (e _).2 = (e (e.symm z)).2 * k
    rw [he,e.apply_symm_apply,e.apply_symm_apply]

theorem extension : Expected.extension.{u} := by
  intro G H X P _ _ _ _ _ _ _ B φ hφ
  let π := associatedProj B (left φ)
  let A := right B φ
  have hp : Continuous π := continuous_associatedProj _ _
  have ha : ∀ p k, π (A.act p k) = π p := by rintro ⟨p,h⟩ k; rfl
  have hc : Continuous (fun z : Total B φ × H => A.act z.1 z.2) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    obtain ⟨c,_,hz⟩ := B.covers (π z.1)
    let d := inducedChart B φ hφ c
    let U : Set (Total B φ × H) := (π ∘ Prod.fst) ⁻¹' c.baseSet
    have ho : IsOpen U := c.isOpen_baseSet.preimage (hp.comp continuous_fst)
    let t : U → d.baseSet × H := fun w => d.trivialization ⟨w.val.1,w.property⟩
    have ht : Continuous t := d.trivialization.continuous.comp
      (continuous_subtype_val.fst.subtype_mk _)
    suffices ContinuousOn (fun w : Total B φ × H => A.act w.1 w.2) U from
      (this z hz).continuousAt (ho.mem_nhds hz)
    rw [continuousOn_iff_continuous_domRestrict]
    have eq : U.domRestrict (fun w => A.act w.1 w.2) = fun w =>
        (d.trivialization.symm ((t w).1,(t w).2 * w.val.2)).val := by
      funext w
      have hw : π (A.act w.val.1 w.val.2) ∈ d.baseSet := by rw [ha]; exact w.property
      let v : π ⁻¹' d.baseSet := ⟨A.act w.val.1 w.val.2,hw⟩
      apply congrArg Subtype.val (show v = _ from d.trivialization.injective ?_)
      rw [Homeomorph.apply_symm_apply]
      exact Prod.ext (Subtype.ext ((d.over_base v).trans
        ((ha _ _).trans (d.over_base ⟨w.val.1,w.property⟩).symm)))
        (d.equivariant ⟨w.val.1,w.property⟩ _ hw)
    rw [eq]
    exact continuous_subtype_val.comp (d.trivialization.symm.continuous.comp
      (ht.fst.prodMk (ht.snd.mul continuous_subtype_val.snd)))
  let D : PrincipalBundle H X (Total B φ) :=
    ⟨inferInstance,π,hp,A,hc,ha,univ,by
      intro x
      obtain ⟨c,_,hx⟩ := B.covers x
      exact ⟨inducedChart B φ hφ c,mem_univ _,hx⟩⟩
  exact ⟨D,fun _ _ => rfl,fun _ _ _ => rfl,fun c => ⟨inducedChart B φ hφ c,rfl⟩⟩

omit [IsTopologicalGroup H] in
theorem descend (A : Extension B φ) (D : PrincipalBundle K X Q)
    (ψ : H →* K) (hψ : Continuous ψ) (a : C(P,Q))
    (ha : ∀ p, D.proj (a p) = B.proj p)
    (he : ∀ p g, a (B.action.act p g) = D.action.act (a p) (ψ (φ g))) :
    ∃ b : C(Total B φ,Q), (∀ z, D.proj (b z) = A.bundle.proj z) ∧
      (∀ z h, b (A.bundle.action.act z h) = D.action.act (b z) (ψ h)) ∧
      ∀ p h, b (mk B φ p h) = D.action.act (a p) (ψ h) := by
  let t (z : P × H) := D.action.act (a z.1) (ψ z.2)
  have ht : Continuous t := D.continuous_action.comp
    ((a.continuous.comp continuous_fst).prodMk (hψ.comp continuous_snd))
  have hr : ∀ x y, (associatedSetoid B (left φ)).r x y → t x = t y := by
    rintro ⟨p,h⟩ ⟨q,j⟩ ⟨g,hp,hj⟩
    change q = B.action.act p g at hp
    change j = φ g⁻¹ * h at hj
    change D.action.act (a p) (ψ h) = D.action.act (a q) (ψ j)
    rw [hp,hj,he,D.action.act_mul,map_mul,map_inv,map_inv,mul_inv_cancel_left]
  let b : C(Total B φ,Q) := ⟨Quotient.lift t hr, ht.quotient_lift _⟩
  refine ⟨b,?_,?_,fun _ _ => rfl⟩
  · rintro ⟨p,h⟩
    change D.proj (D.action.act (a p) (ψ h)) = A.bundle.proj (mk B φ p h)
    rw [D.proj_act,ha,A.proj]
  · rintro ⟨p,h⟩ k
    change b (A.bundle.action.act (mk B φ p h) k) = _
    rw [A.act]
    change D.action.act (a p) (ψ (h*k)) = D.action.act (D.action.act (a p) (ψ h)) (ψ k)
    rw [map_mul,D.action.act_mul]

omit [IsTopologicalGroup H] in
theorem compareIso (A : Extension B φ) (D : PrincipalBundle H X Q) (a : C(P,Q))
    (ha : ∀ p, D.proj (a p) = B.proj p)
    (he : ∀ p g, a (B.action.act p g) = D.action.act (a p) (φ g)) :
    ∃ e : PrincipalIso A.bundle D,
      ∀ p h, e.toHomeomorph (mk B φ p h) = D.action.act (a p) h := by
  obtain ⟨b,hb,eb,h⟩ := descend B φ A D (MonoidHom.id H) continuous_id a ha he
  obtain ⟨e,k⟩ := Associated.iso A.bundle D ⟨b,hb,eb⟩
  exact ⟨e,fun p g => (k _).trans (h p g)⟩

theorem identify : Expected.identify.{u} := by
  intro G H X Y P Q _ _ _ _ _ _ _ _ B φ A D f a ha he
  let b : C(P,PullbackTotal D f) := ⟨fun p => ⟨(B.proj p,a p),(ha p).symm⟩,
    (B.continuous_proj.prodMk a.continuous).subtype_mk _⟩
  obtain ⟨e,k⟩ := compareIso B φ A (pullback D f f.continuous) b (fun _ => rfl)
    (fun p g => Subtype.ext (Prod.ext (B.proj_act p g) (he p g)))
  exact ⟨e,fun p h => congrArg Subtype.val (k p h)⟩

omit [IsTopologicalGroup H] in
theorem unitMap (A : Extension B φ) :
    ∃ a : C(P,Total B φ), (∀ p, a p = mk B φ p 1) ∧
      ∀ p g, a (B.action.act p g) = A.bundle.action.act (a p) (φ g) := by
  refine ⟨⟨fun p => mk B φ p 1,continuous_quotient_mk'.comp
    (continuous_id.prodMk continuous_const)⟩,fun _ => rfl,?_⟩
  intro p g
  change associatedMk B (left φ) (B.action.act p g) 1 = A.bundle.action.act (mk B φ p 1) _
  rw [API.associatedRelation,A.act,one_mul]
  change mk B φ p (φ g * 1) = _
  rw [mul_one]

theorem natural : Expected.natural.{u} := by
  intro G H X Y P _ _ _ _ _ _ _ B φ A f D
  obtain ⟨a,h,k⟩ := unitMap B φ A
  let b : C(PullbackTotal B f, Total B φ) := ⟨fun p => a p.val.2,
    a.continuous.comp continuous_subtype_val.snd⟩
  have hb (p : PullbackTotal B f) : A.bundle.proj (b p) = f p.val.1 := by
    change A.bundle.proj (a p.val.2) = _
    rw [h,A.proj,p.property]
  obtain ⟨e,l⟩ := identify _ φ D A.bundle f b hb (fun p g => k p.val.2 g)
  refine ⟨e,fun p j => ?_⟩
  rw [l]
  change (p.val.1,A.bundle.action.act (a p.val.2) j) = _
  rw [h,A.act,one_mul]

theorem compose : Expected.compose.{u} := by
  intro G H K X P _ _ _ _ _ _ _ _ B φ ψ hψ A D E
  obtain ⟨a,h,k⟩ := unitMap B _ E
  obtain ⟨b,hb,eb,l⟩ := descend B φ A E.bundle ψ hψ a
    (fun p => by rw [h,E.proj]) k
  obtain ⟨e,r⟩ := compareIso _ ψ D E.bundle b hb eb
  refine ⟨e,fun p j g => ?_⟩
  rw [r,l,h,E.act,one_mul,E.act]

private def shuffle (X G Y H : Type u) [TopologicalSpace X] [TopologicalSpace G]
    [TopologicalSpace Y] [TopologicalSpace H] :
    ((X × G) × (Y × H)) ≃ₜ ((X × Y) × (G × H)) where
  toFun z := ((z.1.1,z.2.1),(z.1.2,z.2.2))
  invFun z := ((z.1.1,z.2.1),(z.1.2,z.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable (D : PrincipalBundle H Y Q)

def pairedAction : RightAction (G × H) (P × Q) where
  act z g := (B.action.act z.1 g.1,D.action.act z.2 g.2)
  act_one _ := Prod.ext (B.action.act_one _) (D.action.act_one _)
  act_mul _ _ _ := Prod.ext (B.action.act_mul _ _ _) (D.action.act_mul _ _ _)

def pairedChart (c : PrincipalChart B.proj B.action) (d : PrincipalChart D.proj D.action) :
    PrincipalChart (fun z : P × Q => (B.proj z.1,D.proj z.2)) (pairedAction B D) where
  baseSet := c.baseSet ×ˢ d.baseSet
  isOpen_baseSet := c.isOpen_baseSet.prod d.isOpen_baseSet
  trivialization :=
    (Homeomorph.Set.prod (B.proj ⁻¹' c.baseSet) (D.proj ⁻¹' d.baseSet)).trans
      ((c.trivialization.prodCongr d.trivialization).trans
        ((shuffle _ _ _ _).trans ((Homeomorph.Set.prod c.baseSet d.baseSet).symm.prodCongr
          (Homeomorph.refl (G × H)))))
  over_base z := Prod.ext (c.over_base ⟨z.val.1,z.property.1⟩)
    (d.over_base ⟨z.val.2,z.property.2⟩)
  equivariant z g h := Prod.ext (c.equivariant ⟨z.val.1,z.property.1⟩ g.1 h.1)
    (d.equivariant ⟨z.val.2,z.property.2⟩ g.2 h.2)

theorem product : Expected.product.{u} := by
  intro G H X Y P Q _ _ _ _ _ _ _ _ B D
  let _ := B.group_topology
  let _ := D.group_topology
  let A : PrincipalBundle (G × H) (X × Y) (P × Q) :=
    { group_topology := inferInstance
      proj := fun z => (B.proj z.1,D.proj z.2)
      continuous_proj := (B.continuous_proj.comp continuous_fst).prodMk
        (D.continuous_proj.comp continuous_snd)
      action := pairedAction B D
      continuous_action :=
        (B.continuous_action.comp (continuous_fst.fst.prodMk continuous_snd.fst)).prodMk
          (D.continuous_action.comp (continuous_fst.snd.prodMk continuous_snd.snd))
      proj_act := fun z g => Prod.ext (B.proj_act _ _) (D.proj_act _ _)
      charts := univ
      covers := by
        intro z
        obtain ⟨c,_,hc⟩ := B.covers z.1
        obtain ⟨d,_,hd⟩ := D.covers z.2
        exact ⟨pairedChart B D c d,mem_univ _,hc,hd⟩ }
  exact ⟨A,fun _ => rfl,fun _ _ => rfl,fun c d => ⟨pairedChart B D c d,rfl⟩⟩

theorem weights : Expected.weights.{u} := by
  intro X Y ι κ _ _ ρ σ
  exact prodPartition ρ σ (fun _ => Subset.rfl) (fun _ => Subset.rfl)

theorem numerable : Expected.numerable.{u} := by
  rintro G H X Y P Q _ _ _ _ _ _ _ _ B D ⟨ι,U,⟨o,c,ρ,h⟩,a⟩ ⟨κ,V,⟨p,d,σ,k⟩,b⟩ A
  obtain ⟨τ,t,_⟩ := weights ρ σ
  refine ⟨ι × κ,fun z => U z.1 ×ˢ V z.2,⟨fun z => (o _).prod (p _),?_,τ,?_⟩,?_⟩
  · intro z
    obtain ⟨i,hi⟩ := c z.1
    obtain ⟨j,hj⟩ := d z.2
    exact ⟨(i,j),hi,hj⟩
  · intro z x hx
    exact ⟨h _ (t z hx).1,k _ (t z hx).2⟩
  · intro z
    obtain ⟨e,he⟩ := a z.1
    obtain ⟨f,hf⟩ := b z.2
    obtain ⟨g,hg⟩ := A.charts e f
    exact ⟨g,by rw [hg,he,hf]⟩

theorem preserve : Expected.preserve.{u} := by
  rintro G H X P _ _ _ _ _ _ B φ A ⟨ι,U,h,k⟩
  refine ⟨ι,U,h,fun i => ?_⟩
  obtain ⟨c,hc⟩ := k i
  obtain ⟨d,hd⟩ := A.charts c
  exact ⟨d,hd.trans hc⟩

theorem pull : Expected.pull.{u} := by
  rintro G X Y P _ _ _ _ _ B f ⟨ι,U,h,k⟩
  refine ⟨ι,_,pullNumerable h f f.continuous,fun i => ?_⟩
  obtain ⟨c,hc⟩ := k i
  exact ⟨pullbackChart B f f.continuous c,congrArg (fun V => f ⁻¹' V) hc⟩

theorem fiberwise : Expected.fiberwise.{u} := by
  intro G H X P Q _ _ _ _ _ _ _ B D A
  let f : C(X,X × X) := ⟨fun x => (x,x),continuous_id.prodMk continuous_id⟩
  constructor
  · intro c d
    obtain ⟨e,h⟩ := A.charts c d
    exact ⟨pullbackChart A.bundle f f.continuous e,congrArg (fun V => f ⁻¹' V) h⟩
  · exact fun h k => pull A.bundle f (numerable B D h k A)

theorem powers : Expected.powers.{u} := by
  intro G X P _ _ _ _ B h n
  suffices ∀ {H Y Q : Type u} [Group H] [TopologicalSpace H] [TopologicalSpace Y]
      [TopologicalSpace Q] (D : PrincipalBundle H Y Q), NumerablePrincipal D →
        Iterate B n D from this B h
  induction n with
  | zero =>
    intro H Y Q _ _ _ _ D k
    exact k
  | succ n ih =>
    intro H Y Q _ _ _ _ D k
    obtain ⟨A⟩ := product B D
    have l := numerable B D h k A
    exact ⟨A,l,ih A.bundle l⟩

theorem emptyProduct : Expected.emptyProduct.{u} := by
  let A : RightAction PUnit.{u+1} PUnit.{u+1} :=
    ⟨fun p _ => p,fun _ => rfl,fun _ _ _ => rfl⟩
  let c : PrincipalChart (id : PUnit.{u+1} → _) A :=
    { baseSet := univ
      isOpen_baseSet := isOpen_univ
      trivialization :=
        { toFun := fun p => (p,1)
          invFun := Prod.fst
          left_inv := fun _ => rfl
          right_inv := fun _ => Subsingleton.elim _ _
          continuous_toFun := continuous_id.prodMk continuous_const
          continuous_invFun := continuous_fst }
      over_base := fun _ => rfl
      equivariant := fun _ _ _ => Subsingleton.elim _ _ }
  let B : PrincipalBundle PUnit.{u+1} PUnit.{u+1} PUnit.{u+1} :=
    ⟨inferInstance,id,continuous_id,A,continuous_fst,fun _ _ => rfl,univ,
      fun _ => ⟨c,mem_univ _,mem_univ _⟩⟩
  let ρ : PartitionOfUnity PUnit.{u+1} PUnit.{u+1} univ :=
    { toFun := fun _ => 1
      locallyFinite' := locallyFinite_of_finite _
      nonneg' := fun _ _ => zero_le_one
      sum_eq_one' := by intros; simp [finsum_eq_sum_of_fintype]
      sum_le_one' := by intros; simp [finsum_eq_sum_of_fintype] }
  exact ⟨B,PUnit.{u+1},fun _ => univ,
    ⟨fun _ => isOpen_univ,fun _ => ⟨1,mem_univ _⟩,ρ,fun _ => subset_univ _⟩,
    fun _ => ⟨c,rfl⟩⟩

theorem fiberwisePull : Expected.fiberwisePull.{u} := by
  intro G H X Y P Q _ _ _ _ _ _ _ _ B D A f R E F
  let T := pullback E f f.continuous
  let U := PullbackTotal R.bundle (fun y => (y,y))
  let v (z : U) := (z.val.2.1.val.2,z.val.2.2.val.2)
  have hv (z : U) : (f z.val.1,f z.val.1) = A.bundle.proj (v z) := by
    have h : (z.val.1,z.val.1) = (z.val.2.1.val.1,z.val.2.2.val.1) :=
      z.property.trans (R.proj _)
    rw [A.proj]
    exact Prod.ext ((congrArg f (congrArg Prod.fst h)).trans z.val.2.1.property)
      ((congrArg f (congrArg Prod.snd h)).trans z.val.2.2.property)
  let b (z : U) : PullbackTotal E f := ⟨(z.val.1,⟨(f z.val.1,v z),hv z⟩),rfl⟩
  have hc : Continuous b := by
    have h : Continuous (fun z : U => z.val.2) := continuous_subtype_val.snd
    have k : Continuous v := (continuous_subtype_val.comp h.fst).snd.prodMk
      (continuous_subtype_val.comp h.snd).snd
    exact (continuous_subtype_val.fst.prodMk
      (((f.continuous.comp continuous_subtype_val.fst).prodMk k).subtype_mk _)).subtype_mk _
  have he (z : U) (g : G × H) : b (F.action.act z g) = T.action.act (b z) g := by
    apply Subtype.ext
    refine Prod.ext rfl (Subtype.ext (Prod.ext rfl ?_))
    change ((R.bundle.action.act z.val.2 g).1.val.2,
      (R.bundle.action.act z.val.2 g).2.val.2) = A.bundle.action.act (v z) g
    rw [R.act,A.act]
    rfl
  obtain ⟨e,h⟩ := Associated.iso F T ⟨⟨b,hc⟩,fun _ => rfl,he⟩
  refine ⟨e,fun z => ?_⟩
  rw [h]
  exact ⟨rfl,rfl⟩

end JointTopology.Bundles.Change
