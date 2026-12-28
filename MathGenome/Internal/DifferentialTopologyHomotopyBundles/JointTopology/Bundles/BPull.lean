import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BPull

namespace JointTopology.Bundles.Pull
open Specs.Geo0702.Core.Principal
universe u

theorem projections : BaseChange.projections.{u} := by
  intro X Y E _ _ π f
  exact ⟨continuous_fst.comp continuous_subtype_val, continuous_snd.comp continuous_subtype_val,
    fun z => z.property⟩

theorem universal : BaseChange.universal.{u} := by
  intro X Y E Z _ _ _ _ π f a b h
  refine ⟨⟨fun z => ⟨(a z,b z), h z⟩, (a.continuous.prodMk b.continuous).subtype_mk _⟩,
    fun z => ⟨rfl,rfl⟩, ?_⟩
  intro l hl
  exact ContinuousMap.ext fun z => Subtype.ext (Prod.ext (hl z).1 (hl z).2)

theorem induced : BaseChange.induced.{u} := by
  intro X Y E X' Y' D _ _ _ _ π σ f g a b k ha hb
  refine ⟨⟨fun z => ⟨(a z.val.1,b z.val.2),
    (ha _).trans ((congrArg k z.property).trans (hb _).symm)⟩, ?_⟩, fun _ => rfl⟩
  exact ((a.continuous.comp (projections π f).1).prodMk
    (b.continuous.comp (projections π f).2.1)).subtype_mk _

theorem identity : BaseChange.identity.{u} := by
  intro X Y E π f l hl
  exact funext fun z => Subtype.ext (hl z)

theorem composition : BaseChange.composition.{u} := by
  intro X Y E X' Y' D X'' Y'' T π σ τ f g h a b c d l m n hl hm hn
  funext z
  apply Subtype.ext
  simp only [Function.comp_apply, hm, hl, hn]

theorem successive : BaseChange.successive.{u} := by
  intro X Y E Z _ _ _ π f g
  refine ⟨{ toFun := fun z => ⟨(z.val.1,z.val.2.val.2),
              (congrArg f z.property).trans z.val.2.property⟩
            invFun := fun z => ⟨(z.val.1, ⟨(g z.val.1,z.val.2), z.property⟩), rfl⟩
            left_inv := ?_
            right_inv := fun _ => rfl
            continuous_toFun := by fun_prop
            continuous_invFun := by fun_prop }, fun _ => rfl⟩
  intro z
  exact Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext z.property rfl)))

theorem productIso : BaseChange.productIso.{u} := by
  intro X Y E D _ _ _ π σ f
  refine ⟨{ toFun := fun z => ⟨(⟨(z.val.1,z.val.2.val.1),z.property⟩,
              ⟨(z.val.1,z.val.2.val.2),z.property.trans z.val.2.property⟩), rfl⟩
            invFun := fun z => ⟨(z.val.1.val.1,⟨(z.val.1.val.2,z.val.2.val.2),
              z.val.1.property.symm.trans ((congrArg f z.property).trans z.val.2.property)⟩),
              z.val.1.property⟩
            left_inv := fun _ => rfl
            right_inv := ?_
            continuous_toFun := by fun_prop
            continuous_invFun := by fun_prop }, fun _ => ⟨rfl,rfl⟩⟩
  intro z
  exact Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext z.property rfl)))

theorem principal : BaseChange.principal.{u} := by
  intro G X Y E X' Y' D _ _ _ _ _ _ _ _ B P f g a k b ha
  obtain ⟨l,hl⟩ := induced B.proj P.proj f g a b.toFun k ha b.over_base
  refine ⟨⟨l, fun z => congrArg Prod.fst (hl z), ?_⟩,hl⟩
  intro z t
  apply Subtype.ext
  rw [hl]
  change (a z.val.1, b.toFun (B.action.act z.val.2 t)) =
    ((l z).val.1, P.action.act (l z).val.2 t)
  rw [hl,b.equivariant]

theorem principalSuccessive : BaseChange.principalSuccessive.{u} := by
  intro G X Y E Z _ _ _ _ _ _ B f g
  obtain ⟨e,he⟩ := successive B.proj f g
  refine ⟨⟨e, fun z => congrArg Prod.fst (he z), ?_⟩,he⟩
  intro z t
  apply Subtype.ext
  exact (he ((pullback (pullback B f f.continuous) g g.continuous).action.act z t)).trans
    (congrArg (fun p : Z × E => (p.1,B.action.act p.2 t)) (he z)).symm

variable {X Y E D F H : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace E] [TopologicalSpace D] [TopologicalSpace F] [TopologicalSpace H]
  {π : E → X} {σ : D → X}

private theorem inverseBase (c : LocalChart π F) (x : c.baseSet) (v : F) :
    π (c.trivialization.symm (x,v)).val = x.val := by
  simpa using (c.over_base (c.trivialization.symm (x,v))).symm

private theorem recover (c : LocalChart π F) (x : c.baseSet) (p : π ⁻¹' c.baseSet)
    (h : x.val = π p.val) :
    (c.trivialization.symm (x, (c.trivialization p).2)).val = p.val := by
  have hx : x = (c.trivialization p).1 := Subtype.ext (h.trans (c.over_base p).symm)
  rw [hx, Prod.eta, c.trivialization.symm_apply_apply]

def pullChart (f : C(Y,X)) (c : LocalChart π F) :
    LocalChart (bundlePullbackProj π f) F where
  baseSet := f ⁻¹' c.baseSet
  isOpen_baseSet := c.isOpen_baseSet.preimage f.continuous
  trivialization := by
    let point : (bundlePullbackProj π f ⁻¹' (f ⁻¹' c.baseSet)) → π ⁻¹' c.baseSet :=
      fun z => ⟨z.val.val.2, by change π z.val.val.2 ∈ c.baseSet; rw [← z.val.property]; exact z.property⟩
    let base : (f ⁻¹' c.baseSet) → c.baseSet := fun y => ⟨f y.val,y.property⟩
    refine { toFun := fun z => (⟨z.val.val.1,z.property⟩, (c.trivialization (point z)).2)
             invFun := fun z => ⟨⟨(z.1.val,(c.trivialization.symm (base z.1,z.2)).val),
               (inverseBase c (base z.1) z.2).symm⟩,z.1.property⟩
             left_inv := ?_
             right_inv := ?_
             continuous_toFun := by unfold point; fun_prop
             continuous_invFun := by unfold base; fun_prop }
    · intro z
      exact Subtype.ext (Subtype.ext (Prod.ext rfl
        (recover c (base ⟨z.val.val.1,z.property⟩) (point z) z.val.property)))
    · intro z
      change (z.1, (c.trivialization (c.trivialization.symm (base z.1,z.2))).2) = z
      simp
  over_base := fun _ => rfl

def pullBundle {I : Type u} {K : I → Type u} [∀ i, TopologicalSpace (K i)]
    (B : LocalBundle K X E) (f : C(Y,X)) : LocalBundle K Y (BundlePullbackTotal B.proj f) where
  proj := bundlePullbackProj B.proj f
  continuous_proj := (projections B.proj f).1
  index := B.index ∘ f
  charts i := pullChart f '' B.charts i
  constant_index := by
    rintro i _ ⟨c,hc,rfl⟩ y hy
    exact B.constant_index i c hc (f y) hy
  covers := by
    intro y
    obtain ⟨c,hc,hy⟩ := B.covers (f y)
    exact ⟨pullChart f c, ⟨c,hc,rfl⟩,hy⟩

theorem charts : BaseChange.charts.{u} := by
  intro X Y E I _ _ _ F _ B f
  exact ⟨pullBundle B f,rfl,rfl,fun _ c hc =>
    ⟨pullChart f c,⟨c,hc,rfl⟩,rfl,fun _ _ => rfl⟩⟩

def pairedChart (c : LocalChart π F) (d : LocalChart σ H) :
    LocalChart (fiberProductProj π σ) (F × H) where
  baseSet := c.baseSet ∩ d.baseSet
  isOpen_baseSet := c.isOpen_baseSet.inter d.isOpen_baseSet
  trivialization := by
    let S := c.baseSet ∩ d.baseSet
    let a : S → c.baseSet := fun x => ⟨x.val,x.property.1⟩
    let b : S → d.baseSet := fun x => ⟨x.val,x.property.2⟩
    let p : (fiberProductProj π σ ⁻¹' S) → π ⁻¹' c.baseSet :=
      fun z => ⟨z.val.val.1,z.property.1⟩
    let q : (fiberProductProj π σ ⁻¹' S) → σ ⁻¹' d.baseSet :=
      fun z => ⟨z.val.val.2, by
        change σ z.val.val.2 ∈ d.baseSet
        rw [← z.val.property]
        exact z.property.2⟩
    refine { toFun := fun z => (⟨π z.val.val.1,z.property⟩,
               (c.trivialization (p z)).2,(d.trivialization (q z)).2)
             invFun := fun z => ⟨⟨((c.trivialization.symm (a z.1,z.2.1)).val,
               (d.trivialization.symm (b z.1,z.2.2)).val),
               (inverseBase c (a z.1) z.2.1).trans (inverseBase d (b z.1) z.2.2).symm⟩, by
                 change π (c.trivialization.symm (a z.1,z.2.1)).val ∈ S
                 rw [inverseBase c (a z.1) z.2.1]
                 exact z.1.property⟩
             left_inv := ?_
             right_inv := ?_
             continuous_toFun := ?_
             continuous_invFun := by unfold a b; fun_prop }
    · intro z
      exact Subtype.ext (Subtype.ext (Prod.ext
        (recover c (a ⟨_,z.property⟩) (p z) rfl)
        (recover d (b ⟨_,z.property⟩) (q z) z.val.property)))
    · intro z
      apply Prod.ext
      · exact Subtype.ext (inverseBase c (a z.1) z.2.1)
      · change ((c.trivialization (c.trivialization.symm (a z.1,z.2.1))).2,
          (d.trivialization (d.trivialization.symm (b z.1,z.2.2))).2) = z.2
        simp
    · have hp : Continuous p := by unfold p; fun_prop
      have hq : Continuous q := by unfold q; fun_prop
      apply Continuous.prodMk
      · apply Continuous.subtype_mk
        exact (continuous_subtype_val.comp (continuous_fst.comp
          (c.trivialization.continuous.comp hp))).congr fun z => c.over_base (p z)
      exact (continuous_snd.comp (c.trivialization.continuous.comp hp)).prodMk
        (continuous_snd.comp (d.trivialization.continuous.comp hq))
  over_base := fun _ => rfl

def pairedBundle {I J : Type u} {K : I → Type u} {L : J → Type u}
    [∀ i, TopologicalSpace (K i)] [∀ j, TopologicalSpace (L j)]
    (B : LocalBundle K X E) (C : LocalBundle L X D) :
    LocalBundle (fun ij : I × J => K ij.1 × L ij.2) X (FiberProductTotal B.proj C.proj) where
  proj := fiberProductProj B.proj C.proj
  continuous_proj := B.continuous_proj.comp (continuous_fst.comp continuous_subtype_val)
  index x := (B.index x,C.index x)
  charts ij := {e | ∃ c ∈ B.charts ij.1, ∃ d ∈ C.charts ij.2, pairedChart c d = e}
  constant_index := by
    rintro ij _ ⟨c,hc,d,hd,rfl⟩ x hx
    exact Prod.ext (B.constant_index _ c hc x hx.1) (C.constant_index _ d hd x hx.2)
  covers := by
    intro x
    obtain ⟨c,hc,hx⟩ := B.covers x
    obtain ⟨d,hd,hy⟩ := C.covers x
    exact ⟨pairedChart c d, ⟨c,hc,d,hd,rfl⟩,hx,hy⟩

theorem products : BaseChange.products.{u} := by
  intro X E D I J _ _ _ F H _ _ B C
  exact ⟨pairedBundle B C,rfl,rfl,fun _ _ c hc d hd =>
    ⟨pairedChart c d,⟨c,hc,d,hd,rfl⟩,rfl,fun _ _ _ => rfl⟩⟩

section
variable {I J X' Y' Z : Type u} [TopologicalSpace X'] [TopologicalSpace Y']
  [TopologicalSpace Z] {K : I → Type u} {L : J → Type u}
  [∀ i, TopologicalSpace (K i)] [∀ j, TopologicalSpace (L j)]

theorem pullMap (B : LocalBundle K X E) (P : LocalBundle L X' D)
    (f : C(Y,X)) (g : C(Y',X')) (a : C(Y,Y')) (k : C(X,X')) (b : BundleMap B P k)
    (ha : ∀ y, g (a y) = k (f y)) :
    ∃ l : BundleMap (pullBundle B f) (pullBundle P g) a,
      ∀ z, (l.toFun z).val = (a z.val.1,b.toFun z.val.2) := by
  obtain ⟨l,hl⟩ := induced B.proj P.proj f g a b.toFun k ha b.over_base
  exact ⟨⟨l, fun z => congrArg Prod.fst (hl z)⟩,hl⟩

theorem successiveBundleIso (B : LocalBundle K X E) (f : C(Y,X)) (g : C(Z,Y)) :
    ∃ e : BundleIso (pullBundle (pullBundle B f) g) (pullBundle B (f.comp g)),
      ∀ z, (e.toHomeomorph z).val = (z.val.1,z.val.2.val.2) := by
  obtain ⟨e,he⟩ := successive B.proj f g
  exact ⟨⟨e,fun z => congrArg Prod.fst (he z)⟩,he⟩

theorem pairedBundleIso (B : LocalBundle K X E) (P : LocalBundle L X D) (f : C(Y,X)) :
    ∃ e : BundleIso (pullBundle (pairedBundle B P) f)
        (pairedBundle (pullBundle B f) (pullBundle P f)),
      ∀ z, (e.toHomeomorph z).val.1.val = (z.val.1,z.val.2.val.1) ∧
        (e.toHomeomorph z).val.2.val = (z.val.1,z.val.2.val.2) := by
  obtain ⟨e,he⟩ := productIso B.proj P.proj f
  exact ⟨⟨e,fun z => congrArg Prod.fst (he z).1⟩,he⟩

def principalProjection {G : Type u} [Group G] [TopologicalSpace G]
    (B : PrincipalBundle G X E) (f : C(Y,X)) :
    PrincipalMap (pullback B f f.continuous) B f where
  toFun := ⟨bundlePullbackMap B.proj f, (projections B.proj f).2.1⟩
  over_base z := z.property.symm
  equivariant _ _ := rfl

end
end JointTopology.Bundles.Pull
