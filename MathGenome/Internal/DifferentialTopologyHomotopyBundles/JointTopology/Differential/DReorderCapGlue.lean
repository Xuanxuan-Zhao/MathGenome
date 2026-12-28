import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DReorderCapGlue
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SRim
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCollarCompare
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DGlue
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Applications.InvarianceDomain

noncomputable section
namespace JointTopology.Reorder.Cap
open HandleData SmoothManifolds Set Filter Topology
universe u
variable {d k : ℕ} {W Y Z : Body.{u} (d+1)} {a : Wall k 0 → W.X}
attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact
/-- In equal positive dimensions an injective continuous map can take only
boundary points to the boundary. We need no smoothness across roundings. -/
private theorem pullsBoundary {f : W.X → Y.X} {V : Set W.X} (hv : IsOpen V) (cf : ContinuousOn f V) (hf : InjOn f V)
    {x : W.X} (xv : x ∈ V) (hx : f x ∈ boundary Y.smooth) : x ∈ boundary W.smooth := by
  obtain ⟨c,hc,cx⟩ := W.smooth.smoothStructure.property.1.1 x
  obtain ⟨e,he,ex⟩ := Y.smooth.smoothStructure.property.1.1 (f x)
  have hx' := (mem_modelFace_iff_not_mem_interior _).mp
    ((intrinsicBoundary_iff_chart Y.smooth e he _ ex).mp hx)
  apply (intrinsicBoundary_iff_chart W.smooth c hc _ cx).mpr
  apply (mem_modelFace_iff_not_mem_interior _).mpr
  intro hi
  have ho := c.symm.continuousOn.isOpen_inter_preimage c.open_target
    (cf.isOpen_inter_preimage hv e.open_source)
  obtain ⟨T,hT,h⟩ := isOpen_induced_iff.mp ho
  let U := T ∩ interior (modelSet (d+1) W.kind)
  have hu : IsOpen U := hT.inter isOpen_interior
  let j : U → ModelSpace (d+1) W.kind := fun y => ⟨y.val,interior_subset y.property.2⟩
  have hj (y : U) : j y ∈ c.target ∧ c.symm (j y) ∈ V ∧ f (c.symm (j y)) ∈ e.source := by
    have ht : j y ∈ Subtype.val ⁻¹' T := y.property.1
    rw [h] at ht
    exact ht
  let g : U → Euclidean (d+1) := fun y => (e (f (c.symm (j y)))).val
  have cg : Continuous g := by
    have cj : Continuous j := continuous_subtype_val.subtype_mk _
    exact continuous_subtype_val.comp (e.continuousOn.comp_continuous
      (cf.comp_continuous (c.symm.continuousOn.comp_continuous cj (fun y => (hj y).1)) (fun y => (hj y).2.1)) (fun y => (hj y).2.2))
  have ig : Function.Injective g := by
    intro a b hab
    have eq := c.symm.injOn (hj a).1 (hj b).1
      (hf (hj a).2.1 (hj b).2.1 (e.injOn (hj a).2.2 (hj b).2.2 (Subtype.ext hab)))
    exact Subtype.ext (congrArg (fun z : ModelSpace (d+1) W.kind => z.val) eq)
  let E := (EuclideanSpace.equiv (Fin (d+1)) ℝ).toHomeomorph.symm
  have op := (P202.InvarianceDomain.isOpenMap_injection d _ (E.isOpenMap _ hu)
    (E ∘ g ∘ (E.image U).symm) (E.continuous.comp (cg.comp (E.image U).symm.continuous))
    (E.injective.comp (ig.comp (E.image U).symm.injective))).isOpen_range
  apply hx'
  apply mem_interior_iff_mem_nhds.mpr
  refine mem_of_superset ((op.preimage E.continuous).mem_nhds ?_) ?_
  · have ht : c x ∈ Subtype.val ⁻¹' T := by
      rw [h]
      exact ⟨c.map_source cx,by rwa [c.left_inv cx],show f (c.symm (c x)) ∈ e.source by rwa [c.left_inv cx]⟩
    let y : U := ⟨(c x).val,ht,hi⟩
    refine ⟨E.image U y,?_⟩
    simp only [Function.comp_apply,Homeomorph.symm_apply_apply]
    change E (e (f (c.symm (c x)))).val = _
    rw [c.left_inv cx]
  · rintro z ⟨w,hw⟩
    rw [← E.injective hw]
    exact (e _).property

private lemma offBlock (s : Attachment W Y a) (y : Y.X) (hy : y ∉ range s.block) :
    y ∈ range s.old := by
  obtain ⟨x|p,rfl⟩ := s.quotientMap.surjective y
  · exact mem_range_self x
  · exact (hy (mem_range_self p)).elim

private lemma rest (s : Attachment W Y a) [T2Space Y.X] (x : W.X)
    (hx : x ∈ boundary W.smooth) (ha : x ∉ range a) :
    s.old x ∈ boundary Y.smooth := by
  let : Nonempty W.X := ⟨x⟩
  let g := Function.invFun s.old
  have o := (isCompact_range s.blockEmb.continuous).isClosed.isOpen_compl
  have h : s.old x ∈ (range s.block)ᶜ := by
    rintro ⟨p,hp⟩
    obtain ⟨z,hz,_⟩ := (s.meet x p).mp hp.symm
    exact ha ⟨z,hz⟩
  have e : EqOn (s.old ∘ g) id (range s.block)ᶜ :=
    fun y hy => Function.invFun_eq (offBlock s y hy)
  have cg : ContinuousOn g (range s.block)ᶜ := by
    intro y hy
    apply ContinuousAt.continuousWithinAt
    rw [s.oldEmb.toIsInducing.continuousAt_iff]
    exact continuousAt_id.congr (e.eventuallyEq_of_mem (o.mem_nhds hy)).symm
  apply pullsBoundary (W := Y) (Y := W) o cg (fun u hu v hv eq =>
    (e hu).symm.trans ((congrArg s.old eq).trans (e hv))) h
  rwa [show g (s.old x) = x from Function.leftInverse_invFun s.oldEmb.injective x]


private lemma pull (s : Attachment W Y a) (t : Attachment W Z a)
    (hs : ∀ x, matchesAt (charts W.smooth) (charts Y.smooth) s.old x)
    (ht : ∀ x, matchesAt (charts W.smooth) (charts Z.smooth) t.old x)
    (f : Y.X → Z.X) (U : Set Y.X) (fb : f ∘ s.block = t.block) (o : IsOpen U)
    (sub : range s.block ⊆ U) (inj : InjOn f U) (reg : ∀ x ∈ U, Regular Y Z f x) :
    ∃ r : W.X → W.X, EqOn r id (range a) ∧ EqOn (t.old ∘ r) (f ∘ s.old) (s.old ⁻¹' U) ∧
      ∀ x ∈ s.old ⁻¹' U, Regular W W r x := by
  classical
  have iffOld (y) (hy : y ∈ U) : y ∈ range s.old ↔ f y ∈ range t.old := by
    by_cases hb : y ∈ range s.block
    · obtain ⟨p,rfl⟩ := hb
      rw [show f (s.block p) = t.block p from congrFun fb p]
      exact ⟨fun ⟨x,h⟩ => ⟨x,(t.meet x p).mpr ((s.meet x p).mp h)⟩,
        fun ⟨x,h⟩ => ⟨x,(s.meet x p).mpr ((t.meet x p).mp h)⟩⟩
    · refine iff_of_true (offBlock s y hb) (offBlock t _ ?_)
      rintro ⟨p,hp⟩
      exact hb ⟨p,inj (sub (mem_range_self p)) hy ((congrFun fb p).trans hp)⟩
  let D := s.old ⁻¹' U
  have od : IsOpen D := o.preimage s.oldEmb.continuous
  have ex (x : W.X) : ∃ w, x ∈ D → t.old w = f (s.old x) := by
    by_cases hx : x ∈ D
    · obtain ⟨w,hw⟩ := (iffOld _ hx).mp (mem_range_self x)
      exact ⟨w,fun _ => hw⟩
    exact ⟨x,fun h => (hx h).elim⟩
  choose r hr using ex
  refine ⟨r,?_,fun x hx => hr x hx,?_⟩
  · rintro _ ⟨z,rfl⟩
    have e := (s.meet _ _).mpr ⟨z,rfl,rfl⟩
    apply t.oldEmb.injective
    exact (hr _ (sub ⟨wall z,e.symm⟩)).trans ((congrArg f e).trans
      ((congrFun fb _).trans ((t.meet _ _).mpr ⟨z,rfl,rfl⟩).symm))
  intro x hx
  have eq : t.old ∘ r =ᶠ[𝓝 x] f ∘ s.old :=
    (show EqOn (t.old ∘ r) (f ∘ s.old) D from fun y hy => hr y hy).eventuallyEq_of_mem
      (od.mem_nhds hx)
  refine ⟨?_,⟨D,od.mem_nhds hx,?_⟩,?_⟩
  · apply Filter.map_injective t.oldEmb.injective
    have he : range s.old =ᶠ[𝓝 (s.old x)] f ⁻¹' range t.old := by
      filter_upwards [o.mem_nhds hx] with y hy using propext (iffOld y hy)
    rw [map_map,map_congr eq,← map_map,s.oldEmb.map_nhds_eq,t.oldEmb.map_nhds_eq,
      hr x hx,nhdsWithin_eq_iff_eventuallyEqSet.mpr he,nhdsWithin,map_inf_principal_preimage,(reg _ hx).1]
    rfl
  · intro y hy z hz e
    exact s.oldEmb.injective (inj hy hz ((hr y hy).symm.trans
      ((congrArg t.old e).trans (hr z hz))))
  · intro m E p z hz cp
    subst x
    have w := (hs _ m E p z rfl).trans ((reg _ hx).2.2 (s.old ∘ p) z rfl
      (s.oldEmb.continuous.continuousAt.comp cp))
    have e := eq.comp_tendsto cp
    exact w.trans ((show charts Z.smooth E (f ∘ s.old ∘ p) z ↔
      charts Z.smooth E (t.old ∘ r ∘ p) z from
        ⟨fun h => CollarComparison.charts_congr h e.symm,
         fun h => CollarComparison.charts_congr h e⟩).trans (ht _ m E (r ∘ p) z rfl).symm)

private lemma regularCongr {r m : W.X → W.X} {x : W.X} (h : Regular W W r x)
    (e : r =ᶠ[𝓝 x] m) : Regular W W m x := by
  obtain ⟨h1,⟨U,hu,i⟩,h2⟩ := h
  refine ⟨by rw [← map_congr e,h1,e.eq_of_nhds],⟨U ∩ {y | r y = m y},inter_mem hu e,?_⟩,?_⟩
  · intro y hy z hz eq
    exact i hy.1 hz.1 (hy.2.trans (eq.trans hz.2.symm))
  · intro n D p z hz cp
    subst x
    have a := e.comp_tendsto cp
    exact (h2 p z rfl cp).trans ⟨fun v => CollarComparison.charts_congr v a,
      fun v => CollarComparison.charts_congr v a.symm⟩

private lemma patch [CompactSpace W.X] (s : Attachment W Y a)
    (inside : range s.block ⊆ manifoldInterior Y.smooth)
    (D : Set W.X) (od : IsOpen D) (ad : range a ⊆ D)
    (r : W.X → W.X) (fix : EqOn r id (range a)) (reg : ∀ x ∈ D, Regular W W r x) :
    ∃ m : W.X → W.X, EqOn m id (boundary W.smooth) ∧
      (∀ x ∈ boundary W.smooth, ∀ᶠ y in 𝓝 x, Regular W W m y) ∧
      ∀ x ∈ range a, m =ᶠ[𝓝 x] r := by
  classical
  let : T2Space W.X := W.smooth.topologicalManifold.hausdorff
  let : T2Space Y.X := Y.smooth.topologicalManifold.hausdorff
  have sub : range a ⊆ D ∩ s.old ⁻¹' manifoldInterior Y.smooth := by
    rintro _ ⟨z,rfl⟩
    exact ⟨ad (mem_range_self z), inside ⟨wall z,((s.meet _ _).mpr ⟨z,rfl,rfl⟩).symm⟩⟩
  obtain ⟨V,o,av,cl⟩ := normal_exists_closure_subset
    (isCompact_range s.foot.2.2.1.continuous).isClosed
    (od.inter ((isOpen_manifoldInterior _).preimage s.oldEmb.continuous)) sub
  let m := fun x => if x ∈ V then r x else x
  have near (x) (hx : x ∈ range a) : m =ᶠ[𝓝 x] r := by
    filter_upwards [o.mem_nhds (av hx)] with y hy using ite_eq_left hy
  have away (x) (hx : x ∈ boundary W.smooth) (ha : x ∉ range a) : m =ᶠ[𝓝 x] id := by
    have hn : x ∉ closure V := by
      intro h
      have hi : s.old x ∈ manifoldInterior Y.smooth := (cl h).2
      rw [← compl_intrinsicBoundary] at hi
      exact hi (rest s x hx ha)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with y hy
    exact ite_eq_right (fun h => hy (subset_closure h))
  refine ⟨m,?_,?_,near⟩
  · intro x hx
    by_cases ha : x ∈ range a
    · exact (near x ha).eq_of_nhds.trans (fix ha)
    exact (away x hx ha).eq_of_nhds
  · intro x hx
    by_cases ha : x ∈ range a
    · filter_upwards [od.mem_nhds (ad ha),eventually_eventually_nhds.mpr (near x ha)] with y hy he
      exact regularCongr (reg y hy) (EventuallyEq.symm he)
    filter_upwards [eventually_eventually_nhds.mpr (away x hx ha)] with y he
    exact regularCongr (W := W) (r := id)
      ⟨map_id,⟨univ,univ_mem,Function.injective_id.injOn⟩,fun _ _ _ _ => Iff.rfl⟩
      (EventuallyEq.symm he)

private lemma descendWith (s : Attachment W Y a) (t : Attachment W Z a)
    (H : W.X → W.X) (c : Continuous H) (fix : EqOn H id (range a)) :
    ∃ e : Y.X → Z.X, Continuous e ∧ e ∘ s.old = t.old ∘ H ∧ e ∘ s.block = t.block := by
  let j := Sum.elim s.old s.block
  let l := Sum.elim (t.old ∘ H) t.block
  have cross (x p) (e : s.old x = s.block p) : t.old (H x) = t.block p := by
    obtain ⟨z,rfl,rfl⟩ := (s.meet x p).mp e
    rw [fix (mem_range_self z)]
    exact (t.meet _ _).mpr ⟨z,rfl,rfl⟩
  have h : ∀ x y, j x = j y → l x = l y := by
    rintro (x|p) (y|r) he
    · exact congrArg (t.old ∘ H) (s.oldEmb.injective he)
    · exact cross x r he
    · exact (cross y p he.symm).symm
    · exact congrArg t.block (s.blockEmb.injective he)
  obtain ⟨i,hi⟩ := s.quotientMap.surjective.hasRightInverse
  have eq : (l ∘ i) ∘ j = l := funext fun x => h _ _ (hi (j x))
  refine ⟨l ∘ i,s.quotientMap.continuous_iff.mpr ?_,funext fun x => congrFun eq (.inl x),
    funext fun p => congrFun eq (.inr p)⟩
  change Continuous ((l ∘ i) ∘ j)
  rw [eq]
  exact continuous_sum_dom.mpr ⟨t.oldEmb.continuous.comp c,t.blockEmb.continuous⟩

private lemma glueHomeo (s : Attachment W Y a) (t : Attachment W Z a)
    (H : W.X → W.X) (h : IsDiffeomorphism W.smooth W.smooth H) (fix : EqOn H id (range a)) :
    ∃ e : Y.X ≃ₜ Z.X, e ∘ s.old = t.old ∘ H ∧ e ∘ s.block = t.block := by
  obtain ⟨c,I,ci,l,r⟩ := h
  obtain ⟨e,ce,eo,eb⟩ := descendWith s t H (continuous_iff_continuousAt.mpr fun x => (c x).1) fix
  have fi : EqOn I id (range a) := fun x hx => (congrArg I (fix hx)).symm.trans (l x)
  obtain ⟨i,ci',io,ib⟩ := descendWith t s I (continuous_iff_continuousAt.mpr fun x => (ci x).1) fi
  refine ⟨⟨⟨e,i,?_,?_⟩,ce,ci'⟩,eo,eb⟩
  · intro y
    obtain ⟨x|p,rfl⟩ := s.quotientMap.surjective y
    · exact (congrArg i (congrFun eo x)).trans ((congrFun io (H x)).trans (congrArg s.old (l x)))
    · exact (congrArg i (congrFun eb p)).trans (congrFun ib p)
  · intro z
    obtain ⟨x|p,rfl⟩ := t.quotientMap.surjective z
    · exact (congrArg e (congrFun io x)).trans ((congrFun eo (I x)).trans (congrArg t.old (r x)))
    · exact (congrArg e (congrFun ib p)).trans (congrFun eb p)

private lemma matchOld {X : Type*} {P : Plots X} {j : X → Y.X} {l : X → Z.X}
    {e : Y.X ≃ₜ Z.X} (eq : e ∘ j = l) (ij : Function.Injective j)
    (z : X) (ho : range j ∈ 𝓝 (j z)) (hj : matchesAt P (charts Y.smooth) j z)
    (hl : matchesAt P (charts Z.smooth) l z) :
    matchesAt (charts Y.smooth) (charts Z.smooth) e (j z) := by
  intro n D f x hx
  let : Nonempty X := ⟨z⟩
  let g := Function.invFun j ∘ f
  have sub (cf : ContinuousAt f x) : j ∘ g =ᶠ[𝓝 x] f := by
    filter_upwards [cf.eventually (show ∀ᶠ y in 𝓝 (f x), y ∈ range j by rw [hx]; exact ho)] with y hy
    exact Function.invFun_eq hy
  have h (cf : ContinuousAt f x) (inj : Function.Injective j) :
      charts Y.smooth D f x ↔ charts Z.smooth D (e ∘ f) x := by
    have gz : g x = z := inj ((sub cf).eq_of_nhds.trans hx)
    have w := (hj n D g x gz).symm.trans (hl n D g x gz)
    rw [← eq] at w
    exact ⟨fun a => CollarComparison.charts_congr (w.mp
      (CollarComparison.charts_congr a (sub cf).symm)) ((sub cf).fun_comp e),
      fun a => CollarComparison.charts_congr (w.mpr
        (CollarComparison.charts_congr a ((sub cf).fun_comp e).symm)) (sub cf)⟩
  exact ⟨fun a => (h a.1 ij).mp a,fun a => (h
    (e.isEmbedding.toIsInducing.continuousAt_iff.mpr a.1) ij).mpr a⟩

private lemma finishSmooth (e : Y.X ≃ₜ Z.X)
    (h : ∀ x, matchesAt (charts Y.smooth) (charts Z.smooth) e x) :
    IsDiffeomorphism Y.smooth Z.smooth e := by
  refine ⟨DGlue.smoothOfMatches e.continuous h,e.symm,
    DGlue.smoothOfMatches e.symm.continuous ?_,e.symm_apply_apply,e.apply_symm_apply⟩
  intro z n D f x _
  have a := h _ n D (e.symm ∘ f) x rfl
  rw [show e ∘ e.symm ∘ f = f from funext fun y => e.apply_symm_apply (f y)] at a
  exact a.symm

theorem glue :
  ∀ {d k : ℕ} {A L : Closed.{u} d} (C : Cobordism A L)
    {Y Z : Body.{u} (d+1)} {a : Wall k 0 → C.W.X}
    (s : Attachment C.W Y a) (t : Attachment C.W Z a),
    0 < k → Disjoint (range C.incoming.map) (range a) →
    (∀ x, matchesAt (charts C.W.smooth) (charts Y.smooth) s.old x) →
    (∀ x, matchesAt (charts C.W.smooth) (charts Z.smooth) t.old x) →
    range s.block ⊆ BoundaryData.manifoldInterior Y.smooth →
    ∀ (f : Y.X → Z.X) (U : Set Y.X), f ∘ s.block = t.block → IsOpen U →
    range s.block ⊆ U → InjOn f U → (∀ x ∈ U, Regular Y Z f x) →
    (∀ {m : C.W.X → C.W.X}, EqOn m id (boundary C.W.smooth) →
      (∀ x ∈ boundary C.W.smooth, ∀ᶠ y in 𝓝 x, Regular C.W C.W m y) →
      ∃ H, IsDiffeomorphism C.W.smooth C.W.smooth H ∧
        ∀ x ∈ boundary C.W.smooth, H =ᶠ[𝓝 x] m) →
    ∃ e, IsDiffeomorphism Y.smooth Z.smooth e ∧ EqOn (e ∘ s.old) t.old (range C.incoming.map) := by
  intro d k A L C Y Z a s t _hk _dis hs ht inside f U fb o sub inj reg extend
  let : CompactSpace C.W.X := C.compact
  let : T2Space Y.X := Y.smooth.topologicalManifold.hausdorff
  obtain ⟨r,fix,eq,rg⟩ := pull s t hs ht f U fb o sub inj reg
  have ad : range a ⊆ s.old ⁻¹' U := by
    rintro _ ⟨z,rfl⟩
    exact sub ⟨wall z,((s.meet _ _).mpr ⟨z,rfl,rfl⟩).symm⟩
  have od := o.preimage s.oldEmb.continuous
  obtain ⟨m,fm,rm,nm⟩ := patch s inside _ od ad r fix rg
  obtain ⟨H,hH,germ⟩ := extend fm rm
  have fixed : EqOn H id (boundary C.W.smooth) :=
    fun x hx => (germ x hx).eq_of_nhds.trans (fm hx)
  obtain ⟨e,eo,eb⟩ := glueHomeo s t H hH (fixed.mono s.foot.2.1)
  refine ⟨e,finishSmooth (Y := Y) (Z := Z) e ?_,?_⟩
  · intro y
    by_cases hy : y ∈ range s.block
    · let V := interior {x | e (s.old x) = f (s.old x)}
      have av : range a ⊆ V := by
        intro x hx
        apply mem_interior_iff_mem_nhds.mpr
        filter_upwards [germ x (s.foot.2.1 hx),nm x hx,od.mem_nhds (ad hx)] with z hz hm hd
        exact (congrFun eo z).trans ((congrArg t.old (hz.trans hm)).trans (eq hd))
      have closed := (isOpen_interior (s := {x | e (s.old x) = f (s.old x)})).isClosed_compl
      have miss : y ∉ s.old '' Vᶜ := by
        rintro ⟨x,hx,hxy⟩
        obtain ⟨p,hp⟩ := hy
        obtain ⟨z,hz,_⟩ := (s.meet x p).mp (hxy.trans hp.symm)
        exact hx (av ⟨z,hz⟩)
      have ef : e =ᶠ[𝓝 y] f := by
        filter_upwards [(closed.isCompact.image s.oldEmb.continuous).isClosed.isOpen_compl.mem_nhds miss]
          with w hw
        obtain ⟨x|p,rfl⟩ := s.quotientMap.surjective w
        · have hv : x ∈ V := by
            by_contra h
            exact hw ⟨x,h,rfl⟩
          exact (show V ⊆ {x | e (s.old x) = f (s.old x)} from interior_subset) hv
        · exact (congrFun eb p).trans (congrFun fb p).symm
      intro n D p z hz
      have h (cp : ContinuousAt p z) :
          charts Y.smooth D p z ↔ charts Z.smooth D (e ∘ p) z := by
        subst y
        have E := ef.comp_tendsto cp
        exact ((reg _ (sub hy)).2.2 p z rfl cp).trans
          ⟨fun v => CollarComparison.charts_congr v E.symm,fun v => CollarComparison.charts_congr v E⟩
      exact ⟨fun v => (h v.1).mp v,fun v =>
        (h (e.isEmbedding.toIsInducing.continuousAt_iff.mpr v.1)).mpr v⟩
    · obtain ⟨x,rfl⟩ := offBlock s y hy
      have mem : range s.old ∈ 𝓝 (s.old x) :=
        mem_of_superset ((isCompact_range s.blockEmb.continuous).isClosed.isOpen_compl.mem_nhds hy)
          (fun y h => offBlock s y h)
      apply matchOld (Y := Y) (Z := Z) (e := e) eo s.oldEmb.injective x mem (hs x)
      intro n D p z _
      exact (DGlue.diffeoPlots hH p z).trans (ht _ n D (H ∘ p) z rfl)
  · rintro _ ⟨x,rfl⟩
    exact (congrFun eo _).trans (congrArg t.old (fixed (C.incoming.incl x).property))

end JointTopology.Reorder.Cap
