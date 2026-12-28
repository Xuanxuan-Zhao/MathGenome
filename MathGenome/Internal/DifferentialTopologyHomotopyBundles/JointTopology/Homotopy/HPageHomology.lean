import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HPageHomology

namespace JointTopology.HPages.FilteredChain
noncomputable section
universe u

theorem differential_laws_conditional : differentialLaws.{u} := by
  intro C r p n s m hs hm
  refine ⟨fun x => rfl, ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  change QuotientAddGroup.mk (C.cycleD r s m (s-r) (m-1) rfl rfl
    (C.cycleD r p n s m hs hm x)) = (0 : C.E r (s-r) (m-1))
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  change C.d _ _ rfl (C.d n m hm x.val) ∈ C.denom _ _ _
  rw [C.dd]
  exact AddSubgroup.zero_mem _

theorem differential_natural_conditional : naturality.{u} := by
  intro C D g
  have h (r p n : ℤ) : C.rel r p n ≤ (D.rel r p n).comap (g.onZ r p n) := by
    intro x hx
    change x.val ∈ C.denom r p n at hx
    change g.f n x.val ∈ D.denom r p n
    obtain ⟨y, hy, z, hz, e⟩ := AddSubgroup.mem_sup.mp hx
    obtain ⟨w, hw, rfl⟩ := hz
    rw [← e, map_add, g.comm]
    exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left (g.onZ _ _ _ ⟨y,hy⟩).property)
      (AddSubgroup.mem_sup_right ⟨g.f _ w, (g.onZ _ _ _ ⟨w,hw⟩).property, rfl⟩)
  refine ⟨fun r p n => QuotientAddGroup.map _ _ _ (h r p n), fun _ _ _ _ => rfl, ?_⟩
  intro r p n s m hs hm y
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  exact congrArg (QuotientAddGroup.mk (s := D.rel r s m))
    (show g.onZ r s m (C.cycleD r p n s m hs hm x) =
      D.cycleD r p n s m hs hm (g.onZ r p n x) from Subtype.ext (g.comm _ _ _ _))

private theorem compareQuotients {G K : Type u} [AddCommGroup G] [AddCommGroup K]
    (N : AddSubgroup G) (M : AddSubgroup K) (f : G →+ K)
    (sur : Function.Surjective f) (test : ∀ x, f x ∈ M ↔ x ∈ N) :
    ∃ e : G ⧸ N ≃+ K ⧸ M, ∀ x, QuotientAddGroup.mk (f x) = e (QuotientAddGroup.mk x) := by
  let q := QuotientAddGroup.map N M f (fun x h => (test x).mpr h)
  have bij : Function.Bijective q := by
    constructor
    · intro a b h
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective a
      obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective b
      apply QuotientAddGroup.eq.mpr
      apply (test _).mp
      rw [map_add, map_neg]
      exact QuotientAddGroup.eq.mp h
    · intro y
      obtain ⟨b,rfl⟩ := QuotientAddGroup.mk_surjective y
      obtain ⟨x,rfl⟩ := sur b
      exact ⟨QuotientAddGroup.mk x, rfl⟩
  exact ⟨AddEquiv.ofBijective q bij, fun _ => rfl⟩

variable (C : FilteredChain.{u}) (p n : ℤ)

private theorem zeroZ (x : C.C n) : x ∈ C.Z (1-1) p n ↔ x ∈ C.F p n := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  rw [show p-(1-1) = p by omega]
  exact C.preserves _ _ _ _ h

private def toLayerCycles :
    C.Z 1 p n →+ (C.layerD p n (n-1) rfl).ker :=
  ((QuotientAddGroup.mk' (C.lower p n)).comp
    ((C.Z 1 p n).subtype.codRestrict (C.F p n) fun x => x.property.1)).codRestrict _
      fun x => by
        apply AddMonoidHom.mem_ker.mpr
        exact (QuotientAddGroup.eq_zero_iff (N := C.lower p (n-1))
          ⟨C.d _ _ rfl x.val, C.preserves _ _ _ _ x.property.1⟩).mpr x.property.2

private theorem layerIso :
    ∃ e : C.E 1 p n ≃+ C.layerH p n, ∀ x : C.Z 1 p n,
      QuotientAddGroup.mk (toLayerCycles C p n x) = e (QuotientAddGroup.mk x) := by
  apply compareQuotients _ _ (toLayerCycles C p n)
  · rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective y
    have h := (QuotientAddGroup.eq_zero_iff (N := C.lower p (n-1))
      ⟨C.d _ _ rfl x.val, C.preserves _ _ _ _ x.property⟩).mp
        (AddMonoidHom.mem_ker.mp hy)
    exact ⟨⟨x.val,x.property,h⟩,Subtype.ext rfl⟩
  · intro x
    change C.layerRep p n x ∈ (C.layerD p (n+1) n (by omega)).range ↔
      x.val ∈ C.denom 1 p n
    unfold denom
    rw [show p+1-1 = p by omega]
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨w,rfl⟩ := QuotientAddGroup.mk_surjective y
      let d := C.d (n+1) n (by omega)
      change QuotientAddGroup.mk (s := C.lower p n) ⟨d w.val,C.preserves _ _ _ _ w.property⟩ =
        QuotientAddGroup.mk ⟨x.val,x.property.1⟩ at hy
      have h := QuotientAddGroup.eq.mp hy
      change -d w.val + x.val ∈ C.F (p-1) n at h
      exact AddSubgroup.mem_sup.mpr ⟨_,(zeroZ _ _ _ _).mpr h, d w.val,
        ⟨w.val,(zeroZ _ _ _ _).mpr w.property,rfl⟩, by rw [add_comm, add_neg_cancel_left]⟩
    · intro hx
      obtain ⟨a,ha,b,hb,e⟩ := AddSubgroup.mem_sup.mp hx
      obtain ⟨w,hw,rfl⟩ := hb
      refine ⟨QuotientAddGroup.mk ⟨w,(zeroZ _ _ _ _).mp hw⟩, ?_⟩
      let d := C.d (n+1) n (by omega)
      change QuotientAddGroup.mk (s := C.lower p n) ⟨d w,C.preserves _ _ _ _ ((zeroZ _ _ _ _).mp hw)⟩ =
        QuotientAddGroup.mk ⟨x.val,x.property.1⟩
      apply QuotientAddGroup.eq.mpr
      change -d w + x.val ∈ C.F (p-1) n
      change a + d w = x.val at e
      rw [← e, add_comm a, neg_add_cancel_left]
      exact (zeroZ _ _ _ _).mp ha

theorem first_page_conditional : firstPage.{u} := by
  intro A
  let e := fun p n => (layerIso A p n).choose
  have he := fun p n => (layerIso A p n).choose_spec
  let δ : ∀ p n, A.layerH p n →+ A.layerH (p-1) (n-1) := fun p n => (e (p-1) (n-1)).toAddMonoidHom.comp
    ((A.differential 1 p n (p-1) (n-1) rfl rfl).comp (e p n).symm.toAddMonoidHom)
  have square (p n) (y : A.E 1 p n) : δ p n (e p n y) =
      e (p-1) (n-1) (A.differential 1 p n (p-1) (n-1) rfl rfl y) := by
    simp [δ]
  refine ⟨e, δ, fun p n x => ⟨toLayerCycles A p n x,rfl,he p n x⟩, ?_, square⟩
  intro p n x c hc
  let b := A.cycleD 1 p n (p-1) (n-1) rfl rfl x
  refine ⟨toLayerCycles A _ _ b,rfl,?_⟩
  rw [show c = toLayerCycles A p n x from Subtype.ext hc, he, he]
  exact square p n _

variable (r : ℤ)

private def toPageCycles :
    C.Z (r+1) p n →+ (C.differential r p n (p-r) (n-1) rfl rfl).ker :=
  ((QuotientAddGroup.mk' (C.rel r p n)).comp
    (show C.Z (r+1) p n →+ C.Z r p n from
      { toFun := C.forgetStep r p n
        map_zero' := rfl
        map_add' := fun _ _ => rfl })).codRestrict _ fun x => by
    apply AddMonoidHom.mem_ker.mpr
    apply (QuotientAddGroup.eq_zero_iff (N := C.rel r (p-r) (n-1))
      (C.cycleD r p n _ _ rfl rfl (C.forgetStep r p n x))).mpr
    change C.d n (n-1) rfl x.val ∈ C.denom r (p-r) (n-1)
    apply AddSubgroup.mem_sup_left
    refine ⟨?_, ?_⟩
    · rw [show p-r-1 = p-(r+1) by omega]
      exact x.property.2
    · change C.d _ _ rfl (C.d n (n-1) rfl x.val) ∈ C.F _ _
      rw [C.dd]
      exact AddSubgroup.zero_mem _

private theorem splitTarget (m : ℤ) (hm : m = n-1) (z : C.C m)
    (hz : z ∈ C.denom r (p-r) m) :
    ∃ y ∈ C.Z (r-1) (p-1) n, z - C.d n m hm y ∈ C.F (p-(r+1)) m := by
  have hn : n = m+1 := by omega
  subst n
  obtain ⟨a,ha,b,hb,e⟩ := AddSubgroup.mem_sup.mp hz
  obtain ⟨w,hw,rfl⟩ := hb
  rw [show p-r+r-1 = p-1 by omega] at hw
  refine ⟨w,hw,?_⟩
  rw [← e, add_sub_cancel_right, show p-(r+1) = p-r-1 by omega]
  exact ha.1

private theorem pageSurj : Function.Surjective (toPageCycles C p n r) := by
  rintro ⟨y,hy⟩
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective y
  have hz := (QuotientAddGroup.eq_zero_iff (N := C.rel r (p-r) (n-1))
    (C.cycleD r p n _ _ rfl rfl x)).mp (AddMonoidHom.mem_ker.mp hy)
  obtain ⟨w,hw,he⟩ := splitTarget C p n r (n-1) rfl (C.d _ _ rfl x.val) hz
  have hx : x.val - w ∈ C.Z (r+1) p n := by
    refine ⟨(C.F p n).sub_mem x.property.1 (C.mono (show p-1 ≤ p by omega) _ hw.1), ?_⟩
    change C.d _ _ rfl (x.val - w) ∈ C.F _ _
    rw [map_sub]
    exact he
  refine ⟨⟨_,hx⟩,Subtype.ext ?_⟩
  change QuotientAddGroup.mk (s := C.rel r p n) (C.forgetStep r p n ⟨_,hx⟩) =
    QuotientAddGroup.mk x
  apply QuotientAddGroup.eq.mpr
  change -(x.val - w) + x.val ∈ C.denom r p n
  rw [neg_sub, sub_add_cancel]
  exact AddSubgroup.mem_sup_left hw

private theorem boundaryTest (x : C.Z (r+1) p n) :
    QuotientAddGroup.mk (s := C.rel r p n) (C.forgetStep r p n x) ∈
      (C.differential r (p+r) (n+1) p n (by omega) (by omega)).range ↔
      x.val ∈ C.denom (r+1) p n := by
  let d := C.d (n+1) n (by omega)
  have reduce (w : C.Z r (p+r) (n+1)) :
      C.differential r (p+r) (n+1) p n (by omega) (by omega) (QuotientAddGroup.mk w) =
        QuotientAddGroup.mk (C.forgetStep r p n x) ↔
        -d w.val + x.val ∈ C.denom r p n := by
    exact QuotientAddGroup.eq (s := C.rel r p n)
      (a := C.cycleD r (p+r) (n+1) p n (by omega) (by omega) w)
      (b := C.forgetStep r p n x)
  have bound : x.val ∈ C.denom (r+1) p n ↔
      x.val ∈ C.Z r (p-1) n ⊔ (C.Z r (p+r) (n+1)).map d := by
    unfold denom
    rw [show r+1-1 = r by omega, show p+(r+1)-1 = p+r by omega]
  rw [bound]
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨w,rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨a,ha,b,hb,e⟩ := AddSubgroup.mem_sup.mp ((reduce w).mp hy)
    obtain ⟨v,hv,rfl⟩ := hb
    have ev : v ∈ C.Z r (p+r) (n+1) := by
      refine ⟨C.mono (show p+r-1 ≤ p+r by omega) _ hv.1, ?_⟩
      rw [show p+r-r = p+r-1-(r-1) by omega]
      exact hv.2
    have eq : a + d (v+w.val) = x.val := by
      rw [map_add, ← add_assoc, e, add_comm (-d w.val), add_assoc, neg_add_cancel, add_zero]
    have ea : a ∈ C.Z r (p-1) n := by
      refine ⟨ha.1, ?_⟩
      have h : C.d _ _ rfl x.val ∈ C.F (p-(r+1)) (n-1) := x.property.2
      rw [← eq, map_add, show C.d _ _ rfl (d (v+w.val)) = 0 from C.dd _ _ _ _ _ _,
        add_zero, show p-(r+1) = p-1-r by omega] at h
      exact h
    exact AddSubgroup.mem_sup.mpr ⟨a,ea,_,⟨_,AddSubgroup.add_mem _ ev w.property,rfl⟩,eq⟩
  · intro h
    obtain ⟨a,ha,b,hb,e⟩ := AddSubgroup.mem_sup.mp h
    obtain ⟨w,hw,rfl⟩ := hb
    refine ⟨QuotientAddGroup.mk ⟨w,hw⟩, (reduce ⟨w,hw⟩).mpr ?_⟩
    change -d w + x.val ∈ C.denom r p n
    rw [← e, add_comm a, neg_add_cancel_left]
    exact AddSubgroup.mem_sup_left
      ⟨ha.1, C.mono (show p-1-r ≤ p-1-(r-1) by omega) _ ha.2⟩

theorem page_step_conditional : pageStep.{u} := by
  intro A r p n _
  let out := A.differential r p n (p-r) (n-1) rfl rfl
  let inc := A.differential r (p+r) (n+1) p n (by omega) (by omega)
  obtain ⟨e, he⟩ := compareQuotients (A.rel (r+1) p n)
    (inc.range.comap out.ker.subtype) (toPageCycles A p n r)
    (pageSurj A p n r) (boundaryTest A p n r)
  exact ⟨e, fun x => ⟨toPageCycles A p n r x,rfl,he x⟩⟩

end
end JointTopology.HPages.FilteredChain

universe v8_closure_42d1775a49207212_u0
theorem _root_.«JointTopology».«HPages».«FilteredChain».«differential_laws» : _root_.«JointTopology».«HPages».«FilteredChain».«differentialLaws».{v8_closure_42d1775a49207212_u0} :=
  @_root_.«JointTopology».«HPages».«FilteredChain».«differential_laws_conditional».{v8_closure_42d1775a49207212_u0}
theorem _root_.«JointTopology».«HPages».«FilteredChain».«differential_natural» : _root_.«JointTopology».«HPages».«FilteredChain».«naturality».{v8_closure_42d1775a49207212_u0} :=
  @_root_.«JointTopology».«HPages».«FilteredChain».«differential_natural_conditional».{v8_closure_42d1775a49207212_u0}
theorem _root_.«JointTopology».«HPages».«FilteredChain».«first_page» : _root_.«JointTopology».«HPages».«FilteredChain».«firstPage».{v8_closure_42d1775a49207212_u0} :=
  @_root_.«JointTopology».«HPages».«FilteredChain».«first_page_conditional».{v8_closure_42d1775a49207212_u0}
theorem _root_.«JointTopology».«HPages».«FilteredChain».«page_step» : _root_.«JointTopology».«HPages».«FilteredChain».«pageStep».{v8_closure_42d1775a49207212_u0} :=
  @_root_.«JointTopology».«HPages».«FilteredChain».«page_step_conditional».{v8_closure_42d1775a49207212_u0}
