import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DFillExhaust
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_7
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DExhaustion
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Topology

namespace JointTopology.Fill
open SmoothManifolds ModelData MorseData Set Filter Topology RegularSlab
universe u
variable {M : Type u} [TopologicalSpace M] {K L : Set M}
set_option backward.isDefEq.respectTransparency false

lemma inside : K ⊆ fill K := subset_union_left

lemma compact_fill (hk : IsCompact K) (hf : (exteriors K).Finite) : IsCompact (fill K) :=
  hk.union ((hf.sep (fun C => IsCompact (closure C))).isCompact_biUnion fun _ h => h.2)

section Local
variable [LocallyConnectedSpace M]

lemma comp_closure {U : Set M} (ho : IsOpen U) {x y : M}
    (hy : y ∈ U) (h : y ∈ closure (connectedComponentIn U x)) :
    connectedComponentIn U x = connectedComponentIn U y := by
  obtain ⟨z,hz,hz'⟩ := mem_closure_iff.mp h _ ho.connectedComponentIn (mem_connectedComponentIn hy)
  exact (connectedComponentIn_eq hz').trans (connectedComponentIn_eq hz).symm

lemma outside_iff (hk : IsClosed K) {x : M} (hx : x ∈ Kᶜ) :
    x ∈ fill K ↔ IsCompact (closure (connectedComponentIn Kᶜ x)) := by
  constructor
  · intro h
    obtain ⟨C,hm,hc⟩ := mem_iUnion₂.mp (h.resolve_left hx)
    obtain ⟨⟨y,_,rfl⟩,hc'⟩ := hm
    rwa [← comp_closure hk.isOpen_compl hx hc]
  · intro h
    exact Or.inr (mem_iUnion₂.mpr ⟨_,⟨⟨x,hx,rfl⟩,h⟩,subset_closure (mem_connectedComponentIn hx)⟩)

lemma same (hk : IsClosed K) {x y : M} (hx : x ∈ Kᶜ)
    (hy : y ∈ connectedComponentIn Kᶜ x) : x ∈ fill K ↔ y ∈ fill K := by
  rw [outside_iff hk hx, outside_iff hk (connectedComponentIn_subset _ _ hy),
    connectedComponentIn_eq hy]

lemma escape_fill (hk : IsClosed K) : escapes (fill K) := by
  rintro _ ⟨x,hx,rfl⟩
  have h : x ∈ Kᶜ := fun h => hx (inside h)
  have e : connectedComponentIn (fill K)ᶜ x = connectedComponentIn Kᶜ x :=
    (connectedComponentIn_mono _ (compl_subset_compl.mpr inside)).antisymm
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn h) fun _ hy hh => hx ((same hk h hy).mpr hh))
  rw [e]
  exact fun c => hx ((outside_iff hk h).mpr c)

lemma touch [ConnectedSpace M] (hk : IsClosed K) (hne : K.Nonempty)
    {x : M} (hx : x ∈ Kᶜ) : (closure (connectedComponentIn Kᶜ x) ∩ frontier K).Nonempty := by
  by_contra bad
  have hc : IsClosed (connectedComponentIn Kᶜ x) := by
    apply isClosed_of_closure_subset
    intro y hy
    have h : y ∈ Kᶜ := by
      intro hm
      apply bad
      exact ⟨y,hy,subset_closure hm,fun hi =>
        ((show y ∈ (interior K)ᶜ by rw [← closure_compl]; exact closure_mono (connectedComponentIn_subset _ _) hy))
          hi⟩
    rw [comp_closure hk.isOpen_compl h hy]
    exact mem_connectedComponentIn h
  have eq := (show IsClopen (connectedComponentIn Kᶜ x) from
    ⟨hc,hk.isOpen_compl.connectedComponentIn⟩).eq_univ ⟨x,mem_connectedComponentIn hx⟩
  obtain ⟨y,hy⟩ := hne
  exact connectedComponentIn_subset Kᶜ x (eq.symm ▸ mem_univ y) hy

end Local

/-- A clopen piece missing the outer frontier traps an entire exterior
component. Compact Hausdorff components are intersections of clopen
neighborhoods, so this also treats points on the inner frontier. -/
lemma slab_hits [T2Space M] (hk : IsClosed K) (hl : IsCompact L)
    (he : escapes K) (x : M) (hx : x ∈ L \ interior K) :
    (connectedComponentIn (L \ interior K) x ∩ frontier L).Nonempty := by
  let D := L \ interior K
  have hd : IsCompact D := hl.inter_right isOpen_interior.isClosed_compl
  let : CompactSpace D := isCompact_iff_compactSpace.mp hd
  let z : D := ⟨x,hx⟩
  have step (A : Set D) (ha : IsClopen A) (hz : z ∈ A) :
      ((Subtype.val ⁻¹' frontier L : Set D) ∩ A).Nonempty := by
    by_contra bad
    obtain ⟨O,ho,eq⟩ := isOpen_induced_iff.mp ha.2
    let B := Subtype.val '' A
    have hb : IsCompact B := ha.1.isCompact.image continuous_subtype_val
    have sub : B ⊆ O ∩ interior L := by
      rintro _ ⟨p,hp,rfl⟩
      refine ⟨show p ∈ Subtype.val ⁻¹' O by rwa [eq],?_⟩
      by_contra hn
      exact bad ⟨p,⟨subset_closure p.property.1,hn⟩,hp⟩
    let V := (O ∩ interior L) ∩ Kᶜ
    have vo : IsOpen V := (ho.inter isOpen_interior).inter hk.isOpen_compl
    have vb : V ⊆ B := by
      rintro p ⟨⟨hp,hL⟩,hK⟩
      refine ⟨⟨p,interior_subset hL,fun h => hK (interior_subset h)⟩,?_,rfl⟩
      rw [← eq]
      exact hp
    have xc : x ∈ closure Kᶜ := by rw [closure_compl]; exact hx.2
    obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp xc _ (ho.inter isOpen_interior)
      (sub ⟨z,hz,rfl⟩)
    have trap : connectedComponentIn Kᶜ y ⊆ V :=
      isPreconnected_connectedComponentIn.subset_of_closure_inter_subset vo
        ⟨y,mem_connectedComponentIn hy',hy,hy'⟩
        fun _ h => ⟨sub (closure_minimal vb hb.isClosed h.1),connectedComponentIn_subset _ _ h.2⟩
    exact he _ ⟨y,hy',rfl⟩ (hb.of_isClosed_subset isClosed_closure
      (closure_minimal (trap.trans vb) hb.isClosed))
  have h : ((Subtype.val ⁻¹' frontier L : Set D) ∩ connectedComponent z).Nonempty := by
    rw [connectedComponent_eq_iInter_isClopen]
    exact (isClosed_frontier.preimage continuous_subtype_val).isCompact.inter_iInter_nonempty _
      (fun i => i.2.1.1) fun s => step _ (isClopen_biInter_finset fun i _ => i.2.1)
        (mem_iInter₂.mpr fun i _ => i.2.2)
  obtain ⟨p,hp,hp'⟩ := h
  rw [connectedComponentIn_eq_image hx]
  exact ⟨p.val,⟨p,hp',rfl⟩,hp⟩

variable {m : ℕ} {a : ModelKind} {S : Manifold m a M} {f : M → ℝ} {t : ℝ}

lemma band (hs : IsBoundaryless S) (hf : IsSmoothReal S f)
    (hc : ∀ r, IsCompact (sublevel f r))
    (hr : ∀ p ∈ level f t, ¬ IsCritical S f p) :
    ∃ l r, t ∈ Ioo l r ∧ ProductConclusion S f l r := by
  have cf := scalarContinuous hf
  have hd := ((hc (t+1)).inter_right (regularOpen hf).isClosed_compl).image cf
  have hn : t ∈ ((f '' (sublevel f (t+1) ∩ {p | ¬ IsCritical S f p}ᶜ))ᶜ ∩ Iio (t+1)) := by
    refine ⟨?_,lt_add_one t⟩
    rintro ⟨p,hp,e⟩
    exact hp.2 (hr p e)
  obtain ⟨b,c,⟨hb,hc'⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((hd.isClosed.isOpen_compl.inter isOpen_Iio).mem_nhds hn)
  obtain ⟨l,bl,lt⟩ := exists_between hb
  obtain ⟨r,tr,rc⟩ := exists_between hc'
  refine ⟨l,r,⟨lt,tr⟩,(RegularSlab.interior S f l r (by simp [hs])
    (lt.trans tr) hf ?_ ?_).1⟩
  · exact (hc r).of_isClosed_subset (isClosed_Icc.preimage cf) fun _ h => h.2
  · intro p hp hh
    have h := sub (show f p ∈ Ioo b c from ⟨bl.trans_le hp.1,hp.2.trans_lt rc⟩)
    exact h.1 ⟨p,⟨(show f p < t+1 from h.2).le,fun h' => h' hh⟩,rfl⟩

/-- Project a connected neighborhood to the base of the product collar,
then take its product with the entire positive half interval. -/
lemma patch [LocallyConnectedSpace M] (cf : Continuous f) {l r : ℝ}
    (ht : t ∈ Ioo l r) (prod : ProductConclusion S f l r) (p : M) (hp : f p = t) :
    ∃ y : M, y ∈ (sublevel f t)ᶜ ∧
      ∀ᶠ q in 𝓝 p, q ∈ (sublevel f t)ᶜ → q ∈ connectedComponentIn (sublevel f t)ᶜ y := by
  obtain ⟨_,E,height,_⟩ := prod
  let W := connectedComponentIn (slab f l r) p
  have hw : W ∈ 𝓝 p := connectedComponentIn_mem_nhds
    (mem_of_superset ((isOpen_Ioo.preimage cf).mem_nhds (show f p ∈ Ioo l r by rwa [hp]))
      (preimage_mono Ioo_subset_Icc_self))
  let : PreconnectedSpace W := isPreconnected_iff_preconnectedSpace.mp
    isPreconnected_connectedComponentIn
  let : PreconnectedSpace (Ioc t r) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioc
  let i : W → slab f l r := fun q => ⟨q.val,connectedComponentIn_subset _ _ q.property⟩
  let j : Ioc t r → Icc l r := fun s => ⟨s.val,(ht.1.trans s.property.1).le,s.property.2⟩
  let g : W × Ioc t r → M := fun z => (E ((E.symm (i z.1)).1,j z.2)).val
  have cg : Continuous g := by unfold g i j; fun_prop
  have sub : range g ⊆ (sublevel f t)ᶜ := by
    rintro _ ⟨z,rfl⟩
    change ¬ f (E _).val ≤ t
    rw [height]
    exact z.2.property.1.not_ge
  let w : W × Ioc t r := (⟨p,mem_of_mem_nhds hw⟩,⟨r,ht.2,le_rfl⟩)
  refine ⟨g w,sub (mem_range_self w),?_⟩
  filter_upwards [hw] with q hq hqt
  apply (isPreconnected_range cg).subset_connectedComponentIn (mem_range_self w) sub
  let v : W := ⟨q,hq⟩
  have e : (E.symm (i v)).2.val = f q := by rw [← height, E.apply_symm_apply]
  have h : t < (E.symm (i v)).2.val := e.symm ▸ (lt_of_not_ge hqt : t < f q)
  refine ⟨(v,⟨_,h,(E.symm (i v)).2.property.2⟩),?_⟩
  change (E (E.symm (i v))).val = q
  rw [E.apply_symm_apply]

theorem filling : fillingType.{u} := by
  intro m a M _ _ S hs f hf hc t hr hn
  let := S.topologicalManifold.hausdorff
  let := TopologicalManifold.locallyPathConnectedSpace S.topologicalManifold
  have cf := scalarContinuous hf
  let K := sublevel f t
  have hk : IsClosed K := (hc t).isClosed
  have lev : frontier K ⊆ level f t := by
    intro p h
    refine le_antisymm (hk.closure_eq ▸ h.1 : p ∈ K) (le_of_not_gt fun lt => h.2 ?_)
    exact mem_interior_iff_mem_nhds.mpr (mem_of_superset
      ((isOpen_lt cf continuous_const).mem_nhds lt) fun q h => (show f q < t from h).le)
  obtain ⟨l,r,ht,prod⟩ := band hs hf hc hr
  choose y hy patch' using fun p : level f t => patch cf ht prod p.val p.property
  let V (p : level f t) := {q | q ∈ Kᶜ → q ∈ connectedComponentIn Kᶜ (y p)}
  have hv (p : level f t) : V p ∈ 𝓝 p.val := patch' p
  have fin : (exteriors K).Finite := by
    have cl : IsCompact (level f t) := (hc t).of_isClosed_subset
      (isClosed_eq cf continuous_const) fun _ h => le_of_eq h
    obtain ⟨s,cover⟩ := cl.elim_nhds_subcover' (fun p h => interior (V ⟨p,h⟩)) fun p h =>
      isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr (hv ⟨p,h⟩))
    apply (s.finite_toSet.image (fun p => connectedComponentIn Kᶜ (y p))).subset
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨p,hp,hp'⟩ := touch hk hn hx
    obtain ⟨w,hw,hw'⟩ := mem_iUnion₂.mp (cover (lev hp'))
    obtain ⟨q,hq,hq'⟩ := mem_closure_iff_nhds.mp hp _ (mem_interior_iff_mem_nhds.mp hw')
    exact ⟨w,hw,(connectedComponentIn_eq (hq (connectedComponentIn_subset _ _ hq'))).trans
      (connectedComponentIn_eq hq').symm⟩
  have ck := compact_fill (hc t) fin
  refine ⟨fin,ck,escape_fill hk,hf,hr,?_⟩
  intro p hp
  have hpk : p ∈ K := by
    by_contra h
    have hh : p ∈ fill K := ck.isClosed.closure_eq ▸ hp.1
    exact hp.2 (mem_interior_iff_mem_nhds.mpr
      (mem_of_superset (hk.isOpen_compl.connectedComponentIn.mem_nhds
        (mem_connectedComponentIn (show p ∈ Kᶜ from h))) fun _ hq => (same hk h hq).mp hh))
  have e := lev (show p ∈ frontier K from
    ⟨subset_closure hpk,fun hi => hp.2 (interior_mono inside hi)⟩)
  let w : level f t := ⟨p,e⟩
  have ny : y w ∉ fill K := by
    intro h
    apply hp.2
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hv w] with q hq
    by_cases h' : q ∈ K
    · exact inside h'
    exact (same hk (hy w) (hq h')).mp h
  refine ⟨e,?_⟩
  filter_upwards [hv w] with q hq
  exact propext ⟨fun h => by
    by_contra h'
    exact ny ((same hk (hy w) (hq h')).mpr h),fun h => inside h⟩

lemma high (hf : IsSmoothReal S f) (hc : ∀ r, IsCompact (sublevel f r))
    (hi : ∀ p, IsCritical S f p → ∀ᶠ q in 𝓝 p, IsCritical S f q → q = p) (b : ℝ) :
    ∃ t, b < t ∧ ∀ p ∈ level f t, ¬ IsCritical S f p := by
  let D := sublevel f (b+1) ∩ {p | ¬ IsCritical S f p}ᶜ
  have cd : IsCompact D := (hc _).inter_right (regularOpen hf).isClosed_compl
  obtain ⟨s,_,cover⟩ := cd.elim_nhds_subcover (fun p => {q | IsCritical S f q → q = p})
    fun p hp => hi p (not_not.mp hp.2)
  obtain ⟨t,ht,ht'⟩ := (Ioo_infinite (lt_add_one b)).exists_notMem_finite (s.finite_toSet.image f)
  refine ⟨t,ht.1,?_⟩
  intro p hp h
  obtain ⟨q,hq,e⟩ := mem_iUnion₂.mp (cover (show p ∈ D from
    ⟨le_trans (le_of_eq hp) ht.2.le,fun hn => hn h⟩))
  exact ht' ⟨q,hq,(congrArg f (e h)).symm.trans hp⟩

theorem sequence : sequenceType.{u} := by
  intro m a M _ _ S hs hm hnc
  let := S.topologicalManifold.hausdorff
  obtain ⟨_,f,_,_,_,_,hb,hc,hf,hi,_⟩ := Exhaustion.exhaustion S hs (by omega)
  have cf := scalarContinuous hf.1
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  let State := {K : Set M // IsCompact K ∧ escapes K}
  have start : escapes (∅ : Set M) := by
    rintro _ ⟨x,hx,rfl⟩
    rw [compl_empty, isPreconnected_univ.connectedComponentIn (mem_univ x), closure_univ]
    exact hnc
  have nextLevel (j : ℕ) (A : State) : ∃ t : ℝ, (j : ℝ) < t ∧
      A.val ⊆ interior (sublevel f t) ∧
      IsCompact (fill (sublevel f t)) ∧ escapes (fill (sublevel f t)) ∧
      regularSide S f t (fill (sublevel f t)) := by
    obtain ⟨b,hb'⟩ := (A.property.1.image cf).bddAbove
    obtain ⟨t,ht,hr⟩ := high hf.1 hc hi (max b (max (f p) j))
    obtain ⟨bt,hp,jt⟩ := (show b < t ∧ f p < t ∧ (j : ℝ) < t by simpa [max_lt_iff] using ht)
    refine ⟨t,jt,?_,(filling S hs f hf.1 hc t hr ⟨p,hp.le⟩).2⟩
    intro q hq
    have lt := lt_of_le_of_lt (hb' (mem_image_of_mem f hq)) bt
    exact mem_interior_iff_mem_nhds.mpr (mem_of_superset
      ((isOpen_lt cf continuous_const).mem_nhds lt) fun z h => (show f z < t from h).le)
  choose r large sub good using nextLevel
  let A : ℕ → State := Nat.rec ⟨∅,isCompact_empty,start⟩ fun j B =>
    ⟨fill (sublevel f (r j B)),(good j B).1,(good j B).2.1⟩
  refine ⟨f,fun j => r j (A j),fun j => (A j).val,hf,hb,hc,rfl,?_,?_⟩
  · intro x
    obtain ⟨j,hj⟩ := exists_nat_gt (f x)
    have lt := hj.trans (large j (A j))
    refine ⟨j+1,interior_mono (inside (K := sublevel f (r j (A j)))) ?_⟩
    exact mem_interior_iff_mem_nhds.mpr (mem_of_superset
      ((isOpen_lt cf continuous_const).mem_nhds lt) fun z h => (show f z < r j (A j) from h).le)
  · intro j
    exact ⟨(A j).property.1,(A j).property.2,sub j (A j),inside,
      (sub j (A j)).trans (interior_mono inside),rfl,(good j (A j)).2.2,
      slab_hits (A j).property.1.isClosed (A (j+1)).property.1 (A j).property.2⟩

end JointTopology.Fill
