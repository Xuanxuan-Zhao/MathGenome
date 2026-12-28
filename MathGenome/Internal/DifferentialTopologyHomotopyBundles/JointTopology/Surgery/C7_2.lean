import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C7_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SHeightPushforward
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_7
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Applications.InvarianceDomain

noncomputable section
namespace JointTopology.Marking
open SmoothManifolds HandleData MorseData RegularSlab Filter Topology Set
universe u
variable {n : ℕ} {a : ModelKind} {X : Type u} [TopologicalSpace X]
  {A B : Manifold n a X} {C : Manifold (n+1) .halfSpace (X × unitInterval)}

private abbrev H (z : X × unitInterval) := z.2.val

private lemma smoothH (h : IsSubmersiveHeight C) : IsSmoothReal C H := by
  intro p
  refine ⟨continuousAt_pi.mpr fun _ => (continuous_subtype_val.comp continuous_snd).continuousAt, ?_⟩
  intro c hc hp
  obtain ⟨U,ho,hu,G,hG,e,_⟩ := h p c hc hp
  refine ⟨U,ho,hu,fun z _ => G z,contDiffOn_pi.mpr fun _ => hG,?_⟩
  filter_upwards [e] with y hy
  exact funext fun _ => hy

private lemma regularH (h : IsSubmersiveHeight C) (z : X × unitInterval)
    (hz : z ∉ boundary C) : ¬ IsCritical C H z := by
  rintro ⟨c,G,⟨hc,hp,U,ho,hu,hG,eG⟩,zero⟩
  obtain ⟨V,hv,hw,F,hF,eF,sur⟩ := h z c hc hp
  have hi : (c z).val ∈ _root_.interior (modelSet (n+1) .halfSpace) := by
    by_contra hn
    exact hz ⟨c,hc,hp,(mem_modelFace_iff_not_mem_interior _).mpr hn⟩
  have eq : F =ᶠ[𝓝 (c z).val] G := by
    rw [← nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hi),
      ← map_nhds_subtype_val]
    have ht : Tendsto c.symm (𝓝 (c z)) (𝓝 z) := by
      simpa only [ContinuousAt,c.left_inv hp] using c.symm.continuousAt (c.map_source hp)
    change ∀ᶠ y in 𝓝 (c z), F y.val = G y.val
    filter_upwards [ht.eventually (eF.trans eG.symm),
      c.open_target.eventually_mem (c.map_source hp)] with y ey hy
    simpa only [c.right_inv hy] using ey
  obtain ⟨v,hv⟩ := sur 1
  rw [eq.fderiv_eq,zero] at hv
  exact zero_ne_one hv

private abbrev ES (m : ℕ) := EuclideanSpace ℝ (Fin m)

private lemma openImage {Y : Type} [TopologicalSpace Y] {p : Y}
    {j : Y → ES (n+1)} (hj : IsEmbedding j) (hm : map j (𝓝 p) = 𝓝 (j p))
    {U : Set Y} (hu : U ∈ 𝓝 p) {f : Y → ES (n+1)}
    (hf : ContinuousOn f U) (hi : InjOn f U) :
    f '' U ∈ 𝓝 (f p) := by
  let V := _root_.interior (j '' U)
  have hp : j p ∈ V := mem_interior_iff_mem_nhds.mpr (hm ▸ image_mem_map hu)
  let g : V → Y := fun y => hj.toHomeomorph.symm
    ⟨y.val, image_subset_range j U (interior_subset y.property)⟩
  have eg (y : V) : j (g y) = y.val :=
    congrArg Subtype.val (hj.toHomeomorph.apply_symm_apply _)
  have cg : Continuous g :=
    hj.toHomeomorph.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
  have sub (y : V) : g y ∈ U := by
    obtain ⟨x,hx,ex⟩ := interior_subset y.property
    exact hj.injective (ex.trans (eg y).symm) ▸ hx
  have op := P202.InvarianceDomain.isOpenMap_injection n V isOpen_interior (f ∘ g)
    (hf.comp_continuous cg sub) (by
      intro x y e
      exact Subtype.ext ((eg x).symm.trans ((congrArg j (hi (sub x) (sub y) e)).trans (eg y))))
  refine mem_of_superset ((op univ isOpen_univ).mem_nhds (x := f p) ?_) ?_
  · exact ⟨⟨j p,hp⟩,mem_univ _,congrArg f (hj.injective (eg ⟨j p,hp⟩))⟩
  · rintro _ ⟨x,_,rfl⟩
    exact ⟨_,sub x,rfl⟩

-- Interior time coordinates give Euclidean neighborhoods in the underlying
-- product. Invariance of domain makes their cylinder chart images interior.
private lemma away (hA : IsClosedManifold A) (C : Manifold (n+1) .halfSpace (X × unitInterval))
    (z : X × unitInterval) (ht : H z ∈ Ioo (0 : ℝ) 1) : z ∉ boundary C := by
  rintro ⟨d,hd,hz,face⟩
  obtain ⟨c,hc,hx⟩ := A.smoothStructure.property.1.1 z.1
  have hc' : (c z.1).val ∈ _root_.interior (modelSet n a) := by
    by_contra hn
    exact (show z.1 ∉ boundary A by rw [hA.2]; simp)
      ⟨c,hc,hx,(mem_modelFace_iff_not_mem_interior _).mpr hn⟩
  obtain ⟨L⟩ : Nonempty ((Euclidean n × ℝ) ≃L[ℝ] ES (n+1)) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by
      simp [ES,Euclidean,Module.finrank_prod])
  let R := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n+1) => ℝ)).symm
  let j : ModelSpace n a × unitInterval → Euclidean n × ℝ := Prod.map Subtype.val Subtype.val
  let p := (c z.1,z.2)
  have hm : map j (𝓝 p) = 𝓝 (j p) := by
    have hu : unitInterval ∈ 𝓝 z.2.val := Icc_mem_nhds ht.1 ht.2
    unfold p j
    rw [nhds_prod_eq,← prod_map_map_eq',map_nhds_subtype_val,map_nhds_subtype_val,
      nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hc'),
      nhdsWithin_eq_nhds.mpr hu,nhds_prod_eq]
    rfl
  let e := c.symm.prod (OpenPartialHomeomorph.refl unitInterval)
  have ep : e p = z := Prod.ext (c.left_inv hx) rfl
  let U := e.source ∩ e ⁻¹' d.source
  have hu : U ∈ 𝓝 p := (e.isOpen_inter_preimage d.open_source).mem_nhds
    ⟨⟨c.map_source hx,mem_univ _⟩,show e p ∈ d.source by rw [ep]; exact hz⟩
  have hj : IsEmbedding j := IsEmbedding.prodMap IsEmbedding.subtypeVal IsEmbedding.subtypeVal
  let f := fun y => R (d (e y)).val
  have hf : ContinuousOn f U := R.continuous.comp_continuousOn
    (continuous_subtype_val.comp_continuousOn
      (d.continuousOn.comp (e.continuousOn.mono inter_subset_left) (fun _ hy => hy.2)))
  have hi : InjOn f U := fun _ h _ k eq => e.injOn h.1 k.1
    (d.injOn h.2 k.2 (Subtype.ext (R.injective eq)))
  have hh := openImage (L.toHomeomorph.isEmbedding.comp hj)
    (p := p) (by rw [← map_map, hm]; exact L.toHomeomorph.map_nhds_eq _) hu hf hi
  apply (mem_modelFace_iff_not_mem_interior _).mp face
  apply mem_interior_iff_mem_nhds.mpr
  have he : f p = R (d z).val := by unfold f; rw [ep]
  rw [he] at hh
  apply mem_of_superset (R.continuous.continuousAt.preimage_mem_nhds hh)
  rintro y ⟨w,_,hw⟩
  exact R.injective hw ▸ (d (e w)).property

private lemma pullPlot {Y : Type u} [TopologicalSpace Y]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {i : Y → E} {g : Y → Euclidean n} {d : ℕ} {s : Set (Euclidean d)}
    {f : s → Y} {x : s} (h : JointExtension i g (f x))
    (hf : ContinuousAt f x) (hi : ambient i s f x) : ambient g s f x := by
  obtain ⟨U,ho,hu,F,hF,eF⟩ := h
  obtain ⟨V,hv,hw,G,hG,eG⟩ := hi
  have hg : G x.val ∈ U := by rw [eG.eq_of_nhds]; exact hu
  refine ⟨V ∩ G ⁻¹' U,hG.continuousOn.isOpen_inter_preimage hv ho,⟨hw,hg⟩,
    F ∘ G,hF.comp (hG.mono inter_subset_left) (fun _ ht => ht.2),?_⟩
  filter_upwards [eG,hf.eventually eF] with y ey hy
  exact (congrArg F ey).trans hy

private def Slice (A : Manifold n a X) (C : Manifold (n+1) .halfSpace (X × unitInterval))
    (t : unitInterval) : Prop :=
  ∀ {d : ℕ} (s : Set (Euclidean d)) (g : s → X) (x : s),
    charts A s g x ↔ charts C s (fun y => (g y,t)) x

private lemma slices {t : unitInterval} (h : HasProductCollar A C t) :
    ∀ᶠ r in 𝓝 t, Slice A C r := by
  obtain ⟨V,hv,h⟩ := h
  filter_upwards [hv] with r hr
  intro d s g x
  let f := fun y => (g y,r)
  constructor
  · intro hg
    have cf : ContinuousAt f x := hg.1.prodMk_nhds continuousAt_const
    refine ⟨cf,?_⟩
    intro b hb hp
    obtain ⟨c,hc,hx⟩ := A.smoothStructure.property.1.1 (g x)
    apply pullPlot (h (f x) hr c hc b hb hx hp).1 cf
    obtain ⟨U,ho,hu,F,hF,e⟩ := hg.2 c hc hx
    refine ⟨U,ho,hu,fun z => (F z,r.val),hF.prodMk contDiffOn_const,?_⟩
    filter_upwards [e] with y hy
    exact Prod.ext hy rfl
  · intro hf
    refine ⟨continuous_fst.continuousAt.comp hf.1,?_⟩
    intro c hc hx
    obtain ⟨b,hb,hp⟩ := C.smoothStructure.property.1.1 (f x)
    exact pullPlot (f := f) (h (f x) hr c hc b hb hx hp).2.1 hf.1 (hf.2 b hb hp)

private lemma chooseSlices (ha : HasProductCollar A C 0) (hb : HasProductCollar B C 1) :
    ∃ l r : unitInterval, 0 < l.val ∧ l.val < r.val ∧ r.val < 1 ∧ Slice A C l ∧ Slice B C r := by
  have h : (0 : unitInterval) < 1 := zero_lt_one
  obtain ⟨b,hb',bs⟩ := (nhdsGT_basis_of_exists_gt ⟨_,h⟩).mem_iff.mp
    (mem_nhdsWithin_of_mem_nhds (slices ha))
  obtain ⟨l,hl,hlb⟩ := exists_between hb'
  have hl1 := hlb.trans_le (show b ≤ 1 from b.property.2)
  obtain ⟨c,hc,cs⟩ := (nhdsLT_basis_of_exists_lt ⟨_,hl1⟩).mem_iff.mp
    (mem_nhdsWithin_of_mem_nhds (slices hb))
  obtain ⟨r,hr,hr1⟩ := exists_between (max_lt hl1 hc)
  exact ⟨l,r,hl,(le_max_left _ _).trans_lt hr,hr1,bs ⟨hl,hlb⟩,
    cs ⟨(le_max_right _ _).trans_lt hr,hr1⟩⟩

private lemma extract {l r : unitInterval} (hlt : l.val < r.val)
    (hl : Slice A C l) (hr : Slice B C r)
    (prod : ProductConclusion C H l.val r.val) : HasIsotopicDiffeomorphism A B := by
  obtain ⟨_,E,time,base,plots⟩ := prod
  let J := Icc l.val r.val
  let i : J := ⟨l.val,le_rfl,hlt.le⟩
  let o : J := ⟨r.val,hlt.le,le_rfl⟩
  let q : X → level H l.val := fun x => ⟨(x,l),rfl⟩
  let v : J → unitInterval := fun t => ⟨t.val,l.property.1.trans t.property.1,
    t.property.2.trans r.property.2⟩
  let w : X × J → slab H l.val r.val := fun z => ⟨(z.1,v z.2),z.2.property⟩
  let F := fun z : X × J => (E (q z.1,z.2)).val.1
  let G := fun z : X × J => (E.symm (w z)).1.val.1
  have cq : Continuous q := (continuous_id.prodMk continuous_const).subtype_mk _
  have cv : Continuous v := continuous_subtype_val.subtype_mk _
  have cw : Continuous w := (continuous_fst.prodMk (cv.comp continuous_snd)).subtype_mk _
  have cf : Continuous F := (E.continuous.comp
    ((cq.comp continuous_fst).prodMk continuous_snd)).subtype_val.fst
  have cg : Continuous G := (E.symm.continuous.comp cw).fst.subtype_val.fst
  have forward (x : X) (t : J) : w (F (x,t),t) = E (q x,t) :=
    Subtype.ext (Prod.ext rfl (Subtype.ext (time (q x,t)).symm))
  have backward (x : X) (t : J) : (q (G (x,t)),t) = E.symm (w (x,t)) := by
    have he := time (E.symm (w (x,t)))
    rw [E.apply_symm_apply] at he
    exact Prod.ext (Subtype.ext (Prod.ext rfl (Subtype.ext (E.symm (w (x,t))).1.property.symm)))
      (Subtype.ext he)
  let D : J → X ≃ₜ X := fun t => {
    toFun := fun x => F (x,t)
    invFun := fun x => G (x,t)
    left_inv := by
      intro x
      change (E.symm (w (F (x,t),t))).1.val.1 = x
      rw [forward,E.symm_apply_apply]
    right_inv := by
      intro x
      change (E (q (G (x,t)),t)).val.1 = x
      rw [backward,E.apply_symm_apply]
    continuous_toFun := cf.comp (continuous_id.prodMk continuous_const)
    continuous_invFun := cg.comp (continuous_id.prodMk continuous_const) }
  have matchTop : ∀ x, matchesAt (charts A) (charts B) (D o) x := by
    intro x d s g y _
    refine (hl s g y).trans (Iff.trans ?_ (hr s (D o ∘ g) y).symm)
    change _ ↔ charts C s (fun z => (D o (g z),r)) y
    let k := fun z => (q (g z),o)
    have he : (fun z => (D o (g z),r)) = Subtype.val ∘ E ∘ k :=
      funext fun z => congrArg Subtype.val (forward (g z) o)
    rw [he,← show pair (restricted C (level H l.val)) (ambient Subtype.val) s k y ↔
        charts C s (Subtype.val ∘ E ∘ k) y from plots _ d s k y rfl]
    exact ⟨fun h => ⟨h,univ,isOpen_univ,mem_univ _,fun _ => r.val,contDiffOn_const,.rfl⟩,
      fun h => h.1⟩
  have invTop : ∀ x, matchesAt (charts B) (charts A) (D o).symm x := by
    intro x d s g y _
    simpa only [Function.comp_assoc, Homeomorph.self_comp_symm, Function.id_comp,
      Function.comp_def, Homeomorph.apply_symm_apply] using
      (matchTop _ d s ((D o).symm ∘ g) y rfl).symm
  let T := Icc.convexComb i o
  have ct := continuous_fst.prodMk ((Icc.continuous_convexComb i o).comp
    (continuous_snd (X := X)))
  refine ⟨D o,⟨DGlue.smoothOfMatches (D o).continuous matchTop,
    DGlue.smoothOfMatches (D o).symm.continuous invTop⟩,D ∘ T,?_,?_,cf.comp ct,cg.comp ct⟩
  · simp only [Function.comp_apply,T,Icc.convexComb_zero]
    exact Homeomorph.ext fun x => congrArg Prod.fst (base (q x,i) rfl)
  · simp [T]

theorem concordance : Contracts.concordanceType.{u} := by
  intro n a X _ A B hA
  refine ⟨?_,heightPushforward A B hA⟩
  rintro ⟨C,ha,hb,hs⟩
  obtain ⟨l,r,hl,lt,hr,sl,sr⟩ := chooseSlices ha hb
  have away' : Disjoint (slab H l.val r.val) (boundary C) :=
    Set.disjoint_left.mpr fun z hz => away hA C z ⟨hl.trans_le hz.1,hz.2.trans_lt hr⟩
  let _ := hA.1
  have hk : IsCompact (slab (H (X := X)) l.val r.val) :=
    (isClosed_Icc.preimage (continuous_subtype_val.comp continuous_snd)).isCompact
  exact extract lt sl sr (interiorProduct away' lt (smoothH hs) hk
    (fun z hz => regularH hs z (Set.disjoint_left.mp away' hz)))

end JointTopology.Marking
