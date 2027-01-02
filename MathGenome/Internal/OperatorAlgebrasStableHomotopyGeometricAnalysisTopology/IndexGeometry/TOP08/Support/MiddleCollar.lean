import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MiddleCollar
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.WhitneyDisk
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DDiskCollar

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter IndexGeometry.GEO12 IndexGeometry.TOP08.Whitney
namespace IndexGeometry.TOP08.MiddleCollar
variable {M : Manifold} {p : ℕ} {A B : Sheet M p} {H : Plane → M}

abbrev seg := Icc (-1:ℝ) 1

theorem onSheet (A : Sheet M p) {t : ℝ} (ht : t ∈ seg) :
    A.f (t,0) ∈ A.points := ⟨_, A.contains t ht, rfl⟩

theorem sheet_inj (A : Sheet M p) : InjOn A.f A.U := by
  intro x hx y hy h
  exact congrArg Subtype.val (A.embedded.2.1.injective
    (show A.U.domRestrict A.f ⟨x,hx⟩ = A.U.domRestrict A.f ⟨y,hy⟩ from h))

theorem corner {t : ℝ} (ht : t ∈ ({-1,1} : Set ℝ)) : arc 0 t = arc height t := by
  rcases ht with h|h
  · rw [show t = -1 from h]; norm_num [arc,height]
  · rw [show t = 1 from h]; norm_num [arc,height]

theorem rim_inj
    (ends : ∀ t ∈ ({-1,1} : Set ℝ), A.f (t,0) = B.f (t,0))
    (sep : ∀ t ∈ seg, A.f (t,0) ∈ closure B.points ∨
      B.f (t,0) ∈ closure A.points → t ∈ ({-1,1} : Set ℝ))
    (a : ∀ t ∈ seg, H (arc 0 t) = A.f (t,0))
    (b : ∀ t ∈ seg, H (arc height t) = B.f (t,0)) : InjOn H rim := by
  have one (D : Sheet M p) (g : ℝ → ℝ) (e : ∀ t ∈ seg, H (arc g t) = D.f (t,0)) :
      InjOn H (arc g '' seg) := by
    rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩ h
    rw [e s hs,e t ht] at h
    exact congrArg (arc g) (congrArg Prod.fst
      (sheet_inj D (D.contains s hs) (D.contains t ht) h))
  have cross : ∀ x ∈ arc 0 '' seg, ∀ y ∈ arc height '' seg, H x = H y → x = y := by
    rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩ h
    rw [a s hs,b t ht] at h
    have he := sep s hs (.inl (h.symm ▸ subset_closure (onSheet B ht)))
    rw [corner he]
    exact congrArg (arc height) (congrArg Prod.fst
      (sheet_inj B (B.contains s hs) (B.contains t ht) ((ends s he).symm.trans h)))
  rintro x (hx|hx) y (hy|hy) h
  · exact one A _ a hx hy h
  · exact cross x hx y hy h
  · exact (cross y hy x hx h.symm).symm
  · exact one B _ b hx hy h

/-- Near any marked sheet point even closure points admit preimages
in an arbitrarily prescribed neighborhood of its parameter. -/
theorem closure_lift {x : Strip p} (hx : x ∈ A.U) {S : Set (Strip p)} (hs : S ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 (A.f x), y ∈ closure A.points → y ∈ A.f '' S := by
  obtain ⟨K,hK,hxK,hsub⟩ := exists_compact_subset (A.opened.inter isOpen_interior)
    (show x ∈ A.U ∩ interior S from ⟨hx,mem_interior_iff_mem_nhds.mpr hs⟩)
  have hk : IsClosed (A.f '' K) :=
    (hK.image_of_continuousOn (A.embedded.1.continuousOn.mono (hsub.trans inter_subset_left))).isClosed
  have pre : (Subtype.val : A.U → Strip p) ⁻¹' K ∈ 𝓝 (⟨x,hx⟩ : A.U) :=
    continuousAt_subtype_val (mem_interior_iff_mem_nhds.mp hxK)
  rw [A.embedded.2.1.isInducing.nhds_eq_comap] at pre
  obtain ⟨T,ht,htk⟩ := Filter.mem_comap.mp pre
  change T ∈ 𝓝 (A.f x) at ht
  have sub : T ∩ A.points ⊆ A.f '' K := by
    rintro _ ⟨hy,z,hz,rfl⟩
    exact ⟨z,htk (show (⟨z,hz⟩ : A.U) ∈ A.U.domRestrict A.f ⁻¹' T from hy),rfl⟩
  filter_upwards [isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr ht)] with y hy h
  have hc : y ∈ closure (T ∩ A.points) := by
    apply mem_closure_iff.mpr
    intro V hv hyv
    obtain ⟨z,⟨hz,hzt⟩,hz'⟩ := mem_closure_iff.mp h (V ∩ interior T)
      (hv.inter isOpen_interior) ⟨hyv,hy⟩
    exact ⟨z,hz,interior_subset hzt,hz'⟩
  exact image_mono (show K ⊆ S from fun _ h => interior_subset (hsub h).2)
    (closure_minimal sub hk hc)

/-- Tangent planes have precisely the common longitudinal direction,
with the same longitudinal parameter on each side. -/
def CleanAt (H : Plane → M) (A : Sheet M p) (g : ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ c : M → Ambient M, (∀ᶠ y in 𝓝 (H (arc g t)), ContMDiffAt M.model 𝓘(ℝ,Ambient M) ∞ c y) ∧
    ∀ v : Plane, ∀ w : Strip p,
      fderiv ℝ (c ∘ H) (arc g t) v = fderiv ℝ (c ∘ A.f) (t,0) w →
        v.1 = w.1 ∧ w.2 = 0 ∧ (v.1 = 0 → v = 0)

structure StripData (H : Plane → M) (A : Sheet M p) (g : ℝ → ℝ) : Prop where
  graph : Continuous g
  smooth : ∀ t ∈ seg, ∀ᶠ x in 𝓝 (arc g t), ContMDiffAt 𝓘(ℝ,Plane) M.model ∞ H x
  along : ∀ t ∈ seg, ∀ᶠ s in 𝓝 t, H (arc g s) = A.f (s,0)
  clean : ∀ t ∈ seg, CleanAt H A g t

open ContinuousLinearMap in
theorem difference {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : Plane → E} {G : Strip p → E}
    {x : Plane} {y : Strip p} (hf : ContDiffAt ℝ ∞ F x) (hg : ContDiffAt ℝ ∞ G y)
    (tr : ∀ v : Plane, ∀ w : Strip p, fderiv ℝ F x v = fderiv ℝ G y w →
        v.1 = w.1 ∧ w.2 = 0 ∧ (v.1 = 0 → v = 0)) :
    ∃ V ∈ 𝓝 (x,y), InjOn (fun z : Plane × Strip p => (z.1.1,F z.1 - G z.2)) V := by
  let L := fst ℝ Plane (Strip p)
  let R := snd ℝ Plane (Strip p)
  let T := (fst ℝ ℝ ℝ).comp L
  have h1 : ContDiffAt ℝ ∞ (F ∘ L) (x,y) := hf.comp _ L.contDiff.contDiffAt
  have h2 : ContDiffAt ℝ ∞ (G ∘ R) (x,y) := hg.comp _ R.contDiff.contDiffAt
  apply JointTopology.DDiskCollar.locally_inj (T.contDiff.contDiffAt.prodMk (h1.sub h2))
  have de : HasFDerivAt (fun z : Plane × Strip p => (z.1.1,F z.1 - G z.2))
      (T.prod ((fderiv ℝ F x).comp L - (fderiv ℝ G y).comp R)) (x,y) :=
    T.hasFDerivAt.prodMk (((hf.differentiableAt (by simp)).hasFDerivAt.comp _ L.hasFDerivAt).sub
      ((hg.differentiableAt (by simp)).hasFDerivAt.comp _ R.hasFDerivAt))
  erw [de.fderiv]
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨v,w⟩ e
  change (v.1,fderiv ℝ F x v - fderiv ℝ G y w) = (0,0) at e
  obtain ⟨hv,he⟩ := Prod.mk.inj e
  obtain ⟨h,h',h''⟩ := tr v w (sub_eq_zero.mp he)
  exact Prod.ext (h'' hv) (Prod.ext (h.symm.trans hv) h')

variable {g : ℝ → ℝ} {t : ℝ}

theorem StripData.value (d : StripData H A g) (ht : t ∈ seg) :
    H (arc g t) = A.f (t,0) := (d.along t ht).self_of_nhds

theorem StripData.hit (d : StripData H A g) (ht : t ∈ seg) :
    ∀ᶠ x in 𝓝 (arc g t), H x ∈ closure A.points → x = arc g x.1 := by
  obtain ⟨c,hc₀,htr⟩ := d.clean t ht
  have hc := hc₀.self_of_nhds
  have hh := (d.smooth t ht).self_of_nhds
  have hf := contMDiffAt_iff_contDiffAt.mp (hc.comp _ hh)
  rw [d.value ht] at hc
  have hg := contMDiffAt_iff_contDiffAt.mp
    (hc.comp _ (A.embedded.1.contMDiffAt (A.opened.mem_nhds (A.contains t ht))))
  obtain ⟨V,hV,hi⟩ := difference hf hg htr
  obtain ⟨U,hU,S,hS,hs⟩ := mem_nhds_prod_iff.mp hV
  have lift := closure_lift (A.contains t ht) hS
  rw [← d.value ht] at lift
  have hparam : Continuous (fun x : Plane => (arc g x.1,(x.1,(0 : Block p)))) :=
    (continuous_fst.prodMk (d.graph.comp continuous_fst)).prodMk
      (continuous_fst.prodMk continuous_const)
  filter_upwards [hU,hh.continuousAt.eventually lift,
      hparam.continuousAt (x := arc g t) hV,
      continuous_fst.continuousAt.eventually (d.along t ht)] with x hx hl hp he h
  obtain ⟨w,hw,hw'⟩ := hl h
  have eq : (x,w) = (arc g x.1,(x.1,0)) := hi (hs ⟨hx,hw⟩) hp (by
    simp only [Function.comp_apply,he,hw',sub_self]; rfl)
  exact congrArg Prod.fst eq

theorem StripData.local_regular (d : StripData H A g) (ht : t ∈ seg) :
    (∃ U ∈ 𝓝 (arc g t), InjOn H U) ∧
    ∀ᶠ x in 𝓝 (arc g t), Function.Injective (mfderiv 𝓘(ℝ,Plane) M.model H x) := by
  obtain ⟨c,hc,htr⟩ := d.clean t ht
  have hh := (d.smooth t ht).self_of_nhds
  have hf := contMDiffAt_iff_contDiffAt.mp (hc.self_of_nhds.comp _ hh)
  have hi : Function.Injective (fderiv ℝ (c ∘ H) (arc g t)) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    obtain ⟨h,_,hz⟩ := htr v 0 (hv.trans (map_zero _).symm)
    exact hz h
  obtain ⟨U,hu,hU⟩ := JointTopology.DDiskCollar.locally_inj hf hi
  refine ⟨⟨U,hu,fun _ hx _ hy e => hU hx hy (congrArg c e)⟩,?_⟩
  have he : ∀ᶠ x in 𝓝 (arc g t), Function.Injective (fderiv ℝ (c ∘ H) x) :=
    (hf.continuousAt_fderiv (by simp)).eventually
      (ContinuousLinearMap.isOpen_injective.eventually_mem hi)
  filter_upwards [he,d.smooth t ht,hh.continuousAt.eventually hc] with x hx hs hc'
  have eq := mfderiv_comp (g := c) (f := H) x (hc'.mdifferentiableAt (by simp))
    (hs.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at eq
  intro v w e
  apply hx
  exact (DFunLike.congr_fun eq v).trans ((congrArg (mfderiv M.model 𝓘(ℝ,Ambient M) c (H x)) e).trans (DFunLike.congr_fun eq w).symm)

theorem read_same {x y : M} (c : M → Ambient M) (h : x = y)
    {v : Tangent M x} {w : Tangent M y} (e : HEq v w) :
    mfderiv M.model 𝓘(ℝ,Ambient M) c x v = mfderiv M.model 𝓘(ℝ,Ambient M) c y w := by
  subst y
  rw [eq_of_heq e]

theorem StripData.independent (d : StripData H A g) (ht : t ∈ seg) (hl : arc g t ∈ lens)
    (v : Plane) (w : Block p)
    (he : HEq (mfderivWithin 𝓘(ℝ,Plane) M.model H lens (arc g t) v)
      (mfderiv 𝓘(ℝ,Strip p) M.model A.f (t,0) (0,w))) : w = 0 := by
  obtain ⟨c,hc₀,htr⟩ := d.clean t ht
  have hc := hc₀.self_of_nhds
  have hh := (d.smooth t ht).self_of_nhds.mdifferentiableAt (by simp)
  rw [mfderivWithin_eq_mfderiv (lens_unique.uniqueMDiffOn _ hl) hh] at he
  have e := read_same c (d.value ht) he
  have h1 := mfderiv_comp_apply (g := c) (f := H) _ (hc.mdifferentiableAt (by simp)) hh v
  rw [d.value ht] at hc
  have h2 := mfderiv_comp_apply (g := c) (f := A.f) (t,0) (hc.mdifferentiableAt (by simp))
    ((A.embedded.1.contMDiffAt (A.opened.mem_nhds (A.contains t ht))).mdifferentiableAt
      (by simp)) (0,w)
  rw [mfderiv_eq_fderiv] at h1 h2
  exact (htr v (0,w) (h1.trans (e.trans h2.symm))).2.1

theorem contact_of_hit {C : Set Plane} (d : StripData H A g)
    (hl : ∀ t ∈ seg, arc g t ∈ lens)
    (hn : ∀ t ∈ seg, C ∈ 𝓝[lens] (arc g t)) (hs : C ⊆ lens)
    (hit : ∀ x ∈ C, H x ∈ closure A.points → x = arc g x.1) :
    Contact H C A g := by
  refine ⟨fun t ht => ⟨mem_of_mem_nhdsWithin (hl t ht) (hn t ht),hn t ht⟩,?_,
    fun t ht => ⟨d.value ht,d.independent ht (hl t ht)⟩⟩
  rintro _ ⟨⟨x,hx,rfl⟩,he⟩
  have h := hs hx
  have h' : x.1^2 - 1 ≤ 0 := h.1.trans h.2
  exact ⟨x.1,⟨by nlinarith,by nlinarith⟩,congrArg H (hit x hx he).symm⟩

theorem shrink (a : StripData H A 0) (b : StripData H B height)
    (ia : A.points ⊆ M.model.interior M) (ib : B.points ⊆ M.model.interior M)
    (ends : ∀ t ∈ ({-1,1} : Set ℝ), A.f (t,0) = B.f (t,0))
    (sep : ∀ t ∈ seg, A.f (t,0) ∈ closure B.points ∨
      B.f (t,0) ∈ closure A.points → t ∈ ({-1,1} : Set ℝ))
    {W : Set M} (op : IsOpen W) (hw : ∀ t ∈ seg, A.f (t,0) ∈ W ∧ B.f (t,0) ∈ W) :
    ∃ O C : Set Plane, IsOpen O ∧ C ⊆ O ∧ IsClosed C ∧ C ⊆ lens ∧
      ContMDiffOn 𝓘(ℝ,Plane) M.model ∞ H O ∧
      (∀ r ∈ C, Function.Injective (mfderiv 𝓘(ℝ,Plane) M.model H r)) ∧
      InjOn H C ∧ H '' C ⊆ W ∩ M.model.interior M ∧
      Contact H C A 0 ∧ Contact H C B height := by
  have inj := rim_inj ends sep (fun _ h => a.value h) (fun _ h => b.value h)
  have sm : ∀ x ∈ rim, ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ,Plane) M.model ∞ H y := by
    rintro _ (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
    · exact a.smooth t ht
    · exact b.smooth t ht
  have ct : ∀ x ∈ rim, ContinuousAt H x := fun x hx => (sm x hx).self_of_nhds.continuousAt
  have reg : ∀ x ∈ rim, (∃ U ∈ 𝓝 x, InjOn H U) ∧
      ∀ᶠ y in 𝓝 x, Function.Injective (mfderiv 𝓘(ℝ,Plane) M.model H y) := by
    rintro _ (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
    · exact a.local_regular ht
    · exact b.local_regular ht
  obtain ⟨U,ou,ru,iu⟩ := injectiveNearCompact rim_compact inj ct (fun x hx => (reg x hx).1)
  have inside : ∀ x ∈ rim, H x ∈ W ∩ M.model.interior M := by
    rintro _ (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
    · rw [a.value ht]; exact ⟨(hw t ht).1,ia (onSheet A ht)⟩
    · rw [b.value ht]; exact ⟨(hw t ht).2,ib (onSheet B ht)⟩
  have hits : ∀ x ∈ rim, ∀ᶠ y in 𝓝 x,
      (H y ∈ closure A.points → y = arc 0 y.1) ∧
      (H y ∈ closure B.points → y = arc height y.1) := by
    intro x hx
    have miss (S : Set M) (g : ℝ → ℝ) (h : H x ∉ closure S) :
        ∀ᶠ y in 𝓝 x, H y ∈ closure S → y = arc g y.1 := by
      filter_upwards [ct x hx (isClosed_closure.isOpen_compl.mem_nhds h)] with y hy he
      exact (hy he).elim
    rcases hx with ⟨t,ht,rfl⟩|⟨t,ht,rfl⟩
    · refine (a.hit ht).and ?_
      by_cases h : H (arc 0 t) ∈ closure B.points
      · rw [a.value ht] at h
        rw [corner (sep t ht (.inl h))]
        exact b.hit ht
      exact miss _ _ h
    · refine Eventually.and ?_ (b.hit ht)
      by_cases h : H (arc height t) ∈ closure A.points
      · rw [b.value ht] at h
        rw [← corner (sep t ht (.inr h))]
        exact a.hit ht
      exact miss _ _ h
  let S := {y | y ∈ U ∧ ContMDiffAt 𝓘(ℝ,Plane) M.model ∞ H y ∧
    Function.Injective (mfderiv 𝓘(ℝ,Plane) M.model H y) ∧ H y ∈ W ∩ M.model.interior M ∧
    (H y ∈ closure A.points → y = arc 0 y.1) ∧ (H y ∈ closure B.points → y = arc height y.1)}
  have hS : rim ⊆ interior S := by
    intro x hx
    apply mem_interior_iff_mem_nhds.mpr
    exact inter_mem (ou.mem_nhds (ru hx)) ((sm x hx).and ((reg x hx).2.and
      (Eventually.and (ct x hx ((op.inter (M.model.isOpen_interior (n:=∞) (by simp))).mem_nhds
        (inside x hx))) (hits x hx))))
  obtain ⟨V,ov,rv,vs⟩ := rim_compact.exists_isOpen_closure_subset
    (isOpen_interior.mem_nhdsSet.mpr hS)
  let C := closure V ∩ lens
  have sub : C ⊆ S := inter_subset_left.trans (vs.trans interior_subset)
  have hn : ∀ x ∈ rim, C ∈ 𝓝[lens] x := fun x hx =>
    inter_mem (mem_nhdsWithin_of_mem_nhds (mem_of_superset (ov.mem_nhds (rv hx))
      subset_closure)) self_mem_nhdsWithin
  exact ⟨interior S,C,isOpen_interior,inter_subset_left.trans vs,
    isClosed_closure.inter compact_lens.isClosed,inter_subset_right,
    fun _ h => (show _ ∈ S from interior_subset h).2.1.contMDiffWithinAt,
    fun _ h => (sub h).2.2.1,iu.mono (fun _ h => (sub h).1),
    image_subset_iff.mpr (fun _ h => (sub h).2.2.2.1),
    contact_of_hit a (fun t ht => (in_lens t ht).1) (fun t ht => hn _ (.inl ⟨t,ht,rfl⟩))
      inter_subset_right (fun _ h => (sub h).2.2.2.2.1),
    contact_of_hit b (fun t ht => (in_lens t ht).2) (fun t ht => hn _ (.inr ⟨t,ht,rfl⟩))
      inter_subset_right (fun _ h => (sub h).2.2.2.2.2)⟩

theorem StripData.congr {G : Plane → M} (d : StripData H A g)
    (e : ∀ t ∈ seg, G =ᶠ[𝓝 (arc g t)] H) : StripData G A g := by
  refine ⟨d.graph,?_,?_,?_⟩
  · intro t ht
    filter_upwards [(e t ht).eventually_nhds,d.smooth t ht] with x hx hs
    exact hs.congr_of_eventuallyEq hx
  · intro t ht
    have c : Continuous (arc g) := continuous_id.prodMk d.graph
    filter_upwards [c.continuousAt.eventually (e t ht),d.along t ht] with s hs ha
    exact hs.trans ha
  · intro t ht
    obtain ⟨c,hc,htr⟩ := d.clean t ht
    refine ⟨c,by rwa [(e t ht).self_of_nhds],?_⟩
    rw [((e t ht).fun_comp c).fderiv_eq]
    exact htr

def glue (F G : Plane → M) (x : Plane) : M :=
  if |x.2| ≤ |x.2 - height x.1| then F x else G x

theorem glue_germs {F G : Plane → M}
    (agree : ∀ r ∈ ({-1,1} : Set ℝ), F =ᶠ[𝓝 (arc 0 r)] G) (s : ℝ) :
    glue F G =ᶠ[𝓝 (arc 0 s)] F ∧ glue F G =ᶠ[𝓝 (arc height s)] G := by
  by_cases h : s ∈ ({-1,1} : Set ℝ)
  · rw [← corner h]
    have e : glue F G =ᶠ[𝓝 (arc 0 s)] F := by
      filter_upwards [agree s h] with x hx
      simp [glue,hx]
    exact ⟨e,e.trans (agree s h)⟩
  have hn : height s ≠ 0 := by
    intro e
    have z : (s+1)*(s-1) = 0 := by unfold height at e; nlinarith
    rcases mul_eq_zero.mp z with he|he
    · exact h (.inl (by linarith))
    · exact h (.inr (show s = 1 by linarith))
  have ha : Continuous (fun x : Plane => |x.2|) := by fun_prop
  have hb : Continuous (fun x : Plane => |x.2 - height x.1|) := by unfold height; fun_prop
  constructor
  · have lt : |(arc 0 s).2| < |(arc 0 s).2 - height (arc 0 s).1| := by simp [arc,hn]
    filter_upwards [ha.continuousAt.eventually_lt hb.continuousAt lt] with x hx
    exact ite_eq_left hx.le
  · have lt : |(arc height s).2 - height (arc height s).1| < |(arc height s).2| := by
      simp [arc,hn]
    filter_upwards [hb.continuousAt.eventually_lt ha.continuousAt lt] with x hx
    exact ite_eq_right hx.not_ge

theorem of_strips {F G : Plane → M} (a : StripData F A 0) (b : StripData G B height)
    (agree : ∀ r ∈ ({-1,1} : Set ℝ), F =ᶠ[𝓝 (arc 0 r)] G)
    (ia : A.points ⊆ M.model.interior M) (ib : B.points ⊆ M.model.interior M)
    (ends : ∀ t ∈ ({-1,1} : Set ℝ), A.f (t,0) = B.f (t,0))
    (sep : ∀ t ∈ seg, A.f (t,0) ∈ closure B.points ∨
      B.f (t,0) ∈ closure A.points → t ∈ ({-1,1} : Set ℝ))
    {W : Set M} (op : IsOpen W) (hw : ∀ t ∈ seg, A.f (t,0) ∈ W ∧ B.f (t,0) ∈ W) :
    ∃ (H : Plane → M) (O C : Set Plane), IsOpen O ∧ C ⊆ O ∧ IsClosed C ∧ C ⊆ lens ∧
      ContMDiffOn 𝓘(ℝ,Plane) M.model ∞ H O ∧
      (∀ r ∈ C, Function.Injective (mfderiv 𝓘(ℝ,Plane) M.model H r)) ∧
      InjOn H C ∧ H '' C ⊆ W ∩ M.model.interior M ∧
      Contact H C A 0 ∧ Contact H C B height :=
  ⟨glue F G,shrink (a.congr (fun t _ => (glue_germs agree t).1))
    (b.congr (fun t _ => (glue_germs agree t).2)) ia ib ends sep op hw⟩

theorem opposite_coord (opp : Opposite A B) (ht : t ∈ ({-1,1} : Set ℝ))
    (e : A.f (t,0) = B.f (t,0)) {c : M → Ambient M}
    (hc : IsLocalDiffeomorphAt M.model 𝓘(ℝ,Ambient M) ∞ c (A.f (t,0)))
    (v w : Strip p)
    (h : fderiv ℝ (c ∘ A.f) (t,0) v = fderiv ℝ (c ∘ B.f) (t,0) w) :
    v = 0 ∧ w = 0 := by
  obtain ⟨F,hi,_,hF⟩ := opp
  have sq : t^2 = 1 := by
    rcases ht with h|h
    · rw [show t = -1 from h]; norm_num
    · rw [show t = 1 from h]; norm_num
  have hs : t ∈ seg := ⟨by nlinarith,by nlinarith⟩
  have ha := mfderiv_comp_apply (g := c) (f := A.f) (t,0) (hc.mdifferentiableAt (by simp))
    ((A.embedded.1.contMDiffAt (A.opened.mem_nhds (A.contains t hs))).mdifferentiableAt
      (by simp)) v
  have hc' := hc
  rw [e] at hc'
  have hb := mfderiv_comp_apply (g := c) (f := B.f) (t,0) (hc'.mdifferentiableAt (by simp))
    ((B.embedded.1.contMDiffAt (B.opened.mem_nhds (B.contains t hs))).mdifferentiableAt
      (by simp)) w
  rw [mfderiv_eq_fderiv] at ha hb
  have eq : F t ((-t * v.1,v.2),0) = F t (0,w) := by
    apply (hc.mfderivToContinuousLinearEquiv (by simp)).injective
    rw [(hF t ht).1]
    simp only [show -t * (-t * v.1) = v.1 by nlinarith [congrArg (· * v.1) sq],Prod.mk.eta]
    exact ha.symm.trans (h.trans (hb.trans (read_same c e ((hF t ht).2 w)).symm))
  obtain ⟨hv,hw⟩ := Prod.mk.inj ((hi t hs).1 eq)
  obtain ⟨h1,h2⟩ := Prod.mk.inj (show (-t * v.1,v.2) = (0,0) from hv)
  exact ⟨Prod.ext ((mul_eq_zero.mp h1).resolve_left (by intro he; nlinarith)) h2,hw.symm⟩

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem graph_deriv {F : Plane → E} {G : Strip p → E} {s : ℝ}
    (hg : HasDerivAt g s t) (hf : DifferentiableAt ℝ F (arc g t))
    (hd : DifferentiableAt ℝ G (t,0)) (he : ∀ᶠ u in 𝓝 t, F (arc g u) = G (u,0)) :
    fderiv ℝ F (arc g t) (1,s) = fderiv ℝ G (t,0) (1,0) := by
  have h₁ : HasDerivAt (arc g) (1,s) t := (hasDerivAt_id' t).prodMk hg
  have h₂ : HasDerivAt (fun u : ℝ => (u,(0 : Block p))) (1,0) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const _ _)
  exact (hf.hasFDerivAt.comp_hasDerivAt t h₁).unique
    ((hd.hasFDerivAt.comp_hasDerivAt t h₂).congr_of_eventuallyEq he)

theorem axes (D : Plane →L[ℝ] E) (J K : Strip p →L[ℝ] E)
    {s r : ℝ} (ne : s ≠ r) (a : D (1,s) = J (1,0)) (b : D (1,r) = K (1,0))
    (tr : ∀ v w, J v = K w → v = 0 ∧ w = 0)
    (v : Plane) (w : Strip p) (e : D v = J w) :
    v.1 = w.1 ∧ w.2 = 0 ∧ (v.1 = 0 → v = 0) := by
  let y := (v.2 - v.1 * s) / (r-s)
  let x := v.1 - y
  have h : v = x • ((1,s) : Plane) + y • ((1,r) : Plane) := by
    ext
    · simp [x]
    · simp [x,y]
      field_simp [sub_ne_zero.mpr ne.symm]
      ring
  have eq : J (w - x • ((1,0) : Strip p)) = K (y • ((1,0) : Strip p)) := by
    rw [h,map_add,map_smul,map_smul,a,b] at e
    rw [map_sub,map_smul,map_smul,← e,add_sub_cancel_left]
  obtain ⟨hw,hy⟩ := tr _ _ eq
  have yz : y = 0 := by simpa using congrArg Prod.fst hy
  have vx : v = x • ((1,s) : Plane) := by simpa only [yz,zero_smul,add_zero] using h
  have wx := sub_eq_zero.mp hw
  rw [vx,wx]
  simp; tauto
end

theorem chart_sheet {c : M → Ambient M} (ht : t ∈ seg)
    (hc : ∀ᶠ y in 𝓝 (A.f (t,0)), ContMDiffAt M.model 𝓘(ℝ,Ambient M) ∞ c y) :
    ∀ᶠ z in 𝓝 ((t,0) : Strip p), ContDiffAt ℝ ∞ (c ∘ A.f) z := by
  have h := A.opened.mem_nhds (A.contains t ht)
  filter_upwards [h,(A.embedded.1.contMDiffAt h).continuousAt.eventually hc] with z hz hy
  exact contMDiffAt_iff_contDiffAt.mp (hy.comp z
    (A.embedded.1.contMDiffAt (A.opened.mem_nhds hz)))

structure CornerData (H : Plane → M) (A B : Sheet M p) (r : ℝ) : Prop where
  smooth : ∀ᶠ x in 𝓝 (arc 0 r), ContMDiffAt 𝓘(ℝ,Plane) M.model ∞ H x
  top : ∀ᶠ s in 𝓝 r, H (arc 0 s) = A.f (s,0)
  bottom : ∀ᶠ s in 𝓝 r, H (arc height s) = B.f (s,0)
  cleanA : CleanAt H A 0 r
  cleanB : CleanAt H B height r

theorem corner_data (ia : A.points ⊆ M.model.interior M)
    (opp : Opposite A B) (ht : t ∈ ({-1,1} : Set ℝ))
    (e : A.f (t,0) = B.f (t,0)) : ∃ H, CornerData H A B t := by
  have sq : t^2 = 1 := by
    rcases ht with h|h
    · rw [show t = -1 from h]; norm_num
    · rw [show t = 1 from h]; norm_num
  have hs : t ∈ seg := ⟨by nlinarith,by nlinarith⟩
  have hn : t + t ≠ 0 := by intro he; nlinarith
  obtain ⟨c,hca,_⟩ := ambient_chart (ia (onSheet A hs))
  have hcb : B.f (t,0) ∈ c.source := e ▸ hca
  have cs : ∀ᶠ y in 𝓝 (A.f (t,0)), ContMDiffAt M.model 𝓘(ℝ,Ambient M) ∞ c y := by
    filter_upwards [c.open_source.mem_nhds hca] with y hy
    exact c.contMDiffOn.contMDiffAt (c.open_source.mem_nhds hy)
  have fa := chart_sheet (A := A) hs cs
  have fb := chart_sheet (A := B) hs (by rwa [← e])
  let u := fun x : Plane => x.2 / (x.1 + t)
  let L := fun x : Plane => (x.1 - u x,(0 : Block p))
  let R := fun x : Plane => (t + u x,(0 : Block p))
  have l : ∀ s, L (arc 0 s) = (s,0) := by simp [L,u,arc]
  have r : ∀ s, R (arc 0 s) = (t,0) := by simp [R,u,arc]
  have lr : ∀ᶠ s in 𝓝 t, L (arc height s) = (t,0) ∧ R (arc height s) = (s,0) := by
    filter_upwards [(continuousAt_id.add continuousAt_const).eventually_ne hn] with s h
    have he : u (arc height s) = s - t := by
      change (s^2-1)/(s+t) = s-t
      change s+t ≠ 0 at h
      exact (div_eq_iff h).mpr (by nlinarith)
    simp [L,R,he]
    change s - (s - t) = t
    ring
  let Z := fun x => (c ∘ A.f) (L x) + (c ∘ B.f) (R x) - c (A.f (t,0))
  let H : Plane → M := c.symm ∘ Z
  have za (s) : Z (arc 0 s) = c (A.f (s,0)) := by
    simp only [Z,l,r,Function.comp_apply,e,add_sub_cancel_right]
  have atA (D : Sheet M p) (h : D.f (t,0) ∈ c.source) :
      ∀ᶠ s in 𝓝 t, D.f (s,0) ∈ c.source :=
    ((D.embedded.1.contMDiffAt (D.opened.mem_nhds (D.contains t hs))).continuousAt.comp (f := fun s : ℝ => (s,(0 : Block p)))
      (show ContinuousAt (fun s : ℝ => (s,(0 : Block p))) t by fun_prop))
      (c.open_source.mem_nhds h)
  have a : ∀ᶠ s in 𝓝 t, H (arc 0 s) = A.f (s,0) := by
    filter_upwards [atA A hca] with s h
    exact (congrArg c.symm (za s)).trans (c.left_inv h)
  have b : ∀ᶠ s in 𝓝 t, H (arc height s) = B.f (s,0) := by
    filter_upwards [atA B hcb,lr] with s h he
    have z : Z (arc height s) = c (B.f (s,0)) := by
      simp only [Z,he.1,he.2,Function.comp_apply,add_sub_cancel_left]
    exact (congrArg c.symm z).trans (c.left_inv h)
  have smZ : ∀ᶠ x in 𝓝 (arc 0 t), ContDiffAt ℝ ∞ Z x := by
    have sm : ∀ᶠ x in 𝓝 (arc 0 t), ContDiffAt ℝ ∞ L x ∧ ContDiffAt ℝ ∞ R x := by
      filter_upwards [(continuousAt_fst.add continuousAt_const).eventually_ne
        (show (arc 0 t).1 + t ≠ 0 from hn)] with x hx
      have hu : ContDiffAt ℝ ∞ u x := contDiffAt_snd.div (contDiffAt_fst.add contDiffAt_const) hx
      exact ⟨(contDiffAt_fst.sub hu).prodMk contDiffAt_const,
        (contDiffAt_const.add hu).prodMk contDiffAt_const⟩
    have f1 := sm.self_of_nhds.1.continuousAt.eventually (show ∀ᶠ z in 𝓝 (L (arc 0 t)),
      ContDiffAt ℝ ∞ (c ∘ A.f) z by rwa [l])
    have f2 := sm.self_of_nhds.2.continuousAt.eventually (show ∀ᶠ z in 𝓝 (R (arc 0 t)),
      ContDiffAt ℝ ∞ (c ∘ B.f) z by rwa [r])
    filter_upwards [sm,f1,f2] with x hx h1 h2
    exact ((h1.comp x hx.1).add (h2.comp x hx.2)).sub contDiffAt_const
  have smH : ∀ᶠ x in 𝓝 (arc 0 t), ContMDiffAt 𝓘(ℝ,Plane) M.model ∞ H x := by
    have hz : Z (arc 0 t) ∈ c.symm.source := by rw [za]; exact c.map_source hca
    filter_upwards [smZ,smZ.self_of_nhds.continuousAt (c.symm.open_source.mem_nhds hz)]
      with x hx hy
    exact (c.symm.contMDiffOn.contMDiffAt (c.symm.open_source.mem_nhds hy)).comp x
      (contMDiffAt_iff_contDiffAt.mpr hx)
  have cs' : ∀ᶠ y in 𝓝 (H (arc 0 t)), ContMDiffAt M.model 𝓘(ℝ,Ambient M) ∞ c y := by
    rwa [a.self_of_nhds]
  have df := (contMDiffAt_iff_contDiffAt.mp
    (cs'.self_of_nhds.comp _ smH.self_of_nhds)).differentiableAt (by simp)
  have da := graph_deriv (g := 0) (hasDerivAt_const t 0) df
    (fa.self_of_nhds.differentiableAt (by simp)) (a.mono fun _ h => congrArg c h)
  have dh : HasDerivAt height (2*t) t := by
    unfold height
    simpa using ((hasDerivAt_id' t).pow 2).sub_const 1
  have db := graph_deriv dh (F := c ∘ H) (by rwa [← corner ht])
    (fb.self_of_nhds.differentiableAt (by simp)) (b.mono fun _ h => congrArg c h)
  rw [← corner ht] at db
  have tr := opposite_coord opp ht e (c := c) ⟨c,hca,Set.eqOn_refl _ _⟩
  have ne : (0:ℝ) ≠ 2*t := by intro h; nlinarith
  refine ⟨H,smH,a,b,⟨c,cs',axes _ _ _ ne da db tr⟩,?_⟩
  unfold CleanAt
  rw [← corner ht]
  exact ⟨c,cs',axes _ _ _ ne.symm db da (fun v w h => (tr w v h.symm).symm)⟩

structure Good (H : Plane → M) (A : Sheet M p) (g : ℝ → ℝ) (s : ℝ) : Prop where
  smooth : ∀ᶠ x in 𝓝 (arc g s), ContMDiffAt 𝓘(ℝ,Plane) M.model ∞ H x
  along : ∀ᶠ u in 𝓝 s, H (arc g u) = A.f (u,0)
  clean : CleanAt H A g s

abbrev Chart (M : Manifold) := PartialDiffeomorph M.model 𝓘(ℝ,Ambient M) M (Ambient M) ∞

def vert {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Plane → E) (g : ℝ → ℝ) (t : ℝ) := fderiv ℝ F (arc g t) (0,1)

theorem chart_smooth {c : Chart M} {x : M} (h : x ∈ c.source) :
    ∀ᶠ y in 𝓝 x, ContMDiffAt M.model 𝓘(ℝ,Ambient M) ∞ c y := by
  filter_upwards [c.open_source.mem_nhds h] with y hy
  exact c.contMDiffOn.contMDiffAt (c.open_source.mem_nhds hy)

theorem Good.normal (d : Good H A g t) (ht : t ∈ seg) {c : Chart M}
    (hc : A.f (t,0) ∈ c.source) :
    vert (c ∘ H) g t ∉ Set.range (fderiv ℝ (c ∘ A.f) (t,0)) := by
  have e := d.along.self_of_nhds
  obtain ⟨b,hb,htb⟩ := d.clean
  have hh := d.smooth.self_of_nhds.mdifferentiableAt (by simp)
  have ha := (A.embedded.1.contMDiffAt
    (A.opened.mem_nhds (A.contains t ht))).mdifferentiableAt (by simp)
  have hc' : IsLocalDiffeomorphAt M.model 𝓘(ℝ,Ambient M) ∞ c (A.f (t,0)) :=
    ⟨c,hc,Set.eqOn_refl _ _⟩
  have ch := hc'
  rw [← e] at ch
  rintro ⟨w,hw⟩
  have e1 := mfderiv_comp_apply (g := c) (f := H) _ (ch.mdifferentiableAt (by simp)) hh (0,1)
  have e2 := mfderiv_comp_apply (g := c) (f := A.f) _ (hc'.mdifferentiableAt (by simp)) ha w
  rw [mfderiv_eq_fderiv] at e1 e2
  have back {x y : M} (ex : x = y) (hx : IsLocalDiffeomorphAt M.model 𝓘(ℝ,Ambient M) ∞ c x)
      {v : Tangent M x} {z : Tangent M y}
      (eq : mfderiv M.model 𝓘(ℝ,Ambient M) c x v = mfderiv M.model 𝓘(ℝ,Ambient M) c y z) :
      HEq v z := by
    subst y
    exact heq_of_eq ((hx.mfderivToContinuousLinearEquiv (by simp)).injective eq)
  have he := back e ch (e1.symm.trans (hw.symm.trans e2))
  have hd := hb.self_of_nhds.mdifferentiableAt (by simp)
  have e3 := mfderiv_comp_apply (g := b) (f := H) _ hd hh (0,1)
  rw [e] at hd
  have e4 := mfderiv_comp_apply (g := b) (f := A.f) _ hd ha w
  rw [mfderiv_eq_fderiv] at e3 e4
  have hz := (htb (0,1) w (e3.trans ((read_same b e he).trans e4.symm))).2.2 rfl
  exact one_ne_zero (congrArg Prod.snd hz : (1:ℝ) = 0)

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem normal_clean {D : Plane →L[ℝ] E} {J : Strip p →L[ℝ] E}
    (hi : Function.Injective J) (hn : D (0,1) ∉ Set.range J)
    {r : ℝ} (hd : D (1,r) = J (1,0)) (v : Plane) (w : Strip p) (e : D v = J w) :
    v.1 = w.1 ∧ w.2 = 0 ∧ (v.1 = 0 → v = 0) := by
  let z := v.2 - v.1 * r
  have hv : v = v.1 • ((1,r) : Plane) + z • ((0,1) : Plane) := by
    ext <;> simp [z]
  have h : J (w - v.1 • ((1,0) : Strip p)) = z • D (0,1) := by
    rw [map_sub,map_smul,← hd,← e,← map_smul,← map_sub,← map_smul]
    exact congrArg D (sub_eq_iff_eq_add'.mpr hv)
  have hz : z = 0 := by
    by_contra hne
    exact hn ⟨z⁻¹ • (w - v.1 • ((1,0) : Strip p)),by
      rw [map_smul,h,inv_smul_smul₀ hne]⟩
  rw [hz,zero_smul] at h hv
  have hw := sub_eq_zero.mp (hi (h.trans (map_zero _).symm))
  rw [hw]
  exact ⟨by simp,by simp,fun h => hv.trans (by simp [h])⟩

open ContinuousLinearMap in
theorem normal_open {X : Type} [TopologicalSpace X] {x : X}
    {J : X → Strip p →L[ℝ] E} {v : X → E}
    (hj : ContinuousAt J x) (hv : ContinuousAt v x) (hi : Function.Injective (J x))
    (hn : v x ∉ Set.range (J x)) :
    ∀ᶠ y in 𝓝 x, v y ∉ Set.range (J y) := by
  let L := fst ℝ (Strip p) ℝ
  let R := snd ℝ (Strip p) ℝ
  let P := fun y => (J y).comp L - R.smulRight (v y)
  have hp : ContinuousAt P x := by
    exact (hj.clm_comp continuousAt_const).sub (((smulRightL ℝ _ E) R).continuous.continuousAt.comp hv)
  have inj : Function.Injective (P x) := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨w,a⟩ h
    change J x w - a • v x = 0 at h
    have e := sub_eq_zero.mp h
    by_cases ha : a = 0
    · rw [ha,zero_smul] at e
      exact Prod.ext (hi (e.trans (map_zero _).symm)) ha
    exact (hn ⟨a⁻¹ • w,by rw [map_smul,e,inv_smul_smul₀ ha]⟩).elim
  filter_upwards [hp.eventually (ContinuousLinearMap.isOpen_injective.eventually_mem inj)]
    with y hy
  rintro ⟨w,hw⟩
  have hz : P y (w,1) = P y 0 := by
    rw [map_zero]
    change J y w - (1:ℝ) • v y = 0
    rw [hw,one_smul,sub_self]
  exact one_ne_zero (congrArg Prod.snd ((show Function.Injective (P y) from hy) hz) : (1:ℝ) = 0)
end

variable {c : Chart M}

def jac (c : Chart M) (A : Sheet M p) (s : ℝ) := fderiv ℝ (c ∘ A.f) (s,0)

theorem jac_inj (ht : t ∈ seg) (hc : A.f (t,0) ∈ c.source) :
    Function.Injective (jac c A t) := by
  have hi := A.embedded.2.2 _ (A.contains t ht)
  rw [mfderivWithin_of_mem_nhds (A.opened.mem_nhds (A.contains t ht))] at hi
  have h : IsLocalDiffeomorphAt M.model 𝓘(ℝ,Ambient M) ∞ c (A.f (t,0)) :=
    ⟨c,hc,Set.eqOn_refl _ _⟩
  have e := mfderiv_comp (g := c) (f := A.f) (t,0) (h.mdifferentiableAt (by simp))
    ((A.embedded.1.contMDiffAt (A.opened.mem_nhds (A.contains t ht))).mdifferentiableAt (by simp))
  have hj : Function.Injective
      (mfderiv 𝓘(ℝ,Strip p) 𝓘(ℝ,Ambient M) (c ∘ A.f) (t,0)) := by
    rw [e]
    exact (h.mfderivToContinuousLinearEquiv (by simp)).injective.comp hi
  rw [mfderiv_eq_fderiv] at hj
  exact hj

theorem jac_ct (ht : t ∈ seg) (hc : A.f (t,0) ∈ c.source) : ContinuousAt (jac c A) t :=
  ((chart_sheet ht (chart_smooth hc)).self_of_nhds.continuousAt_fderiv (by simp)).comp
    (f := fun s : ℝ => (s,(0 : Block p))) (by fun_prop)

theorem chart_arc (ht : t ∈ seg) (hc : A.f (t,0) ∈ c.source) :
    ∀ᶠ s in 𝓝 t, A.f (s,0) ∈ c.source :=
  ((A.embedded.1.contMDiffAt (A.opened.mem_nhds (A.contains t ht))).continuousAt.comp
    (f := fun s : ℝ => (s,(0 : Block p))) (by fun_prop)) (c.open_source.mem_nhds hc)

theorem good_of_normal (hg : ContDiff ℝ ∞ g) (ht : t ∈ seg) (hc : A.f (t,0) ∈ c.source)
    (hs : ∀ᶠ x in 𝓝 (arc g t), ContMDiffAt 𝓘(ℝ,Plane) M.model ∞ H x)
    (he : ∀ᶠ u in 𝓝 t, H (arc g u) = A.f (u,0))
    (hn : vert (c ∘ H) g t ∉ Set.range (jac c A t)) : Good H A g t := by
  have cs := chart_smooth hc
  have cs' := cs
  rw [← he.self_of_nhds] at cs'
  have hf := contMDiffAt_iff_contDiffAt.mp (cs'.self_of_nhds.comp _ hs.self_of_nhds)
  have ha := (chart_sheet ht cs).self_of_nhds
  have hd := graph_deriv (hg.differentiable (by simp) t).hasDerivAt
    (hf.differentiableAt (by simp)) (ha.differentiableAt (by simp))
    (he.mono fun _ h => congrArg c h)
  exact ⟨hs,he,c,cs',normal_clean (jac_inj ht hc) hn hd⟩

theorem Good.in_chart (d : Good H A g t) (hc : A.f (t,0) ∈ c.source) :
    ∀ᶠ x in 𝓝 (arc g t), ContDiffAt ℝ ∞ (c ∘ H) x := by
  have h : H (arc g t) ∈ c.source := by rwa [d.along.self_of_nhds]
  filter_upwards [d.smooth,d.smooth.self_of_nhds.continuousAt.eventually (chart_smooth h)]
    with x hx hy
  exact contMDiffAt_iff_contDiffAt.mp (hy.comp _ hx)

theorem Good.vert_ct (d : Good H A g t) (hg : Continuous g) (hc : A.f (t,0) ∈ c.source) :
    ContinuousAt (vert (c ∘ H) g) t := by
  have h := (d.in_chart hc).self_of_nhds.continuousAt_fderiv (by simp)
  exact (h.comp (f := arc g) (continuous_id.prodMk hg).continuousAt).clm_apply continuousAt_const

theorem Good.near (d : Good H A g t) (hg : ContDiff ℝ ∞ g) (ht : t ∈ seg)
    (ia : A.points ⊆ M.model.interior M) :
    ∀ᶠ s in 𝓝 t, s ∈ seg → Good H A g s := by
  obtain ⟨φ,hφ,_⟩ := ambient_chart (ia (onSheet A ht))
  have h := normal_open (jac_ct ht hφ) (d.vert_ct hg.continuous hφ)
    (jac_inj ht hφ) (d.normal ht hφ)
  have ct : Continuous (arc g) := continuous_id.prodMk hg.continuous
  filter_upwards [h,chart_arc ht hφ,d.along.eventually_nhds,
    ct.continuousAt.eventually d.smooth.eventually_nhds] with s hn hc he hs hseg
  exact good_of_normal hg hseg hc hs he hn

theorem Good.congr {G : Plane → M} (d : Good H A g t) (hg : Continuous g)
    (e : G =ᶠ[𝓝 (arc g t)] H) : Good G A g t := by
  refine ⟨?_,?_,?_⟩
  · filter_upwards [e.eventually_nhds,d.smooth] with x hx hs
    exact hs.congr_of_eventuallyEq hx
  · have ct : Continuous (arc g) := continuous_id.prodMk hg
    filter_upwards [ct.continuousAt.eventually e,d.along] with s hs ha
    exact hs.trans ha
  · obtain ⟨b,hb,htr⟩ := d.clean
    refine ⟨b,by rwa [e.self_of_nhds],?_⟩
    rw [(e.fun_comp b).fderiv_eq]
    exact htr

theorem coord_good (hg : ContDiff ℝ ∞ g) (ht : t ∈ seg) (hc : A.f (t,0) ∈ c.source)
    {F : Plane → Ambient M}
    (hs : ∀ᶠ x in 𝓝 (arc g t), ContDiffAt ℝ ∞ F x)
    (he : ∀ᶠ u in 𝓝 t, F (arc g u) = c (A.f (u,0)))
    (hn : vert F g t ∉ Set.range (jac c A t)) : Good (c.symm ∘ F) A g t := by
  have hm : F (arc g t) ∈ c.target := by rw [he.self_of_nhds]; exact c.map_source hc
  have hv := hs.self_of_nhds.continuousAt (c.open_target.mem_nhds hm)
  apply good_of_normal hg ht hc
  · filter_upwards [hs,hv] with x hx hy
    exact (c.symm.contMDiffOn.contMDiffAt (c.open_target.mem_nhds hy)).comp x
      (contMDiffAt_iff_contDiffAt.mpr hx)
  · filter_upwards [he,chart_arc ht hc] with u hu hm'
    exact (congrArg c.symm hu).trans (c.left_inv hm')
  · have eq : c ∘ (c.symm ∘ F) =ᶠ[𝓝 (arc g t)] F := by
      filter_upwards [hv] with x hx
      exact c.right_inv hx
    unfold vert
    rwa [eq.fderiv_eq]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
def mix (a b w : E) (u : ℝ) := (1-u) • a + u • b + (u*(1-u)) • w

theorem spare [FiniteDimensional ℝ E] (dim : p+3 < Module.finrank ℝ E)
    (J : Strip p →L[ℝ] E) (a b : E) :
    ∃ w : E, ∀ (z : Strip p) (x y : ℝ), J z + (x • a + y • b) ≠ w := by
  let L := J.toLinearMap.coprod (((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight a).coprod
    ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight b))
  have hn : ¬ Function.Surjective L := by
    intro h
    have h' := LinearMap.finrank_le_finrank_of_surjective h
    simp [Strip,Block] at h'
    omega
  unfold Function.Surjective at hn
  push Not at hn
  obtain ⟨w,hw⟩ := hn
  exact ⟨w,fun z x y => hw (z,x,y)⟩

theorem bend [FiniteDimensional ℝ E] (dim : p+3 < Module.finrank ℝ E)
    {J : Strip p →L[ℝ] E} {a b : E} (ha : a ∉ Set.range J) (hb : b ∉ Set.range J) :
    ∃ w : E, ∀ u : ℝ, mix a b w u ∉ Set.range J := by
  obtain ⟨w,hw⟩ := spare dim J a b
  refine ⟨w,fun u => ?_⟩
  by_cases h : u = 0
  · simpa [mix,h] using ha
  by_cases h' : u = 1
  · simpa [mix,h'] using hb
  let q := u*(1-u)
  have hq : q ≠ 0 := mul_ne_zero h (sub_ne_zero.mpr (Ne.symm h'))
  rintro ⟨z,hz⟩
  apply hw (q⁻¹ • z) (-(q⁻¹*(1-u))) (-(q⁻¹*u))
  rw [map_smul,hz]
  unfold mix
  rw [smul_add,smul_add,smul_smul,smul_smul,inv_smul_smul₀ hq,neg_smul,neg_smul]
  abel

theorem vert_deriv {F : Plane → E} (h : DifferentiableAt ℝ F (arc g t)) :
    HasDerivAt (fun y => F (t,y)) (vert F g t) (g t) :=
  h.hasFDerivAt.comp_hasDerivAt (g t)
    ((hasDerivAt_const (g t) t).prodMk (hasDerivAt_id' (g t)))

def blend (F G : Plane → E) (g ρ : ℝ → ℝ) (w : E) (x : Plane) :=
  mix (F x) (G x) ((x.2 - g x.1) • w) (ρ x.1)

theorem blend_vert {F G : Plane → E} (hf : DifferentiableAt ℝ F (arc g t))
    (hg : DifferentiableAt ℝ G (arc g t)) (ρ : ℝ → ℝ) (w : E)
    (hb : DifferentiableAt ℝ (blend F G g ρ w) (arc g t)) :
    vert (blend F G g ρ w) g t = mix (vert F g t) (vert G g t) w (ρ t) := by
  have hv : HasDerivAt (fun y => (y - g t) • w) w (g t) := by
    simpa using (((hasDerivAt_id' (g t)).sub_const (g t)).smul_const w)
  exact (vert_deriv hb).unique ((((vert_deriv hf).const_smul (1-ρ t)).add
    ((vert_deriv hg).const_smul (ρ t))).add (hv.const_smul (ρ t*(1-ρ t))))

theorem bend_near [FiniteDimensional ℝ E] (dim : p+3 < Module.finrank ℝ E)
    {J : ℝ → Strip p →L[ℝ] E} {a b : ℝ → E}
    (hj : ContinuousAt J t) (hi : Function.Injective (J t))
    (ca : ContinuousAt a t) (cb : ContinuousAt b t)
    (ha : a t ∉ Set.range (J t)) (hb : b t ∉ Set.range (J t)) :
    ∃ w : E, ∀ᶠ s in 𝓝 t, ∀ u ∈ Icc (0:ℝ) 1, mix (a s) (b s) w u ∉ Set.range (J s) := by
  obtain ⟨w,hw⟩ := bend dim ha hb
  let S : Set Plane := {x | mix (a x.1) (b x.1) w x.2 ∉ Set.range (J x.1)}
  have sub : ({t} : Set ℝ) ×ˢ Icc (0:ℝ) 1 ⊆ interior S := by
    rintro ⟨s,u⟩ ⟨hs,_⟩
    obtain rfl : s = t := hs
    have cv : ContinuousAt (fun x : Plane => mix (a x.1) (b x.1) w x.2) (s,u) := by
      unfold mix
      exact (((continuousAt_const.sub continuousAt_snd).smul (ca.comp continuousAt_fst)).add
        (continuousAt_snd.smul (cb.comp continuousAt_fst))).add
          ((continuousAt_snd.mul (continuousAt_const.sub continuousAt_snd)).smul continuousAt_const)
    exact mem_interior_iff_mem_nhds.mpr (normal_open (hj.comp continuousAt_fst) cv hi (hw u))
  obtain ⟨U,V,ou,_,hu,hv,hs⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    isOpen_interior sub
  refine ⟨w,?_⟩
  filter_upwards [ou.mem_nhds (hu (mem_singleton t))] with s h u h'
  exact interior_subset (hs (show (s,u) ∈ U ×ˢ V from ⟨h,hv h'⟩))
end

theorem local_strip (hg : ContDiff ℝ ∞ g) (ht : t ∈ seg)
    (ia : A.points ⊆ M.model.interior M) (dim : p+3 < Module.finrank ℝ (Ambient M)) :
    ∃ H, Good H A g t := by
  obtain ⟨φ,hφ,_⟩ := ambient_chart (ia (onSheet A ht))
  obtain ⟨w,hw⟩ := spare dim (jac φ A t) 0 0
  let F := fun x : Plane => φ (A.f (x.1,0)) + (x.2 - g x.1) • w
  have hs : ∀ᶠ x in 𝓝 (arc g t), ContDiffAt ℝ ∞ F x := by
    have ct : Continuous (fun x : Plane => (x.1,(0 : Block p))) := by fun_prop
    filter_upwards [ct.continuousAt (x := arc g t) |>.eventually
      (chart_sheet ht (chart_smooth hφ))] with x hx
    exact (hx.comp x (contDiffAt_fst.prodMk contDiffAt_const)).add
      ((contDiffAt_snd.sub (hg.contDiffAt.comp x contDiffAt_fst)).smul contDiffAt_const)
  refine ⟨_,coord_good hg ht hφ hs (by filter_upwards with u; simp [F,arc]) ?_⟩
  have hv : HasDerivAt (fun y => F (t,y)) w (g t) := by
    simpa [F] using ((((hasDerivAt_id' (g t)).sub_const (g t)).smul_const w).const_add
      (φ (A.f (t,0))))
  rw [(vert_deriv (hs.self_of_nhds.differentiableAt (by simp))).unique hv]
  rintro ⟨z,hz⟩
  exact hw z 0 0 (by simp [hz])

variable {F G : Plane → M}

theorem blend_good (hg : ContDiff ℝ ∞ g) (ht : t ∈ seg) (hc : A.f (t,0) ∈ c.source)
    (a : Good F A g t) (b : Good G A g t)
    {w : Ambient M} {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hn : mix (vert (c ∘ F) g t) (vert (c ∘ G) g t) w (ρ t) ∉ Set.range (jac c A t)) :
    Good (c.symm ∘ blend (c ∘ F) (c ∘ G) g ρ w) A g t := by
  have hs : ∀ᶠ x in 𝓝 (arc g t), ContDiffAt ℝ ∞ (blend (c ∘ F) (c ∘ G) g ρ w) x := by
    filter_upwards [a.in_chart hc,b.in_chart hc] with x hx hy
    have hr := hρ.contDiffAt (x := x.1) |>.comp x (contDiffAt_fst (𝕜 := ℝ) (p := x))
    exact (((contDiffAt_const.sub hr).smul hx).add (hr.smul hy)).add
      ((hr.mul (contDiffAt_const.sub hr)).smul
        ((contDiffAt_snd.sub (hg.contDiffAt.comp x contDiffAt_fst)).smul contDiffAt_const))
  apply coord_good hg ht hc hs
  · filter_upwards [a.along,b.along] with u hu hu'
    simp only [blend,Function.comp_apply,hu,hu',mix]
    simp [arc,← add_smul]
  · rw [blend_vert ((a.in_chart hc).self_of_nhds.differentiableAt (by simp))
      ((b.in_chart hc).self_of_nhds.differentiableAt (by simp)) ρ w
      (hs.self_of_nhds.differentiableAt (by simp))]
    exact hn

/-- Interpolate in a chart, bending away from the span of both vertical
vectors and the sheet. The transition only needs to work on a short interval. -/
theorem join (hg : ContDiff ℝ ∞ g) (ia : A.points ⊆ M.model.interior M)
    (dim : p+3 < Module.finrank ℝ (Ambient M)) {z : ℝ}
    (ht : -1 < t) (hz : t < z) (hz' : z ≤ 1)
    (a : ∀ s ∈ Icc (-1:ℝ) t, Good F A g s)
    (b : ∀ s ∈ Icc t z, Good G A g s) :
    ∃ H : Plane → M, (∀ s ∈ Icc (-1:ℝ) z, Good H A g s) ∧
      H =ᶠ[𝓝 (arc g (-1))] F ∧ H =ᶠ[𝓝 (arc g z)] G := by
  have ts : t ∈ seg := ⟨ht.le,hz.le.trans hz'⟩
  have fa := a t ⟨ht.le,le_rfl⟩
  have fb := b t ⟨le_rfl,hz.le⟩
  obtain ⟨φ,hφ,_⟩ := ambient_chart (ia (onSheet A ts))
  obtain ⟨w,hw⟩ := bend_near dim (jac_ct ts hφ) (jac_inj ts hφ)
    (fa.vert_ct hg.continuous hφ) (fb.vert_ct hg.continuous hφ)
    (fa.normal ts hφ) (fb.normal ts hφ)
  obtain ⟨l,r,⟨hl,hr⟩,sub⟩ := (hw.and ((chart_arc ts hφ).and
    ((fa.near hg ts ia).and (fb.near hg ts ia)))).exists_Ioo_subset
  obtain ⟨u,hu,ut⟩ := exists_between (max_lt ht hl)
  obtain ⟨v,tv,hv⟩ := exists_between (lt_min hz hr)
  have uv := ut.trans tv
  have pos := sub_pos.mpr uv
  let ρ := fun x => Real.smoothTransition ((x-u)/(v-u))
  have hρ : ContDiff ℝ ∞ ρ := by unfold ρ; fun_prop
  have left : ∀ x ≤ u, ρ x = 0 := fun x hx =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hx) pos.le)
  have right : ∀ x ≥ v, ρ x = 1 := fun x hx =>
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ pos).mpr (by linarith))
  let K := φ.symm ∘ blend (φ ∘ F) (φ ∘ G) g ρ w
  let H := fun x : Plane => if x.1 ≤ u then F x else if v ≤ x.1 then G x else K x
  have hl' (s : ℝ) (hs : s < u) : H =ᶠ[𝓝 (arc g s)] F := by
    filter_upwards [continuous_fst.continuousAt (x := arc g s)
      (isOpen_Iio.mem_nhds (show (arc g s).1 ∈ Iio u from hs))] with x hx
    exact ite_eq_left (show x.1 ≤ u from le_of_lt hx)
  have hr' (s : ℝ) (hs : v < s) : H =ᶠ[𝓝 (arc g s)] G := by
    filter_upwards [continuous_fst.continuousAt (x := arc g s)
      (isOpen_Ioi.mem_nhds (show (arc g s).1 ∈ Ioi v from hs))] with x hx
    have hh : v < x.1 := hx
    simp [H,(uv.trans hh).not_ge,hh.le]
  refine ⟨H,?_,hl' _ (lt_of_le_of_lt (le_max_left _ _) hu),
    hr' _ (lt_of_lt_of_le hv (min_le_left _ _))⟩
  intro s hs
  by_cases h : s < u
  · exact (a s ⟨hs.1,(h.trans ut).le⟩).congr hg.continuous (hl' s h)
  by_cases h' : v < s
  · exact (b s ⟨(tv.trans h').le,hs.2⟩).congr hg.continuous (hr' s h')
  have hseg : s ∈ seg := ⟨hs.1,hs.2.trans hz'⟩
  obtain ⟨hn,hc,hf,hg'⟩ := sub (show s ∈ Ioo l r from
    ⟨lt_of_lt_of_le ((le_max_right _ _).trans_lt hu) (le_of_not_gt h),
      lt_of_le_of_lt (le_of_not_gt h') (hv.trans_le (min_le_right _ _))⟩)
  have good : Good K A g s := blend_good hg hseg hc (hf hseg) (hg' hseg) hρ
    (hn _ ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩)
  apply good.congr hg.continuous
  have fm : F (arc g s) ∈ φ.source := by rwa [(hf hseg).along.self_of_nhds]
  have gm : G (arc g s) ∈ φ.source := by rwa [(hg' hseg).along.self_of_nhds]
  filter_upwards [(hf hseg).smooth.self_of_nhds.continuousAt (φ.open_source.mem_nhds fm),
    (hg' hseg).smooth.self_of_nhds.continuousAt (φ.open_source.mem_nhds gm)] with x hx hy
  change F x ∈ φ.source at hx
  change G x ∈ φ.source at hy
  by_cases he : x.1 ≤ u
  · simp [H,he,K,blend,mix,left _ he,φ.left_inv hx]
  by_cases he' : v ≤ x.1
  · simp [H,he,he',K,blend,mix,right _ he',φ.left_inv hy]
  simp [H,he,he']

/-- Continuous induction extends a strip from its left endpoint.
At a limit, splice strictly before the limit into a local strip there.
For the final splice use the prescribed right germ. -/
theorem extend (hg : ContDiff ℝ ∞ g) (ia : A.points ⊆ M.model.interior M)
    (dim : p+3 < Module.finrank ℝ (Ambient M))
    (a : Good F A g (-1)) (b : Good G A g 1) :
    ∃ H : Plane → M, StripData H A g ∧
      H =ᶠ[𝓝 (arc g (-1))] F ∧ H =ᶠ[𝓝 (arc g 1)] G := by
  let Reach := fun (z : ℝ) (H : Plane → M) =>
    (∀ s ∈ Icc (-1:ℝ) z, Good H A g s) ∧ H =ᶠ[𝓝 (arc g (-1))] F
  let S := {z : ℝ | ∃ H, Reach z H}
  have base : (-1:ℝ) ∈ S := by
    refine ⟨F,?_,EventuallyEq.rfl⟩
    intro s hs
    rwa [le_antisymm hs.2 hs.1]
  have step (t : ℝ) (ht : t ∈ closure S) (ht' : t ∈ seg) (lt : -1 < t)
      (K : Plane → M) (hk : Good K A g t) :
      ∃ r > t, ∀ z ∈ Ico t r, z ≤ 1 → ∃ H, Reach z H ∧ H =ᶠ[𝓝 (arc g z)] K := by
    obtain ⟨l,r,⟨hl,hr⟩,sub⟩ := (hk.near hg ht' ia).exists_Ioo_subset
    obtain ⟨y,hy,H,ha,he⟩ := mem_closure_iff.mp ht (Ioi (max (-1) l)) isOpen_Ioi
      (max_lt lt hl)
    obtain ⟨u,hu,hu'⟩ := exists_between (lt_min hy (max_lt lt hl))
    refine ⟨r,hr,fun z hz hz' => ?_⟩
    have lu := (le_max_left _ _).trans_lt hu
    obtain ⟨J,hj,h1,h2⟩ := join hg ia dim lu
      ((hu'.trans_le (min_le_right _ _)).trans_le hz.1) hz'
      (fun s hs => ha s ⟨hs.1,hs.2.trans (hu'.trans_le (min_le_left _ _)).le⟩)
      (G := K) (fun s hs => sub
        (show s ∈ Ioo l r from ⟨((le_max_right _ _).trans_lt hu).trans_le hs.1,
          hs.2.trans_lt hz.2⟩) ⟨lu.le.trans hs.1,hs.2.trans hz'⟩)
    exact ⟨J,⟨hj,h1.trans he⟩,h2⟩
  have all : seg ⊆ closure S := by
    apply IsClosed.Icc_subset_of_forall_mem_nhdsWithin
      (isClosed_closure.inter isClosed_Icc) (subset_closure base)
    rintro t ⟨ht,hl,hr⟩
    rcases hl.eq_or_lt with he|lt
    · subst t
      obtain ⟨l,r,⟨hl',hr'⟩,sub⟩ :=
        (a.near hg (show (-1:ℝ) ∈ seg from ⟨le_rfl,by norm_num⟩) ia).exists_Ioo_subset
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (isOpen_Iio.mem_nhds (show (-1:ℝ) ∈ Iio (min r 1) from lt_min hr' hr))] with z hz hz'
      have zz : z < min r 1 := hz'
      exact subset_closure (show z ∈ S from ⟨F,fun s hs => sub
        (show s ∈ Ioo l r from ⟨hl'.trans_le hs.1,hs.2.trans_lt (lt_min_iff.mp zz).1⟩)
        ⟨hs.1,hs.2.trans (lt_min_iff.mp zz).2.le⟩,EventuallyEq.rfl⟩)
    · obtain ⟨K,hk⟩ := local_strip hg (show t ∈ seg from ⟨lt.le,hr.le⟩) ia dim
      obtain ⟨r,tr,h⟩ := step t ht ⟨lt.le,hr.le⟩ lt K hk
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (isOpen_Iio.mem_nhds (show t ∈ Iio (min r 1) from lt_min tr hr))] with z hz hz'
      have zz : z < min r 1 := hz'
      obtain ⟨J,hj,_⟩ := h z ⟨(show t < z from hz).le,(lt_min_iff.mp zz).1⟩
        (lt_min_iff.mp zz).2.le
      exact subset_closure (show z ∈ S from ⟨J,hj⟩)
  have h1 : (1:ℝ) ∈ seg := ⟨by norm_num,le_rfl⟩
  obtain ⟨r,hr,h⟩ := step 1 (all h1) h1 (by norm_num) G b
  obtain ⟨H,⟨hh,he⟩,he'⟩ := h 1 ⟨le_rfl,hr⟩ le_rfl
  exact ⟨H,⟨hg.continuous,fun t ht => (hh t ht).smooth,fun t ht => (hh t ht).along,
    fun t ht => (hh t ht).clean⟩,he,he'⟩

theorem collar : Specs.IndexGeometry.TOP08.MiddleCollar.collar := by
  intro k M hk hd A B ia ib ends opp sep W op hw
  have dim : k-1+3 < Module.finrank ℝ (Ambient M) := by
    simp [Ambient,SmoothManifolds.ModelData.Euclidean,hd]
    omega
  have hl : (-1:ℝ) ∈ ({-1,1} : Set ℝ) := .inl rfl
  have hr : (1:ℝ) ∈ ({-1,1} : Set ℝ) := .inr rfl
  obtain ⟨L,l⟩ := corner_data ia opp hl (ends _ hl)
  obtain ⟨R,r⟩ := corner_data ia opp hr (ends _ hr)
  obtain ⟨F,a,fl,fr⟩ := extend (g := 0) (contDiff_const (c := (0:ℝ))) ia dim
    (F := L) (G := R) ⟨l.smooth,l.top,l.cleanA⟩ ⟨r.smooth,r.top,r.cleanA⟩
  obtain ⟨G,b,gl,gr⟩ := extend (g := height) (by unfold height; fun_prop) ib dim
    (F := L) (G := R) ⟨by rw [← corner hl]; exact l.smooth,l.bottom,l.cleanB⟩
    ⟨by rw [← corner hr]; exact r.smooth,r.bottom,r.cleanB⟩
  rw [← corner hl] at gl
  rw [← corner hr] at gr
  refine of_strips a b ?_ ia ib ends sep op hw
  rintro t (ht|ht)
  · rw [show t = -1 from ht]
    exact fl.trans gl.symm
  · rw [show t = 1 from ht]
    exact fr.trans gr.symm

end IndexGeometry.TOP08.MiddleCollar
