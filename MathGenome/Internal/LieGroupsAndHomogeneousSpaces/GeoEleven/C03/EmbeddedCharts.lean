import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.RankForms
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.EmbeddedCharts

open Set Filter
open scoped ContDiff Manifold Topology

namespace GeoEleven
open Specs.GeoEleven.EmbeddedCharts

variable {E A B M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [TopologicalSpace M] [ChartedSpace E M]

private abbrev SliceChart :=
  PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, A × B) M (A × B) ∞

private def plane (u : A) : A × B := (u, 0)

private theorem plane_smooth : ContDiff ℝ ∞ (plane : A → A × B) :=
  contDiff_id.prodMk contDiff_const

variable {S : Set M}

private theorem slice_inverse_mem {a : SliceChart (E := E) (A := A) (B := B) (M := M)}
    (ha : IsSliceChart S a) {u : A} (hu : plane (B := B) u ∈ a.target) :
    a.symm (plane u) ∈ S := by
  apply (ha _ (a.map_target' hu)).2
  change (a (a.symm (plane u))).2 = 0
  rw [show a (a.symm (plane u)) = plane u from a.right_inv' hu]
  rfl

private noncomputable def restrictSliceChart
    (a : SliceChart (E := E) (A := A) (B := B) (M := M)) (ha : IsSliceChart S a)
    (x : S) : OpenPartialHomeomorph S A := by
  classical
  refine
    { toFun := fun y => (a y.val).1
      invFun := fun u => if h : plane u ∈ a.target then
        ⟨a.symm (plane u), slice_inverse_mem ha h⟩ else x
      source := Subtype.val ⁻¹' a.source
      target := plane ⁻¹' a.target
      map_source' := ?_
      map_target' := ?_
      left_inv' := ?_
      right_inv' := ?_
      open_source := a.open_source.preimage continuous_subtype_val
      open_target := a.open_target.preimage plane_smooth.continuous
      continuousOn_toFun := ?_
      continuousOn_invFun := ?_ }
  · intro y hy
    have hplane : plane ((a y.val).1) = a y.val := Prod.ext rfl ((ha _ hy).1 y.prop).symm
    change plane ((a y.val).1) ∈ a.target
    exact hplane ▸ a.map_source' hy
  · intro u hu
    change plane u ∈ a.target at hu
    simp only [dite_eq_left hu, mem_preimage]
    exact a.map_target' hu
  · intro y hy
    have hplane : plane ((a y.val).1) = a y.val := Prod.ext rfl ((ha _ hy).1 y.prop).symm
    have ht : plane ((a y.val).1) ∈ a.target := hplane ▸ a.map_source' hy
    simp only [dite_eq_left ht]
    apply Subtype.ext
    change a.symm (plane ((a y.val).1)) = y.val
    rw [hplane]
    exact a.left_inv' hy
  · intro u hu
    change plane u ∈ a.target at hu
    simp only [dite_eq_left hu]
    exact congrArg Prod.fst (a.right_inv' hu)
  · exact continuous_fst.comp_continuousOn
      (a.contMDiffOn.continuousOn.comp continuous_subtype_val.continuousOn fun _ h => h)
  · apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    refine (a.symm.contMDiffOn.continuousOn.comp plane_smooth.continuous.continuousOn
      (fun _ h => h)).congr ?_
    intro u hu
    change plane u ∈ a.target at hu
    simp only [Function.comp_apply, dite_eq_left hu]

private theorem inverseSliceFormula
    (a : SliceChart (E := E) (A := A) (B := B) (M := M)) (ha : IsSliceChart S a)
    (e : OpenPartialHomeomorph S A) (hs : e.source = Subtype.val ⁻¹' a.source)
    (hf : ∀ y ∈ e.source, e y = (a y.val).1) {u : A} (hu : u ∈ e.target) :
    plane (B := B) u ∈ a.target ∧ (e.symm u).val = a.symm (plane u) := by
  have hm := e.map_target hu
  have hz : (e.symm u).val ∈ a.source := by simpa only [hs, mem_preimage] using hm
  have hplane : a (e.symm u).val = plane u :=
    Prod.ext ((hf _ hm).symm.trans (e.right_inv hu)) ((ha _ hz).1 (e.symm u).prop)
  exact ⟨hplane ▸ a.map_source' hz, hplane ▸ (a.left_inv' hz).symm⟩

private theorem sliceAtlas_isManifold [IsManifold 𝓘(ℝ, E) ∞ M]
    [c : ChartedSpace A S] (h : IsSliceAtlas (E := E) B S c) :
    IsManifold 𝓘(ℝ, A) ∞ S := by
  apply isManifold_of_contDiffOn
  intro e d he hd
  obtain ⟨a, ha, hs, hf⟩ := h e he
  obtain ⟨b, _, hs', hf'⟩ := h d hd
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, preimage_id, range_id, inter_univ]
  rw [← contMDiffOn_iff_contDiffOn]
  have hm : MapsTo plane (e.symm ≫ₕ d).source a.target :=
    fun _ hu => (inverseSliceFormula a ha e hs hf hu.1).1
  have hm' : MapsTo (a.symm ∘ plane) (e.symm ≫ₕ d).source b.source := by
    intro u hu
    rw [Function.comp_apply, ← (inverseSliceFormula a ha e hs hf hu.1).2]
    have hh : e.symm u ∈ d.source := hu.2
    simpa only [hs', mem_preimage] using hh
  have hplane := (plane_smooth (A := A) (B := B)).contDiffOn (s := (e.symm ≫ₕ d).source)
  have hfst : ContDiff ℝ ∞ (Prod.fst : A × B → A) := contDiff_fst
  refine ((hfst.contDiffOn (s := univ)).contMDiffOn.comp
    (b.contMDiffOn.comp (a.symm.contMDiffOn.comp hplane.contMDiffOn hm) hm')
    (mapsTo_univ _ _)).congr ?_
  intro u hu
  change d (e.symm u) = (b (a.symm (plane u))).1
  rw [hf' _ (show e.symm u ∈ d.source from hu.2),
    (inverseSliceFormula a ha e hs hf hu.1).2]

private theorem sliceAtlas_smoothInclusion [IsManifold 𝓘(ℝ, E) ∞ M]
    [c : ChartedSpace A S] (h : IsSliceAtlas (E := E) B S c) :
    ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, E) ∞ (Subtype.val : S → M) := by
  intro x
  let e := chartAt A x
  obtain ⟨a, ha, hs, hf⟩ := h e (chart_mem_atlas A x)
  rw [contMDiffAt_iff_source]
  simp only [modelWithCornersSelf_coe, range_id, contMDiffWithinAt_univ]
  change ContMDiffAt 𝓘(ℝ, A) 𝓘(ℝ, E) ∞ (Subtype.val ∘ e.symm) (e x)
  have hx : e x ∈ e.target := e.map_source (mem_chart_source A x)
  have ha' := (inverseSliceFormula a ha e hs hf hx).1
  have hinv := a.symm.contMDiffOn.contMDiffAt (a.open_target.mem_nhds ha')
  refine (hinv.comp (e x) (plane_smooth.contMDiff.contMDiffAt)).congr_of_eventuallyEq ?_
  filter_upwards [e.open_target.mem_nhds hx] with u hu
  exact (inverseSliceFormula a ha e hs hf hu).2

private theorem sliceAtlas_inclusion_injective_mfderiv [IsManifold 𝓘(ℝ, E) ∞ M]
    [c : ChartedSpace A S] [IsManifold 𝓘(ℝ, A) ∞ S]
    (h : IsSliceAtlas (E := E) B S c) (x : S) :
    Function.Injective (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, E) (Subtype.val : S → M) x) := by
  let e := chartAt A x
  have hx : x ∈ e.source := mem_chart_source A x
  obtain ⟨a, ha, hs, hf⟩ := h e (chart_mem_atlas A x)
  have hxa : x.val ∈ a.source := by simpa only [hs, mem_preimage] using hx
  have heq : (a ∘ Subtype.val : S → A × B) =ᶠ[𝓝 x] plane ∘ e := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact Prod.ext (hf y hy).symm
      ((ha _ (by simpa only [hs, mem_preimage] using hy)).1 y.prop)
  have he : e.MDifferentiable 𝓘(ℝ, A) 𝓘(ℝ, A) := mdifferentiable_chart x
  have hplane (u : A) : mfderiv 𝓘(ℝ, A) 𝓘(ℝ, A × B) (plane : A → A × B) u =
      ContinuousLinearMap.inl ℝ A B := by
    rw [mfderiv_eq_fderiv]
    exact (ContinuousLinearMap.inl ℝ A B).hasFDerivAt.fderiv
  have hincl := (sliceAtlas_smoothInclusion h x).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp x (a.mdifferentiableAt (by simp) hxa) hincl
  have hm := heq.mfderiv_eq (I := 𝓘(ℝ, A)) (I' := 𝓘(ℝ, A × B))
  rw [hcomp, mfderiv_comp x ((plane_smooth (A := A) (B := B)).contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    (he.mdifferentiableAt hx), hplane] at hm
  let Da : E →L[ℝ] A × B := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, A × B) a x.val
  let Di : A →L[ℝ] E := mfderiv 𝓘(ℝ, A) 𝓘(ℝ, E) (Subtype.val : S → M) x
  let De : A →L[ℝ] A := mfderiv 𝓘(ℝ, A) 𝓘(ℝ, A) e x
  change Da.comp Di = (ContinuousLinearMap.inl ℝ A B).comp De at hm
  have hcoord (v : A) : (Da (Di v)).1 = De v :=
    congrArg (fun D : A →L[ℝ] A × B => (D v).1) hm
  intro v w hvw
  apply he.mfderiv_injective hx
  change Di v = Di w at hvw
  change De v = De w
  rw [← hcoord v, ← hcoord w, hvw]

theorem embeddedSliceAtlas : embeddedSliceAtlasType := by
  intro E A B M _ _ _ _ _ _ _ _ _ _ _ _ _ _ S h
  classical
  choose a hsource hplane using h
  let e := fun x => restrictSliceChart (a x) (hplane x) x
  let c : ChartedSpace A S :=
    { atlas := range e
      chartAt := e
      mem_chart_source := hsource
      chart_mem_atlas := fun x => mem_range_self x }
  let : ChartedSpace A S := c
  have hs : IsSliceAtlas (E := E) B S c := by
    rintro _ ⟨x, rfl⟩
    exact ⟨a x, hplane x, rfl, fun _ _ => rfl⟩
  let : IsManifold 𝓘(ℝ, A) ∞ S := sliceAtlas_isManifold hs
  exact ⟨c, hs, inferInstance, ⟨sliceAtlas_smoothInclusion hs,
    sliceAtlas_inclusion_injective_mfderiv hs⟩, Topology.IsEmbedding.subtypeVal⟩

theorem embeddedSliceFactor : embeddedSliceFactorType := by
  intro E A B M _ _ _ _ _ _ _ _ _ _ _ _ _ _ S c _ h F N _ _ _ _ _ _ _ _ g x hg
  let e := chartAt A (g x)
  obtain ⟨a, ha, hs, hf⟩ := h e (chart_mem_atlas A (g x))
  have hx : g x ∈ e.source := mem_chart_source A (g x)
  have hxa : (g x).val ∈ a.source := by simpa only [hs, mem_preimage] using hx
  have hc : ContinuousAt g x := Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hg.continuousAt
  apply contMDiffAt_iff_target.mpr
  refine ⟨hc, ?_⟩
  change ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, A) ∞ (e ∘ g) x
  have hfst : ContDiff ℝ ∞ (Prod.fst : A × B → A) := contDiff_fst
  have hamb := (a.contMDiffOn.contMDiffAt (a.open_source.mem_nhds hxa)).comp x hg
  refine (hfst.contMDiff.contMDiffAt.comp x hamb).congr_of_eventuallyEq ?_
  filter_upwards [hc.preimage_mem_nhds (e.open_source.mem_nhds hx)] with y hy
  exact hf _ hy

theorem embeddedSliceTangent : embeddedSliceTangentType := by
  intro E A B M _ _ _ _ _ _ _ _ _ _ _ _ _ _ S c _ h a ha x hx
  let f : S → A × B := a ∘ Subtype.val
  let L := mfderiv 𝓘(ℝ, A) 𝓘(ℝ, A × B) f x
  change Set.range L = _
  have hi := (sliceAtlas_smoothInclusion h x).mdifferentiableAt (by simp)
  have had : a.toOpenPartialHomeomorph.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, A × B) :=
    ⟨a.mdifferentiableOn (by simp), a.symm.mdifferentiableOn (by simp)⟩
  have hL : Function.Injective L := by
    change Function.Injective (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, A × B) (a ∘ Subtype.val) x)
    rw [mfderiv_comp x (a.mdifferentiableAt (by simp) hx) hi]
    exact (had.mfderiv_injective hx).comp (sliceAtlas_inclusion_injective_mfderiv h x)
  let snd := ContinuousLinearMap.snd ℝ A B
  have hzero : snd ∘ f =ᶠ[𝓝 x] fun _ => 0 := by
    have hopen : IsOpen (Subtype.val ⁻¹' a.source : Set S) :=
      a.open_source.preimage continuous_subtype_val
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact (ha _ hy).1 y.prop
  have hLzero : ∀ v, (L v).2 = 0 := by
    have hs := hzero.mfderiv_eq (I := 𝓘(ℝ, A)) (I' := 𝓘(ℝ, B))
    have hsd : MDifferentiableAt 𝓘(ℝ, A × B) 𝓘(ℝ, B) snd (f x) :=
      snd.contDiff.contMDiff.contMDiffAt.mdifferentiableAt (n := ∞) (by simp)
    have hfd : MDifferentiableAt 𝓘(ℝ, A) 𝓘(ℝ, A × B) f x :=
      (a.mdifferentiableAt (by simp) hx).comp x hi
    rw [mfderiv_comp x hsd hfd, mfderiv_const, mfderiv_eq_fderiv,
      snd.hasFDerivAt.fderiv] at hs
    change snd.comp L = (0 : A →L[ℝ] B) at hs
    intro v
    exact congrArg (fun D : A →L[ℝ] B => D v) hs
  let fstL : A →ₗ[ℝ] A :=
    ((ContinuousLinearMap.fst ℝ A B).comp L).toLinearMap
  have hsurj : Function.Surjective fstL :=
    LinearMap.injective_iff_surjective.mp fun v w hvw =>
      hL (Prod.ext hvw ((hLzero v).trans (hLzero w).symm))
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    exact hLzero w
  · intro hv
    obtain ⟨w, hw⟩ := hsurj v.1
    exact ⟨w, Prod.ext hw ((hLzero w).trans hv.symm)⟩

theorem embeddedSliceUnique : embeddedSliceUniqueType := by
  intro E A B M _ _ _ _ _ _ _ _ _ _ _ _ _ _ S c _ h F _ _ _ d hd
  let : ChartedSpace F S := d
  obtain ⟨hdM, hdemb⟩ := hd
  let : IsManifold 𝓘(ℝ, F) ∞ S := hdM
  let i : S → M := Subtype.val
  refine ⟨{ toEquiv := Equiv.refl S
            contMDiff_toFun := ?_
            contMDiff_invFun := ?_ }, fun _ => rfl⟩
  · intro x
    exact embeddedSliceFactor (B := B) h id x (hdemb.1.1 x)
  · intro x
    obtain ⟨_, a, b, hxa, _, hxb, _, _, hab⟩ :=
      immersionNormalForm hdemb.1.1 (hdemb.1.2 x)
    let r := Module.finrank ℝ F
    let k : RankCoordinates r (Module.finrank ℝ E - r) → RankCoordinates r (r - r) :=
      fun p => (p.1, 0)
    have hdim : Subsingleton (EuclideanSpace ℝ (Fin (r - r))) := by
      rw [Nat.sub_self]
      infer_instance
    have heq (y : S) (hy : y ∈ a.source) : k (b (i y)) = a y := by
      apply Prod.ext
      · change (b (i y)).1 = (a y).1
        rw [hab y hy]
      · exact hdim.elim _ _
    have hval : k (b (i x)) ∈ a.target := by
      rw [heq x hxa]
      exact a.map_source' hxa
    have hk : ContDiff ℝ ∞ k := contDiff_fst.prodMk contDiff_const
    have hix := sliceAtlas_smoothInclusion h x
    have hbx := (b.contMDiffOn.contMDiffAt (b.open_source.mem_nhds hxb)).comp x hix
    have hkx := hk.contMDiff.contMDiffAt.comp x hbx
    have hax := (a.symm.contMDiffOn.contMDiffAt (a.open_target.mem_nhds hval)).comp x hkx
    refine hax.congr_of_eventuallyEq ?_
    filter_upwards [a.open_source.mem_nhds hxa] with y hy
    change y = a.symm (k (b (i y)))
    rw [heq y hy]
    exact (a.left_inv' hy).symm

end GeoEleven
