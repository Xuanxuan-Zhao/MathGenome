import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.RegularFiber
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.RankForms
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.EmbeddedCharts
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.Algebra.SMul

open Set Filter Function
open scoped ContDiff Manifold Topology

namespace GeoEleven

private abbrev Coord (n : ℕ) := EuclideanSpace ℝ (Fin n)

section LocalLevels
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E M]
  [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N]

private theorem localLevelSlice {S : Set M} {x : S} {f : M → N}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    (hsur : Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x.val))
    (hlevel : ∀ᶠ z in 𝓝 x.val, z ∈ S ↔ f z = f x.val) :
    ∃ a : PartialDiffeomorph 𝓘(ℝ, E)
      𝓘(ℝ, Coord (Module.finrank ℝ E - Module.finrank ℝ F) × Coord (Module.finrank ℝ F))
      M (Coord (Module.finrank ℝ E - Module.finrank ℝ F) × Coord (Module.finrank ℝ F)) ∞,
      x.val ∈ a.source ∧ IsSliceChart S a := by
  obtain ⟨_, a, b, hax, _, hbx, hb0, hmaps, hnormal⟩ := submersionNormalForm hf hsur
  obtain ⟨U, hUsub, hU, hxU⟩ := mem_nhds_iff.mp hlevel
  let swap := (ContinuousLinearEquiv.prodComm ℝ (Coord (Module.finrank ℝ F))
    (Coord (Module.finrank ℝ E - Module.finrank ℝ F))).toDiffeomorph.toPartialDiffeomorph
  let d := a.trans swap
  let e := d.toOpenPartialHomeomorph.restrOpen U hU
  have hSource : e.source ⊆ d.source := fun _ hz => hz.1
  have hTarget : e.target ⊆ d.target := fun _ hz => hz.1
  let c : PartialDiffeomorph 𝓘(ℝ, E) _ M _ ∞ :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := d.contMDiffOn_toFun.mono hSource
      contMDiffOn_invFun := d.contMDiffOn_invFun.mono hTarget }
  refine ⟨c, ⟨⟨hax, mem_univ _⟩, hxU⟩, ?_⟩
  intro z hz
  have hza : z ∈ a.source := hz.1.1
  change z ∈ S ↔ (a z).1 = 0
  rw [show z ∈ S ↔ f z = f x.val from hUsub hz.2]
  constructor
  · intro heq
    exact congrArg Prod.fst ((hnormal z hza).symm.trans ((congrArg b heq).trans hb0))
  · intro hz0
    apply b.toPartialEquiv.injOn (hmaps hza) hbx
    rw [hnormal z hza, hz0, hb0]
    rfl

omit [FiniteDimensional ℝ F] [T2Space M] [SecondCountableTopology M]
  [T2Space N] [SecondCountableTopology N] [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsManifold 𝓘(ℝ, F) ∞ N] in
/-- The tangent image of an embedded subset of the expected dimension equals
the kernel of any local regular defining map. -/
private theorem range_inclusion_eq_kernel
    {S : Set M} {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [ChartedSpace A S]
    (hDim : Module.finrank ℝ A = Module.finrank ℝ E - Module.finrank ℝ F)
    (he : SmoothEmbedding 𝓘(ℝ, A) 𝓘(ℝ, E) (Subtype.val : S → M))
    {x : S} {f : M → N}
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) f x.val)
    (hsur : Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x.val))
    (hlevel : ∀ᶠ z in 𝓝 x, f z.val = f x.val) :
    Set.range (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, E) (Subtype.val : S → M) x) =
      (LinearMap.ker (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x.val).toLinearMap : Set _) := by
  let i := mfderiv 𝓘(ℝ, A) 𝓘(ℝ, E) (Subtype.val : S → M) x
  let D := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x.val
  let : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) x.val) := inferInstanceAs (FiniteDimensional ℝ E)
  have hcomp : D.comp i = 0 := by
    rw [← mfderiv_comp x hf ((he.1.1 x).mdifferentiableAt (by simp))]
    have hconst : (f ∘ (Subtype.val : S → M)) =ᶠ[𝓝 x] fun _ => f x.val := hlevel
    rw [hconst.mfderiv_eq, mfderiv_const, ContinuousLinearMap.comp_zero]
  have hle : LinearMap.range i.toLinearMap ≤ LinearMap.ker D.toLinearMap := by
    rintro _ ⟨v, rfl⟩
    exact DFunLike.congr_fun hcomp v
  have hrange : Module.finrank ℝ (LinearMap.range i.toLinearMap) = Module.finrank ℝ A :=
    LinearMap.finrank_range_of_inj (he.1.2 x)
  have hker := LinearMap.finrank_range_add_finrank_ker D.toLinearMap
  rw [LinearMap.range_eq_top.mpr hsur, finrank_top] at hker
  change Module.finrank ℝ F + Module.finrank ℝ (LinearMap.ker D.toLinearMap) =
    Module.finrank ℝ E at hker
  have heq := Submodule.eq_of_le_of_finrank_le hle (by omega)
  exact congrArg (fun P : Submodule ℝ (TangentSpace 𝓘(ℝ, E) x.val) => (P : Set (TangentSpace 𝓘(ℝ, E) x.val))) heq

end LocalLevels

open Specs.GeoEleven.RegularFiber

theorem regularFiber : regularFiberType := by
  intro E F M N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f y hf S hsur A B
  have hslices : ∀ x : S, ∃ a : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, A × B) M (A × B) ∞,
      x.val ∈ a.source ∧ IsSliceChart S a := by
    intro x
    exact localLevelSlice hf (hsur x) (Eventually.of_forall fun z => by
      have hx : f x.val = y := x.property
      change f z = y ↔ _
      rw [hx])
  obtain ⟨c, hc, hm, he⟩ := embeddedSliceAtlas S hslices
  refine ⟨c, hc, hm, he, ?_⟩
  let := c
  intro x
  refine range_inclusion_eq_kernel ?_ he ((hf x.val).mdifferentiableAt (by simp)) (hsur x) ?_
  · exact finrank_euclideanSpace_fin
  · exact Eventually.of_forall fun z => (show f z.val = y from z.property).trans
      (show f x.val = y from x.property).symm

section FiberProducts
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E M]
  [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N]

private theorem smoothChartGerm (y : N) :
    ∃ k : N → F, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ k ∧ k =ᶠ[𝓝 y] chartAt F y := by
  let a := chartAt F y
  have hy : y ∈ a.source := mem_chart_source F y
  let : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace F N
  obtain ⟨U, hU, hyU, hclosure⟩ := normal_exists_closure_subset
    (isClosed_singleton (x := y)) a.open_source (singleton_subset_iff.mpr hy)
  obtain ⟨φ, hφ0, hφ1, _⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, F) hU.isClosed_compl
      (isClosed_singleton (x := y))
      (disjoint_compl_left_iff_subset.mpr hyU) (n := ⊤)
  let k : N → F := fun z => φ z • a z
  have hφ : tsupport (φ : N → ℝ) ⊆ a.source := by
    refine (closure_mono ?_).trans hclosure
    intro z hz
    by_contra hzU
    exact hz (hφ0.self_of_nhdsSet z hzU)
  refine ⟨k, contMDiff_of_tsupport ?_, ?_⟩
  · intro z hz
    have ha : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ a a.source := contMDiffOn_chart
    exact (φ.contMDiff.contMDiffAt.of_le (by simp)).smul
      (ha.contMDiffAt (a.open_source.mem_nhds (hφ (tsupport_smul_subset_left _ _ hz))))
  · rw [nhdsSet_singleton] at hφ1
    filter_upwards [hφ1] with z hz
    simp [k, a, hz]

omit [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M]
  [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- In a common target chart, the fiber product is locally cut out by the
difference of the two coordinate images. -/
private theorem localFiberProductEquation {p : M → N}
    (hp : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ p) {x y : M}
    (hsur : Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) p x))
    (hxy : p x = p y) :
    letI : ChartedSpace (E × E) (M × M) := prodChartedSpace E M E M
    ∃ g : M × M → F, ContMDiff 𝓘(ℝ, E × E) 𝓘(ℝ, F) ∞ g ∧
      Surjective (mfderiv 𝓘(ℝ, E × E) 𝓘(ℝ, F) g (x, y)) ∧
      (∀ᶠ z in 𝓝 (x, y), p z.1 = p z.2 ↔ g z = g (x, y)) ∧
      ∀ v : E × E, mfderiv 𝓘(ℝ, E × E) 𝓘(ℝ, F) g (x, y) v = 0 ↔
        tangentSpaceCast (I := 𝓘(ℝ, F)) (p x) (p y)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) p x v.1) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) p y v.2 := by
  let : ChartedSpace (E × E) (M × M) := prodChartedSpace E M E M
  obtain ⟨k, hk, hkChart⟩ := smoothChartGerm (F := F) (p x)
  let a := chartAt F (p x)
  let h := k ∘ p
  let g : M × M → F := (h ∘ Prod.fst) - (h ∘ Prod.snd)
  have hh := hk.comp hp
  have hfst : ContMDiff 𝓘(ℝ, E × E) 𝓘(ℝ, E) ∞ (@Prod.fst M M) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_fst
  have hsnd : ContMDiff 𝓘(ℝ, E × E) 𝓘(ℝ, E) ∞ (@Prod.snd M M) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_snd
  have hg : ContMDiff 𝓘(ℝ, E × E) 𝓘(ℝ, F) ∞ g := (hh.comp hfst).sub (hh.comp hsnd)
  have hl : ∀ᶠ z in 𝓝 (x, y), p z.1 = p z.2 ↔ g z = g (x, y) := by
    have ha : a.source ∈ 𝓝 (p x) := a.open_source.mem_nhds (mem_chart_source F (p x))
    have hnear : ∀ᶠ t in 𝓝 (p x), k t = a t ∧ t ∈ a.source := hkChart.and ha
    have hnear' : ∀ᶠ t in 𝓝 (p y), k t = a t ∧ t ∈ a.source := hxy ▸ hnear
    have h₁ := ((hp.continuous.comp continuous_fst).continuousAt (x := (x, y))).tendsto
    have h₂ := ((hp.continuous.comp continuous_snd).continuousAt (x := (x, y))).tendsto
    have hzero : g (x, y) = 0 := by change k (p x) - k (p y) = 0; rw [hxy, sub_self]
    filter_upwards [h₁.eventually hnear, h₂.eventually hnear'] with z hz₁ hz₂
    rw [hzero]
    change p z.1 = p z.2 ↔ k (p z.1) - k (p z.2) = 0
    rw [sub_eq_zero, (show k (p z.1) = a (p z.1) from hz₁.1),
      (show k (p z.2) = a (p z.2) from hz₂.1)]
    exact ⟨congrArg a, a.injOn hz₁.2 hz₂.2⟩
  have hkd : Bijective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) k (p x)) := by
    rw [hkChart.mfderiv_eq]
    change Bijective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) a (p x))
    exact (mdifferentiable_chart (I := 𝓘(ℝ, F)) (p x)).mfderiv_bijective (mem_chart_source F _)
  have hdfst : ∀ v : E × E, mfderiv 𝓘(ℝ, E × E) 𝓘(ℝ, E) (@Prod.fst M M) (x, y) v = v.1 := by
    rw [modelWithCornersSelf_prod]
    intro v
    rw [mfderiv_fst]
    rfl
  have hdsnd : ∀ v : E × E, mfderiv 𝓘(ℝ, E × E) 𝓘(ℝ, E) (@Prod.snd M M) (x, y) v = v.2 := by
    rw [modelWithCornersSelf_prod]
    intro v
    rw [mfderiv_snd]
    rfl
  have hformula (v : E × E) :
      mfderiv 𝓘(ℝ, E × E) 𝓘(ℝ, F) g (x, y) v =
        Sub.sub (α := F)
          (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) k (p x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) p x v.1))
          (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) k (p y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) p y v.2)) := by
    have hmd1 := (hfst (x, y)).mdifferentiableAt (by simp)
    have hmd2 := (hsnd (x, y)).mdifferentiableAt (by simp)
    have hhmd (z : M) := (hh z).mdifferentiableAt (by simp)
    change mfderiv 𝓘(ℝ, E × E) 𝓘(ℝ, F) ((h ∘ Prod.fst) - (h ∘ Prod.snd)) (x, y) v = _
    erw [mfderiv_sub ((hhmd x).comp (x, y) hmd1) ((hhmd y).comp (x, y) hmd2),
      sub_apply, mfderiv_comp (x, y) (hhmd x) hmd1,
      mfderiv_comp (x, y) (hhmd y) hmd2]
    unfold h
    erw [mfderiv_comp x ((hk (p x)).mdifferentiableAt (by simp))
      ((hp x).mdifferentiableAt (by simp)),
      mfderiv_comp y ((hk (p y)).mdifferentiableAt (by simp))
      ((hp y).mdifferentiableAt (by simp))]
    change Sub.sub (α := F)
      (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) k (p x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) p x (mfderiv 𝓘(ℝ, E × E) 𝓘(ℝ, E) Prod.fst (x, y) v)))
      (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) k (p y)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) p y (mfderiv 𝓘(ℝ, E × E) 𝓘(ℝ, E) Prod.snd (x, y) v))) = _
    rw [hdfst v, hdsnd v]
  refine ⟨g, hg, ?_, hl, ?_⟩
  · intro w
    obtain ⟨u, hu⟩ := hkd.2 w
    obtain ⟨v, hv⟩ := hsur u
    refine ⟨(v, 0), ?_⟩
    rw [hformula, hv]
    erw [map_zero, map_zero]
    exact (sub_zero (G := F) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) k (p x) u)).trans hu
  · intro v
    let u : F := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) p x v.1
    let w : F := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) p y v.2
    have hkSame : (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) k (p y) w : F) =
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) k (p x) w : F) := by rw [hxy]
    rw [hformula]
    change Sub.sub (α := F) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) k (p x) u)
      (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) k (p y) w) = (0 : F) ↔ u = w
    erw [sub_eq_zero, hkSame]
    exact hkd.1.eq_iff

end FiberProducts

theorem submersionFiberProduct : submersionFiberProductType := by
  intro E F M N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p hp hsur S A B
  let : ChartedSpace (E × E) (M × M) := prodChartedSpace E M E M
  have : IsManifold 𝓘(ℝ, E × E) ∞ (M × M) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod M M
  have hslices : ∀ x : S, ∃ a : PartialDiffeomorph 𝓘(ℝ, E × E) 𝓘(ℝ, A × B)
      (M × M) (A × B) ∞, x.val ∈ a.source ∧ IsSliceChart S a := by
    intro x
    obtain ⟨g, hg, hsg, hgerm, _⟩ :=
      localFiberProductEquation hp (hsur x.val.1) x.property
    exact localLevelSlice (x := x) hg hsg hgerm
  obtain ⟨c, hc, hm, he⟩ := embeddedSliceAtlas S hslices
  refine ⟨c, hc, hm, he, ?_⟩
  let := c
  intro x
  obtain ⟨g, hg, hsg, hgerm, hkernel⟩ :=
    localFiberProductEquation hp (hsur x.val.1) x.property
  have hl : ∀ᶠ z in 𝓝 x, g z.val = g x.val := by
    filter_upwards [continuous_subtype_val.continuousAt.tendsto.eventually hgerm] with z hz
    exact hz.mp z.property
  rw [range_inclusion_eq_kernel finrank_euclideanSpace_fin he
    ((hg x.val).mdifferentiableAt (by simp)) hsg hl]
  ext v
  exact hkernel v

end GeoEleven
