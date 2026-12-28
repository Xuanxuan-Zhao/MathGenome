import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C5_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C1_1
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace JointTopology.Differential
open SmoothManifolds.ModelData SmoothManifolds.MapData
  SmoothManifolds.PartitionData Set Filter Topology
universe u
variable {m N r d : ℕ} {b : SmoothManifolds.ModelKind} {M : Type u} [TopologicalSpace M]
  (S : Manifold m b M)

private abbrev Weight := {g : M → ℝ // SmoothManifolds.PartitionData.ScalarSmooth S.smoothStructure.val g}

private def separates (s : Finset (Weight S)) (x : Fin r → M) : Prop :=
  ∀ i, ∃ g ∈ s, ∀ j, g.val (x j) = if j = i then 1 else 0

private theorem localWeights (x : Fin r → M) (hx : Function.Injective x) :
    ∃ s : Finset (Weight S), x ∈ interior {y | separates S s y} := by
  classical
  let _ := S.topologicalManifold.hausdorff
  have one (i : Fin r) : ∃ g : Weight S, ∀ j : Fin r,
      ∀ᶠ y : Fin r → M in 𝓝 x, g.val (y j) = if j = i then 1 else 0 := by
    let A := x '' {j | j ≠ i}
    have ho : IsOpen Aᶜ := ((Set.toFinite _).image x).isClosed.isOpen_compl
    have hi : x i ∈ Aᶜ := by
      rintro ⟨j,hj,e⟩
      exact hj (hx e)
    obtain ⟨g,hs,_,ht,V,hV,hxV,he⟩ := fixedCutoff S {x i} Aᶜ isCompact_singleton ho
      (singleton_subset_iff.mpr hi)
    refine ⟨⟨fun z => (g z).val,hs⟩,?_⟩
    intro j
    refine ((continuous_apply j).continuousAt (x := x)).eventually (p := fun z => (g z).val = if j = i then 1 else 0) ?_
    by_cases h : j = i
    · subst j
      filter_upwards [hV.mem_nhds (hxV (mem_singleton _))] with z hz
      simpa using he z hz
    · have hn : x j ∉ tsupport (fun z => (g z).val) :=
        fun hh => ht hh ⟨j,h,rfl⟩
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with z hz
      rw [ite_eq_right h]
      exact hz
  choose g hg using one
  refine ⟨Finset.univ.image g, mem_interior_iff_mem_nhds.mpr ?_⟩
  have h := eventually_all.mpr (fun i => eventually_all.mpr (hg i))
  filter_upwards [h] with y hy i
  exact ⟨g i,Finset.mem_image_of_mem _ (Finset.mem_univ _),hy i⟩

private theorem compactWeights (K : Set (Fin r → M)) (hk : IsCompact K)
    (hd : ∀ x ∈ K, Function.Injective x) :
    ∃ s : Finset (Weight S), K ⊆ interior {x | separates S s x} := by
  classical
  obtain ⟨t,ht⟩ := hk.elim_finite_subcover
    (fun s => interior {x : Fin r → M | separates S s x}) (fun _ => isOpen_interior)
    (fun x hx => mem_iUnion.mpr (localWeights S x (hd x hx)))
  refine ⟨t.biUnion id,?_⟩
  intro x hx
  obtain ⟨s,hs,h⟩ := mem_iUnion₂.mp (ht hx)
  refine interior_mono ?_ h
  intro y hy i
  obtain ⟨g,hg,e⟩ := hy i
  exact ⟨g,Finset.mem_biUnion.mpr ⟨s,hs,hg⟩,e⟩

omit [TopologicalSpace M] in
private theorem onto (f : M → Euclidean N) (w : Fin d → M → ℝ) (x : Fin r → M)
    (h : ∀ i, ∃ k, ∀ j, w k (x j) = if j = i then 1 else 0)
    (a : Fin d → Euclidean N) :
    Function.Surjective (fderiv ℝ (fun p : Fin d → Euclidean N =>
      fun i => f (x i) + ∑ k, w k (x i) • p k) a) := by
  let L : (Fin d → Euclidean N) →L[ℝ] (Fin r → Euclidean N) :=
    ContinuousLinearMap.pi fun i => ∑ k : Fin d,
      w k (x i) • (ContinuousLinearMap.proj k :
        (Fin d → Euclidean N) →L[ℝ] Euclidean N)
  have ev (p : Fin d → Euclidean N) (i : Fin r) :
      L p i = ∑ k, w k (x i) • p k := by
    simp [L]
  have e : (fun p : Fin d → Euclidean N => fun i => f (x i) + ∑ k, w k (x i) • p k) =
      fun p => (fun i => f (x i)) + L p := by
    funext p i
    exact congrArg (f (x i) + ·) (ev p i).symm
  rw [e, (L.hasFDerivAt (x := a) |>.const_add (fun i => f (x i))).fderiv]
  choose k hk using h
  intro v
  refine ⟨∑ i, (fun l => if l = k i then v i else 0),?_⟩
  funext j
  rw [map_sum, Finset.sum_apply]
  simp [ev, hk, smul_ite]

private theorem smoothBlocks (f : M → Euclidean N)
    (hf : ∀ x, ManifoldContDiffToEuclideanAt ⊤ S.smoothStructure.val f x)
    (w : Fin d → Weight S) :
    let F := fun z : (Fin d → Euclidean N) × M =>
      f z.2 + ∑ k, (w k).val z.2 • z.1 k
    Continuous F ∧
      ∀ z : (Fin d → Euclidean N) × M, ∀ c ∈ S.smoothStructure.val, z.2 ∈ c.source →
        JointExtension (fun y : (Fin d → Euclidean N) × M => (y.1, (c y.2).val)) F z := by
  constructor
  · have cf := continuous_iff_continuousAt.mpr (fun x => (hf x).1)
    refine (cf.comp continuous_snd).add (continuous_finsetSum _ fun k _ => ?_)
    have cw : Continuous (w k).val :=
      (continuous_apply (0 : Fin 1)).comp
        (continuous_iff_continuousAt.mpr fun x => ((w k).property x).1)
    exact (cw.comp continuous_snd).smul ((continuous_apply k).comp continuous_fst)
  intro z c hc hz
  obtain ⟨U,ho,hu,G,hG,eg⟩ := (hf z.2).2 c hc hz
  have hw := fun k => ((w k).property z.2).2 c hc hz
  unfold LocalCoordinateExtension at hw
  choose V hv using hw
  choose H hH using fun k => (hv k).2.2
  let W := U ∩ ⋂ k, V k
  have hW : IsOpen W := ho.inter (isOpen_iInter_of_finite fun k => (hv k).1)
  refine ⟨Prod.snd ⁻¹' W,hW.preimage continuous_snd,
    ⟨hu,mem_iInter.mpr fun k => (hv k).2.1⟩,
    fun y => G y.2 + ∑ k, H k y.2 0 • y.1 k,?_,?_⟩
  · refine (hG.comp contDiffOn_snd (fun _ h => h.1)).add (ContDiffOn.sum fun k _ => ?_)
    have hHk : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun y : (Fin d → Euclidean N) × Euclidean m => H k y.2) (Prod.snd ⁻¹' W) :=
      (hH k).1.comp contDiffOn_snd (fun _ h => mem_iInter.mp h.2 k)
    exact ((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).comp_contDiffOn hHk).smul
      (((contDiff_apply ℝ (fun _ : Fin d => Euclidean N) k).comp contDiff_fst).contDiffOn)
  · have hall := eventually_all.mpr (fun k => (hH k).2)
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      (eg.and hall)] with y hy
    exact congrArg₂ (· + ·) hy.1 (Finset.sum_congr rfl fun k _ =>
      congrArg (fun t : Euclidean 1 => t 0 • y.1 k) (hy.2 k))

/-- A common finite list of smooth weights provides independent variations
on open neighborhoods of all the prescribed compact configuration sets. -/
theorem independentPerturbations : Contracts.independentPerturbationsType.{u} := by
  classical
  intro m N b M _ S _ f hf q r K hk hd
  choose s hs using fun j => compactWeights S (K j) (hk j) (hd j)
  let t := Finset.univ.biUnion s
  let d := Fintype.card ↥t
  let e : Fin d ≃ ↥t := (Fintype.equivFin ↥t).symm
  let w : Fin d → Weight S := fun k => (e k).val
  obtain ⟨hc,he⟩ := smoothBlocks S f hf w
  refine ⟨d,fun z => f z.2 + ∑ k, (w k).val z.2 • z.1 k,hc,he,by simp,?_⟩
  intro j
  refine ⟨_,isOpen_interior,hs j,?_⟩
  intro x hx
  have h : separates S (s j) x := interior_subset hx
  constructor
  · intro i l hil
    obtain ⟨g,_,hg⟩ := h i
    by_contra hn
    have eq := hg i
    rw [hil, hg l, ite_eq_right (Ne.symm hn), ite_eq_left rfl] at eq
    exact zero_ne_one eq
  · apply onto f (fun k => (w k).val) x
    intro i
    obtain ⟨g,hg,eg⟩ := h i
    have hgt : g ∈ t := Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hg⟩
    obtain ⟨k,hk'⟩ := e.surjective ⟨g,hgt⟩
    exact ⟨k,by simpa only [w,hk'] using eg⟩

end JointTopology.Differential
