import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.BanachPresentation
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.Links
import Mathlib.Topology.Algebra.IsUniformGroup.Constructions
import Mathlib.Topology.UniformSpace.UniformEmbedding
import Mathlib.Topology.UniformSpace.Pi

open ExpandedFA.P1 Topology Filter
namespace JointAnalysis.AN07.BanachPresentation
open D02_01Spec Links

section
variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  {X : ℕ → Type*} [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace 𝕜 (X n)]
  {a : ∀ i k : ℕ, i ≤ k → X k →L[𝕜] X i} (f : E →L[𝕜] limit a)

theorem diagonal_inducing {p : ℕ → Seminorm 𝕜 E} (hp : WithSeminorms p)
    (hn : ∀ x i, ‖(f x).val i‖ = p i x) : IsInducing f := by
  refine isInducing_iff_nhds.mpr fun x => le_antisymm (f.continuous.tendsto x).le_comap ?_
  change Tendsto id (comap f (𝓝 (f x))) (𝓝 x)
  refine (hp.tendsto_nhds id x).mpr fun i ε hε => ?_
  have ht := ((projection a i).continuous.tendsto (f x)).comp
    (tendsto_comap (f := ⇑f) (x := 𝓝 (f x)))
  filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with y hy
  rw [← hn, id_eq, map_sub]
  rw [dist_eq_norm] at hy
  exact hy

theorem diagonal_dense (ha : ∀ i k (h : i ≤ k), ‖a i k h‖ ≤ 1)
    (hd : ∀ i, DenseRange fun x => (f x).val i) : DenseRange f := by
  intro b
  obtain ⟨r, _, hr, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose x hx using fun k => Metric.denseRange_iff.mp (hd k) (b.val k) (r k) (hr k)
  suffices h : Tendsto (fun k => f (x k)) atTop (𝓝 b) from
    mem_closure_of_tendsto h (Eventually.of_forall fun k => ⟨x k, rfl⟩)
  apply IsInducing.subtypeVal.tendsto_nhds_iff.mpr
  refine tendsto_pi_nhds.mpr fun i => Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [eventually_ge_atTop i, ht.eventually (gt_mem_nhds hε)] with k hik hk
  change dist ((f (x k)).val i) (b.val i) < ε
  rw [dist_comm, ← b.property i k hik, ← (f (x k)).property i k hik,
    dist_eq_norm, ← map_sub]
  refine ((a i k hik).le_of_opNorm_le (ha i k hik) _).trans_lt ?_
  rw [one_mul, ← dist_eq_norm]
  exact (hx k).trans hk

theorem diagonal_closed [IsTopologicalAddGroup E] (hc : TranslationComplete E)
    (hi : IsInducing f) : IsClosed (Set.range f) := by
  let := IsTopologicalAddGroup.rightUniformSpace E
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace E := hc
  have : IsUniformAddGroup (limit a) := .comap (limit a).subtype
  exact (AddMonoidHom.isUniformInducing_of_isInducing hi).isComplete_range.isClosed
end

theorem presentation : Spec.Presentation := by
  intro 𝕜 E _ _ _ _ _ _ hE p hm hp
  obtain ⟨⟨hadd, _, hmet, hc⟩, _⟩ := hE
  let a : ∀ i k : ℕ, i ≤ k → B (p k) →L[𝕜] B (p i) := fun _ _ h => J (hm h)
  let g : ∀ i, E →L[𝕜] B (p i) := fun i =>
    ⟨j (p i), continuous_j (p i) (hp.continuous_seminorm i)⟩
  let f : E →L[𝕜] limit a :=
    (ContinuousLinearMap.pi g).codRestrict (limit a) fun x _ _ h => J_j (hm h) x
  have hn : ∀ x i, ‖(f x).val i‖ = p i x := fun x i => norm_j (p i) x
  have hi := diagonal_inducing f hp hn
  have hd := diagonal_dense f (fun _ _ h => norm_J_le (hm h)) (fun i => dense_j (p i))
  have hcl := diagonal_closed f hc hi
  refine ⟨fun q => NullQuotient.existsNormedCopy q, a,
    fun _ _ h => ⟨J_j (hm h), norm_J_le (hm h)⟩,
    fun i => J_id (p i), fun _ _ _ h g' => J_comp (hm h) (hm g'),
    f, fun x i => ⟨rfl, hn x i⟩, hi.isEmbedding, hd, hcl, ?_⟩
  intro b
  change b ∈ Set.range f
  rw [← hcl.closure_eq]
  exact hd b

end JointAnalysis.AN07.BanachPresentation
