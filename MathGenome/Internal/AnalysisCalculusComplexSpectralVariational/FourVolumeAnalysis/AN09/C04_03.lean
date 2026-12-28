import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C04_03
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.DualGraph
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C04_02
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.LinearAlgebra.StdBasis

open ExpandedFA.Unbounded BanachAdjointSpec Filter Topology
namespace FourVolumeAnalysis.AN09

variable {𝕜 Y : Type*} [RCLike 𝕜] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

private theorem separatePoint (D : Submodule 𝕜 Y) (hc : IsClosed (D : Set Y))
    (y : Y) (hy : y ∉ D) :
    ∃ f : Y →L[𝕜] 𝕜, (∀ z ∈ D, f z = 0) ∧ f y ≠ 0 := by
  let _ : IsClosed (D : Set Y) := hc
  have hn : D.mkQL y ≠ 0 := fun h => hy (Submodule.Quotient.mk_eq_zero D |>.mp h)
  obtain ⟨g, _, hg⟩ := exists_dual_vector 𝕜 _ (norm_ne_zero_iff.mpr hn)
  refine ⟨g.comp D.mkQL, fun z hz => ?_, ?_⟩
  · have he : D.mkQL z = 0 := (Submodule.Quotient.mk_eq_zero D).mpr hz
    rw [ContinuousLinearMap.comp_apply, he, map_zero]
  · rw [ContinuousLinearMap.comp_apply, hg]
    exact_mod_cast norm_ne_zero_iff.mpr hn

/-- Separate the finite evaluation vector from the image and transpose
the separator into a vector of the original space. -/
private theorem matchFinite (D : Submodule 𝕜 (Y →L[𝕜] 𝕜))
    (h : ∀ y : Y, (∀ g ∈ D, g y = 0) → y = 0)
    (f : Y →L[𝕜] 𝕜) (s : Finset Y) :
    ∃ g ∈ D, ∀ y ∈ s, g y = f y := by
  classical
  let E : (Y →L[𝕜] 𝕜) →ₗ[𝕜] (s → 𝕜) :=
    { toFun := fun g i => g i.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  suffices E f ∈ D.map E by
    obtain ⟨g, hg, he⟩ := this
    exact ⟨g, hg, fun y hy => congrFun he ⟨y, hy⟩⟩
  by_contra hn
  obtain ⟨l, hl, hne⟩ := separatePoint _ (D.map E).closed_of_finiteDimensional _ hn
  let v := ∑ i : s, l (Pi.basisFun 𝕜 s i) • i.val
  have eq (g : Y →L[𝕜] 𝕜) : g v = l (E g) := by
    have e := congrArg l ((Pi.basisFun 𝕜 s).sum_repr (E g))
    rw [← e]
    simp only [v, map_sum, map_smul, Pi.basisFun_repr, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hv := h v fun g hg => (eq g).trans (hl _ ⟨g, hg, rfl⟩)
  exact hne (by rw [← eq, hv, map_zero])

theorem weakStarCriterion : BanachSpec.weakStarCriterion := by
  classical
  intro 𝕜 Y _ _ _ D
  constructor
  · intro h f
    choose g hg he using matchFinite D h f.toStrongDual
    let u : Finset Y → WeakDual 𝕜 Y := fun s => StrongDual.toWeakDual (g s)
    have ht : Tendsto u atTop (𝓝 f) := by
      apply tendsto_iff_forall_eval_tendsto_topDualPairing.mpr
      intro y
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop ({y} : Finset Y)] with s hs
      exact (he s y (hs (Finset.mem_singleton_self y))).symm
    exact mem_closure_of_tendsto ht (Eventually.of_forall fun s => ⟨_, hg s, rfl⟩)
  · intro h y hy
    have hz : ∀ f : WeakDual 𝕜 Y, f y = 0 := by
      intro f
      refine closure_minimal ?_ (isClosed_eq (WeakDual.eval_continuous y)
        (continuous_const (y := (0 : 𝕜)))) (h f)
      rintro _ ⟨g, hg, rfl⟩
      exact hy g hg
    by_contra hn
    obtain ⟨g, _, hg⟩ := exists_dual_vector 𝕜 y (norm_ne_zero_iff.mpr hn)
    have he : (‖y‖ : 𝕜) = 0 := hg.symm.trans (hz (StrongDual.toWeakDual g))
    exact (norm_ne_zero_iff.mpr hn) (by exact_mod_cast he)

theorem vertical : BanachSpec.vertical := by
  intro 𝕜 X Y _ _ _ _ _ A hA y
  constructor
  · intro hy g hg
    let f := adjointValue A ⟨g, hg⟩
    have hs : (A.graph : Set (X × Y)) ⊆ {z | f z.1 = g z.2} := by
      intro z hz
      obtain ⟨x, rfl⟩ := A.mem_graph_iff'.mp hz
      exact (adjointExtension A hA ⟨g, hg⟩ f).mp rfl x
    have he : f 0 = g y := closure_minimal hs
      (isClosed_eq (f.continuous.comp continuous_fst) (g.continuous.comp continuous_snd)) hy
    exact he.symm.trans (map_zero f)
  · intro hy
    by_contra hn
    obtain ⟨l, hl, hne⟩ := separatePoint A.graph.topologicalClosure isClosed_closure (0, y) hn
    let f := l.comp (ContinuousLinearMap.inl 𝕜 X Y)
    let g := l.comp (ContinuousLinearMap.inr 𝕜 X Y)
    have hp : (f, g) ∈ {p : (X →L[𝕜] 𝕜) × (Y →L[𝕜] 𝕜) |
        ∀ z : X × Y, z ∈ A.graph → p.1 z.1 + p.2 z.2 = 0} := by
      rintro ⟨x, u⟩ hz
      change l (x, 0) + l (0, u) = 0
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
      exact hl _ (subset_closure hz)
    rw [adjointAnnihilator A hA] at hp
    obtain ⟨q, hq⟩ := hp
    have he : g = q.val := congrArg Prod.snd hq
    exact hne (hy g (he.symm ▸ q.property))

theorem closability : BanachSpec.closability := by
  intro 𝕜 X Y _ _ _ _ _ A hA
  suffices he : A.IsClosable ↔
      ∀ y : Y, (∀ g ∈ (adjointValue A).domain, g y = 0) → y = 0 from
    ⟨he, he.trans (weakStarCriterion _)⟩
  constructor
  · intro hc y hy
    apply A.closure.graph_fst_eq_zero_snd (x := 0) _ rfl
    rw [← hc.graph_closure_eq_closure_graph]
    exact (vertical A hA y).mpr hy
  · intro h
    apply (closable_iff_sequence A).mpr
    intro x y hx hy
    apply h y
    apply (vertical A hA y).mp
    exact mem_closure_iff_seq_limit.mpr
      ⟨_, fun n => A.mem_graph (x n), hx.prodMk_nhds hy⟩

end FourVolumeAnalysis.AN09
