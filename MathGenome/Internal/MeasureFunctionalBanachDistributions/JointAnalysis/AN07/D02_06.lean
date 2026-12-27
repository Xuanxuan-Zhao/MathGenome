import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D02_06
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.CauchyStage
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D02_05
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C02_03
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.TvsDefinitions

open ExpandedFA.P1 Filter Topology Set

namespace JointAnalysis.AN07.D02_06

variable {E X ι : Type*} [AddCommGroup E] [TopologicalSpace E]
  [AddCommGroup X] [TopologicalSpace X] [Preorder ι]

private theorem pullback {𝕜 : Type*} [RCLike 𝕜] [Module 𝕜 X] [Module 𝕜 E]
    {j : X →ₗ[𝕜] E} (hj : IsClosedEmbedding j) (y : ι → X)
    (hy : CauchyNet (fun i => j (y i))) : CauchyNet y := by
  intro U hU
  rw [hj.isInducing.nhds_eq_comap, map_zero] at hU
  obtain ⟨V, hV, hv⟩ := mem_comap.mp hU
  obtain ⟨a, ha⟩ := hy V hV
  refine ⟨a, fun i hi k hk => hv ?_⟩
  rw [mem_preimage, map_sub]
  exact ha i hi k hk



private theorem differences {x : ι → E} (hx : CauchyNet x)
    {α : Type*} {l : Filter α} {f g : α → ι}
    (hf : Tendsto f l atTop) (hg : Tendsto g l atTop) :
    Tendsto (fun i => x (f i) - x (g i)) l (𝓝 0) := by
  intro U hU
  obtain ⟨a, ha⟩ := hx U hU
  exact ((hf.eventually (eventually_ge_atTop a)).and
    (hg.eventually (eventually_ge_atTop a))).mono fun i hi => ha _ hi.1 _ hi.2

private theorem first {α β : Type*} [Preorder α] [Preorder β] :
    Tendsto (@Prod.fst α β) atTop atTop := by
  rw [← prod_atTop_atTop_eq]
  exact tendsto_fst

private theorem second {α β : Type*} [Preorder α] [Preorder β] :
    Tendsto (@Prod.snd α β) atTop atTop := by
  rw [← prod_atTop_atTop_eq]
  exact tendsto_snd

variable [IsDirectedOrder ι] [Nonempty ι]

private structure Index (ι E : Type*) [AddCommGroup E] [TopologicalSpace E] where
  val : ι × Set E
  property : val.2 ∈ 𝓝 (0 : E)

private theorem converge_of_meets [IsTopologicalAddGroup E] [IsTopologicalAddGroup X]
    {𝕜 : Type*} [RCLike 𝕜] [Module 𝕜 X] [Module 𝕜 E]
    {j : X →ₗ[𝕜] E} (hj : IsClosedEmbedding j) (hc : TranslationComplete X)
    {x : ι → E} (hx : CauchyNet x)
    (hm : ∀ U ∈ 𝓝 (0 : E), ∀ a, ∃ b ≥ a, ∃ y, j y - x b ∈ U) :
    ∃ z, Tendsto x atTop (𝓝 z) := by
  let D := Index ι E
  let : Preorder D := Preorder.lift fun i => (i.val.1, OrderDual.toDual i.val.2)
  let : Nonempty D := ⟨⟨(Classical.arbitrary ι, univ), univ_mem⟩⟩
  let : IsDirectedOrder D := ⟨fun i k => by
    obtain ⟨a, ha, hk⟩ := exists_ge_ge i.val.1 k.val.1
    exact ⟨⟨(a, i.val.2 ∩ k.val.2), inter_mem i.property k.property⟩,
      ⟨ha, show i.val.2 ∩ k.val.2 ⊆ i.val.2 from inter_subset_left⟩,
      ⟨hk, show i.val.2 ∩ k.val.2 ⊆ k.val.2 from inter_subset_right⟩⟩⟩
  choose b hb y hy using fun i : D => hm i.val.2 i.property i.val.1
  have cofinal : Tendsto b atTop atTop := tendsto_atTop.mpr fun a =>
    eventually_atTop.mpr ⟨⟨(a, univ), univ_mem⟩, fun i hi => le_trans hi.1 (hb i)⟩
  have err : Tendsto (fun i => j (y i) - x (b i)) atTop (𝓝 0) := by
    intro U hU
    apply eventually_atTop.mpr
    exact ⟨⟨(Classical.arbitrary ι, U), hU⟩, fun i hi =>
      (show i.val.2 ⊆ U from hi.2) (hy i)⟩
  have cy : CauchyNet y := by
    apply pullback hj
    have hd : Tendsto (fun i : D × D => j (y i.1) - j (y i.2)) atTop (𝓝 0) := by
      have H := ((err.comp (first (β := D))).add
        (differences hx (cofinal.comp first) (cofinal.comp second))).sub (err.comp second)
      rw [zero_add, sub_zero] at H
      convert H using 1
      funext i
      simp only [Function.comp_apply]
      abel
    intro U hU
    exact eventually_atTop_prod_self'.mp (hd.eventually (eventually_mem_set.mpr hU))
  obtain ⟨z, hz⟩ := complete_cauchy_nets_converge X D hc y cy
  have lim : Tendsto (fun i => x (b i)) atTop (𝓝 (j z)) := by
    simpa only [Function.comp_apply, sub_sub_cancel, sub_zero] using
      (hj.continuous.continuousAt.tendsto.comp hz).sub err
  refine ⟨j z, ?_⟩
  have H := (differences hx (first (β := D)) (cofinal.comp second)).add (lim.comp second)
  simp only [Function.comp_apply, sub_add_cancel, zero_add] at H
  rw [← map_fst_prod (atTop : Filter ι) (atTop : Filter D), tendsto_map'_iff,
    prod_atTop_atTop_eq]
  exact H

private theorem sequence_bound {𝕜 : Type*} [RCLike 𝕜] [Module 𝕜 E]
    {x : ℕ → E} (hx : CauchyNet x) (p : Seminorm 𝕜 E) (hp : Continuous p) :
    BddAbove (p '' range x) := by
  have h0 : p 0 < 1 := by rw [map_zero]; exact zero_lt_one
  obtain ⟨a, ha⟩ := hx _ (hp.continuousAt.preimage_mem_nhds (Iio_mem_nhds h0))
  obtain ⟨C, hC⟩ := ((finite_Iio a).image (fun i => p (x i))).bddAbove
  refine ⟨max C (1 + p (x a)), ?_⟩
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  rcases lt_or_ge i a with hi | hi
  · exact le_max_of_le_left (hC ⟨i, hi, rfl⟩)
  · apply le_max_of_le_right
    have he : p (x i - x a) < 1 := ha i hi a le_rfl
    calc
      p (x i) = p (x i - x a + x a) := by rw [sub_add_cancel]
      _ ≤ p (x i - x a) + p (x a) := map_add_le_add p _ _
      _ ≤ 1 + p (x a) := add_le_add_left he.le _

theorem completeness : D02_06Spec.completeness := by
  intro 𝕜 _ E _ _ F _ _ _ _ _ j t h
  let := Module.restrictScalars ℝ 𝕜 E
  let := IsScalarTower.restrictScalars ℝ 𝕜 E
  let := h.2.isTopologicalAddGroup
  obtain ⟨hT, hj, hB⟩ := D02_05.closedStepsAndBoundedSets j h
  constructor
  · intro hc
    apply (complete_iff_cauchy_nets E).mpr
    intro ι _ _ _ x hx
    obtain ⟨n, hm⟩ := CauchyStage.meetsStage j h x hx
    let := (h.1.lcs n).1.1
    exact converge_of_meets (hj n) (hc n) hx hm
  · intro hc x hx
    have hb : Bounded (range x) := by
      apply (C02_03.bounded_iff_seminorm_bddAbove 𝕜 _ _ h.2).mpr
      exact fun p => sequence_bound hx p.val (h.2.continuous_seminorm p)
    obtain ⟨n, hn, _⟩ := (hB _).mp hb
    have lifts (i : ℕ) : ∃ y, j n y = x i := hn (mem_range_self i)
    choose y hy using lifts
    have eq : (fun i => j n (y i)) = x := funext hy
    obtain ⟨z, hz⟩ := hc n y (pullback (hj n) y (eq.symm ▸ hx))
    refine ⟨j n z, ?_⟩
    rw [← eq]
    exact (hj n).continuous.continuousAt.tendsto.comp hz

end JointAnalysis.AN07.D02_06
