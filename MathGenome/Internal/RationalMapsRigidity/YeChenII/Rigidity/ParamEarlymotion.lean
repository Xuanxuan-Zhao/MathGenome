import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ParamEarlymotion
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClPeriodlabels
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ParamClosure
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.BaseRepelling
import Mathlib.Topology.UniformSpace.HeineCantor
import Batteries.Tactic.OpenPrivate

noncomputable section

namespace YeChenII

open Set Filter
open scoped Topology
open DiskSpec (S)
open RatdefsSpec (Rat ratIterate)
open ClPeriodlabelsSpec (repellingPeriodicPoints)
open ClDivisorSpec (fixedPointMultiplier)
open CyclesSpec (Cycle IsRepellingCycle)
open ParamEarlymotionSpec

open private exact_period_iterate from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.LocalAttract
open private rat_continuous from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.JuliaExist
open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal

private theorem repellingCycle_subset_repellingPeriodicPoints {d : ℕ} {f : Rat d}
    {C : Cycle f} (hC : IsRepellingCycle C) : C.val ⊆ repellingPeriodicPoints f := by
  intro x hx
  obtain ⟨a, m, ha, horbit⟩ := C.property
  obtain ⟨k, rfl⟩ := horbit ▸ hx
  have hp := exact_period_iterate ha k
  refine ⟨m, hp, ?_⟩
  change 1 < ‖CyclesSpec.returnMultiplier f (ratIterate f k a) m‖
  exact (multiplier_cycle C hx hp).symm ▸ hC

theorem closure_repellingPeriodicPoints {d : ℕ} (f : Rat d) (hd : 2 ≤ d) :
    closure (repellingPeriodicPoints f) = DynSpec.juliaSet f := by
  refine subset_antisymm (closure_minimal ?_ (juliaSet_closed f)) ?_
  · rintro x ⟨m, hp, hr⟩
    exact repellingPoint_mem_juliaSet f hd hp hr
  · intro x hx
    refine mem_closure_iff.mpr fun U hU hxU => ?_
    obtain ⟨C, hC, ⟨y, hyU, hyC⟩, _⟩ :=
      (repellingCycles_infinite f hd hU ⟨x, hxU, hx⟩ ∅).nonempty
    exact ⟨y, hyU, repellingCycle_subset_repellingPeriodicPoints hC hyC⟩

private theorem repellingPeriodicPoints_three {d : ℕ} (f : Rat d) (hd : 2 ≤ d) :
    ∃ a b c : repellingPeriodicPoints f, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  classical
  have hinf : (repellingPeriodicPoints f).Infinite := by
    intro hfin
    have he := closure_repellingPeriodicPoints f hd
    rw [hfin.isClosed.closure_eq] at he
    apply juliaSet_infinite f hd
    rwa [← he]
  obtain ⟨a, ha⟩ := hinf.nonempty
  obtain ⟨b, hb, hba⟩ := hinf.exists_notMem_finset {a}
  obtain ⟨c, hc, hcab⟩ := hinf.exists_notMem_finset {a, b}
  refine ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ?_, ?_, ?_⟩
  · intro h
    exact hba (Finset.mem_singleton.mpr (congrArg Subtype.val h).symm)
  · intro h
    have he : a = c := congrArg Subtype.val h
    exact hcab (he ▸ Finset.mem_insert_self a {b})
  · intro h
    exact hcab (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr
      (congrArg Subtype.val h).symm))

private theorem hausdorff_tendsto_of_continuous_family
    {T X Y : Type*} [UniformSpace T] [WeaklyLocallyCompactSpace T]
    [UniformSpace X] [CompactSpace X] [PseudoMetricSpace Y]
    {H : T → X → Y} (hH : Continuous fun p : T × X => H p.1 p.2) (b : T) :
    Tendsto (fun t => Metric.hausdorffDist (range (H t)) (range (H b))) (𝓝 b) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hunif := Metric.tendstoUniformly_iff.mp (Continuous.tendstoUniformly H hH b)
  filter_upwards [hunif (ε / 2) (half_pos hε)] with t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg]
  have hbound : Metric.hausdorffDist (range (H t)) (range (H b)) ≤ ε / 2 := by
    apply Metric.hausdorffDist_le_of_mem_dist (half_pos hε).le
    · rintro _ ⟨x, rfl⟩
      exact ⟨H b x, mem_range_self x, (dist_comm _ _).trans_le (ht x).le⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨H t x, mem_range_self x, (ht x).le⟩
  exact hbound.trans_lt (half_lt_self hε)

theorem parameterBall_earlyMotion : parameterBall_earlyMotion_type := by
  intro d B
  refine ⟨parameterBall_noNeutral B, ?_⟩
  intro t₀
  let P (J : Set S) : Prop :=
    ∃ (H : ClParamdefsSpec.ParameterSpace (2 * d + 1) → J → S)
        (hf : MapsTo (B.rat t₀).val J J),
      ClParamdefsSpec.IsHolomorphicMotion B.center B.radius t₀.val J H ∧
      Continuous (fun p : B.ball × J => H p.1.val p.2) ∧
      ∀ t : B.ball, range (H t.val) = DynSpec.juliaSet (B.rat t) ∧
        ∀ x : J, (B.rat t).val (H t.val x) =
          H t.val ⟨(B.rat t₀).val x.val, hf x.property⟩
  change P (DynSpec.juliaSet (B.rat t₀)) ∧ _
  let E := repellingPeriodicPoints (B.rat t₀)
  have hclosure : closure E = DynSpec.juliaSet (B.rat t₀) :=
    closure_repellingPeriodicPoints _ B.degree_ge_two
  obtain ⟨h, he, hmotion, hrep⟩ := repellingPeriodicMotion B t₀
  obtain ⟨H, hH, hagree, hcont, hRange, _⟩ :=
    holomorphicMotion_closure (repellingPeriodicPoints_three _ B.degree_ge_two) hmotion
  have hf : MapsTo (B.rat t₀).val (closure E) (closure E) := by
    rw [hclosure]
    intro x hx
    change x ∈ (B.rat t₀).val ⁻¹' DynSpec.juliaSet (B.rat t₀)
    rwa [juliaSet_preimage]
  have hJulia (t : B.ball) : range (H t.val) = DynSpec.juliaSet (B.rat t) := by
    rw [hRange t.val t.property, (hrep t).1, closure_repellingPeriodicPoints _ B.degree_ge_two]
  have hP : P (closure E) := by
    refine ⟨H, hf, hH, hcont, fun t => ⟨hJulia t, ?_⟩⟩
    let q : closure E → closure E := fun x => ⟨(B.rat t₀).val x.val, hf x.property⟩
    let i : E → closure E := inclusion subset_closure
    have hdense : DenseRange i := (denseRange_inclusion_iff subset_closure).mpr subset_rfl
    have hslice : Continuous (H t.val) := hcont.comp (continuous_const.prodMk continuous_id)
    have hq : Continuous q :=
      ((rat_continuous (B.rat t₀)).comp continuous_subtype_val).subtype_mk _
    have heq : (B.rat t).val ∘ H t.val = H t.val ∘ q := by
      apply Continuous.ext_on hdense ((rat_continuous (B.rat t)).comp hslice) (hslice.comp hq)
      rintro _ ⟨x, rfl⟩
      change (B.rat t).val (H t.val (i x)) = H t.val (i ⟨(B.rat t₀).val x.val, he x.property⟩)
      have hlabel (y : E) : H t.val (i y) = h t.val y := hagree t.val t.property y
      exact ((congrArg (B.rat t).val (hlabel x)).trans ((hrep t).2 x)).trans (hlabel _).symm
    exact congrFun heq
  refine ⟨hclosure ▸ hP, ?_⟩
  intro m hm
  have hm' : m = sphericalSpace := by
    apply MetricSpace.ext
    change Dist.mk (@dist S m.toDist) = Dist.mk (@dist S sphericalSpace.toDist)
    exact congrArg Dist.mk (funext fun x => funext fun y =>
      (hm x y).trans (sphericalSpace_dist x y).symm)
  subst m
  let := sphericalSpace
  let : CompactSpace (closure E) :=
    isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  let : LocallyCompactSpace B.ball :=
    (Metric.isOpen_ball (x := B.center) (ε := B.radius)).locallyCompactSpace
  have ht := hausdorff_tendsto_of_continuous_family
    (H := fun (t : B.ball) (x : closure E) => H t.val x) hcont t₀
  exact ht.congr fun t => congrArg₂ Metric.hausdorffDist (hJulia t) (hJulia t₀)

end YeChenII
