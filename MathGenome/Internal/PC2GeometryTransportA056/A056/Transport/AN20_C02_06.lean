import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C02_06
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C02_05
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTDual
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity

open MeasureTheory Set
open scoped BoundedContinuousFunction
noncomputable section
namespace A056.OT
namespace CompactDual
open BoundedContinuousFunction

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
    [Nonempty X] [Nonempty Y] {c : X × Y → ℝ}

def transform (hc : Continuous c) (g : Y →ᵇ ℝ) : X →ᵇ ℝ :=
  mkOfCompact ⟨fun x => sInf (range fun y => c (x,y) - g y), by
    have h := isCompact_univ.continuous_sInf (f := fun (x : X) (y : Y) => c (x,y) - g y)
      (hc.sub (g.continuous.comp continuous_snd))
    simpa only [image_univ] using h⟩

lemma least (hc : Continuous c) (g : Y →ᵇ ℝ) (x : X) :
    IsLeast (range fun y => c (x,y) - g y) (transform hc g x) :=
  (isCompact_range (show Continuous fun y => c (x,y) - g y from
    (hc.comp (continuous_const.prodMk continuous_id)).sub g.continuous)).isLeast_sInf
      (range_nonempty _)

lemma dist_min {u v : Y → ℝ} {a b r : ℝ} (ha : IsLeast (range u) a)
    (hb : IsLeast (range v) b) (h : ∀ y, dist (u y) (v y) ≤ r) : dist a b ≤ r := by
  obtain ⟨i, hi⟩ := ha.1
  obtain ⟨j, hj⟩ := hb.1
  simp only [Real.dist_eq, abs_le] at h ⊢
  constructor
  · linarith [hb.2 (mem_range_self i), (h i).1]
  · linarith [ha.2 (mem_range_self j), (h j).2]

lemma continuous_transform (hc : Continuous c) : Continuous (transform hc) := by
  apply LipschitzWith.continuous (K := 1)
  rw [lipschitzWith_iff_dist_le_mul]
  intro f g
  simp only [NNReal.coe_one, one_mul]
  refine (BoundedContinuousFunction.dist_le dist_nonneg).2 fun x =>
    dist_min (least hc f x) (least hc g x) fun y => ?_
  simpa only [dist_sub_left] using (dist_coe_le_dist (f := f) (g := g) y)

def normalized (hc : Continuous c) (o : X) (g : Y →ᵇ ℝ) : X →ᵇ ℝ :=
  transform hc g - const X (transform hc g o)

lemma compact_family (hc : Continuous c) (o : X) :
    IsCompact (closure (range (normalized hc o))) := by
  have osc (g : Y →ᵇ ℝ) (x x' : X) (r : ℝ)
      (h : ∀ y, dist (c (x,y)) (c (x',y)) ≤ r) :
      dist (normalized hc o g x) (normalized hc o g x') ≤ r := by
    simp only [normalized, BoundedContinuousFunction.sub_apply, BoundedContinuousFunction.const_apply, dist_sub_right]
    exact dist_min (least hc g x) (least hc g x') fun y => by
      simpa only [dist_sub_right] using h y
  let b : X × Y →ᵇ ℝ := mkOfCompact ⟨c, hc⟩
  apply arzela_ascoli (Metric.closedBall (0 : ℝ) (2 * ‖b‖)) (isCompact_closedBall _ _)
  · rintro _ x ⟨g, rfl⟩
    have h := osc g x o (2 * ‖b‖) fun y =>
      (dist_le_norm_add_norm (b (x,y)) (b (o,y))).trans
        ((add_le_add (b.norm_coe_le_norm _) (b.norm_coe_le_norm _)).trans_eq (two_mul _).symm)
    simpa [normalized, Metric.mem_closedBall] using h
  · apply UniformEquicontinuous.equicontinuous
    rw [Metric.uniformEquicontinuous_iff]
    intro ε he
    obtain ⟨δ, hd, hδ⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hc) (ε/2)
      (half_pos he)
    refine ⟨δ, hd, fun x x' hx i => ?_⟩
    rcases i with ⟨_, g, rfl⟩
    exact (osc g x x' (ε/2) fun y => (hδ (a := (x,y)) (b := (x',y))
      (by simpa [Prod.dist_eq, hd] using hx)).le).trans_lt (half_lt_self he)

lemma dominates (hc : Continuous c) (f : X →ᵇ ℝ) (g : Y →ᵇ ℝ)
    (h : ∀ x y, f x + g y ≤ c (x,y)) : ∀ x, f x ≤ transform hc g x := by
  intro x
  obtain ⟨y, hy⟩ := (least hc g x).1
  rw [← hy]
  exact le_sub_iff_add_le.mpr (h x y)

lemma feasible (hc : Continuous c) (g : Y →ᵇ ℝ) (x : X) (y : Y) :
    transform hc g x + g y ≤ c (x,y) :=
  le_sub_iff_add_le.mp ((least hc g x).2 (mem_range_self y))

variable [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]

lemma continuous_mean (μ : ProbabilityMeasure X) :
    Continuous fun f : X →ᵇ ℝ => ∫ x, f x ∂(μ : Measure X) := by
  apply LipschitzWith.continuous (K := 1)
  rw [lipschitzWith_iff_dist_le_mul]
  intro f g
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  rw [← integral_sub (f.integrable _) (g.integrable _)]
  exact (f - g).norm_integral_le_norm (μ : Measure X)

lemma improve (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (hc : Continuous c) (o : X) (f : X →ᵇ ℝ) (g : Y →ᵇ ℝ)
    (h : ∀ x y, f x + g y ≤ c (x,y)) :
    dualObjective μ ν f g ≤ dualObjective μ ν (normalized hc o g)
      (transform (hc.comp continuous_swap) (normalized hc o g)) := by
  let a := transform hc g o
  let k := g + const Y a
  have hk : ∀ y, k y ≤ transform (hc.comp continuous_swap) (normalized hc o g) y := by
    apply dominates
    intro y x
    change g y + a + (transform hc g x - a) ≤ c (x,y)
    linarith [feasible hc g x y]
  unfold dualObjective
  refine le_trans ?_ (add_le_add (le_refl _) (integral_mono (k.integrable _)
    ((transform (hc.comp continuous_swap) (normalized hc o g)).integrable _) hk))
  change _ ≤ (∫ x, transform hc g x - a ∂(μ : Measure X)) +
    ∫ y, g y + a ∂(ν : Measure Y)
  rw [integral_sub ((transform hc g).integrable _) (integrable_const _),
    MeasureTheory.integral_add (g.integrable _) (integrable_const _)]
  simp only [integral_const, probReal_univ, one_smul]
  linarith [integral_mono (f.integrable (μ : Measure X)) ((transform hc g).integrable _)
    (dominates hc f g h)]

end CompactDual

open CompactDual in
theorem compactDualAttainment : Spec.compactDualAttainment := by
  intro X Y _ _ _ _ _ _ _ _ _ _ μ ν c hc
  let C : X × Y → EReal := fun z => c z
  constructor
  · let o : X := Classical.arbitrary X
    let T := transform (hc.comp continuous_swap)
    let J : (X →ᵇ ℝ) → ℝ := fun f => dualObjective μ ν f (T f)
    have hJ : Continuous J := (continuous_mean μ).add
      ((continuous_mean ν).comp (continuous_transform (hc.comp continuous_swap)))
    obtain ⟨u, _, hu⟩ := (compact_family hc o).exists_isMaxOn
      (range_nonempty _).closure hJ.continuousOn
    let g := T u
    let f := transform hc g
    have hf : DualFeasible C f g := fun x y => EReal.coe_le_coe_iff.mpr (feasible hc g x y)
    refine ⟨f, g, hf, le_antisymm ?_ ?_, least hc g⟩
    · exact le_iSup_of_le f (le_iSup_of_le g (le_iSup_of_le hf le_rfl))
    · have huf : ∀ x, u x ≤ f x := by
        apply dominates
        intro x y
        rw [add_comm]
        exact feasible (hc.comp continuous_swap) u y x
      have hle : J u ≤ dualObjective μ ν f g :=
        add_le_add (integral_mono (u.integrable _) (f.integrable _) huf) le_rfl
      refine iSup_le fun v => iSup_le fun w => iSup_le fun hvw =>
        EReal.coe_le_coe_iff.mpr ?_
      exact (improve μ ν hc o v w fun x y => EReal.coe_le_coe_iff.mp (hvw x y)).trans
        ((hu (subset_closure (mem_range_self w))).trans hle)
  · intro f g hfg hmax
    have hclosed : IsClosed {z : X × Y | f z.1 + g z.2 = c z} :=
      isClosed_eq ((f.continuous.comp continuous_fst).add (g.continuous.comp continuous_snd)) hc
    refine ⟨hclosed, ?_⟩
    intro π hp
    obtain ⟨z, _, hz⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
    have hd : kantorovich C μ ν = dualValue C μ ν :=
      (kantorovichDuality μ ν (c := C) (b := c z)
        (continuous_coe_real_ereal.comp hc).lowerSemicontinuous
        (fun w => EReal.coe_le_coe_iff.mpr (hz (mem_univ w)))).1
    have hi : Integrable c (π : Measure (X × Y)) :=
      hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    obtain ⟨hs, he⟩ := integral_marginal_sum hp (f.integrable _) (g.integrable _)
    have hm : (∫ w, f w.1 + g w.2 ∂(π : Measure (X × Y))) = dualObjective μ ν f g := he
    change (π ∈ couplings μ ν ∧ planCost C π = kantorovich C μ ν) ↔ _
    rw [and_iff_right hp, hd, ← hmax, ← hm, planCost, show C = (fun w => (c w : EReal)) from rfl,
      integral_real hi, EReal.coe_eq_coe_iff, eq_comm,
      integral_eq_iff_of_ae_le hs hi (Filter.Eventually.of_forall fun w =>
        EReal.coe_le_coe_iff.mp (hfg w.1 w.2))]
    exact ⟨fun h => Measure.support_subset_of_isClosed hclosed h,
      fun h => Filter.mem_of_superset Measure.support_mem_ae h⟩

end A056.OT
