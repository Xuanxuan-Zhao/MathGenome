import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.PartitionMeans
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.D02_03
import Mathlib.MeasureTheory.Measure.SeparableMeasure

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace JointAnalysis.AN08
namespace RefiningPartitions

variable {Ω : Type*} [m : MeasurableSpace Ω] (P : RefiningPartitions Ω)
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

theorem cell_generated {n : ℕ} {A : Set Ω} (ha : A ∈ P.cells n) :
    MeasurableSet[P.generated] A :=
  MeasurableSpace.measurableSet_generateFrom (show A ∈ {B | ∃ k, B ∈ P.cells k} from ⟨n, ha⟩)

private theorem ancestor {n k : ℕ} (h : n ≤ k) {B : Set Ω} (hb : B ∈ P.cells k) :
    ∃ A ∈ P.cells n, B ⊆ A := by
  induction h generalizing B with
  | refl => exact ⟨B, hb, Subset.rfl⟩
  | step _ ih =>
    obtain ⟨C,hc,hbc⟩ := P.refine _ _ hb
    obtain ⟨A,ha,hca⟩ := ih hc
    exact ⟨A,ha,hbc.trans hca⟩

private def alg : Set (Set Ω) :=
  {s | MeasurableSet[P.generated] s ∧ ∀ᶠ n in atTop,
    ∀ A ∈ P.cells n, ∀ x ∈ A, ∀ y ∈ A, x ∈ s ↔ y ∈ s}

private theorem algebra : IsSetAlgebra P.alg where
  empty_mem := ⟨@MeasurableSet.empty Ω P.generated, Eventually.of_forall fun _ _ _ _ _ _ _ => Iff.rfl⟩
  compl_mem := by
    rintro s ⟨hs,h⟩
    exact ⟨hs.compl, h.mono fun n hn A ha x hx y hy => not_congr (hn A ha x hx y hy)⟩
  union_mem := by
    rintro s t ⟨hs,h⟩ ⟨ht,g⟩
    refine ⟨hs.union ht, ?_⟩
    filter_upwards [h,g] with n hn gn
    exact fun A ha x hx y hy => or_congr (hn A ha x hx y hy) (gn A ha x hx y hy)

private theorem gen_alg : P.generated = MeasurableSpace.generateFrom P.alg := by
  refine le_antisymm (MeasurableSpace.generateFrom_mono ?_)
    (MeasurableSpace.generateFrom_le fun _ hs => hs.1)
  rintro A ⟨n,ha⟩
  refine ⟨P.cell_generated ha, ?_⟩
  filter_upwards [eventually_ge_atTop n] with k hk
  intro B hb x hx y hy
  obtain ⟨C,hc,hbc⟩ := P.ancestor hk hb
  by_cases e : A = C
  · subst C
    exact iff_of_true (hbc hx) (hbc hy)
  · have hd : Disjoint A C := P.disjoint n ha hc e
    exact iff_of_false (fun h => Set.disjoint_left.mp hd h (hbc hx))
      (fun h => Set.disjoint_left.mp hd h (hbc hy))

def step (g : Ω → X) : Prop :=
  ∀ᶠ n in atTop, ∀ A ∈ P.cells n, ∃ c, ∀ x ∈ A, g x = c

omit [NormedSpace ℝ X] [CompleteSpace X] in
private theorem approx {ν : Measure Ω} [IsFiniteMeasure ν] (hm : m = P.generated)
    {f : Ω → X} (hf : Integrable f ν) {ε : ℝ} (he : 0 < ε) :
    ∃ g : Ω → X, Integrable g ν ∧ P.step g ∧ (∫ x, ‖f x - g x‖ ∂ν) < ε := by
  have hd : ν.MeasureDense P.alg := {
    measurable := fun _ hs => (show P.generated ≤ m from hm.ge) _ hs.1
    approx := fun _ hs _ _ hε => measureApproximation ν P.algebra (hm.trans P.gen_alg)
      hs (ENNReal.ofReal_pos.mpr hε) }
  let D : AddSubmonoid (Lp X 1 ν) :=
    { carrier := {u | ∃ g : Ω → X, u =ᵐ[ν] g ∧ P.step g}
      zero_mem' := ⟨0, Lp.coeFn_zero .., Eventually.of_forall fun _ _ _ => ⟨0, fun _ _ => rfl⟩⟩
      add_mem' := by
        rintro u v ⟨g,hg,sg⟩ ⟨k,hk,sk⟩
        refine ⟨g+k, (Lp.coeFn_add u v).trans (hg.add hk), ?_⟩
        unfold step at *
        filter_upwards [sg,sk] with n hn kn
        intro A ha
        obtain ⟨a,h⟩ := hn A ha
        obtain ⟨b,l⟩ := kn A ha
        exact ⟨a+b, fun x hx => congrArg₂ (· + ·) (h x hx) (l x hx)⟩ }
  have dense : ∀ u : Lp X 1 ν, u ∈ closure (D : Set (Lp X 1 ν)) := by
    refine Lp.induction ENNReal.one_ne_top (motive := fun u => u ∈ closure (D : Set (Lp X 1 ν)))
      ?_ ?_ isClosed_closure
    · intro c s hs hν
      rw [Lp.simpleFunc.coe_indicatorConst]
      have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
      apply closure_mono _ (hd.indicatorConstLp_subset_closure 1 c ⟨s,hs,hν.ne,rfl⟩)
      rintro _ ⟨t,ht,htν,rfl⟩
      refine ⟨t.indicator (fun _ => c), indicatorConstLp_coeFn, ?_⟩
      refine ht.2.mono fun n hn A ha => ?_
      by_cases h : ∃ x ∈ A, x ∈ t
      · obtain ⟨x,hx,hxt⟩ := h
        exact ⟨c, fun y hy => indicator_of_mem ((hn A ha x hx y hy).mp hxt) _⟩
      · exact ⟨0, fun y hy => indicator_of_notMem (fun hyt => h ⟨y,hy,hyt⟩) _⟩
    · intro f g _ _ _ h k
      exact D.topologicalClosure.add_mem h k
  obtain ⟨u,⟨g,hg,sg⟩,hu⟩ := SeminormedAddCommGroup.mem_closure_iff.mp
    (dense (hf.toL1 f)) ε he
  refine ⟨g, (L1.integrable_coeFn u).congr hg, sg, ?_⟩
  rw [L1.norm_eq_integral_norm] at hu
  refine lt_of_eq_of_lt (integral_congr_ae ?_) hu
  filter_upwards [Lp.coeFn_sub (hf.toL1 f) u, hf.coeFn_toL1, hg] with x h k l
  rw [h, Pi.sub_apply,k,l]

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem means_cell (f : Ω → X) {n : ℕ} {A : Set Ω} (ha : A ∈ P.cells n)
    {x : Ω} (hx : x ∈ A) :
    P.means μ f n x = (μ.real A)⁻¹ • ∫ y in A, f y ∂μ := by
  classical
  rw [means, Finset.sum_apply, Finset.sum_eq_single_of_mem A ha, indicator_of_mem hx]
  intro B hb hne
  have hd : Disjoint B A := P.disjoint n hb ha hne
  exact indicator_of_notMem (fun h => disjoint_left.mp hd h hx) _

theorem means_trim_integrable (f : Ω → X) (n : ℕ) :
    Integrable (P.means μ f n) (μ.trim P.generated_le) := by
  apply integrable_finsetSum'
  intro A ha
  exact (integrable_const _).indicator (P.cell_generated ha)

theorem means_integrable (f : Ω → X) (n : ℕ) :
    Integrable (P.means μ f n) μ :=
  integrable_of_integrable_trim P.generated_le (P.means_trim_integrable μ f n)

omit [IsProbabilityMeasure μ] in
private theorem split_integral {g : Ω → ℝ} (hg : Integrable g μ) (n : ℕ) :
    (∫ x, g x ∂μ) = ∑ A ∈ P.cells n, ∫ x in A, g x ∂μ := by
  have h := integral_biUnion_finset (P.cells n) (s := id)
    (P.measurable n) (P.disjoint n) (fun _ _ => hg.integrableOn)
  simpa only [id_eq, P.cover, setIntegral_univ] using h

private theorem means_preserve (f : Ω → X) {n : ℕ} {A : Set Ω} (ha : A ∈ P.cells n) :
    (∫ x in A, P.means μ f n x ∂μ) = ∫ x in A, f x ∂μ := by
  by_cases h : μ A = 0
  · simp [Measure.restrict_eq_zero.mpr h]
  have h' : μ.real A ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨h,measure_ne_top _ _⟩
  rw [setIntegral_congr_fun (P.measurable n A ha)
    (g := fun _ => (μ.real A)⁻¹ • ∫ y in A, f y ∂μ) (fun _ hx => P.means_cell μ f ha hx),
    setIntegral_const, smul_inv_smul₀ h']

/-- Cellwise contraction against a function already constant on the partition. -/
theorem means_le {f g : Ω → X} (hf : Integrable f μ) (hg : Integrable g μ)
    {n : ℕ} (hs : ∀ A ∈ P.cells n, ∃ c, ∀ x ∈ A, g x = c) :
    (∫ x, ‖P.means μ f n x - g x‖ ∂μ) ≤ ∫ x, ‖f x - g x‖ ∂μ := by
  rw [P.split_integral μ (g := fun x => ‖P.means μ f n x - g x‖) ((P.means_integrable μ f n).sub hg).norm n,
    P.split_integral μ (g := fun x => ‖f x - g x‖) (hf.sub hg).norm n]
  apply Finset.sum_le_sum
  intro A ha
  obtain ⟨c,hc⟩ := hs A ha
  let d := (μ.real A)⁻¹ • (∫ y in A, f y ∂μ) - c
  have he : EqOn (fun x => P.means μ f n x - g x) (fun _ => d) A :=
    fun x hx => congrArg₂ (· - ·) (P.means_cell μ f ha hx) (hc x hx)
  have hA := P.measurable n A ha
  calc
    _ = ‖∫ x in A, P.means μ f n x - g x ∂μ‖ := by
      rw [setIntegral_congr_fun hA (g := fun _ => ‖d‖) (fun _ hx => congrArg norm (he hx)),
        setIntegral_congr_fun hA he, setIntegral_const, setIntegral_const, norm_smul,
        Real.norm_of_nonneg measureReal_nonneg, smul_eq_mul]
    _ = ‖∫ x in A, f x - g x ∂μ‖ := by
      rw [integral_sub (P.means_integrable μ f n).integrableOn hg.integrableOn,
        integral_sub hf.integrableOn hg.integrableOn, P.means_preserve μ f ha]
    _ ≤ _ := norm_integral_le_integral_norm _

theorem means_contraction {f : Ω → X} (hf : Integrable f μ) (n : ℕ) :
    (∫ x, ‖P.means μ f n x‖ ∂μ) ≤ ∫ x, ‖f x‖ ∂μ := by
  simpa using P.means_le μ hf (integrable_const (0 : X)) (n := n)
    (fun _ _ => ⟨0, fun _ _ => rfl⟩)

theorem step_fixed {g : Ω → X} (hg : Integrable g μ) (hs : P.step g) :
    ∀ᶠ n in atTop, (∫ x, ‖P.means μ g n x - g x‖ ∂μ) = 0 := by
  filter_upwards [hs] with n hn
  exact le_antisymm (by simpa using P.means_le μ hg hg hn)
    (integral_nonneg fun _ => norm_nonneg _)

omit [NormedSpace ℝ X] [CompleteSpace X] in
private theorem trim_approx {f : Ω → X} (hf : Integrable f (μ.trim P.generated_le))
    {ε : ℝ} (he : 0 < ε) :
    ∃ g : Ω → X, Integrable g μ ∧ P.step g ∧ (∫ x, ‖f x - g x‖ ∂μ) < ε := by
  let Q : @RefiningPartitions Ω P.generated :=
    @RefiningPartitions.mk Ω P.generated P.cells (fun _ _ h => P.cell_generated h) P.cover P.disjoint P.refine
  obtain ⟨g,hg,hs,hlt⟩ := @approx Ω P.generated Q X _ (μ.trim P.generated_le) _ rfl f hf ε he
  refine ⟨g, integrable_of_integrable_trim P.generated_le hg, hs, ?_⟩
  rw [integral_trim_ae (f := fun x => ‖f x - g x‖) P.generated_le (hf.sub hg).norm.aestronglyMeasurable]
  exact hlt

end RefiningPartitions

theorem partitionMeans
    {Ω : Type*} [m : MeasurableSpace Ω] (P : RefiningPartitions Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (f : Ω → X) (hf : Integrable f (μ.trim P.generated_le)) :
    Integrable f μ ∧ (∀ n, Integrable (P.means μ f n) (μ.trim P.generated_le)) ∧
    (∀ n, Integrable (P.means μ f n) μ) ∧
    Tendsto (fun n => ∫ x, ‖P.means μ f n x - f x‖ ∂(μ.trim P.generated_le)) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ x, ‖P.means μ f n x - f x‖ ∂μ) atTop (𝓝 0) := by
  have hi := integrable_of_integrable_trim P.generated_le hf
  have ht := P.means_trim_integrable μ f
  have ha := P.means_integrable μ f
  refine ⟨hi, ht, ha, ?_⟩
  have hlim : Tendsto (fun n => ∫ x, ‖P.means μ f n x - f x‖ ∂μ) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨g,hg,hs,herr⟩ := P.trim_approx μ hf (half_pos he)
    filter_upwards [hs] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have h₁ : Integrable (fun x => ‖P.means μ f n x - g x‖) μ := ((ha n).sub hg).norm
    have h₂ : Integrable (fun x => ‖f x - g x‖) μ := (hi.sub hg).norm
    calc
      _ ≤ ∫ x, ‖P.means μ f n x - g x‖ + ‖f x - g x‖ ∂μ := by
        apply integral_mono ((ha n).sub hi).norm (h₁.add h₂)
        intro x
        simp only [Pi.sub_apply, Pi.add_apply, ← dist_eq_norm]
        exact dist_triangle_right _ _ _
      _ < ε := by
        rw [integral_add h₁ h₂]
        exact (add_lt_add ((P.means_le μ hi hg hn).trans_lt herr) herr).trans_eq (add_halves ε)
  refine ⟨hlim.congr' (Eventually.of_forall fun n => ?_), hlim⟩
  exact integral_trim_ae P.generated_le ((ht n).sub hf).norm.aestronglyMeasurable

end JointAnalysis.AN08
