import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C03_05
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C02_01
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.KernelSections
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.MeasureTheory.Measure.Continuity

namespace PC2D1.FND06.KernelSections
open PC2D1.FND05.SequenceTrees Analytic MeasureTheory ProbabilityTheory Set Filter Topology
universe u v
variable {X : Type u} {Y : Type v}

theorem borelEvaluation [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel X Y) [IsMarkovKernel κ] {B : Set (X × Y)} (hB : MeasurableSet B) :
    Measurable fun x => (κ x).real (Prod.mk x ⁻¹' B) :=
  (Kernel.measurable_kernel_prodMk_left (κ := κ) hB).ennreal_toReal

/-- Truncation to a compact box eventually leaves each coordinate unchanged. -/
private theorem extract {w : ℕ → Baire} {b : Baire}
    (h : ∀ i, ∀ᶠ n in atTop, w n i ≤ b i) :
    ∃ z : Baire, z ≤ b ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (w ∘ φ) atTop (𝓝 z) := by
  let v : ℕ → Baire := fun n i => min (w n i) (b i)
  have hc : IsCompact (univ.pi fun i => Iic (b i)) :=
    isCompact_univ_pi fun i => (finite_Iic (b i)).isCompact
  obtain ⟨z,hz,φ,hφ,hv⟩ := hc.tendsto_subseq (x := v) (fun n i _ => min_le_right (w n i) (b i))
  refine ⟨z, fun i => hz i trivial, φ, hφ, tendsto_pi_nhds.mpr fun i => ?_⟩
  apply (tendsto_pi_nhds.mp hv i).congr'
  exact (hφ.tendsto_atTop.eventually (h i)).mono fun n hn => min_eq_left hn

section
variable [TopologicalSpace Y] [PolishSpace Y]

theorem closedBoundedProjection {F : Set (Y × Baire)} (hF : IsClosed F) :
    IsClosed {p : Y × Baire | ∃ z : Baire, (p.1,z) ∈ F ∧ z ≤ p.2} := by
  apply IsSeqClosed.isClosed
  intro p q hp hq
  change ∀ n, ∃ z : Baire, ((p n).1,z) ∈ F ∧ z ≤ (p n).2 at hp
  choose w hw hl using hp
  obtain ⟨z,hz,φ,hφ,hwφ⟩ := extract (w := w) (b := q.2) fun i =>
    ((tendsto_pi_nhds.mp hq.snd_nhds i).eventually (gt_mem_nhds (Nat.lt_succ_self _))).mono
      fun n hn => (hl n i).trans (Nat.le_of_lt_succ hn)
  exact ⟨z, hF.mem_of_tendsto ((hq.fst_nhds.comp hφ.tendsto_atTop).prodMk_nhds hwφ)
    (Eventually.of_forall fun n => hw (φ n)), hz⟩

private def stage (F : Set (Y × Baire)) (n : ℕ) (b : Baire) : Set Y :=
  {y | ∃ z : Baire, (y,z) ∈ F ∧ ∀ i < n, z i ≤ b i}

variable [MeasurableSpace Y] [BorelSpace Y]

private theorem completeAnalytic (μ : Measure Y) [IsProbabilityMeasure μ] {A : Set Y}
    (h : analytic A) : NullMeasurableSet A μ :=
  Regularity.generated_universal
    (MeasurableSpace.measurableSet_generateFrom ((C02_01.standardAnalytic_iff A).mpr h))
    μ inferInstance

private theorem stage_meas (μ : Measure Y) [IsProbabilityMeasure μ] {F : Set (Y × Baire)}
    (hF : IsClosed F) (n : ℕ) (b : Baire) : NullMeasurableSet (stage F n b) μ := by
  apply completeAnalytic
  let D := {p : Y × Baire | ∀ i < n, p.2 i ≤ b i}
  have hd : IsClosed D := by
    simp only [D, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_le ((continuous_apply i).comp continuous_snd) continuous_const
  refine (C02_01.analytic_iff_closed _).mpr ⟨F ∩ D,hF.inter hd,?_⟩
  ext y
  constructor
  · rintro ⟨z,hz,hl⟩
    exact ⟨(y,z),⟨hz,hl⟩,rfl⟩
  · rintro ⟨⟨y,z⟩,⟨hz,hl⟩,rfl⟩
    exact ⟨z,hz,hl⟩

omit [TopologicalSpace Y] [PolishSpace Y] [BorelSpace Y] in
private theorem step (μ : Measure Y) [IsProbabilityMeasure μ] {F : Set (Y × Baire)}
    {r : ℝ} (n : ℕ) (b : Baire) (h : r < μ.real (stage F n b)) :
    ∃ c : Baire, r < μ.real (stage F (n+1) c) ∧ ∀ i < n, c i = b i := by
  let c : ℕ → Baire := fun m i => if i < n then b i else m
  let S := fun m => stage F (n+1) (c m)
  have hm : Monotone S := by
    intro j k hj y hy
    obtain ⟨z,hz,hl⟩ := hy
    refine ⟨z,hz,fun i hi => (hl i hi).trans ?_⟩
    simp only [c]
    split <;> simp [hj]
  have hs : stage F n b ⊆ ⋃ m, S m := by
    rintro y ⟨z,hz,hl⟩
    refine mem_iUnion.mpr ⟨z n,z,hz,fun i hi => ?_⟩
    by_cases hin : i < n
    · simpa [c,hin] using hl i hin
    · have : i = n := by omega
      simp [c,this]
  have ht : Tendsto (fun m => μ.real (S m)) atTop (𝓝 (μ.real (⋃ m, S m))) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop hm)
  obtain ⟨m,hM⟩ := (ht.eventually (lt_mem_nhds (h.trans_le (measureReal_mono hs)))).exists
  exact ⟨c m,hM,fun i hi => by simp [c,hi]⟩

theorem singleBound (μ : Measure Y) [IsProbabilityMeasure μ] {F : Set (Y × Baire)}
    (hF : IsClosed F) {t : ℝ} (ht : t < μ.real (Prod.fst '' F)) :
    ∃ b : Baire, t < μ.real {y | ∃ z : Baire, (y,z) ∈ F ∧ z ≤ b} := by
  obtain ⟨r,htr,hr⟩ := exists_between ht
  let Good := fun n => {b : Baire // r < μ.real (stage F n b)}
  have h0 : Prod.fst '' F ⊆ stage F 0 (fun _ => 0) := by
    rintro _ ⟨⟨y,z⟩,hz,rfl⟩
    exact ⟨z,hz,fun i hi => False.elim (Nat.not_lt_zero _ hi)⟩
  let start : Good 0 := ⟨_,hr.trans_le (measureReal_mono h0)⟩
  let nextB : ∀ n, Good n → Good (n+1) := fun n a =>
    ⟨(step μ n a.val a.property).choose, (step μ n a.val a.property).choose_spec.1⟩
  let a : ∀ n, Good n := Nat.rec start nextB
  let b : Baire := fun i => (a (i+1)).val i
  have stable (i n : ℕ) (hi : i < n) : (a n).val i = b i := by
    induction n, hi using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      exact ((step μ n (a n).val (a n).property).choose_spec.2 i hn).trans ih
  let S := fun n => stage F n b
  have high (n : ℕ) : r < μ.real (S n) := by
    apply (a n).property.trans_le
    refine measureReal_mono ?_
    rintro y ⟨z,hz,hl⟩
    exact ⟨z,hz,fun i hi => (hl i hi).trans_eq (stable i n hi)⟩
  have hm : Antitone S := by
    rintro m n h y ⟨z,hz,hl⟩
    exact ⟨z,hz,fun i hi => hl i (hi.trans_le h)⟩
  have htend : Tendsto (fun n => μ.real (S n)) atTop (𝓝 (μ.real (⋂ n, S n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
      (tendsto_measure_iInter_atTop (fun n => stage_meas μ hF n b) hm ⟨0,measure_ne_top μ _⟩)
  have hlim := ge_of_tendsto htend (Eventually.of_forall fun n => (high n).le)
  refine ⟨b,htr.trans_le (hlim.trans (measureReal_mono ?_))⟩
  intro y hy
  have hw : ∀ n : ℕ, ∃ z : Baire, (y,z) ∈ F ∧ ∀ i < n, z i ≤ b i := mem_iInter.mp hy
  choose w hw hl using hw
  obtain ⟨z,hz,φ,hφ,hwφ⟩ := extract (w := w) (b := b) fun i =>
    (eventually_gt_atTop i).mono fun n hn => hl n i hn
  exact ⟨z,hF.mem_of_tendsto (tendsto_const_nhds.prodMk_nhds hwφ)
    (Eventually.of_forall fun n => hw (φ n)),hz⟩
end

theorem analyticEvaluation [TopologicalSpace X] [PolishSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y] (κ : Kernel X Y) [IsMarkovKernel κ]
    {A : Set (X × Y)} (hA : analytic A) :
    (∀ x, NullMeasurableSet (Prod.mk x ⁻¹' A) (κ x)) ∧
    ∀ t : ℝ, analytic {x | t < (κ x).real (Prod.mk x ⁻¹' A)} := by
  refine ⟨fun x => completeAnalytic _ (C02_01.analytic_preimage measurable_prodMk_left hA), ?_⟩
  intro t
  obtain ⟨F,hF,rfl⟩ := (C02_01.analytic_iff_closed A).mp hA
  let D := {p : (X × Baire) × Y | ∃ z : Baire, ((p.1.1,p.2),z) ∈ F ∧ z ≤ p.1.2}
  have hd : IsClosed D :=
    (closedBoundedProjection hF).preimage
      (f := fun p : (X × Baire) × Y => ((p.1.1,p.2),p.1.2)) (by fun_prop)
  let E := {p : X × Baire | t < (κ p.1).real (Prod.mk p ⁻¹' D)}
  have he : MeasurableSet E :=
    measurableSet_lt measurable_const
      (borelEvaluation (κ.comap Prod.fst measurable_fst) hd.measurableSet)
  suffices {x | t < (κ x).real (Prod.mk x ⁻¹' (Prod.fst '' F))} = Prod.fst '' E by
    rw [this]
    exact C02_01.analytic_projection (C02_01.analytic_of_borel he)
  ext x
  constructor
  · intro hx
    let G := {p : Y × Baire | ((x,p.1),p.2) ∈ F}
    have hg : IsClosed G := hF.preimage (f := fun p : Y × Baire => ((x,p.1),p.2)) (by fun_prop)
    have hs : Prod.mk x ⁻¹' (Prod.fst '' F) ⊆ Prod.fst '' G := by
      rintro y ⟨⟨p,z⟩,hp,hp'⟩
      change p = (x,y) at hp'
      subst p
      exact ⟨(y,z),hp,rfl⟩
    obtain ⟨b,hb⟩ := singleBound (κ x) hg (t := t)
      (lt_of_lt_of_le hx (measureReal_mono hs))
    exact ⟨(x,b),hb,rfl⟩
  · rintro ⟨⟨x,b⟩,hx,rfl⟩
    change t < (κ x).real (Prod.mk (x,b) ⁻¹' D) at hx
    refine hx.trans_le (measureReal_mono ?_)
    rintro y ⟨z,hz,_⟩
    exact ⟨((x,y),z),hz,rfl⟩

end PC2D1.FND06.KernelSections
