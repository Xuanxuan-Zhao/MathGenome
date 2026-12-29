import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTDyadicLaw
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTMeshLaws
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTCostLSC
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

open MeasureTheory Filter Topology Set
namespace A056.OT
variable {X : Type*} [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
  [Nonempty X] [MeasurableSpace X] [BorelSpace X] {p : ℝ} {hp : 1 ≤ p}

omit [Nonempty X] in
private lemma tightSequence {I : Type} [Countable I]
    (ρ : ℕ → ProbabilityMeasure (I → X)) (ν : I → ProbabilityMeasure X)
    (h : ∀ i, Tendsto (fun n => (ρ n).map (fun x => x i)) atTop (𝓝 (ν i))) :
    IsCompact (closure (range ρ)) := by
  apply isCompact_closure_of_isTightMeasureSet
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  obtain ⟨δ, hd, hs⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' I
  have coord (i : I) : ∃ K : Set X, IsCompact K ∧
      ∀ n, (ρ n).toMeasure {x | x i ∉ K} ≤ δ i := by
    have hc := (h i).isCompact_insert_range
    have ht := isTightMeasureSet_of_isCompact_closure
      (by rw [hc.isClosed.closure_eq]; exact hc : IsCompact (closure
        (insert (ν i) (range fun n => (ρ n).map (fun x => x i)))))
    obtain ⟨K,hK,b⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht _ (hd i)
    refine ⟨K,hK,fun n => ?_⟩
    exact (Measure.le_map_apply (μ := (ρ n).toMeasure) (measurable_pi_apply i).aemeasurable Kᶜ).trans
      (b _ ⟨(ρ n).map (fun x => x i), Or.inr ⟨n,rfl⟩,rfl⟩)
  choose K hc hb using coord
  refine ⟨_,isCompact_univ_pi hc,?_⟩
  rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
  have sub : (univ.pi K)ᶜ ⊆ ⋃ i, {x : I → X | x i ∉ K i} := by
    intro x hx
    simp only [mem_compl_iff, mem_univ_pi, not_forall] at hx
    exact mem_iUnion.mpr hx
  exact (measure_mono sub).trans ((measure_iUnion_le _).trans
    ((ENNReal.tsum_le_tsum fun i => hb i n).trans hs.le))

private lemma optimalLimit {μ ν : Pp X p hp}
    {ρ : ℕ → ProbabilityMeasure (X × X)} {π : ProbabilityMeasure (X × X)}
    (lim : Tendsto ρ atTop (𝓝 π)) (opt : ∀ n, IsPowerOptimal μ ν (ρ n)) :
    IsPowerOptimal μ ν π := by
  have mem : π ∈ couplings μ.law ν.law :=
    couplingLimit (μ := fun _ => μ.law) (ν := fun _ => ν.law)
      tendsto_const_nhds tendsto_const_nhds ρ (fun n => (opt n).1) strictMono_id lim
  refine ⟨mem,le_antisymm ?_ (iInf₂_le π mem)⟩
  have lsc : LowerSemicontinuous (powerCost (X := X) p) :=
    (continuous_coe_real_ereal.comp ((continuous_fst.dist continuous_snd).rpow_const
      (p := p) fun _ => Or.inr (zero_le_one.trans hp))).lowerSemicontinuous
  refine (integral_le_liminf lim lsc (b := 0)
    (fun _ => EReal.coe_le_coe_iff.mpr (Real.rpow_nonneg dist_nonneg _))).trans ?_
  change liminf (fun n => planCost (powerCost p) (ρ n)) atTop ≤ _
  simp_rw [show ∀ n, planCost (powerCost p) (ρ n) = kantorovich (powerCost p) μ.law ν.law
    from fun n => (opt n).2, liminf_const]
  exact le_rfl

private lemma padded (h : 1 < p) (μ : unitInterval → Pp X p hp)
    (geo : ∀ s t : unitInterval, Wp (μ s) (μ t) =
      |(s : ℝ) - (t : ℝ)| * Wp (μ 0) (μ 1))
    (S : Set unitInterval) [Countable ↥S] (h₀ : 0 ∈ S) (h₁ : 1 ∈ S)
    (T : Finset unitInterval) (a : 0 ∈ T) (b : 1 ∈ T) :
    ∃ γ : ProbabilityMeasure (↥S → X),
      (∀ i : ↥S, i.val ∈ T → γ.map (fun x => x i) = (μ i.val).law) ∧
      IsPowerOptimal (μ 0) (μ 1) (γ.map (fun x => (x ⟨0,h₀⟩, x ⟨1,h₁⟩))) ∧
      ∀ i j : ↥S, i.val ∈ T → j.val ∈ T → ∀ᵐ x ∂γ.toMeasure,
        dist (x i) (x j) = |(i.val : ℝ) - (j.val : ℝ)| * dist (x ⟨0,h₀⟩) (x ⟨1,h₁⟩) := by
  classical
  obtain ⟨ρ,marg,opt,eq⟩ := meshLaws h μ geo T a b
  let r : ↥S → ↥T := fun i => if hi : i.val ∈ T then ⟨i.val,hi⟩ else ⟨0,a⟩
  have hr (i : ↥S) (hi : i.val ∈ T) : r i = ⟨i.val,hi⟩ := dite_eq_left hi
  let f : (↥T → X) → ↥S → X := fun x i => x (r i)
  have mf : Measurable f := Measurable.of_eval fun i => measurable_pi_apply (r i)
  refine ⟨ρ.map f, ?_, ?_, ?_⟩
  · intro i hi
    have e : (ρ.map f).map (fun x => x i) = ρ.map (fun x => x (r i)) :=
      ProbabilityMeasure.toMeasure_injective (Measure.map_map (measurable_pi_apply i) mf)
    rw [e, hr i hi]
    exact marg _
  · have e : (ρ.map f).map (fun x => (x ⟨0,h₀⟩, x ⟨1,h₁⟩)) =
        ρ.map (fun x => (x (r ⟨0,h₀⟩), x (r ⟨1,h₁⟩))) :=
      ProbabilityMeasure.toMeasure_injective (Measure.map_map
        ((measurable_pi_apply _).prodMk (measurable_pi_apply _)) mf)
    rw [e, hr ⟨0,h₀⟩ a, hr ⟨1,h₁⟩ b]
    exact opt
  · intro i j hi hj
    refine (ae_map_iff mf.aemeasurable (measurableSet_eq_fun (by fun_prop)
      (by fun_prop))).mpr ?_
    filter_upwards [eq] with x hx
    simp only [f,hr i hi,hr j hj,hr ⟨0,h₀⟩ a,hr ⟨1,h₁⟩ b]
    exact hx ⟨i.val,hi⟩ ⟨j.val,hj⟩

theorem dyadicLaw : Spec.dyadicLaw := by
  classical
  intro X _ _ _ _ _ _ p hp h μ geo S count h₀ h₁
  obtain ⟨u,hu⟩ := (show S.Countable from count).exists_eq_range ⟨0,h₀⟩
  let T (n : ℕ) := insert (0 : unitInterval) (insert 1 ((Finset.range n).image u))
  have covers (i : ↥S) : ∀ᶠ n in atTop, i.val ∈ T n := by
    obtain ⟨k,hk⟩ := (show i.val ∈ range u by rw [← hu]; exact i.property)
    filter_upwards [eventually_gt_atTop k] with n hn
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr hn,hk⟩))
  choose ρ marg opt eq using fun n =>
    padded h μ geo S h₀ h₁ (T n) (by simp [T]) (by simp [T])
  have hm (i : ↥S) : Tendsto (fun n => (ρ n).map (fun x => x i)) atTop
      (𝓝 (μ i.val).law) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [covers i] with n hn
    exact (marg n i hn).symm
  have hc := tightSequence ρ (fun i => (μ i.val).law) hm
  obtain ⟨γ,_,φ,hφ,lim⟩ := hc.tendsto_subseq (x := ρ)
    (fun n => subset_closure (mem_range_self n))
  refine ⟨γ,?_,?_,?_⟩
  · intro i
    exact tendsto_nhds_unique
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ lim (continuous_apply i))
      ((hm i).comp hφ.tendsto_atTop)
  · exact optimalLimit (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ lim
      ((continuous_apply (⟨0,h₀⟩ : ↥S)).prodMk (continuous_apply (⟨1,h₁⟩ : ↥S)))) (fun n => opt (φ n))
  · refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    let C : Set (↥S → X) := {x | dist (x i) (x j) =
      |(i.val : ℝ) - (j.val : ℝ)| * dist (x ⟨0,h₀⟩) (x ⟨1,h₁⟩)}
    have closed : IsClosed C := isClosed_eq (by fun_prop) (by fun_prop)
    have ev : ∀ᶠ n in atTop, (ρ (φ n)).toMeasure Cᶜ = 0 := by
      filter_upwards [hφ.tendsto_atTop.eventually (covers i),
        hφ.tendsto_atTop.eventually (covers j)] with n hi hj
      exact ae_iff.mp (eq (φ n) i j hi hj)
    apply ae_iff.mpr
    change γ.toMeasure Cᶜ = 0
    apply nonpos_iff_eq_zero.mp
    refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto lim closed.isOpen_compl).trans ?_
    simp only [Function.comp_apply]
    rw [liminf_congr (v := fun _ => 0) ev, liminf_const]

/-- The dyadic times in the unit interval, with both endpoints. -/
def dyadicTimes : Set unitInterval :=
  (Subtype.val : unitInterval → ℝ) ⁻¹' range (fun kn : ℕ × ℕ => (kn.1 : ℝ) / 2 ^ kn.2)

instance : Countable ↥dyadicTimes :=
  (countable_range (fun kn : ℕ × ℕ => (kn.1 : ℝ) / 2 ^ kn.2)).preimage
    (Subtype.val_injective (p := fun x : ℝ => x ∈ Set.Icc (0 : ℝ) 1))

theorem zero_mem_dyadicTimes : 0 ∈ dyadicTimes := by
  exact ⟨(0,0), by simp⟩

theorem one_mem_dyadicTimes : 1 ∈ dyadicTimes := by
  exact ⟨(1,0), by simp⟩

theorem lawOnDyadicTimes (h : 1 < p) (μ : unitInterval → Pp X p hp)
    (geo : ∀ s t : unitInterval, Wp (μ s) (μ t) =
      |(s : ℝ) - (t : ℝ)| * Wp (μ 0) (μ 1)) :
    ∃ γ : ProbabilityMeasure (↥dyadicTimes → X),
      (∀ i : ↥dyadicTimes, γ.map (fun x => x i) = (μ i.val).law) ∧
      IsPowerOptimal (μ 0) (μ 1)
        (γ.map (fun x => (x ⟨0,zero_mem_dyadicTimes⟩, x ⟨1,one_mem_dyadicTimes⟩))) ∧
      ∀ᵐ x ∂γ.toMeasure, ∀ i j : ↥dyadicTimes, dist (x i) (x j) =
        |(i.val : ℝ) - (j.val : ℝ)| *
          dist (x ⟨0,zero_mem_dyadicTimes⟩) (x ⟨1,one_mem_dyadicTimes⟩) :=
  dyadicLaw h μ geo dyadicTimes zero_mem_dyadicTimes one_mem_dyadicTimes

end A056.OT
