import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ApproxRule
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Extract
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.KernelRecovery
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Portmanteau

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace ArithmeticShiftLaws.ApproxRule

open ApproxRuleSpec ShiftLawSpec
open ShiftLimits.ProcessSpec (empiricalLaw uniformPrefix shiftedRow Stationary shift marginal)
open ShiftLimits.EntropySpec (symbolCoding)

universe u v

private theorem map_comp {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (p : ProbabilityMeasure A) {f : A → B} {g : B → C}
    (hf : Measurable f) (hg : Measurable g) :
    (p.map f).map g = p.map (g ∘ f) :=
  ProbabilityMeasure.toMeasure_injective (Measure.map_map hg hf)

private theorem map_ordinary {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (b : E → F) (hb : Measurable b) (d : E) (r : ℕ → E) (n : ℕ+) :
    (ordinaryEmpiricalLaw d r n).map (symbolCoding b) =
      ordinaryEmpiricalLaw (b d) (b ∘ r) n := by
  change ((uniformPrefix n).map (shiftedRow (CoreSpec.signedExtension d r))).map _ =
    (uniformPrefix n).map (shiftedRow (CoreSpec.signedExtension (b d) (b ∘ r)))
  rw [map_comp _ (measurable_of_countable _) (ShiftLimits.measurable_symbolCoding hb)]
  congr 1
  funext k h
  simp only [Function.comp_apply, symbolCoding, shiftedRow, CoreSpec.signedExtension]
  split <;> rfl

private theorem marginal_eq_zero {E : Type*} [MeasurableSpace E]
    (ν : ProcessLaw E) (hs : Stationary ν) (i : ℤ) :
    marginal i ν = marginal 0 ν := by
  have step (j : ℤ) : marginal (j + 1) ν = marginal j ν := by
    change ν.map ((fun x : Path E => x j) ∘ shift) = _
    rw [← map_comp _ ShiftLimits.measurable_shift (measurable_pi_apply j), hs]
    rfl
  induction i using Int.induction_on with
  | zero => rfl
  | succ j ih => exact (step _).trans ih
  | pred j ih =>
    have h := step (-(j : ℤ) - 1)
    rw [sub_add_cancel] at h
    exact h.symm.trans ih

private theorem measurable_sequence_limit {E A : Type*} [MetricSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace A]
    (d : E) (f : ℕ → A → E) (hf : ∀ n, Measurable (f n)) :
    ∃ b : A → E, Measurable b ∧
      ∀ a y, Tendsto (fun n => f n a) atTop (𝓝 y) → b a = y := by
  classical
  let : Nonempty E := ⟨d⟩
  let S : Set A := {a | ∃ y, Tendsto (fun n => f n a) atTop (𝓝 y)}
  have hS : MeasurableSet S := measurableSet_exists_tendsto hf
  let b := S.piecewise (fun a => limUnder atTop (fun n => f n a)) (fun _ => d)
  have hm (n : ℕ) : Measurable (S.piecewise (f n) (fun _ => d)) :=
    (hf n).piecewise hS measurable_const
  refine ⟨b, measurable_of_tendsto_metrizable hm ?_, ?_⟩
  · apply tendsto_pi_nhds.mpr
    intro a
    by_cases ha : a ∈ S
    · simpa only [b, Set.piecewise_eq_of_mem S _ _ ha] using
        (tendsto_nhds_limUnder ha)
    · simpa only [b, Set.piecewise_eq_of_notMem S _ _ ha] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => d) atTop (𝓝 d))
  · intro a y hy
    have ha : a ∈ S := ⟨y, hy⟩
    rw [show b a = limUnder atTop (fun n => f n a) from Set.piecewise_eq_of_mem S _ _ ha]
    exact tendsto_nhds_unique (tendsto_nhds_limUnder ha) hy

private theorem errors_in_limit {E : Type*} [MetricSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {N : ℕ → ℕ+} {d : ℕ → E} {rows : ℕ → ℕ → ℕ → E}
    (ha : Approximation N d rows) {θ : ℕ → ℕ} (hθ : StrictMono θ)
    {ν : ProcessLaw (ℕ → E)} (hν : Tendsto (jointLaws N d rows ∘ θ) atTop (𝓝 ν)) :
    TendstoInMeasure (ν : Measure _) (fun j (x : Path (ℕ → E)) => x 0 (j + 1))
      atTop (fun x => x 0 0) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  apply ENNReal.tendsto_nhds_zero.mpr
  intro δ hδ
  filter_upwards [ha.2 (ε / 2) (by positivity) δ hδ] with j hj
  let G : Set (Path (ℕ → E)) := {x | ε / 2 < dist (x 0 (j + 1)) (x 0 0)}
  have hG : IsOpen G := isOpen_lt continuous_const
    (((continuous_apply (j + 1)).comp (continuous_apply 0)).dist
      ((continuous_apply 0).comp (continuous_apply 0)))
  have hbound : ∀ᶠ k in atTop, (jointLaws N d rows (θ k) : Measure _) G ≤ δ :=
    hθ.tendsto_atTop.eventually hj
  refine (measure_mono (t := G) ?_).trans
    ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν hG).trans
      (liminf_le_of_frequently_le' hbound.frequently))
  intro x hx
  exact (half_lt_self hε).trans_le hx

private theorem recover {E : Type*} [MetricSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] (d : E) (ν : ProcessLaw (ℕ → E))
    (hs : Stationary ν)
    (he : TendstoInMeasure (ν : Measure _) (fun j (x : Path (ℕ → E)) => x 0 (j + 1))
      atTop (fun x => x 0 0)) :
    ∃ b : (ℕ → E) → E, Measurable b ∧
      ∀ᵐ x ∂(ν : Measure (Path (ℕ → E))), ∀ h : ℤ, x h 0 = b (approximantPath x h) := by
  obtain ⟨s, _, hlim⟩ := he.exists_seq_tendsto_ae
  obtain ⟨b, hb, hrecover⟩ := measurable_sequence_limit d
    (fun n (a : ℕ → E) => a (s n)) (fun n => measurable_pi_apply (s n))
  have hzero : ∀ᵐ x ∂(ν : Measure _), x 0 0 = b (approximantPath x 0) := by
    filter_upwards [hlim] with x hx
    exact (hrecover (approximantPath x 0) (x 0 0) hx).symm
  refine ⟨b, hb, ae_all_iff.mpr fun h => ?_⟩
  let bad : Set (ℕ → E) := {a | a 0 ≠ b (fun j => a (j + 1))}
  have hbad : MeasurableSet bad :=
    (measurableSet_eq_fun (measurable_pi_apply 0)
      (hb.comp (measurable_pi_iff.mpr fun j => measurable_pi_apply (j + 1)))).compl
  rw [ae_iff] at hzero ⊢
  change (ν : Measure _) ((fun x : Path (ℕ → E) => x h) ⁻¹' bad) = 0
  rw [← ProbabilityMeasure.map_apply' ν (measurable_pi_apply h).aemeasurable hbad]
  change (marginal h ν : Measure _) bad = 0
  rw [marginal_eq_zero ν hs h]
  exact (ProbabilityMeasure.map_apply' ν (measurable_pi_apply 0).aemeasurable hbad).trans hzero

theorem jointRecovery : JointRecovery.{u} := by
  intro E _ _ _ _ _ N d rows hN ha μ φ hφ hμ
  have hφN : Tendsto (fun k => (N (φ k) : ℕ)) atTop atTop := hN.comp hφ.tendsto_atTop
  have ht (i : ℕ) : ExtractSpec.TightLaws
      (fun k => marginal 0 (ordinaryEmpiricalLaw (d i) (rows (φ k) i) (N (φ k)))) :=
    (ha.1 i).subset (by
      rintro _ ⟨k, rfl⟩
      exact ⟨φ k, rfl⟩)
  obtain ⟨_, ν, ψ, hψ, _, hν⟩ :=
    Extract.jointExtraction (N ∘ φ) d (rows ∘ φ) hφN ht
  change Tendsto (jointLaws N d rows ∘ φ ∘ ψ) atTop (𝓝 ν) at hν
  have hs : Stationary ν := Extract.stationaryLimit d
    (fun k m i => rows k i m) N ν
    ⟨φ ∘ ψ, hφ.comp hψ, hN.comp (hφ.comp hψ).tendsto_atTop, hν⟩
  have htarget : Continuous (targetPath (E := E)) :=
    continuous_pi fun h => (continuous_apply 0).comp (continuous_apply h)
  have hm : ν.map targetPath = μ := by
    apply Extract.preserveMarginal (jointLaws N d rows ∘ φ) ν μ targetPath ψ htarget hψ _ hν
    convert hμ using 1
    funext k
    exact map_ordinary (fun a : ℕ → E => a 0) (measurable_pi_apply 0)
      d (fun m i => rows (φ k) i m) (N (φ k))
  obtain ⟨b, hb, hrec⟩ := recover (d 0) ν hs (errors_in_limit ha (hφ.comp hψ) hν)
  exact ⟨ψ, ν, b, hψ, hν, hm, hb, hrec⟩

theorem conditionalProduct : ConditionalProduct.{u,v} := by
  intro E _ _ _ _ hbound N d rows hN ha happ μ hμ
  obtain ⟨φ, hφ, _, hμ⟩ := hμ
  obtain ⟨ψ, ν, b, hψ, hν, hm, hb, hrec⟩ :=
    jointRecovery hbound N d rows hN ha μ φ hφ hμ
  let θ := φ ∘ ψ
  have hθ : StrictMono θ := hφ.comp hψ
  have hs : Stationary ν := Extract.stationaryLimit d
    (fun k m i => rows k i m) N ν ⟨θ, hθ, hN.comp hθ.tendsto_atTop, hν⟩
  have haPath : Continuous (approximantPath (E := E)) :=
    continuous_pi fun h => continuous_pi fun j =>
      (continuous_apply (j + 1)).comp (continuous_apply h)
  let ρ := ν.map approximantPath
  have hρ : Stationary ρ :=
    ShiftLimits.stationary_symbolCoding hs
      (measurable_pi_iff.mpr fun j => measurable_pi_apply (j + 1))
  have hp (n : ℕ) : ConditionalLawSpec.hasConditionalProductValue.{u,v}
      (ρ.map (PrefixProductSpecs.prefixPath n)) := by
    let p (a : ℕ → E) (i : Fin n) := a (i.val + 1)
    have hc : Continuous (symbolCoding p) := continuous_pi fun h =>
      continuous_pi fun i => (continuous_apply (i.val + 1)).comp (continuous_apply h)
    apply happ n
    refine ⟨θ, hθ, hN.comp hθ.tendsto_atTop, ?_⟩
    rw [show ρ.map (PrefixProductSpecs.prefixPath n) = ν.map (symbolCoding p) by
      rw [map_comp _ haPath.measurable
        (measurable_pi_iff.mpr fun h => measurable_pi_iff.mpr fun i =>
          (measurable_pi_apply i.val).comp (measurable_pi_apply h))]
      rfl]
    convert ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hν hc using 1
    funext k
    exact (map_ordinary p (measurable_pi_iff.mpr fun i => measurable_pi_apply (i.val + 1))
      d (fun m i => rows (θ k) i m) (N (θ k))).symm
  have hprod := KernelRecovery.countableVector.{u,v} ρ hρ hp
  have hcode : ρ.map (symbolCoding b) = μ := by
    rw [show ρ.map (symbolCoding b) = ν.map (symbolCoding b ∘ approximantPath) from
      map_comp _ haPath.measurable (ShiftLimits.measurable_symbolCoding hb), ← hm]
    apply ProbabilityMeasure.toMeasure_injective
    apply Measure.map_congr
    filter_upwards [hrec] with x hx
    exact funext fun h => (hx h).symm
  rw [← hcode]
  exact KernelRecovery.siteMap.{u,u,u} ρ b hb hprod

end ArithmeticShiftLaws.ApproxRule
