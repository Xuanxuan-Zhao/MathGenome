import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.SamplerApprox
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.TaylorPaths
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApDisintegration
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Complex.Tietze
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open OrdinaryV89.ApDisintegration.Specs (UniformDomain uniform)

open private uniform_probability from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApDisintegration
open scoped BoundedContinuousFunction Topology Uniformity

namespace ArithmeticShiftLaws
namespace SamplerApprox

noncomputable section

open SamplerApproxSpec

private theorem position_mem_interval {I : Type*} [Countable I] (μ : BackgroundSpec.Law I)
    (hμ : BackgroundSpec.IsAllowedBackground μ) :
    ∀ᵐ b ∂(μ : Measure (BackgroundSpec.Point I)), b.2.1 ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨N, t, _, _, ht⟩ := hμ
  let C : Set (BackgroundSpec.Point I) := (fun b => b.2.1) ⁻¹' Icc (0 : ℝ) 1
  have hC : IsClosed C := isClosed_Icc.preimage continuous_snd.fst
  have hm (j : ℕ) : (BackgroundSpec.backgroundEmpiricalLaw (N j) (t j) : Measure _) C = 1 := by
    let sample (n : ℕ) : BackgroundSpec.Point I :=
      ((n : OrdinaryV89.ProfiniteInt), (n : ℝ) / (N j : ℕ),
        fun h i => BackgroundSpec.frequencyPhase (t j i) ((n : ℤ) + h))
    change ((ShiftLimits.ProcessSpec.uniformPrefix (N j)).map sample : Measure _) C = 1
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (measurable_of_countable _) hC.measurableSet]
    change uniformOn (Icc 1 (N j : ℕ)) (sample ⁻¹' C) = 1
    rw [← uniformOn_inter_self (finite_Icc _ _)]
    have hsub : Icc 1 (N j : ℕ) ⊆ sample ⁻¹' C := by
      intro n hn
      change (n : ℝ) / (N j : ℕ) ∈ Icc (0 : ℝ) 1
      exact ⟨by positivity, (div_le_one (by exact_mod_cast (N j).pos)).mpr (by exact_mod_cast hn.2)⟩
    rw [inter_eq_left.mpr hsub]
    exact uniformOn_self (finite_Icc _ _) ⟨1, le_rfl, (N j).property⟩
  have hb := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ht hC
  simp only [hm, limsup_const] at hb
  exact (mem_ae_iff_prob_eq_one hC.measurableSet).2 (le_antisymm prob_le_one hb)

private abbrev Coordinate (I : Type*) := ℕ+ ⊕ (I ⊕ Bool)

private def Factor {I : Type*} : Coordinate I → Type
  | .inl q => ZMod q.val
  | .inr (.inl _) => Circle
  | .inr (.inr _) => UnitInterval

private instance {I : Type*} (i : Coordinate I) : UniformSpace (Factor i) :=
  match i with
  | .inl _ => ⊥
  | .inr (.inl _) => inferInstanceAs (UniformSpace Circle)
  | .inr (.inr _) => inferInstanceAs (UniformSpace UnitInterval)

private instance {I : Type*} (i : Coordinate I) : CompactSpace (Factor i) := by
  rcases i with q | (i | b)
  · change @CompactSpace (ZMod q.val) inferInstance
    infer_instance
  · exact inferInstanceAs (CompactSpace Circle)
  · exact inferInstanceAs (CompactSpace UnitInterval)

private instance {I : Type*} (i : Coordinate I) : T2Space (Factor i) := by
  rcases i with q | (i | b)
  · exact inferInstanceAs (T2Space (ZMod q.val))
  · exact inferInstanceAs (T2Space Circle)
  · exact inferInstanceAs (T2Space UnitInterval)

private def coordinates {I : Type*} (x : Input I) (i : Coordinate I) : Factor i :=
  match i with
  | .inl q => ResidueSpecs.residueValue q.val x.1
  | .inr (.inl j) => x.2.2.1 j
  | .inr (.inr false) => x.2.1
  | .inr (.inr true) => x.2.2.2

private theorem continuous_coordinates {I : Type*} : Continuous (@coordinates I) := by
  apply continuous_pi
  rintro (q | (i | b))
  · exact (OrdinaryV89.ProfiniteInt.continuous_residue q.val).comp continuous_fst
  · exact (continuous_apply i).comp continuous_snd.snd.fst
  · cases b
    · exact continuous_snd.fst
    · exact continuous_snd.snd.snd

private theorem coordinates_injective {I : Type*} : Function.Injective (@coordinates I) := by
  intro x y h
  apply Prod.ext
  · apply OrdinaryV89.ProfiniteInt.ext_of_residue
    intro q hq
    exact congrFun h (.inl ⟨q, Nat.pos_of_ne_zero hq.out⟩)
  · apply Prod.ext
    · exact congrFun h (.inr (.inr false))
    · exact Prod.ext (funext fun i => congrFun h (.inr (.inl i))) (congrFun h (.inr (.inr true)))

private theorem finite_approximation {I : Type*} [Countable I] {r : ℕ}
    (f : Input I →ᵇ (Fin r → ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Input I →ᵇ (Fin r → ℂ), UsesFiniteCoordinates g ∧ ∀ x, ‖g x - f x‖ < ε := by
  classical
  let A := (i : Coordinate I) → Factor i
  have he := continuous_coordinates.isClosedEmbedding (coordinates_injective (I := I))
  obtain ⟨F, hF⟩ := f.toContinuousMap.exists_extension' he
  have hu : UniformContinuous F := CompactSpace.uniformContinuous_of_continuous F.continuous
  have hm : {p : A × A | dist (F p.1) (F p.2) < ε} ∈ 𝓤 A :=
    hu (Metric.dist_mem_uniformity hε)
  rw [Pi.uniformity] at hm
  obtain ⟨S, hS, V, hV, hEq⟩ := Filter.mem_iInf.mp hm
  let g₀ (x : Input I) (i : Coordinate I) : Factor i :=
    if i ∈ S then coordinates x i else coordinates (0, ⟨0, by simp⟩, fun _ => 1, ⟨0, by simp⟩) i
  have hg₀ : Continuous g₀ := continuous_pi fun i => by
    by_cases hi : i ∈ S
    · simpa only [g₀, ite_eq_left hi, Function.comp_def] using (continuous_apply i).comp continuous_coordinates
    · simpa only [g₀, ite_eq_right hi] using (continuous_const (y :=
        coordinates (0, ⟨0, by simp⟩, fun _ : I => 1, ⟨0, by simp⟩) i))
  let g := BoundedContinuousFunction.mkOfCompact (F.comp ⟨g₀, hg₀⟩)
  refine ⟨g, ?_, fun x => ?_⟩
  · let Q := hS.toFinset.biUnion (fun i => match i with
      | .inl q => {q} | .inr _ => ∅)
    let J := hS.toFinset.biUnion (fun i => match i with
      | .inr (.inl j) => {j} | _ => ∅)
    refine ⟨Q, J, fun x y hq hp hi hu => congrArg F (funext fun i => ?_)⟩
    change g₀ x i = g₀ y i
    by_cases hs : i ∈ S
    · simp only [g₀, ite_eq_left hs]
      rcases i with q | (j | b)
      · exact hq q (Finset.mem_biUnion.mpr ⟨_, hS.mem_toFinset.mpr hs, Finset.mem_singleton_self _⟩)
      · exact hi j (Finset.mem_biUnion.mpr ⟨_, hS.mem_toFinset.mpr hs, Finset.mem_singleton_self _⟩)
      · cases b
        · exact hp
        · exact hu
    · simp [g₀, hs]
  · have H : dist (F (g₀ x)) (F (coordinates x)) < ε := by
      change (g₀ x, coordinates x) ∈ {p : A × A | dist (F p.1) (F p.2) < ε}
      rw [hEq]
      refine mem_iInter.mpr fun i => ?_
      obtain ⟨W, hW, hWV⟩ := Filter.mem_comap.mp (hV i)
      apply hWV
      change (g₀ x i, coordinates x i) ∈ W
      rw [show g₀ x i = coordinates x i by simp [g₀, i.property]]
      exact refl_mem_uniformity hW
    have hx : F (coordinates x) = f x := congrFun hF x
    rw [dist_eq_norm, hx] at H
    exact H

private theorem truncated_approximation {A E : Type*} [TopologicalSpace A] [NormalSpace A]
    [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (ν : Measure A) [IsProbabilityMeasure ν] [ν.WeaklyRegular]
    (D : A → E) (hD : Measurable D) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : A →ᵇ E, (∫ x, min 1 ‖f x - D x‖ ∂ν) ≤ ε := by
  let T (n : ℕ) (x : A) := if ‖D x‖ ≤ (n : ℝ) then D x else 0
  have hT (n : ℕ) : Measurable (T n) :=
    Measurable.ite (measurableSet_le hD.norm measurable_const) hD measurable_const
  have hTi (n : ℕ) : Integrable (T n) ν := by
    apply (integrable_const (n : ℝ)).mono' (hT n).aestronglyMeasurable
    exact ae_of_all _ fun x => by dsimp [T]; split <;> simp_all
  let err (n : ℕ) (x : A) := min 1 ‖T n x - D x‖
  have hE (n : ℕ) : Measurable (err n) := measurable_const.min ((hT n).sub hD).norm
  have hb (n : ℕ) (x : A) : ‖err n x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (norm_nonneg _))]
    exact min_le_left _ _
  have ht : Tendsto (fun n => ∫ x, err n x ∂ν) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (μ := ν) (F := err) (f := fun _ => 0) (fun _ => 1)
      (fun n => (hE n).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (hb n)) (ae_of_all _ fun x => by
        obtain ⟨k, hk⟩ := exists_nat_ge ‖D x‖
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop k] with n hn
        have hkn : ‖D x‖ ≤ (n : ℝ) := hk.trans (by exact_mod_cast hn)
        simp [err, T, hkn])
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (half_pos hε))).exists
  obtain ⟨f, hf, hfi⟩ := (hTi n).exists_boundedContinuous_integral_sub_le (half_pos hε)
  have hfc : Measurable (fun x => min 1 ‖f x - D x‖) :=
    measurable_const.min (f.continuous.measurable.sub hD).norm
  have hfDi : Integrable (fun x => min 1 ‖f x - D x‖) ν :=
    (integrable_const (1 : ℝ)).mono' hfc.aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (norm_nonneg _))]
        exact min_le_left _ _)
  have hEi : Integrable (err n) ν :=
    (integrable_const (1 : ℝ)).mono' (hE n).aestronglyMeasurable (ae_of_all _ (hb n))
  have hnorm : Integrable (fun x => ‖T n x - f x‖) ν := ((hTi n).sub hfi).norm
  refine ⟨f, ?_⟩
  calc
    _ ≤ ∫ x, ‖T n x - f x‖ + err n x ∂ν := by
      refine integral_mono hfDi (hnorm.add hEi) fun x => ?_
      change min 1 ‖f x - D x‖ ≤ ‖T n x - f x‖ + min 1 ‖T n x - D x‖
      rcases le_total 1 ‖T n x - D x‖ with h | h
      · rw [min_eq_left h]
        linarith [min_le_left (1 : ℝ) ‖f x - D x‖, norm_nonneg (T n x - f x)]
      · rw [min_eq_right h, norm_sub_rev (T n x) (f x)]
        exact (min_le_right _ _).trans (norm_sub_le_norm_sub_add_norm_sub _ _ _)
    _ ≤ ε := by
      rw [integral_add hnorm hEi]
      linarith


private def siteInput {I : Type*} (h : ℤ) (x : BackgroundSpec.Point I × UniformDomain) :
    BackgroundSpec.Site I × UniformDomain :=
  (BackgroundSpec.expandBackground x.1 h, x.2)

private theorem measurable_siteInput {I : Type*} (h : ℤ) :
    Measurable (siteInput (I := I) h) :=
  (((measurable_pi_apply h).comp measurableExpandBackground).comp
    measurable_fst).prodMk measurable_snd

private def clipInput {I : Type*} (x : BackgroundSpec.Site I × UniformDomain) : Input I :=
  (x.1.1, projIcc 0 1 zero_le_one x.1.2.1, x.1.2.2,
    ⟨x.2.val, x.2.property.1, x.2.property.2.le⟩)

private theorem continuous_clipInput {I : Type*} :
    Continuous (clipInput (I := I)) :=
  continuous_fst.fst.prodMk <| (continuous_projIcc.comp continuous_fst.snd.fst).prodMk <|
    continuous_fst.snd.snd.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)

private theorem siteInput_law {I : Type*} [Countable I] (μ : BackgroundSpec.Law I)
    (hμ : BackgroundSpec.IsAllowedBackground μ) (h : ℤ) :
    Measure.map (siteInput h) ((μ : Measure (BackgroundSpec.Point I)).prod uniform) =
      Measure.map (siteInput 0) ((μ : Measure (BackgroundSpec.Point I)).prod uniform) := by
  let : IsProbabilityMeasure uniform := uniform_probability
  let W : Measure (ShiftLawSpec.Path (BackgroundSpec.Site I)) :=
    (BackgroundSpec.expandedBackgroundLaw μ : Measure _)
  have hW : Measure.map ShiftLimits.ProcessSpec.shift W = W :=
    ((ShiftLimits.stationary_iff_measurePreserving _).mp (TaylorPaths.expandedStationary μ hμ)).map_eq
  have step (j : ℤ) : W.map (fun x => x (j + 1)) = W.map (fun x => x j) := by
    change W.map ((fun x => x j) ∘ ShiftLimits.ProcessSpec.shift) = _
    rw [← Measure.map_map (measurable_pi_apply j) ShiftLimits.measurable_shift, hW]
  have hm : W.map (fun x => x h) = W.map (fun x => x 0) := by
    induction h using Int.induction_on with
    | zero => rfl
    | succ j ih => exact (step _).trans ih
    | pred j ih =>
        have h := step (- (j : ℤ) - 1)
        rw [sub_add_cancel] at h
        exact h.symm.trans ih
  have he (j : ℤ) : W.map (fun x => x j) =
      (μ : Measure (BackgroundSpec.Point I)).map (fun x => BackgroundSpec.expandBackground x j) := by
    change ((μ.map BackgroundSpec.expandBackground).toMeasure : Measure _).map _ = _
    rw [ProbabilityMeasure.toMeasure_map,
      Measure.map_map (measurable_pi_apply j) measurableExpandBackground]
    rfl
  rw [he, he] at hm
  have hp (j : ℤ) :
      Measure.map (siteInput j) ((μ : Measure (BackgroundSpec.Point I)).prod uniform) =
        ((μ : Measure (BackgroundSpec.Point I)).map
          (fun x => BackgroundSpec.expandBackground x j)).prod (uniform.map id) :=
    (Measure.map_prod_map _ _ ((measurable_pi_apply j).comp measurableExpandBackground)
      measurable_id).symm
  rw [hp h, hp 0, hm]

private def compactSampler {I : Type*} {r : ℕ}
    (D : BackgroundSpec.Site I × UniformDomain → (Fin r → ℂ)) (x : Input I) : Fin r → ℂ :=
  if hx : x.2.2.2.val < 1 then
    D ((x.1, x.2.1.val, x.2.2.1), ⟨x.2.2.2.val, x.2.2.2.property.1, hx⟩)
  else 0

private theorem measurable_compactSampler {I : Type*} {r : ℕ}
    {D : BackgroundSpec.Site I × UniformDomain → (Fin r → ℂ)} (hD : Measurable D) :
    Measurable (compactSampler D) := by
  let s : Set (Input I) := {x | x.2.2.2.val < 1}
  have hr : Measurable (fun x : Input I => x.2.2.2.val) :=
    measurable_subtype_coe.comp measurable_snd.snd.snd
  have hs : MeasurableSet s := measurableSet_lt hr measurable_const
  let read (x : s) : BackgroundSpec.Site I × UniformDomain :=
    ((x.val.1, x.val.2.1.val, x.val.2.2.1),
      ⟨x.val.2.2.2.val, x.val.2.2.2.property.1, x.property⟩)
  have hr' : Measurable read := by
    exact ((measurable_fst.prodMk
      ((measurable_subtype_coe.comp measurable_snd.fst).prodMk measurable_snd.snd.fst)).comp
        measurable_subtype_coe).prodMk ((hr.comp measurable_subtype_coe).subtype_mk)
  exact Measurable.dite (s := s) (hD.comp hr') (measurable_const (a := 0)) hs

private theorem compactSampler_clipInput {I : Type*} {r : ℕ}
    (D : BackgroundSpec.Site I × UniformDomain → (Fin r → ℂ))
    (x : BackgroundSpec.Site I × UniformDomain) (hx : x.1.2.1 ∈ Icc (0 : ℝ) 1) :
    compactSampler D (clipInput x) = D x := by
  have hr := x.2.property.2
  simp [compactSampler, clipInput, hr, projIcc_of_mem _ hx]

set_option maxHeartbeats 1000000 in
private theorem exists_approximation {I : Type*} [Countable I] {r : ℕ}
    (ν : Measure (Input I)) [IsProbabilityMeasure ν] (D : Input I → (Fin r → ℂ))
    (hD : Measurable D) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Input I →ᵇ (Fin r → ℂ), UsesFiniteCoordinates g ∧
      (∫ x, min 1 ‖g x - D x‖ ∂ν) < ε := by
  obtain ⟨f, hf⟩ := truncated_approximation ν D hD (ε := ε / 3) (by positivity)
  obtain ⟨g, hg, hgf⟩ := finite_approximation f (ε := ε / 3) (by positivity)
  have hi (u : Input I →ᵇ (Fin r → ℂ)) : Integrable (fun x => min 1 ‖u x - D x‖) ν := by
    apply (integrable_const (1 : ℝ)).mono'
      (measurable_const.min (u.continuous.measurable.sub hD).norm).aestronglyMeasurable
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (norm_nonneg _))]
      exact min_le_left _ _
  refine ⟨g, hg, ?_⟩
  calc
    _ ≤ ∫ x, ε / 3 + min 1 ‖f x - D x‖ ∂ν := by
      refine integral_mono (hi g) ((integrable_const _).add (hi f)) fun x => ?_
      rcases le_total 1 ‖f x - D x‖ with h | h
      · rw [min_eq_left h]
        linarith [min_le_left (1 : ℝ) ‖g x - D x‖]
      · rw [min_eq_right h]
        have htri : ‖g x - D x‖ ≤ ‖g x - f x‖ + ‖f x - D x‖ := by
          have he : g x - f x + (f x - D x) = g x - D x := by abel
          simpa only [he] using norm_add_le (g x - f x) (f x - D x)
        calc
          min 1 ‖g x - D x‖ ≤ ‖g x - D x‖ := min_le_right _ _
          _ ≤ ‖g x - f x‖ + ‖f x - D x‖ := htri
          _ ≤ ε / 3 + ‖f x - D x‖ := add_le_add (hgf x).le le_rfl
    _ < ε := by
      rw [integral_add (integrable_const _) (hi f)]
      simp only [integral_const, probReal_univ, one_smul]
      linarith

end
end SamplerApprox

open SamplerApprox SamplerApproxSpec

theorem samplerApproximation : samplerApproximationStatement := by
  classical
  intro I _ r μ hμ D hD
  let : IsProbabilityMeasure uniform := uniform_probability
  let P := (μ : Measure (BackgroundSpec.Point I)).prod uniform
  let ν := P.map (compactInput 0)
  have hc (h : ℤ) : Measurable (compactInput (I := I) h) :=
    continuous_clipInput.measurable.comp (measurable_siteInput h)
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff (hc 0).aemeasurable).2
    inferInstance
  obtain ⟨Dₗ, hfinite⟩ := Classical.skolem.mp
    (fun l : ℕ => exists_approximation ν (compactSampler D) (measurable_compactSampler hD)
      (ε := (2 : ℝ)⁻¹ ^ l) (by positivity))
  -- Choice is performed once under the common one-site input law.
  refine ⟨Dₗ, fun l => (hfinite l).1, fun l h => ?_⟩
  have heval (j : ℤ) :
      (∫ x, min 1 ‖Dₗ l (compactInput j x) - D (siteInput j x)‖ ∂P) =
        ∫ s, min 1 ‖Dₗ l (clipInput s) - D s‖ ∂(P.map (siteInput j)) := by
    have hm : Measurable (fun s => min 1 ‖Dₗ l (clipInput s) - D s‖) :=
      measurable_const.min (((Dₗ l).continuous.comp continuous_clipInput).measurable.sub hD).norm
    exact (integral_map (measurable_siteInput j).aemeasurable hm.aestronglyMeasurable).symm
  change (∫ x, min 1 ‖Dₗ l (compactInput h x) - D (siteInput h x)‖ ∂P) < _
  rw [heval h, siteInput_law μ hμ h, ← heval 0]
  refine lt_of_eq_of_lt ?_ (hfinite l).2
  have hm : Measurable (fun s => min 1 ‖Dₗ l s - compactSampler D s‖) :=
    measurable_const.min ((Dₗ l).continuous.measurable.sub (measurable_compactSampler hD)).norm
  calc
    _ = ∫ x, min 1 ‖Dₗ l (compactInput 0 x) - compactSampler D (compactInput 0 x)‖ ∂P := by
      apply integral_congr_ae
      have hp := (Measure.quasiMeasurePreserving_fst (ν := uniform)).ae (position_mem_interval μ hμ)
      filter_upwards [hp] with x hx
      rw [show compactSampler D (compactInput 0 x) = D (siteInput 0 x) from
        compactSampler_clipInput D (siteInput 0 x) hx]
    _ = _ := (integral_map (hc 0).aemeasurable hm.aestronglyMeasurable).symm

end ArithmeticShiftLaws
