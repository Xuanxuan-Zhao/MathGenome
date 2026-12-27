import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C04_KADEC
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.KadecSmall
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.KadecHilbert
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.KadecUnits

open MeasureTheory Filter ExpandedFA.P1.EquivalentBases.Spec
open scoped ENNReal unitInterval Topology
noncomputable section
namespace JointAnalysis.AN08.Kadec
open ExpandedFA.P1 KadecLower
local notation "μ" => volume.restrict (Set.Icc (0 : ℝ) 1)
private abbrev X (p : ℝ≥0∞) := Lp ℝ p (volume : Measure I)
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

private def restrictIso (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℝ p μ ≃ₗᵢ[ℝ] X p := by
  let A : Lp ℝ p μ →ₗᵢ[ℝ] X p :=
    Lp.compMeasurePreservingₗᵢ ℝ _ unitInterval.measurePreserving_coe
  let r := Set.projIcc (0 : ℝ) 1 zero_le_one
  have hr : Measurable r := continuous_projIcc.measurable
  have hid : r ∘ ((↑) : I → ℝ) = id := funext (Set.projIcc_val zero_le_one)
  have hm : MeasurePreserving r μ (volume : Measure I) := by
    refine ⟨hr, ?_⟩
    rw [← unitInterval.measurePreserving_coe.map_eq, Measure.map_map hr measurable_subtype_coe,
      hid, Measure.map_id]
  apply LinearIsometryEquiv.ofSurjective A
  intro f
  refine ⟨Lp.compMeasurePreserving r hm f, ?_⟩
  change Lp.compMeasurePreserving _ unitInterval.measurePreserving_coe
    (Lp.compMeasurePreserving r hm f) = f
  rw [← Lp.compMeasurePreserving_comp_apply]
  simp only [hid, Lp.compMeasurePreserving_id_apply]

private lemma fullUnits (hf : p ≠ ∞) :
    closedSpan (𝕜 := ℝ) (fun i : ℕ => lp.single (E := fun _ => ℝ) p i 1) = ⊤ := by
  apply top_unique
  intro a _
  apply (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (lp.hasSum_single hf a)
  refine Eventually.of_forall fun s => Submodule.le_topologicalClosure _
    (Submodule.sum_mem _ fun i _ => ?_)
  have h := Submodule.smul_mem
    (Submodule.span ℝ (Set.range (fun j : ℕ => lp.single (E := fun _ => ℝ) p j 1)))
    (a i) (Submodule.subset_span (Set.mem_range_self i))
  simpa only [← lp.single_smul, smul_eq_mul, mul_one] using h

private lemma liftCopy (hf : p ≠ ∞) (v : ℕ → Lp ℝ p μ)
    (he : EquivalentFamilies (𝕜 := ℝ) (fun i => lp.single (E := fun _ => ℝ) p i 1) v)
    (P : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) (hi : P.comp P = P) (hr : P.range = closedSpan v) :
    let A := (restrictIso p).toContinuousLinearEquiv
    Spec.copyOf p (A ∘ v) ∧
      ∃ Q : X p →L[ℝ] X p, Q.comp Q = Q ∧ Q.range = closedSpan (A ∘ v) := by
  intro A
  have hm := EquivalentBases.map_closedSpan A v
  constructor
  · obtain ⟨U,hU⟩ := he
    let W := (LinearIsometryEquiv.ofTop _ _ (fullUnits hf)).toContinuousLinearEquiv
    let V := A.ofSubmodules _ _ hm
    refine ⟨(W.symm.trans U).trans V, fun i => ?_⟩
    let e := fun j : ℕ => lp.single (E := fun _ => ℝ) p j 1
    have hw : W (spanVector e i) = e i := rfl
    change V (U (W.symm (e i))) = _
    rw [← hw, W.symm_apply_apply, hU]
    rfl
  · refine ⟨A.toContinuousLinearMap.comp (P.comp A.symm.toContinuousLinearMap), ?_, ?_⟩
    · apply ContinuousLinearMap.ext
      intro z
      change A (P (A.symm (A (P (A.symm z))))) = A (P (A.symm z))
      rw [A.symm_apply_apply]
      exact congrArg A (DFunLike.congr_fun hi (A.symm z))
    · change _ = closedSpan (fun i => A (v i))
      rw [← hm, ← hr]
      ext z
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨P (A.symm a), ⟨A.symm a, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
        refine ⟨A a, ?_⟩
        change A (P (A.symm (A a))) = A (P a)
        rw [A.symm_apply_apply]

private lemma smallCase (hp : 2 < p) (hf : p < ∞) (x : ℕ → X p)
    (hn : ∀ i, ‖x i‖ = 1)
    (ht : Tendsto (fun i => ‖intoTwo hp.le (x i)‖) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ Spec.copyOf p (x ∘ k) ∧
      ∃ P : X p →L[ℝ] X p, P.comp P = P ∧ P.range = closedSpan (x ∘ k) := by
  let A := restrictIso p
  let f := A.symm ∘ x
  have he (i) : eLpNorm (f i) 2 μ = ENNReal.ofReal ‖intoTwo hp.le (x i)‖ := by
    have e : eLpNorm (A (f i)) 2 (volume : Measure I) = eLpNorm (f i) 2 μ :=
      (f i).val.eLpNorm_compMeasurePreserving unitInterval.measurePreserving_coe
    rw [← e, show A (f i) = x i from A.apply_symm_apply _, Lp.norm_def,
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    rfl
  have ht' : Tendsto (fun i => eLpNorm (f i) 2 μ) atTop (𝓝 0) := by
    simp_rw [he]
    simpa using (ENNReal.tendsto_ofReal ht)
  obtain ⟨k,hk,hu,P,hi,hr⟩ := small p hp hf.ne f
    (fun i => (A.symm.norm_map _).trans (hn i)) ht'
  have h := liftCopy hf.ne (f ∘ k) hu P hi hr
  have eq : A.toContinuousLinearEquiv ∘ (f ∘ k) = x ∘ k :=
    funext fun i => A.apply_symm_apply _
  change Spec.copyOf p (A.toContinuousLinearEquiv ∘ (f ∘ k)) ∧
    (∃ P : X p →L[ℝ] X p, P.comp P = P ∧
      P.range = closedSpan (A.toContinuousLinearEquiv ∘ (f ∘ k))) at h
  rw [eq] at h
  exact ⟨k,hk,h⟩

theorem dichotomy : Spec.dichotomy := by
  intro r hr
  let p := ENNReal.ofReal r
  have hp : 2 < p := by
    simpa only [ENNReal.ofReal_ofNat] using (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < r)).mpr hr
  have hf : p < ∞ := ENNReal.ofReal_lt_top
  let _ : Fact (1 ≤ p) := ⟨le_trans one_le_two hp.le⟩
  intro E x hn hw
  let a (i : ℕ) := ‖intoTwo hp.le (x i)‖
  by_cases h : MapClusterPt 0 atTop a
  · obtain ⟨s,hs,ht⟩ := h.tendsto_subseq
    obtain ⟨k,hk,hu,hP⟩ := smallCase hp hf (x ∘ s) (fun i => hn _) ht
    exact ⟨s ∘ k, hs.comp hk, Or.inr hu, hP⟩
  · rw [Metric.nhds_basis_ball.mapClusterPt_iff_frequently] at h
    push Not at h
    obtain ⟨b,hb,hb'⟩ := h
    obtain ⟨N,hN⟩ := eventually_atTop.1 hb'
    let s := fun i : ℕ => N + i
    have hs : StrictMono s := fun _ _ hlt => Nat.add_lt_add_left hlt _
    have hl (i) : b ≤ a (s i) := by
      simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (show 0 ≤ a (s i) from norm_nonneg _)]
        using hN (s i) (Nat.le_add_right _ _)
    obtain ⟨k,hk,hu,hP⟩ := KadecHilbert.extract p hp hf (x ∘ s) (fun i => hn _)
      (fun φ => (hw φ).comp hs.tendsto_atTop) b hb hl
    exact ⟨s ∘ k, hs.comp hk, Or.inl hu, hP⟩

theorem subspace : Spec.subspace := by
  intro r hr
  let _ : Fact (1 ≤ ENNReal.ofReal r) :=
    ⟨by simpa using ENNReal.ofReal_le_ofReal (show 1 ≤ r by linarith)⟩
  intro E Y hc hd
  obtain ⟨x,hx,hn,hw⟩ := weaklyNullUnits r hr Y hc hd
  obtain ⟨k,_,hu,hP⟩ := dichotomy r hr x hn hw
  refine ⟨x ∘ k, Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hc, hu, hP⟩
  rintro _ ⟨i,rfl⟩
  exact hx (k i)

end JointAnalysis.AN08.Kadec
