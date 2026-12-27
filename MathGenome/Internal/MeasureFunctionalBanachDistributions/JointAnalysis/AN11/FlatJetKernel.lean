import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.FlatTrace
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Sobolev.SobolevTraceAndKernel
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.FlatJetKernel
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.FlatJets
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.GraphDensity

noncomputable section
open Set Filter TopologicalSpace MeasureTheory P102.U4 P102.Trace
open scoped ENNReal Topology ContDiff
namespace JointAnalysis.AN11
open Expected (boundaryEuclidean)
namespace Jet
variable {n d m : ℕ} {𝕜 : Type} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Ω : Opens (Space d)}

theorem lower (u : Sobolev 𝕜 Ω m p) (a : MultiIndex d) (ha : a.card < m) :
    ∃ v : Sobolev 𝕜 Ω 1 p, sobolevUnderlying v = sobolevDerivative u ⟨a,ha.le⟩ := by
  apply (Set.ext_iff.mp (sobolev_range Ω 1 p) _).mpr
  intro β hβ
  have h : (β+a).card ≤ m := by rw [Multiset.card_add]; omega
  refine ⟨sobolevDerivative u ⟨_,h⟩, ?_⟩
  rw [← sobolev_derivative_distribution Ω m p u ⟨a,ha.le⟩, ← derivative_add]
  exact sobolev_derivative_distribution Ω m p u ⟨_,h⟩

theorem next_eq (u : Sobolev 𝕜 Ω m p) (a : MultiIndex d) (ha : a.card < m)
    (v : Sobolev 𝕜 Ω 1 p) (hv : sobolevUnderlying v = sobolevDerivative u ⟨a,ha.le⟩)
    (β : SobolevIndex d 1) :
    sobolevDerivative v β = sobolevDerivative u ⟨β.val+a, by
      rw [Multiset.card_add]; have := β.property; omega⟩ := by
  symm
  apply sobolev_derivative_unique
  rw [hv, ← sobolev_derivative_distribution Ω m p u ⟨a,ha.le⟩, ← derivative_add]
  exact sobolev_derivative_distribution Ω m p u ⟨_,_⟩

theorem lower_limit (u : Sobolev 𝕜 Ω m p) (a : MultiIndex d) (ha : a.card < m)
    (v : Sobolev 𝕜 Ω 1 p) (hv : sobolevUnderlying v = sobolevDerivative u ⟨a,ha.le⟩)
    (φ : ℕ → WholeTests d 𝕜) (hφ : GraphApproximation u p φ) :
    ∃ w : ℕ → Sobolev 𝕜 Ω 1 p, Tendsto w atTop (𝓝 v) ∧
      ∀ j, sobolevUnderlying (w j) =ᵐ[volume.restrict Ω] multiPartial (φ j) a := by
  choose U hU using fun j => smoothTest_hasSobolevRepresentative m p (φ j)
  let V := fun j => restrictWholeSobolev Ω (U j)
  have he (j) (β : SobolevIndex d m) :
      sobolevDerivative (V j) β =ᵐ[volume.restrict Ω] multiPartial (φ j) β.val :=
    (restrictWholeLp_ae Ω _).trans ((hU j β).filter_mono (ae_mono Measure.restrict_le_self))
  choose w hw using fun j => lower (V j) a ha
  refine ⟨w, ?_, fun j => by rw [hw]; exact he j _⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht (β : SobolevIndex d 1) : Tendsto (fun j => sobolevDerivative (w j) β) atTop (𝓝 (sobolevDerivative v β)) := by
    simp only [next_eq u a ha v hv, show ∀ j, sobolevDerivative (w j) β = _ from fun j => next_eq (V j) a ha _ (hw j) β]
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine (hφ ⟨β.val+a, by rw [Multiset.card_add]; have := β.property; omega⟩).congr' ?_
    exact Eventually.of_forall fun j => eLpNorm_congr_ae
      (((he j _).symm).sub EventuallyEq.rfl)
  have hs := tendsto_finsetSum Finset.univ (fun β _ => tendsto_iff_norm_sub_tendsto_zero.mp (ht β))
  simp only [Finset.sum_const_zero] at hs
  refine hs.congr' (Eventually.of_forall fun j => ?_)
  exact (P102.U4.sobolev_norm Ω 1 p (w j - v)).symm

def face (n : ℕ) : Space n →L[ℝ] Space (n+1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (Fin.snoc x.ofLp (0 : ℝ))
      map_add' := by
        intro x y
        ext i
        cases i using Fin.lastCases <;> simp
      map_smul' := by
        intro c x
        ext i
        cases i using Fin.lastCases <;> simp }

theorem face_point (x : Space n) :
    point n (boundaryCoordinates n x.ofLp) 0 = face n x := by
  change WithLp.toLp 2 (ExpandedFA.Sobolev.Lines.coordinateLine _
    (ExpandedFA.Sobolev.Trace.transverseFinEquiv (Fin.last n) x.ofLp) _) = _
  rw [ExpandedFA.Sobolev.Trace.coordinateLine_transverseFinEquiv, Fin.insertNth_last']
  rfl

theorem face_vec (i : Fin n) :
    face n (coordinateVector n i) = coordinateVector (n+1) i.castSucc := by
  change WithLp.toLp 2 (Fin.snoc (α := fun _ : Fin (n+1) => ℝ) (coordinateVector n i).ofLp (0 : ℝ)) = _
  ext j
  cases j using Fin.lastCases <;> simp [coordinateVector, PiLp.single_apply, Pi.single_apply]

theorem face_partial {f : Space (n+1) → 𝕜} (hf : ContDiff ℝ ∞ f)
    (α : MultiIndex n) (a : MultiIndex (n+1)) :
    multiPartial (multiPartial f a ∘ face n) α =
      multiPartial f (α.map Fin.castSucc + a) ∘ face n := by
  have aux (l : List (Fin n)) :
      partialWord (multiPartial f a ∘ face n) l =
      partialWord f (l.map Fin.castSucc ++ a.sort (· ≤ ·)) ∘ face n := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      funext x
      simp only [List.map_cons, List.cons_append, partialWord, ih, Function.comp_apply]
      rw [fderiv_comp x ((partialWord_contDiff hf _).differentiable (by simp) _)
        (face n).differentiableAt, ContinuousLinearMap.fderiv,
        ContinuousLinearMap.comp_apply, face_vec]
  unfold multiPartial at *
  rw [aux]
  congr 1
  apply partialWord_perm hf
  apply Multiset.coe_eq_coe.mp
  simp

  change Multiset.map Fin.castSucc (↑(α.sort (· ≤ ·)) : Multiset (Fin n)) +
    (↑(a.sort (· ≤ ·)) : Multiset (Fin (n+1))) = _
  simp

variable {T : HalfSobolev n 𝕜 p →L[𝕜] BoundaryLp n 𝕜 p}

theorem smooth_trace (hp : p ≠ ⊤) (hT : IsFlatTrace T) (v : HalfSobolev n 𝕜 p)
    (f : Space (n+1) → 𝕜) (hf : Continuous f)
    (hv : sobolevUnderlying v =ᵐ[volume.restrict (halfSpace n)] f) :
    regularDistribution ⊤ (boundaryEuclidean n 𝕜 p (T v)) =
      regularDistribution ⊤ (f ∘ face n) := by
  apply (regular_injectivity n 𝕜 ⊤ _ _ (domainLp_locallyIntegrable ⊤ p _)
    ((hf.comp (face n).continuous).continuousOn.locallyIntegrableOn isOpen_univ.measurableSet)).mpr
  have hmp : MeasurePreserving (fun x : Space n => boundaryCoordinates n x.ofLp)
      (volume.restrict ((⊤ : Opens (Space n)) : Set _)) volume := by
    rw [Opens.coe_top, Measure.restrict_univ]
    exact (boundaryCoordinates_measurePreserving n).comp (PiLp.volume_preserving_ofLp (Fin n))
  refine (Lp.coeFn_compMeasurePreserving (T v) hmp).trans ?_
  have hh := hmp.quasiMeasurePreserving.ae
    (flatTrace_restriction n 𝕜 p hp T hT v f hf.continuousOn hv)
  filter_upwards [hh] with x hx
  exact hx.trans (congrArg f (face_point x))

theorem closed_deriv (α : MultiIndex d) {u v : DomainLp 𝕜 Ω p}
    {U V : ℕ → DomainLp 𝕜 Ω p} (hu : Tendsto U atTop (𝓝 u)) (hv : Tendsto V atTop (𝓝 v))
    (h : ∀ j, distributionPartial α (regularDistribution Ω (U j)) =
      regularDistribution Ω (V j)) :
    distributionPartial α (regularDistribution Ω u) = regularDistribution Ω v := by
  apply (distributionPartial_eq_regularLp_iff Ω p α u v).mpr
  intro φ
  apply tendsto_nhds_unique ((lpTestPairing Ω p φ).continuous.continuousAt.tendsto.comp hv)
  refine (((lpTestPairing Ω p (testPartialWord Ω (α.sort (· ≤ ·)) φ)).continuous.continuousAt.tendsto.comp hu).const_mul _).congr' ?_
  exact Eventually.of_forall fun j =>
    ((distributionPartial_eq_regularLp_iff Ω p α _ _).mp (h j) φ).symm

end Jet
open Jet

theorem flatMixedTrace : Expected.FlatMixedTrace := by
  intro n m 𝕜 _ p _ hp T hT u b α h
  let a := (normalIndex n b).val
  have ha : a.card < m := by simp [a, normalIndex, Expected.normalIndexValue]
  have hb : (α.map Fin.castSucc + a).card < m := by
    simpa [a, normalIndex, Expected.normalIndexValue] using h
  obtain ⟨v,hv⟩ := lower u _ hb
  refine ⟨v,hv,?_⟩
  obtain ⟨φ,hφ⟩ := graphDensity _ (flatGraph n) m (by omega) p hp u
  obtain ⟨U,hU,eU⟩ := lower_limit u a ha (normalDerivative b u)
    (normalDerivative_underlying b u) φ hφ
  obtain ⟨V,hV,eV⟩ := lower_limit u _ hb v hv φ hφ
  let L := (boundaryEuclidean n 𝕜 p).toContinuousLinearMap.comp T
  refine closed_deriv α (L.continuous.continuousAt.tendsto.comp hU)
    (L.continuous.continuousAt.tendsto.comp hV) ?_
  intro j
  have hs (c : MultiIndex (n+1)) : ContDiff ℝ ∞ (multiPartial (φ j) c) :=
    partialWord_contDiff (φ j).contDiff _
  exact (congrArg (distributionPartial α) (smooth_trace hp hT _ _ (hs a).continuous (eU j))).trans
    ((derivative_classicalCompatibility n 𝕜 ⊤ α _ (((hs a).comp (face n).contDiff).of_le
      (by simp)).contDiffOn).trans (by
        rw [face_partial (φ j).contDiff]
        exact (smooth_trace hp hT _ _ (hs _).continuous (eV j)).symm))

namespace Jet
variable {n m : ℕ} {𝕜 : Type} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {T : HalfSobolev n 𝕜 p →L[𝕜] BoundaryLp n 𝕜 p}

theorem split_index (a : MultiIndex (n+1)) :
    ∃ (α : MultiIndex n) (b : ℕ), a = α.map Fin.castSucc + Multiset.replicate b (Fin.last n) := by
  induction a using Multiset.induction_on with
  | empty => exact ⟨0,0,by simp⟩
  | cons i a ih =>
    obtain ⟨α,b,rfl⟩ := ih
    cases i using Fin.lastCases with
    | last => exact ⟨α,b+1,by simp [Multiset.replicate_succ]⟩
    | cast i => exact ⟨i ::ₘ α,b,by simp⟩

theorem all_traces (hp : p ≠ ⊤) (hT : IsFlatTrace T)
    (u : Sobolev 𝕜 (halfSpace n) m p) (hz : ∀ j, flatJet hp T hT j u = 0)
    (a : MultiIndex (n+1)) (ha : a.card < m)
    (v : HalfSobolev n 𝕜 p) (hv : sobolevUnderlying v = sobolevDerivative u ⟨a,ha.le⟩) :
    T v = 0 := by
  obtain ⟨α,b,rfl⟩ := split_index a
  have hab : α.card + b < m := by simpa using ha
  let j : Fin m := ⟨b,by omega⟩
  obtain ⟨w,hw,h⟩ := flatMixedTrace hp T hT u j α hab
  have he : w = v := sobolevUnderlying_injective _ _ _ (hw.trans hv.symm)
  subst w
  rw [show Expected.flatJetValue hp T hT j u = 0 from hz j, map_zero] at h
  apply (boundaryEuclidean n 𝕜 p).injective
  rw [map_zero]
  apply regularLp_injective ⊤ p
  change regularDistribution ⊤ (boundaryEuclidean n 𝕜 p (T v)) =
    regularDistribution ⊤ (0 : DomainLp (d := n) 𝕜 ⊤ p)
  rw [← h]
  apply (distributionPartial_eq_regularLp_iff ⊤ p α _ _).mpr
  intro φ
  simp

/-- Once the distributional derivative agrees with the extension of the
interior derivative, a global Sobolev representative provides the first-order
extension needed by the trace criterion. -/
theorem trace_from_extension (hp : p ≠ ⊤) (hT : IsFlatTrace T)
    (u : Sobolev 𝕜 (halfSpace n) m p)
    (w : Sobolev (d := n+1) 𝕜 ⊤ m p)
    (hw : sobolevUnderlying w = flatZeroExtension (sobolevUnderlying u))
    (a : MultiIndex (n+1)) (ha : a.card < m)
    (v : HalfSobolev n 𝕜 p) (hv : sobolevUnderlying v = sobolevDerivative u ⟨a,ha.le⟩)
    (he : distributionPartial a (regularDistribution ⊤ (flatZeroExtension (sobolevUnderlying u))) =
      regularDistribution ⊤ (flatZeroExtension (sobolevDerivative u ⟨a,ha.le⟩))) :
    T v = 0 := by
  obtain ⟨z,hz⟩ := lower w a ha
  apply (flatTrace_kernel n 𝕜 p hp T hT v).2.mpr
  refine ⟨z,?_⟩
  rw [hz,hv]
  symm
  apply sobolev_derivative_unique
  rw [hw]
  exact he

/-- Under either hypothesis the extension commutes with each derivative.
In the reverse direction only the previous order's identity is used to
obtain a zero trace before advancing one order. -/
theorem commute (hp : p ≠ ⊤) (hT : IsFlatTrace T)
    (u : Sobolev 𝕜 (halfSpace n) m p)
    (h : (∀ j, flatJet hp T hT j u = 0) ∨
      ∃ w : Sobolev (d := n+1) 𝕜 ⊤ m p,
        sobolevUnderlying w = flatZeroExtension (sobolevUnderlying u))
    (a : MultiIndex (n+1)) (ha : a.card ≤ m) :
    distributionPartial a (regularDistribution ⊤ (flatZeroExtension (sobolevUnderlying u))) =
      regularDistribution ⊤ (flatZeroExtension (sobolevDerivative u ⟨a,ha⟩)) := by
  induction a using Multiset.induction_on with
  | empty => exact derivative_zero _ _ _ _
  | cons i a ih =>
    have hl : a.card < m := by simpa using ha
    obtain ⟨v,hv⟩ := lower u a hl
    have ht : T v = 0 := by
      rcases h with h | ⟨w,hw⟩
      · exact all_traces hp hT u h a hl v hv
      · exact trace_from_extension hp hT u w hw a hl v hv (ih hl.le)
    have hb := flatTrace_vertical hp hT v
    rw [ht] at hb
    obtain ⟨z,hz⟩ := zero_trace_extension_tuple hp v hb
    have he : sobolevUnderlying z = flatZeroExtension (sobolevDerivative u ⟨a,hl.le⟩) := by
      rw [← hv]
      exact hz (zeroSobolevIndex _ _)
    let β : SobolevIndex (n+1) 1 := ⟨{i},by simp⟩
    have hd := sobolev_derivative_distribution ⊤ 1 p z β
    rw [he, hz, next_eq u a hl v hv] at hd
    rw [← ih hl.le, ← derivative_add] at hd
    have eq : (⟨i ::ₘ a,ha⟩ : SobolevIndex (n+1) m) =
        ⟨β.val + a, by rw [Multiset.card_add]; have := β.property; omega⟩ :=
      Subtype.ext (Multiset.singleton_add i a).symm
    rw [eq]
    conv_lhs => rw [← Multiset.singleton_add]
    exact hd

end Jet

theorem flatJetKernel : Expected.FlatJetKernel := by
  intro n m 𝕜 _ p _ _ hp T hT u
  constructor
  · intro hz
    apply (Set.ext_iff.mp (sobolev_range (⊤ : Opens (Space (n+1))) m p) _).mpr
    intro a ha
    exact ⟨_, Jet.commute hp hT u (.inl hz) a ha⟩
  · rintro ⟨w,hw⟩ j
    have hj : (normalIndex n j).val.card < m := by
      simp [normalIndex, Expected.normalIndexValue]
    exact trace_from_extension hp hT u w hw _ hj (normalDerivative j u)
      (normalDerivative_underlying j u) (Jet.commute hp hT u (.inr ⟨w,hw⟩) _ hj.le)

end JointAnalysis.AN11
