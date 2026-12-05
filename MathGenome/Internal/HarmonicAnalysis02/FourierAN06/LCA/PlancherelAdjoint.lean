import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.LCA.PlancherelAdjoint
import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.CharacterData
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.BanachAlgebra.GroupAlgebraCharacters
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Integral.Prod

import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.LCA.PlancherelSurjective
noncomputable section

open Filter Function MeasureTheory Set
open scoped CompactlySupported ComplexConjugate ENNReal InnerProductSpace

namespace FourierAN06.LCA

universe u

open Specs.FourierAN06.LCA
  (dualBorelValue characterEvalValue bidualEvalValue fourierIntegralValue
    InverseFourierIntegralType inverseFourierIntegralValue plancherelAdjointProp
    fourierBidualNormProp existsUniquePlancherelEquivProp)

attribute [local instance] dualBorelValue

local instance {G : Type*} [Monoid G] [TopologicalSpace G] :
    BorelSpace (PontryaginDual G) := ⟨rfl⟩

noncomputable def inverseFourierIntegral_conditional : InverseFourierIntegralType.{u} :=
  inverseFourierIntegralValue

section FourierIntegral

variable {G : Type u} [CommGroup G] [TopologicalSpace G] [LocallyCompactSpace G]

local notation "D" => PontryaginDual G

private theorem continuous_eval_complex :
    Continuous (fun p : D × G => (p.1 p.2 : ℂ)) :=
  continuous_subtype_val.comp
    (show Continuous (fun p : (G →ₜ* Circle) × G => p.1 p.2) from continuous_eval)

private theorem continuous_inverseCompact (m : Measure D) [IsFiniteMeasureOnCompacts m]
    (a : C_c(D, ℂ)) : Continuous (inverseFourierIntegralValue m a) := by
  let F : G → D → ℂ := fun x χ => a χ * (χ x : ℂ)
  have hF : Continuous (Function.uncurry F) :=
    (a.continuous.comp continuous_snd).mul (continuous_eval_complex.comp continuous_swap)
  exact continuousOn_univ.mp
    (continuousOn_integral_of_compact_support (μ := m) a.hasCompactSupport hF.continuousOn
      (fun x χ _ hχ => by simp [image_eq_zero_of_notMem_tsupport hχ]))

private theorem continuous_fourierCompact [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (h : C_c(G, ℂ)) :
    Continuous (fourierIntegralValue μ h) := by
  let F : D → G → ℂ := fun χ x => h x * conj (χ x : ℂ)
  have hF : Continuous (Function.uncurry F) :=
    (h.continuous.comp continuous_snd).mul continuous_eval_complex.star
  exact continuousOn_univ.mp
    (continuousOn_integral_of_compact_support (μ := μ) h.hasCompactSupport hF.continuousOn
      (fun χ x _ hx => by simp [image_eq_zero_of_notMem_tsupport hx]))

private theorem inverseCompact_pairing [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    (m : Measure D) [IsFiniteMeasureOnCompacts m] (a : C_c(D, ℂ)) (h : C_c(G, ℂ)) :
    (∫ x, conj (h x) * inverseFourierIntegralValue m a x ∂μ) =
      ∫ χ, conj (fourierIntegralValue μ h χ) * a χ ∂m := by
  let F : G → D → ℂ := fun x χ => conj (h x) * (a χ * (χ x : ℂ))
  have hF : Continuous (Function.uncurry F) :=
    (h.continuous.comp continuous_fst).star.mul
      ((a.continuous.comp continuous_snd).mul (continuous_eval_complex.comp continuous_swap))
  have hFc : HasCompactSupport (Function.uncurry F) := by
    refine HasCompactSupport.intro' (h.hasCompactSupport.prod a.hasCompactSupport)
      ((isClosed_tsupport _).prod (isClosed_tsupport _)) ?_
    rintro ⟨x, χ⟩ hp
    by_cases hx : x ∈ tsupport (h : G → ℂ)
    · have hχ : χ ∉ tsupport (a : D → ℂ) := fun hc => hp ⟨hx, hc⟩
      simp [F, image_eq_zero_of_notMem_tsupport hχ]
    · simp [F, image_eq_zero_of_notMem_tsupport hx]
  calc
    _ = ∫ x, (∫ χ, F x χ ∂m) ∂μ := by
      congr 1 with x
      exact (integral_const_mul _ _).symm
    _ = ∫ χ, (∫ x, F x χ ∂μ) ∂m :=
      integral_integral_swap_of_hasCompactSupport hF hFc
    _ = _ := by
      congr 1 with χ
      change (∫ x, F x χ ∂μ) = conj (∫ x, h x * conj (χ x : ℂ) ∂μ) * a χ
      rw [← integral_conj, ← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [F, map_mul, starRingEnd_self_apply]
      ring

end FourierIntegral

section CompactTests

variable {X : Type u} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

omit [TopologicalSpace X] [BorelSpace X] in
private theorem inner_toLp {μ : Measure X} {f g : X → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫_ℂ = ∫ x, conj (f x) * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  rw [hfx, hgx]
  exact RCLike.inner_apply' _ _

private def compactLp (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (h : C_c(X, ℂ)) :
    Lp ℂ 2 μ :=
  (h.continuous.memLp_of_hasCompactSupport h.hasCompactSupport).toLp h

variable [T2Space X] [LocallyCompactSpace X]
  {μ : Measure X} [μ.Regular]

private theorem denseRange_compactLp : DenseRange (compactLp μ) := by
  intro v
  refine EMetric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hδε⟩ := exists_between hε
  obtain ⟨g, hgk, hg, hgc, hgLp⟩ :=
    ExpandedFA.BanachAlgebra.GroupAlgebraCharacters.exists_compact_continuous_approximation
      (by simp) (Lp.memLp v) hδ.ne'
  let a : C_c(X, ℂ) := ⟨⟨g, hgc⟩, hgk⟩
  refine ⟨compactLp μ a, ⟨a, rfl⟩, ?_⟩
  change edist v (hgLp.toLp g) < ε
  rw [← Lp.toLp_coeFn v (Lp.memLp v), Lp.edist_toLp_toLp]
  exact hg.trans_lt hδε

/-- Localize the difference by a compact cutoff. Its L² pairing vanishes
against every compact test, by applying the given identity to the test
multiplied by the conjugate cutoff. -/
private theorem ae_eq_on_compact_of_test_pairing {f : X → ℂ} (hf : Continuous f)
    (v : Lp ℂ 2 μ)
    (htest : ∀ h : C_c(X, ℂ), (∫ x, conj (h x) * f x ∂μ) =
      ∫ x, conj (h x) * v x ∂μ)
    {K : Set X} (hK : IsCompact K) : f =ᵐ[μ.restrict K] v := by
  obtain ⟨r, hrK, _, hrk, _⟩ :=
    exists_continuous_one_zero_of_isCompact hK isClosed_empty (disjoint_empty K)
  let c : X → ℂ := fun x => (r x : ℂ)
  have hc : Continuous c := Complex.continuous_ofReal.comp r.continuous
  have hck : HasCompactSupport c := hrk.comp_left Complex.ofReal_zero
  let g : X → ℂ := fun x => c x * f x - c x * v x
  have hg : MemLp g 2 μ :=
    ((hc.mul hf).memLp_of_hasCompactSupport hck.mul_right).sub
      ((hc.memLp_of_hasCompactSupport (p := ∞) hck).fun_mul (Lp.memLp v))
  let w := hg.toLp g
  have hw : ∀ h : C_c(X, ℂ), ⟪compactLp μ h, w⟫_ℂ = 0 := by
    intro h
    let j : C_c(X, ℂ) :=
      ⟨⟨fun x => h x * conj (c x), h.continuous.mul hc.star⟩, h.hasCompactSupport.mul_right⟩
    have hj : MemLp (fun x => conj (j x)) 2 μ :=
      j.continuous.star.memLp_of_hasCompactSupport
        (j.hasCompactSupport.comp_left (star_zero ℂ))
    have hf' : Integrable (fun x => conj (j x) * f x) μ :=
      (j.continuous.star.mul hf).integrable_of_hasCompactSupport
        (j.hasCompactSupport.comp_left (star_zero ℂ)).mul_right
    have hv' : Integrable (fun x => conj (j x) * v x) μ :=
      memLp_one_iff_integrable.mp (hj.fun_mul (Lp.memLp v))
    change ⟪(h.continuous.memLp_of_hasCompactSupport h.hasCompactSupport).toLp h,
      hg.toLp g⟫_ℂ = 0
    rw [inner_toLp]
    calc
      _ = ∫ x, conj (j x) * f x - conj (j x) * v x ∂μ := by
        congr 1 with x
        change conj (h x) * (c x * f x - c x * v x) =
          conj (h x * conj (c x)) * f x - conj (h x * conj (c x)) * v x
        simp only [map_mul, starRingEnd_self_apply]
        ring
      _ = 0 := by rw [integral_sub hf' hv', htest j, sub_self]
  have hall : (fun z : Lp ℂ 2 μ => ⟪z, w⟫_ℂ) = fun _ => 0 :=
    Continuous.ext_on denseRange_compactLp (continuous_id.inner continuous_const)
      continuous_const (by rintro _ ⟨h, rfl⟩; exact hw h)
  have hw0 : w = 0 := inner_self_eq_zero.mp (congrFun hall w)
  have hg0 : g =ᵐ[μ] (0 : X → ℂ) := by
    have h0 := hg.coeFn_toLp
    change (w : X → ℂ) =ᵐ[μ] g at h0
    rw [hw0] at h0
    exact h0.symm.trans (Lp.coeFn_zero ℂ 2 μ)
  apply (ae_restrict_iff' hK.measurableSet).2
  filter_upwards [hg0] with x hx hxK
  have hcx : c x = 1 := by
    change (r x : ℂ) = 1
    rw [show r x = 1 from hrK hxK, Complex.ofReal_one]
  simpa [g, hcx, sub_eq_zero] using hx

end CompactTests

section GlobalAgreement

variable {X : Type u} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
  {μ : Measure X} [μ.Regular]

/-- Open inner regularity bounds each superlevel set of the continuous
function by the corresponding finite-measure superlevel set of the L²
representative. Compact inner regularity then detects disagreement on
these finite-measure sets. -/
private theorem ae_eq_of_ae_eq_on_compacts {f : X → ℂ} (hf : Continuous f)
    (v : Lp ℂ 2 μ) (hlocal : ∀ K : Set X, IsCompact K → f =ᵐ[μ.restrict K] v) :
    f =ᵐ[μ] v := by
  have hv := (Lp.stronglyMeasurable v).measurable
  let A (r : ℝ≥0∞) := {x | r < ‖f x‖ₑ}
  let B (r : ℝ≥0∞) := {x | r < ‖v x‖ₑ}
  have hAopen (r : ℝ≥0∞) : IsOpen (A r) := isOpen_lt continuous_const hf.enorm
  have hBmeas (r : ℝ≥0∞) : MeasurableSet (B r) := measurableSet_lt measurable_const hv.enorm
  have hBfinite {r : ℝ≥0∞} (hr : r ≠ 0) : μ (B r) < ∞ := by
    have hsub : B r ⊆ {x | r ≤ ‖v x‖ₑ} := by
      intro x hx
      exact (show r < ‖v x‖ₑ from hx).le
    exact (measure_mono hsub).trans_lt
      ((Lp.memLp v).meas_ge_lt_top'_enorm (by simp) (by simp) hr (by simp))
  have hAle (r : ℝ≥0∞) : μ (A r) ≤ μ (B r) := by
    rw [(hAopen r).measure_eq_iSup_isCompact μ]
    refine iSup_le fun K => iSup₂_le fun hKA hK => ?_
    refine measure_mono_ae ?_
    have heq := (ae_restrict_iff' hK.measurableSet).1 (hlocal K hK)
    filter_upwards [heq] with x hx hxK
    have hxA : x ∈ A r := hKA hxK
    simpa only [A, B, mem_ofPred_eq, hx hxK] using hxA
  let S (r : ℝ≥0∞) := {x | f x ≠ v x} ∩ (A r ∪ B r)
  have hd : MeasurableSet {x | f x ≠ v x} :=
    (measurableSet_eq_fun hf.measurable hv).compl
  have hS (r : ℝ≥0∞) (hr : r ≠ 0) : μ (S r) = 0 := by
    have hs : MeasurableSet (S r) :=
      hd.inter ((hAopen r).measurableSet.union (hBmeas r))
    have hsf : μ (S r) ≠ ∞ := by
      refine ((measure_mono inter_subset_right).trans_lt
        ((measure_union_le _ _).trans_lt ?_)).ne
      exact ENNReal.add_lt_top.mpr ⟨(hAle r).trans_lt (hBfinite hr), hBfinite hr⟩
    rw [hs.measure_eq_iSup_isCompact_of_ne_top hsf]
    refine le_antisymm (iSup_le fun K => iSup₂_le fun hKS hK => ?_) bot_le
    have heq := ae_iff.mp (hlocal K hK)
    rw [Measure.restrict_apply hd] at heq
    have hsub : K ⊆ {x | f x ≠ v x} ∩ K := fun x hx => ⟨(hKS hx).1, hx⟩
    exact (measure_mono hsub).trans heq.le
  let r (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (1 / (n + 1 : ℝ))
  have hcover : {x | f x ≠ v x} ⊆ ⋃ n, S (r n) := by
    intro x hx
    have hex : ∀ z : ℂ, z ≠ 0 → ∃ n, r n < ‖z‖ₑ := by
      intro z hz
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hz)
      exact ⟨n, by simpa only [r, ofReal_norm] using
        (ENNReal.ofReal_lt_ofReal_iff (norm_pos_iff.mpr hz)).mpr hn⟩
    by_cases hfx : f x = 0
    · obtain ⟨n, hn⟩ := hex (v x) (fun hvx => hx (hfx.trans hvx.symm))
      exact mem_iUnion.mpr ⟨n, hx, Or.inr hn⟩
    · obtain ⟨n, hn⟩ := hex (f x) hfx
      exact mem_iUnion.mpr ⟨n, hx, Or.inl hn⟩
  exact ae_iff.mpr (measure_mono_null hcover
    (measure_iUnion_null fun n => hS (r n) (by dsimp [r]; positivity)))

end GlobalAgreement

theorem plancherelAdjoint_conditional : plancherelAdjointProp.{u} := by
  intro G _ _ _ _ _ _ _ μ _ _ m hm T hT a
  have : m.IsHaarMeasure := hm.1
  let a₂ := compactLp m a
  let f := inverseFourierIntegralValue m a
  let L : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 m := T
  let v := L.adjoint a₂
  change Continuous f ∧ MemLp f 2 μ ∧ f =ᵐ[μ] v
  have hf : Continuous f := continuous_inverseCompact m a
  have htest (h : C_c(G, ℂ)) :
      (∫ x, conj (h x) * f x ∂μ) = ∫ x, conj (h x) * v x ∂μ := by
    have hL1 : Integrable (h : G → ℂ) μ := h.continuous.integrable_of_hasCompactSupport
      h.hasCompactSupport
    have hL2 : MemLp (h : G → ℂ) 2 μ := h.continuous.memLp_of_hasCompactSupport
      h.hasCompactSupport
    have ha₂ : (a₂ : PontryaginDual G → ℂ) =ᵐ[m] a :=
      MemLp.coeFn_toLp (a.continuous.memLp_of_hasCompactSupport a.hasCompactSupport)
    have hTransform : (L (compactLp μ h) : PontryaginDual G → ℂ) =ᵐ[m]
        fourierIntegralValue μ h := hT h hL1 hL2
    calc
      _ = ∫ χ, conj (fourierIntegralValue μ h χ) * a χ ∂m := inverseCompact_pairing μ m a h
      _ = ⟪L (compactLp μ h), a₂⟫_ℂ := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hTransform, ha₂] with χ hχ haχ
        rw [RCLike.inner_apply', hχ, haχ]
      _ = ⟪compactLp μ h, v⟫_ℂ := (L.adjoint_inner_right _ _).symm
      _ = _ := by
        change ⟪hL2.toLp h, v⟫_ℂ = _
        simpa only [Lp.toLp_coeFn] using inner_toLp hL2 (Lp.memLp v)
  have hagree : f =ᵐ[μ] v := ae_eq_of_ae_eq_on_compacts hf v
    (fun _ hK => ae_eq_on_compact_of_test_pairing hf v htest hK)
  exact ⟨hf, (Lp.memLp v).ae_eq hagree.symm, hagree⟩

theorem fourierBidualNorm_conditional
    (hUnitary : existsUniquePlancherelEquivProp.{u}) : fourierBidualNormProp.{u} := by
  intro G _ _ _ _ _ _ _ μ _ _ m hm a
  have : m.IsHaarMeasure := hm.1
  let E := bidualEvalValue (G := G)
  let F := fourierIntegralValue m a
  let f := inverseFourierIntegralValue m a
  have hE : Continuous E := AN06.Groups.continuous_bidualEval G
  have hF : Continuous F := continuous_fourierCompact m a
  have hsign (x : G) : F (E x) = f x⁻¹ := by
    change (∫ χ : PontryaginDual G, a χ * conj (χ x : ℂ) ∂m) =
      ∫ χ : PontryaginDual G, a χ * (χ (x⁻¹) : ℂ) ∂m
    simp only [map_inv, Circle.coe_inv_eq_conj]
  obtain ⟨T, hT, _⟩ := hUnitary μ m hm
  obtain ⟨_, hf, hAdj⟩ := plancherelAdjoint_conditional μ m hm T hT a
  have hInv := Measure.measurePreserving_inv μ
  have hcomp : F ∘ E = f ∘ Inv.inv := funext hsign
  change (∀ x, F (E x) = f x⁻¹) ∧ MemLp F 2 (Measure.map E μ) ∧
    eLpNorm F 2 (Measure.map E μ) = eLpNorm a 2 m
  refine ⟨hsign, ?_, ?_⟩
  · rw [memLp_map_measure_iff hF.aestronglyMeasurable hE.measurable.aemeasurable, hcomp]
    exact hf.comp_measurePreserving hInv
  · let a₂ := compactLp m a
    have ha : MemLp (a : PontryaginDual G → ℂ) 2 m :=
      a.continuous.memLp_of_hasCompactSupport a.hasCompactSupport
    rw [eLpNorm_map_measure hF.aestronglyMeasurable hE.measurable.aemeasurable, hcomp,
      eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hInv]
    change f =ᵐ[μ] ((T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 m).adjoint a₂ : G → ℂ) at hAdj
    rw [T.adjoint_eq_symm] at hAdj
    rw [eLpNorm_congr_ae hAdj, ← Lp.enorm_def]
    change ‖T.symm a₂‖ₑ = eLpNorm a 2 m
    rw [T.symm.enorm_map]
    exact Lp.enorm_toLp ha

end FourierAN06.LCA

universe v8_closure_1ef356e57444ab6a_u0
theorem _root_.«FourierAN06».«LCA».«fourierBidualNorm» : _root_.«Specs».«FourierAN06».«LCA».«fourierBidualNormProp».{v8_closure_1ef356e57444ab6a_u0} :=
  @_root_.«FourierAN06».«LCA».«fourierBidualNorm_conditional».{v8_closure_1ef356e57444ab6a_u0} (@_root_.«FourierAN06».«LCA».«existsUnique_plancherelEquiv».{v8_closure_1ef356e57444ab6a_u0})
def _root_.«FourierAN06».«LCA».«inverseFourierIntegral» : _root_.«Specs».«FourierAN06».«LCA».«InverseFourierIntegralType».{v8_closure_1ef356e57444ab6a_u0} :=
  @_root_.«FourierAN06».«LCA».«inverseFourierIntegral_conditional».{v8_closure_1ef356e57444ab6a_u0}
theorem _root_.«FourierAN06».«LCA».«plancherelAdjoint» : _root_.«Specs».«FourierAN06».«LCA».«plancherelAdjointProp».{v8_closure_1ef356e57444ab6a_u0} :=
  @_root_.«FourierAN06».«LCA».«plancherelAdjoint_conditional».{v8_closure_1ef356e57444ab6a_u0}
