import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C04_08
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.RellichLebesgue
import MathGenome.Internal.FourierSobolev.P102.Sobolev.Rellich

noncomputable section
open MeasureTheory TopologicalSpace P102.U4 Filter Set
open P102.Fractional (geometryCoordinates IsBoundedLipschitzOpen)
open P102.Sobolev.Rellich
open scoped NNReal ENNReal Topology

namespace JointAnalysis.AN11
namespace Rellich
variable {d m k n : ℕ} {𝕜 : Type} [RCLike 𝕜] {Ω : Opens (Space d)}
  {p q r : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] [Fact (1 ≤ (q : ℝ≥0∞))]

private def liftIdx (hk : k < m) (a : SobolevIndex d k) : SobolevIndex d m :=
  ⟨a.val, a.property.trans hk.le⟩

private lemma agree (hk : k < m) (u : Sobolev 𝕜 Ω m p) (v : Sobolev 𝕜 Ω k q)
    (h : (sobolevUnderlying v : Space d → 𝕜) =ᵐ[volume.restrict Ω] sobolevUnderlying u)
    (a : SobolevIndex d k) :
    (sobolevDerivative v a : Space d → 𝕜) =ᵐ[volume.restrict Ω]
      sobolevDerivative u (liftIdx hk a) := by
  apply (regular_injectivity d 𝕜 Ω _ _ (domainLp_locallyIntegrable Ω q _)
    (domainLp_locallyIntegrable Ω p _)).mp
  rw [← sobolev_derivative_distribution Ω k q v a,
    ← sobolev_derivative_distribution Ω m p u (liftIdx hk a),
    (regular_injectivity d 𝕜 Ω _ _ (domainLp_locallyIntegrable Ω q _)
      (domainLp_locallyIntegrable Ω p _)).mpr h]
  rfl

private lemma firstOrder (hk : k < m) (u : Sobolev 𝕜 Ω m p) (a : SobolevIndex d k) :
    ∃ v : Sobolev 𝕜 Ω 1 p, sobolevUnderlying v = sobolevDerivative u (liftIdx hk a) ∧
      ‖v‖ ≤ Fintype.card (SobolevIndex d 1) * ‖u‖ := by
  let j : SobolevIndex d 1 → SobolevIndex d m := fun b =>
    ⟨b.val + a.val, by
      rw [Multiset.card_add]
      have := b.property
      have := a.property
      omega⟩
  have hj : j (zeroSobolevIndex d 1) = liftIdx hk a := Subtype.ext (zero_add _)
  let t : SobolevTuple 𝕜 Ω 1 p := WithLp.toLp 1 fun b => sobolevDerivative u (j b)
  have ht : t ∈ sobolevSubmodule 𝕜 Ω 1 p := by
    apply (mem_sobolevSubmodule_iff Ω 1 p t).mpr
    intro b
    apply (distributionPartial_eq_regularLp_iff Ω p b.val _ _).mp
    change distributionPartial _ (regularDistribution Ω
      (sobolevDerivative u (j (zeroSobolevIndex d 1)))) =
        regularDistribution Ω (sobolevDerivative u (j b))
    rw [hj, ← sobolev_derivative_distribution Ω m p u (liftIdx hk a), ← derivative_add]
    exact sobolev_derivative_distribution Ω m p u (j b)
  refine ⟨⟨t,ht⟩, congrArg (sobolevDerivative u) hj, ?_⟩
  rw [sobolev_norm]
  calc
    _ ≤ ∑ _b : SobolevIndex d 1, ‖u‖ :=
      Finset.sum_le_sum fun b _ => PiLp.norm_apply_le u.val (j b)
    _ = _ := by simp

private def HigherBound (𝕜 : Type) [RCLike 𝕜] (Ω : Opens (Space d))
    (hk : k < m) (p r : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))] : Prop :=
  ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : Sobolev 𝕜 Ω m p) (a : SobolevIndex d k),
    eLpNorm (sobolevDerivative u (liftIdx hk a)) r (volume.restrict (Ω : Set (Space d))) ≤
      C * ENNReal.ofReal ‖u‖

private lemma buildMap [IsFiniteMeasure (volume.restrict (Ω : Set (Space d)))]
    (hk : k < m) (hq : 0 < q) (hqr : q < r) (H : HigherBound 𝕜 Ω hk p r) :
    ∃ J : Sobolev 𝕜 Ω m p →L[𝕜] Sobolev 𝕜 Ω k q, Function.Injective J ∧
      ∀ u, (sobolevUnderlying (J u) : Space d → 𝕜) =ᵐ[volume.restrict Ω]
        sobolevUnderlying u := by
  obtain ⟨C,hC,h⟩ := H
  let μ := volume.restrict (Ω : Set (Space d))
  let B := μ univ ^ (1/(q : ℝ) - 1/(r : ℝ))
  have hB : B ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg
    (sub_nonneg.mpr (one_div_le_one_div_of_le (by exact_mod_cast hq) (by exact_mod_cast hqr.le)))
    (measure_ne_top μ univ)
  have hle : (q : ℝ≥0∞) ≤ r := by exact_mod_cast hqr.le
  let f := fun (u : Sobolev 𝕜 Ω m p) a => sobolevDerivative u (liftIdx hk a)
  have hf (u a) : MemLp (f u a) q μ := by
    have hr : MemLp (f u a) r μ :=
      (h u a).trans_lt (ENNReal.mul_lt_top hC.lt_top ENNReal.ofReal_lt_top)
    exact hr.mono_exponent hle
  let t := fun u => (WithLp.toLp 1 fun a => (hf u a).toLp (f u a) : SobolevTuple 𝕜 Ω k q)
  have he (u a) : t u a =ᵐ[μ] f u a := (hf u a).coeFn_toLp
  have ht (u) : t u ∈ sobolevSubmodule 𝕜 Ω k q := by
    apply (mem_sobolevSubmodule_iff Ω k q (t u)).mpr
    intro a φ
    have hu := (mem_sobolevSubmodule_iff Ω m p u.val).mp u.property (liftIdx hk a) φ
    simp only [lpTestPairing_eq_integral] at hu ⊢
    calc
      _ = ∫ x in Ω, f u a x * φ x := integral_congr_ae ((he u a).mul EventuallyEq.rfl)
      _ = _ := hu
      _ = _ := congrArg (fun z => (-1 : 𝕜) ^ a.val.card * z)
        (integral_congr_ae ((he u (zeroSobolevIndex d k)).mul EventuallyEq.rfl)).symm
  let J : Sobolev 𝕜 Ω m p →ₗ[𝕜] Sobolev 𝕜 Ω k q :=
    { toFun := fun u => ⟨t u, ht u⟩
      map_add' := by
        intro u v
        apply Subtype.ext
        ext1 a
        apply Lp.ext
        exact (he (u+v) a).trans ((Lp.coeFn_add (f u a) (f v a)).trans
          (((he u a).add (he v a)).symm.trans (Lp.coeFn_add (t u a) (t v a)).symm))
      map_smul' := by
        intro c u
        apply Subtype.ext
        ext1 a
        apply Lp.ext
        exact (he (c • u) a).trans ((Lp.coeFn_smul c (f u a)).trans
          (((he u a).const_smul c).symm.trans (Lp.coeFn_smul c (t u a)).symm)) }
  have hb (u) : ‖J u‖ ≤ Fintype.card (SobolevIndex d k) * B.toReal * C.toReal * ‖u‖ := by
    rw [sobolev_norm]
    calc
      _ ≤ ∑ _a : SobolevIndex d k, B.toReal * C.toReal * ‖u‖ := by
        apply Finset.sum_le_sum
        intro a _
        change ‖(hf u a).toLp (f u a)‖ ≤ _
        rw [Lp.norm_toLp]
        have h1 : eLpNorm (f u a) q μ ≤ C * ENNReal.ofReal ‖u‖ * B := by
          refine le_trans ?_ (mul_le_mul_left (h u a) B)
          simpa only [B, ENNReal.coe_toReal] using
            eLpNorm_le_eLpNorm_mul_rpow_measure_univ hle (Lp.aestronglyMeasurable (f u a))
        have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top
          (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) hB) h1
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _)] at h2
        exact h2.trans_eq (by ring)
      _ = _ := by simp [mul_assoc]
  refine ⟨J.mkContinuous _ hb, ?_, fun u => he u (zeroSobolevIndex d k)⟩
  intro u v huv
  have h0 : t u = t v := congrArg Subtype.val huv
  apply sobolevUnderlying_injective Ω m p
  apply Lp.ext
  exact (he u (zeroSobolevIndex d k)).symm.trans (by rw [h0]; exact he v _)

private lemma compactCoordinate {Ω : Opens (Space (n+1))}
    [IsFiniteMeasure (volume.restrict (Ω : Set (Space (n+1))))]
    (hΩ : IsBoundedLipschitzOpen (n := n) Ω)
    (hk : k < m) (hq : 0 < q) (hqr : q < r) (H : HigherBound 𝕜 Ω hk p r)
    (J : Sobolev 𝕜 Ω m p →L[𝕜] Sobolev 𝕜 Ω k q)
    (hJ : ∀ u, (sobolevUnderlying (J u) : Space (n+1) → 𝕜) =ᵐ[volume.restrict Ω]
      sobolevUnderlying u)
    (A : Set (Sobolev 𝕜 Ω m p)) (hA : Bornology.IsBounded A)
    (a : SobolevIndex (n+1) k) :
    IsCompact (closure ((fun u => sobolevDerivative (J u) a) '' A)) := by
  obtain ⟨P, _, hP, hc⟩ := same_exponent n (geometryCoordinates n) Ω hΩ 𝕜 p ENNReal.coe_ne_top
  obtain ⟨C,hC,h⟩ := H
  obtain ⟨M, _, hM⟩ := hA.exists_pos_norm_le
  choose D hD hB using fun u : Sobolev 𝕜 Ω m p => firstOrder hk u a
  have hb : Bornology.IsBounded (D '' A) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨Fintype.card (SobolevIndex (n+1) 1) * M, ?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact (hB u).trans (mul_le_mul_of_nonneg_left (hM u hu) (Nat.cast_nonneg _))
  apply ExpandedFA.Sobolev.Rellich.compact_closure_of_subsequences
  intro f hf
  choose u hu he using hf
  obtain ⟨g, _, σ, hσ, ht⟩ := (hc _ hb).tendsto_subseq
    (fun i => subset_closure (mem_image_of_mem P (mem_image_of_mem D (hu i))))
  let μ := volume.restrict (Ω : Set (Space (n+1)))
  have ha (i) : (f i : Space (n+1) → 𝕜) =ᵐ[μ] sobolevDerivative (u i) (liftIdx hk a) := by
    rw [← he i]
    exact agree hk _ _ (hJ _) a
  have hm : TendstoInMeasure μ (fun i => f (σ i)) atTop g := by
    apply (tendstoInMeasure_of_tendsto_Lp ht).congr_left
    intro i
    exact (hP (D (u (σ i)))).trans (by rw [hD]; exact (ha _).symm)
  have hn (i) : eLpNorm (f (σ i)) r μ ≤ C * ENNReal.ofReal M := by
    rw [eLpNorm_congr_ae (ha _)]
    exact (h _ a).trans (by gcongr; exact hM _ (hu _))
  obtain ⟨z,hz⟩ := ExpandedFA.Sobolev.Rellich.lp_convergent_of_higher_bound hq hqr
    (fun i => f (σ i)) g (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) hn hm
  exact ⟨z,σ,hσ,hz⟩

private lemma compactTuple (J : Sobolev 𝕜 Ω m p →L[𝕜] Sobolev 𝕜 Ω k q)
    (A : Set (Sobolev 𝕜 Ω m p))
    (h : ∀ a, IsCompact (closure ((fun u => sobolevDerivative (J u) a) '' A))) :
    IsCompact (closure (J '' A)) := by
  let e := PiLp.homeomorph 1 (fun _ : SobolevIndex d k => DomainLp 𝕜 Ω q)
  have emb := e.isClosedEmbedding.comp
    (sobolevSubmodule_isClosed (𝕜 := 𝕜) Ω k q).isClosedEmbedding_subtypeVal
  have hc := emb.isCompact_preimage (isCompact_pi_infinite h)
  apply hc.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hc.isClosed
  rintro _ ⟨u,hu,rfl⟩ a
  exact subset_closure (mem_image_of_mem (fun v => sobolevDerivative (J v) a) hu)

private lemma fromSup [IsFiniteMeasure (volume.restrict (Ω : Set (Space d)))]
    (hk : k < m) (r : ℝ≥0) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ (u : Sobolev 𝕜 Ω m p) (a : SobolevIndex d k),
      ∀ᵐ x ∂volume.restrict (Ω : Set (Space d)),
        ‖sobolevDerivative u (liftIdx hk a) x‖ ≤ C * ‖u‖) :
    HigherBound 𝕜 Ω hk p r := by
  let μ := volume.restrict (Ω : Set (Space d))
  let F := μ univ ^ (r : ℝ)⁻¹
  have hF : F ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top μ univ)
  refine ⟨F * ENNReal.ofReal C, ENNReal.mul_ne_top hF ENNReal.ofReal_ne_top, fun u a => ?_⟩
  rw [mul_assoc, ← ENNReal.ofReal_mul hC]
  simpa only [F, ENNReal.coe_toReal] using eLpNorm_le_of_ae_bound
    (p := (r : ℝ≥0∞)) (μ := μ) (Lp.aestronglyMeasurable _) (h u a)

private lemma fromLp (𝕜 : Type) [RCLike 𝕜] {Ω : Opens (Space (n+1))}
    (hΩ : IsBoundedLipschitzOpen (n := n) Ω) (hk : k < m)
    (p r : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))] (hr : 1 ≤ r)
    (H : (((m-k : ℕ) : ℝ) * p < ↑(n+1 : ℕ) ∧
      (r : ℝ) ≤ ↑(n+1 : ℕ) * (p : ℝ) / (↑(n+1 : ℕ) - ((m-k : ℕ) : ℝ) * p) ∨
     ((m-k : ℕ) : ℝ) * p = ↑(n+1 : ℕ) ∧ 1 < p)) :
    HigherBound 𝕜 Ω hk p r := by
  let : Fact (1 ≤ (r : ℝ≥0∞)) := ⟨by exact_mod_cast hr⟩
  obtain ⟨C,hC,h⟩ := Higher.domainHigherLp 𝕜 n Ω hΩ m k hk p r H
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun u a => ?_⟩
  obtain ⟨v,hv,hn⟩ := h u
  rw [← eLpNorm_congr_ae (agree hk u v hv a), ← Lp.enorm_def,
    ← ofReal_norm, ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal ((PiLp.norm_apply_le v.val a).trans hn)

private lemma larger (𝕜 : Type) [RCLike 𝕜] {Ω : Opens (Space (n+1))}
    [IsFiniteMeasure (volume.restrict (Ω : Set (Space (n+1))))]
    (hΩ : IsBoundedLipschitzOpen (n := n) Ω) (hk : k < m)
    (p q : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))] (hq : 1 ≤ q)
    (H : 1 / (p : ℝ) - ((m-k : ℕ) : ℝ) / ↑(n+1 : ℕ) < 1 / (q : ℝ)) :
    ∃ r : ℝ≥0, q < r ∧ HigherBound 𝕜 Ω hk p r := by
  have hp : 1 ≤ p := by exact_mod_cast (Fact.out : 1 ≤ (p : ℝ≥0∞))
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast zero_lt_one.trans_le hp
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast zero_lt_one.trans_le hq
  have hd : 0 < (↑(n+1 : ℕ) : ℝ) := by positivity
  by_cases hs : ((m-k : ℕ) : ℝ) * p < ↑(n+1 : ℕ)
  · have hlt : (q : ℝ) < ↑(n+1 : ℕ) * (p : ℝ) /
        (↑(n+1 : ℕ) - ((m-k : ℕ) : ℝ) * p) := by
      apply (lt_div_iff₀ (sub_pos.mpr hs)).mpr
      field_simp at H
      linarith
    obtain ⟨s,hsq,hsr⟩ := exists_between hlt
    let r : ℝ≥0 := ⟨s,(hq0.trans hsq).le⟩
    have hqr : q < r := hsq
    exact ⟨r,hqr,fromLp 𝕜 hΩ hk p r (hq.trans hqr.le) (.inl ⟨hs,hsr.le⟩)⟩
  refine ⟨q+1, by simp, ?_⟩
  rcases hp.eq_or_lt with he | hp1
  · subst p
    simp only [NNReal.coe_one, mul_one, not_lt] at hs
    have hmk : n+1 ≤ m-k := by exact_mod_cast hs
    obtain ⟨C,hC,h⟩ := Higher.domainHigherOne 𝕜 n Ω hΩ m (by omega)
    refine fromSup hk _ C hC fun u a => ?_
    obtain ⟨f,_,hf⟩ := h u
    have ha : (liftIdx hk a).val.card ≤ m-(n+1) :=
      a.property.trans (by omega)
    obtain ⟨he,_,hb,_⟩ := hf (liftIdx hk a) ha
    filter_upwards [he] with x hx
    rw [hx]
    exact hb x
  rcases (le_of_not_gt hs).eq_or_lt with he | hgt
  · exact fromLp 𝕜 hΩ hk p _ (by simp) (.inr ⟨he.symm,hp1⟩)
  have hg : 0 < (m : ℝ) - ↑(n+1 : ℕ) / (p : ℝ) - k := by
    rw [Nat.cast_sub hk.le] at hgt
    have h := (div_lt_iff₀ hp0).mpr hgt
    linarith
  let β := min (1/2 : ℝ) ((m : ℝ) - ↑(n+1 : ℕ) / (p : ℝ) - k)
  have hb : β < 1 := (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨C,hC,h⟩ := Higher.domainHigherContinuous 𝕜 n Ω hΩ m k hk p hp1 β
    (lt_min (by norm_num) hg) hb.le (min_le_right _ _) (fun he => (hb.ne he).elim)
  refine fromSup hk _ C hC fun u a => ?_
  obtain ⟨w,hw,f,hf,_⟩ := h u
  obtain ⟨_,he,hf',_⟩ := hf (liftIdx hk a) a.property
  filter_upwards [(hw (liftIdx hk a)).trans (ae_restrict_of_ae he)] with x hx
  rw [hx]
  exact hf' x

end Rellich

open Rellich in
theorem rellichLebesgue : Expected.RellichLebesgue := by
  intro 𝕜 _ n Ω hΩ m k hk p q _ _ H
  let : IsFiniteMeasure (volume.restrict (Ω : Set (Space (n+1)))) :=
    isFiniteMeasure_restrict.mpr (bounded_domain (geometryCoordinates n) Ω hΩ).measure_lt_top.ne
  have hq : 1 ≤ q := by exact_mod_cast (Fact.out : 1 ≤ (q : ℝ≥0∞))
  have hq0 := zero_lt_one.trans_le hq
  obtain ⟨r,hqr,hr⟩ := larger 𝕜 hΩ hk p q hq H
  obtain ⟨J,hi,hJ⟩ := buildMap hk hq0 hqr hr
  exact ⟨J,hi,hJ,fun A hA => compactTuple J A (compactCoordinate hΩ hk hq0 hqr hr J hJ A hA)⟩

end JointAnalysis.AN11
