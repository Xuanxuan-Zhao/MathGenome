import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D04_CAPACITY
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Capacity
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.ClipPotentials
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D04_PRODUCTS
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.CapacityConvergence
noncomputable section
open TopologicalSpace Set Filter MeasureTheory
open scoped ENNReal Topology ComplexConjugate
namespace FourVolumes.AN05

theorem capacityMono_conditional : Expected.capacityMono := by
  intro n hn B hb E F he hf h hs
  unfold relativeCapacity
  exact iSup_mono fun v => iSup_mono fun hv => iSup_mono fun μ =>
    iSup_mono fun hμ => measure_mono h

theorem capacitySubadditive_conditional : Expected.capacitySubadditive := by
  intro n hn B hb E he hs
  unfold relativeCapacity
  refine iSup_le fun v => iSup_le fun hv => iSup_le fun μ => iSup_le fun hμ =>
    (measure_iUnion_le E).trans (ENNReal.tsum_le_tsum fun i => ?_)
  exact le_iSup_of_le v (le_iSup_of_le hv (le_iSup_of_le μ (le_iSup_of_le hμ le_rfl)))

theorem localCapacityConvergence_conditional (h : Expected.capacityConvergence) :
    Expected.localCapacityConvergence := h

private lemma larger {n} {B : Opens (Cn n)} {K : Set (Cn n)}
    (hk : IsCompact K) (hs : K ⊆ B) :
    ∃ L : Set (Cn n), IsCompact L ∧ L ⊆ B ∧ K ⊆ interior L := by
  obtain ⟨δ,hδ,ht⟩ := hk.exists_cthickening_subset_open B.isOpen hs
  exact ⟨_,hk.cthickening,ht,subset_interior_iff_mem_nhdsSet.mpr
    (Metric.cthickening_mem_nhdsSet _ hδ)⟩

open Regularization in
theorem quasiContinuity_conditional (hc : Expected.capacityConvergence) :
    Expected.quasiContinuity := by
  intro n hn B D a R hR hB hD u hu K hk hs ε hε
  obtain ⟨L,hl,hLB,hKL⟩ := larger hk hs
  obtain ⟨ρ,hρ⟩ := Clip.kernel n
  let U := fun z => (u z : EReal)
  have hne : ∀ x ∈ D, ∃ y ∈ connectedComponentIn (D : Set _) x, U y ≠ ⊥ :=
    fun x hx => ⟨x,mem_connectedComponentIn hx,EReal.coe_ne_bot _⟩
  obtain ⟨d,hd,hpos,hlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have ht : Tendsto d atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim,Eventually.of_forall hpos⟩
  obtain ⟨N,hN⟩ := (ht.eventually (small D.isOpen (Radial.compact a hR.le) hD)).exists
  let V : Opens (Cn n) := ⟨(D : Set _) ∩ smoothingRegion D (d N),
    D.isOpen.inter (region_open D.isOpen (hpos N))⟩
  have hV : euclideanClosedBall a R ⊆ (V : Set (Cn n)) := subset_inter hD hN
  have hBV : (B : Set _) ⊆ (V : Set (Cn n)) := by
    rw [hB]
    exact fun z hz => hV (show euclideanDist z a ≤ R from le_of_lt hz)
  have sub (j : ℕ) : (V : Set (Cn n)) ⊆ smoothingRegion D (d (j+N)) := by
    intro z hz
    obtain ⟨r,hr,hr'⟩ := hz.2
    exact ⟨r,(hd.antitone (Nat.le_add_left N j)).trans_lt hr,hr'⟩
  let f := fun j => conv U ρ (d (j+N))
  have smooth (j) : ContinuousOn (f j) V :=
    (psh hu.1 hne hρ (hpos (j+N))).1.continuousOn.mono (sub j)
  have dec : DecreasingPSH V (f,u) := by
    refine ⟨fun j => Clip.restrict (psh hu.1 hne hρ (hpos (j+N))).2 V.isOpen (sub j),
      ⟨Clip.restrict hu.1 V.isOpen inter_subset_left,
       fun A ha h => hu.2 A ha (h.trans inter_subset_left)⟩,?_⟩
    intro z hz
    refine ⟨fun i j hij => (compare hu.1 hne hρ (hpos (i+N)) (region_ball (sub i hz))).2
      _ (hpos (j+N)) (hd.antitone (Nat.add_le_add_right hij N)),?_⟩
    have H := ((regularization hu.1 hne).2 hρ |>.2.1 z hz.1).2.comp
      (ht.comp (tendsto_add_atTop_nat N))
    simpa [Function.comp_def,f,conv,U] using
      (EReal.tendsto_toReal (EReal.coe_ne_top _) (EReal.coe_ne_bot _)).comp H
  obtain ⟨δ,hδ,hsum⟩ := ENNReal.exists_pos_sum_of_countable'
    (ENNReal.ofReal_pos.mpr hε).ne' ℕ
  let hb : IsCapacityBall B := ⟨a,R,hR,hB⟩
  have pick (i : ℕ) : ∃ j : ℕ, ∃ G : Set (Cn n), ∃ ho : IsOpen G, ∃ hg : G ⊆ B,
      relativeCapacity hn B hb G ho.measurableSet hg < δ i ∧
      ∀ z ∈ K \ G, dist (f j z) (u z) ≤ d i := by
    obtain ⟨hm,H⟩ := hc hn B V a R hR hB hV (f,u) dec L hl hLB (d i) (hpos i)
    obtain ⟨j,hj⟩ := (H.eventually (gt_mem_nhds (hδ i))).exists
    let G := interior L ∩ {z | d i < f j z - u z}
    have ho : IsOpen G := by
      apply isOpen_iff_mem_nhds.mpr
      intro z hz
      have hv := hBV (hLB (interior_subset hz.1))
      obtain ⟨b,hb₁,hb₂⟩ := exists_between (show u z < f j z - d i by
        linarith [show d i < f j z - u z from hz.2])
      have h := hu.1.2.1.1 z hv.1 (b : EReal) (EReal.coe_lt_coe_iff.mpr hb₁)
      rw [nhdsWithin_eq_nhds.mpr (D.isOpen.mem_nhds hv.1)] at h
      filter_upwards [isOpen_interior.mem_nhds hz.1,h,
        ((smooth j).continuousAt (V.isOpen.mem_nhds hv)).tendsto.eventually
          (lt_mem_nhds (show b + d i < f j z by linarith))] with y hy h1 h2
      exact ⟨hy,show d i < f j y - u y by linarith [EReal.coe_lt_coe_iff.mp h1]⟩
    refine ⟨j,G,ho,inter_subset_left.trans (interior_subset.trans hLB),
      lt_of_le_of_lt (capacityMono_conditional hn B hb G _ ho.measurableSet (hm j)
        (fun _ h => ⟨interior_subset h.1,h.2⟩) (inter_subset_left.trans hLB)) hj,?_⟩
    intro z hz
    obtain ⟨ha,ht'⟩ := dec.2.2 z (hBV (hs hz.1))
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (ha.le_of_tendsto ht' j))]
    exact le_of_not_gt fun h => hz.2 ⟨hKL hz.1,h⟩
  choose j G ho hg hsmall hdist using pick
  refine ⟨⋃ i, G i,isOpen_iUnion ho,iUnion_subset hg,
    lt_of_le_of_lt ((capacitySubadditive_conditional hn B hb G
      (fun i => (ho i).measurableSet) hg).trans
      (ENNReal.tsum_le_tsum fun i => (hsmall i).le)) hsum,?_⟩
  have H : TendstoUniformlyOn (fun i => f (j i)) u atTop (K \ ⋃ i, G i) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro r hr
    filter_upwards [hlim.eventually (gt_mem_nhds hr)] with i hi z hz
    rw [dist_comm]
    exact (hdist i z ⟨hz.1,fun h => hz.2 (mem_iUnion.mpr ⟨i,h⟩)⟩).trans_lt hi
  apply H.continuousOn
  apply Eventually.frequently
  exact Eventually.of_forall fun i =>
    (smooth (j i)).mono (sdiff_subset.trans (hs.trans hBV))

namespace CapacityBounds
open Finset StrongCone FormCalculus CoefficientMass
variable {n m : ℕ} {Ω : Opens (Cn n)}

private def phaseFactor : ℕ → ℂ
  | 0 => 1
  | k+1 => Complex.I * (-1)^k * phaseFactor k

private lemma phase_ne (k : ℕ) : phaseFactor k ≠ 0 := by
  induction k with
  | zero => simp [phaseFactor]
  | succ k ih => simp [phaseFactor,ih]

private lemma entry (i j : Fin n) (b : Form n) (S T : Idx n) :
    w (basisForm {i} {j}) b S T =
      if i ∈ S ∧ j ∈ T then
        (rankSign i S * (-1 : ℂ)^(S.erase i).card * rankSign j T) *
          b (S.erase i) (T.erase j) else 0 := by
  change formWedge _ _ _ _ = _
  simp [formWedge,wedgeWith,basisForm,ite_and,formInversions,
    sdiff_singleton_eq_erase,pow_add,rankSign,filter_erase,erase_eq_of_notMem]

-- Each elementary product has an outer product of coefficients up to a common phase.
private lemma gram (a : Fin m → Cn n) :
    ∃ f : Idx n → ℂ, ∀ S T : Idx n, S.card = m → T.card = m →
      elementaryProduct a S T = phaseFactor m * f S * conj (f T) := by
  induction m with
  | zero =>
    refine ⟨fun _ => 1,fun S T h g => ?_⟩
    simp [elementaryProduct,wedgeProduct,unitForm,basisForm,phaseFactor,
      card_eq_zero.mp h, card_eq_zero.mp g]
  | succ m ih =>
    obtain ⟨f,hf⟩ := ih (fun i => a i.succ)
    let F := fun S : Idx n => ∑ i ∈ S, a 0 i * rankSign i S * f (S.erase i)
    refine ⟨F,fun S T h g => ?_⟩
    have eq : elementaryProduct a =
        w (positivePair (a 0)) (elementaryProduct (fun i => a i.succ)) := by
      simp [elementaryProduct,wedgeProduct,List.ofFn_succ];rfl
    rw [eq,positivePair]
    change w (Complex.I • w _ _) _ _ _ = _
    simp only [map_smul,map_sum,LinearMap.smul_apply,LinearMap.sum_apply,cross,
      Finset.sum_apply,Pi.smul_apply,smul_eq_mul,entry,F,map_mul,mul_sum,sum_mul]
    rw [← sum_subset (subset_univ T) (by
      intro j _ hj
      simp [hj])]
    apply sum_congr rfl
    intro j hj
    rw [← sum_subset (subset_univ S) (by
      intro i _ hi
      simp [hi])]
    apply sum_congr rfl
    intro i hi
    have hS : (S.erase i).card = m := by rw [card_erase_of_mem hi,h]; omega
    have hT : (T.erase j).card = m := by rw [card_erase_of_mem hj,g]; omega
    rw [ite_eq_left ⟨hi,hj⟩,hS,hf _ _ hS hT,phaseFactor]
    simp only [rankSign,map_pow,map_neg,map_one]
    ring

private lemma diagonal {b : Form n} (hb : StronglyPositive n b) :
    ∃ r : ℝ, 0 ≤ r ∧ (phaseFactor n)⁻¹ * b univ univ = (r : ℂ) := by
  obtain ⟨k,c,a,hc,rfl⟩ := hb
  choose f hf using fun i => gram (a i)
  refine ⟨∑ i, c i * Complex.normSq (f i univ),
    sum_nonneg fun i _ => mul_nonneg (hc i) (Complex.normSq_nonneg _),?_⟩
  simp only [Finset.sum_apply,mul_sum,Complex.ofReal_sum,Complex.ofReal_mul,Pi.smul_apply,
    smul_eq_mul]
  apply sum_congr rfl
  intro i _
  rw [hf i _ _ (by simp) (by simp),← Complex.mul_conj]
  field_simp [phase_ne]

private def D (Ω : Opens (Cn n)) : ScalarDistribution Ω ℂ :=
  regularDistribution Ω (fun _ => (1 : ℂ))
    (by unfold lebesgueVolume; exact locallyIntegrableOn_const _)

private lemma D_apply (f : SmoothTest Ω ℂ) :
    D Ω f = ∫ x, f x ∂lebesgueVolume n := by
  unfold D regularDistribution
  rw [TestFunction.integralAgainstBilinCLM_eq_integral
    (show LocallyIntegrableOn (fun _ => (1 : ℂ)) Ω (lebesgueVolume n) by
      unfold lebesgueVolume; exact locallyIntegrableOn_const _)]
  simp

private def normalized (Ω : Opens (Cn n)) : Current Ω :=
  (phaseFactor n)⁻¹ • (D Ω).comp
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Idx n => SmoothTest Ω ℂ) univ).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Idx n => Idx n → SmoothTest Ω ℂ) univ))

private lemma norm_apply (φ : TestForm Ω) :
    normalized Ω φ = (phaseFactor n)⁻¹ * D Ω (φ univ univ) := rfl

private lemma positive (Ω : Opens (Cn n)) : PositiveCurrent 0 (normalized Ω) := by
  refine ⟨⟨Nat.zero_le _,Nat.zero_le _,fun φ => ?_⟩,fun φ h => ?_⟩
  · simp [norm_apply,typePart]
  rw [Nat.sub_zero] at h
  let g := fun z => (phaseFactor n)⁻¹ * φ univ univ z
  have H (z) : ∃ r : ℝ, 0 ≤ r ∧ g z = (r : ℂ) := by
    by_cases hz : z ∈ Ω
    · exact diagonal (h.2 z hz)
    · refine ⟨0,le_rfl,?_⟩
      simp [g,Recursive.outside (φ := φ) (fun e => hz (Recursive.supportSub φ e))]
  have hi : Integrable g (lebesgueVolume n) := by
    unfold lebesgueVolume
    exact ((φ univ univ).contDiff.continuous.integrable_of_hasCompactSupport
      (φ univ univ).hasCompactSupport).const_mul _
  rw [norm_apply,D_apply,← integral_const_mul]
  change RCLike.im (∫ z, g z ∂lebesgueVolume n) = 0 ∧
    0 ≤ RCLike.re (∫ z, g z ∂lebesgueVolume n)
  rw [← integral_im hi,← integral_re hi]
  constructor
  · convert integral_zero (Cn n) ℝ (μ := lebesgueVolume n) using 1
    apply integral_congr_ae
    filter_upwards with z
    obtain ⟨r,_,hr⟩ := H z
    simp [hr]
  · apply integral_nonneg
    intro z
    obtain ⟨r,hp,hr⟩ := H z
    simpa [hr] using hp

private lemma zeroDerivative (v : Cn n) (f : SmoothTest Ω ℂ) :
    D Ω (TestFunction.lineDerivCLM ℂ v f) = 0 := by
  rw [D_apply,lebesgueVolume]
  have hd := f.contDiff.differentiable (by simp)
  have eq : ⇑(TestFunction.lineDerivCLM ℂ v f : SmoothTest Ω ℂ) = fun x => fderiv ℝ f x v := by
    funext x
    rw [Distributions.testDeriv_apply,(hd x).lineDeriv_eq_fderiv]
  let g : SmoothTest Ω ℂ := TestFunction.lineDerivCLM ℂ v f
  have hi : Integrable g volume :=
    g.contDiff.continuous.integrable_of_hasCompactSupport g.hasCompactSupport
  rw [eq] at hi ⊢
  simpa using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ => (1 : ℂ)) (g := ⇑f) (v := v)
    (by simp) (by simpa using hi)
    (by simpa using (show Integrable (⇑f) volume from f.contDiff.continuous.integrable_of_hasCompactSupport f.hasCompactSupport))
    (fun _ _ => differentiableAt_const _) (fun x _ => hd x)

private lemma closed (Ω : Opens (Cn n)) : ClosedCurrent (normalized Ω) := by
  intro φ
  rw [← Recursive.splitD,norm_apply]
  simp [testD,formDerivative,leftWedge,wedgeWith,Finset.sum_apply,testX,testY,zeroDerivative]

-- For a mass bound we only need a fixed scalar, so the frame determinant can remain unevaluated.
private lemma scalar (Ω : Opens (Cn n)) :
    unitCurrent Ω = ((frameMat n).det * phaseFactor n) • normalized Ω := by
  apply ContinuousLinearMap.ext
  intro φ
  have eq (z : Cn n) : (topEvaluation φ) z = topEvaluation (testAt φ z) := by
    let ev : SmoothTest Ω ℂ →ₗ[ℂ] ℂ := ⟨⟨fun f => f z,fun _ _ => rfl⟩,fun _ _ => rfl⟩
    change ev (topEvaluation φ) = _
    unfold topEvaluation evalForm
    simp only [map_sum]
    apply sum_congr rfl
    intro I _
    apply sum_congr rfl
    intro J _
    split <;> rfl
  change Capacity.unitCurrent Ω φ = _ * normalized Ω φ
  rw [Capacity.unitCurrent_apply,norm_apply,D_apply]
  simp_rw [eq,topEval,testAt]
  rw [integral_const_mul,← mul_assoc,mul_assoc _ (phaseFactor n),
    mul_inv_cancel₀ (phase_ne n),mul_one]

private lemma scaleProduct {c : ℂ} {T S R : Current Ω} {us : List (Cn n → ℝ)}
    (hu : ∀ u ∈ us, BoundedPSH Ω u)
    (hS : RecursiveProduct (c • T) us S) (hR : RecursiveProduct T us R) : S = c • R := by
  induction us generalizing S R with
  | nil =>
    rw [RecursiveProduct] at hS hR
    rw [hS,hR]
  | cons u us ih =>
    rw [RecursiveProduct] at hS hR
    obtain ⟨A,M,hA,hM,hS⟩ := hS
    obtain ⟨B,N,hB,hN,hR⟩ := hR
    have e := ih (fun v hv => hu v (List.mem_cons_of_mem _ hv)) hA hB
    subst A
    have he (ψ : TestForm Ω) : M ψ = c * N ψ := by
      obtain ⟨g,hg,-⟩ := Recursive.approx (Recursive.compactSupport ψ)
        (Recursive.supportSub ψ) (hu u (by simp))
      exact tendsto_nhds_unique (hM.2 ψ g hg) ((hN.2 ψ g hg).const_mul c)
    apply ContinuousLinearMap.ext
    intro φ
    change S φ = c * R φ
    rw [hS,hR,currentDDcAction,currentDDcAction,he]

private lemma traceScale {p} {S : Current Ω} {c : ℂ} {μ ν : Measure (Cn n)}
    (hμ : IsTraceMeasure p (c • S) μ) (hν : IsTraceMeasure p S ν)
    {K L : Set (Cn n)} (hk : IsCompact K) (hl : IsCompact L)
    (hs : L ⊆ Ω) (he : K ⊆ interior L) : μ.real K ≤ ‖c‖ * ν.real L := by
  -- Restrict the bound to the fixed compact support by a cutoff inside L.
  let V : Opens (Cn n) := ⟨interior L,isOpen_interior⟩
  obtain ⟨f,hf,ef⟩ := PositiveMeasure.cutoff (U := V) hk he
  have hv : V ≤ Ω := Set.Subset.trans interior_subset hs
  let g := liftReal (D04.extend hv f)
  refine (D04.lower hμ hk.measurableSet
    (hμ.1.2 K hk (he.trans (interior_subset.trans hs))).1 (D04.extend hv f)
    (fun z => (hf z).1) ef).trans ?_
  change ‖c * traceAction p S g‖ ≤ _
  rw [norm_mul,hν.2]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hz : ∀ z, z ∉ L → g z = 0 := by
    intro z h
    have e : f z = 0 := by
      by_contra hn
      exact h (interior_subset (f.tsupport_subset (subset_tsupport f hn)))
    change (f z : ℂ) = 0
    simp [e]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  simpa only [one_mul] using norm_setIntegral_le_of_norm_le_const
    (f := ⇑g) (C := 1) (hν.1.2 L hl hs).1 (fun z _ => by
      change ‖(f z : ℂ)‖ ≤ 1
      simpa [abs_of_nonneg (hf z).1] using (hf z).2)

end CapacityBounds

open CapacityBounds CoefficientMass in
theorem capacityFinite_conditional : Expected.capacityFinite := by
  intro n hn B hb K hk hs
  obtain ⟨L,hl,hlb,hkl⟩ := larger hk hs
  obtain ⟨M,hm,hmb,hlm⟩ := larger hl hlb
  have hp := positive B
  have hc := closed B
  obtain ⟨τ,hτ⟩ := existsTrace hn hp
  obtain ⟨C,hC,_,H⟩ := D04.mass hn (Ω := B) 0 n (by simp) L M
    hl.measurableSet hm hmb (by rwa [hl.isClosed.closure_eq])
  let c := (frameMat n).det * phaseFactor n
  refine lt_of_le_of_lt (b := ENNReal.ofReal (‖c‖ * (C * τ.real M))) ?_ ENNReal.ofReal_lt_top
  unfold relativeCapacity
  refine iSup_le fun v => iSup_le fun hv => iSup_le fun μ => iSup_le fun hμ => ?_
  obtain ⟨_,hu,S,hS,htrace⟩ := hμ
  let us := List.replicate n v
  have len : us.length = n := List.length_replicate
  have hpsh : ∀ u ∈ us, BoundedPSH B u := by
    intro u h
    have e := (List.mem_replicate.mp h).2
    exact e.symm ▸ hu
  obtain ⟨⟨R,hR,_⟩,pos⟩ := Recursive.recursiveExists hn hp hc us (by simp [len]) hpsh
  rw [scalar] at hS
  have e : S = c • R := scaleProduct hpsh hS hR
  rw [e] at htrace
  obtain ⟨ν,hν⟩ := existsTrace hn (pos R hR).1
  rw [len] at hν
  have bound := H hp hc us len hpsh hR τ ν hτ hν
  rw [Nat.zero_add] at hν
  have hbnd : compactSup M v ≤ 1 := by
    apply Real.sSup_le
    · rintro _ ⟨x,hx,rfl⟩
      change |v x| ≤ 1
      rw [abs_of_nonneg (hv x (hmb hx)).1]
      exact (hv x (hmb hx)).2
    · exact zero_le_one
  have hprod : (us.map (compactSup M)).prod ≤ 1 := by
    rw [show us = List.replicate n v from rfl,List.map_replicate,List.prod_replicate]
    exact pow_le_one₀ D04.supNonneg hbnd
  rw [← ofReal_measureReal (htrace.1.2 K hk hs).1.ne]
  apply ENNReal.ofReal_le_ofReal
  refine (traceScale htrace hν hk hl hlb hkl).trans
    (mul_le_mul_of_nonneg_left (bound.trans ?_) (norm_nonneg c))
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hC.le hprod) measureReal_nonneg

end FourVolumes.AN05

theorem _root_.«FourVolumes».«AN05».«capacityFinite» : _root_.«FourVolumes».«AN05».«Expected».«capacityFinite» :=
  @_root_.«FourVolumes».«AN05».«capacityFinite_conditional»
theorem _root_.«FourVolumes».«AN05».«capacityMono» : _root_.«FourVolumes».«AN05».«Expected».«capacityMono» :=
  @_root_.«FourVolumes».«AN05».«capacityMono_conditional»
theorem _root_.«FourVolumes».«AN05».«capacitySubadditive» : _root_.«FourVolumes».«AN05».«Expected».«capacitySubadditive» :=
  @_root_.«FourVolumes».«AN05».«capacitySubadditive_conditional»
theorem _root_.«FourVolumes».«AN05».«localCapacityConvergence» : _root_.«FourVolumes».«AN05».«Expected».«localCapacityConvergence» :=
  @_root_.«FourVolumes».«AN05».«localCapacityConvergence_conditional» (@_root_.«FourVolumes».«AN05».«capacityConvergence»)
theorem _root_.«FourVolumes».«AN05».«quasiContinuity» : _root_.«FourVolumes».«AN05».«Expected».«quasiContinuity» :=
  @_root_.«FourVolumes».«AN05».«quasiContinuity_conditional» (@_root_.«FourVolumes».«AN05».«capacityConvergence»)
