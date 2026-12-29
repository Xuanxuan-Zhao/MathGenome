import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.GraphL2
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.LocalMapping
import Mathlib.Analysis.Normed.Operator.Extend
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C05_06
noncomputable section
open MeasureTheory TopologicalSpace Filter Topology
open P102.U4 (testToSchwartz coefficientTestProduct)
namespace JointExpansions.AN19.GraphL2
open SobolevCore ProperAction
open private pair_ext pair_apply from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction
set_option maxHeartbeats 1200000
variable {n r : ℕ} {X Y : Opens (E n)}
private abbrev Global (n : ℕ) := TestSpace (⊤ : Opens (E n))
private def whole (u : TestSpace X) : Global n :=
  ⟨u,u.contDiff,u.hasCompactSupport,Set.subset_univ _⟩
private def bar (u : TestSpace X) : TestSpace X :=
  ⟨fun x => starRingEnd ℂ (u x),Complex.conjCLE.contDiff.comp u.contDiff,
    u.hasCompactSupport.comp_left (map_zero _),
    (tsupport_comp_subset (map_zero (starRingEnd ℂ)) u).trans u.tsupport_subset⟩
private def cut (χ : TestSpace X) : Global n →ₗ[ℂ] TestSpace X where
  toFun u := coefficientTestProduct ⟨u,u.contDiff.contDiffOn⟩ χ
  map_add' u v := by ext x; exact add_mul (u x) (v x) (χ x)
  map_smul' c u := by ext x; exact mul_assoc c (u x) (χ x)
private def embed (X : Opens (E n)) : TestSpace X →ₗ[ℂ] Hilbert n where
  toFun u := (testToSchwartz n ℂ (whole u)).toLp 2 volume
  map_add' u v := by
    change (SchwartzMap.toLpCLM ℂ ℂ 2 volume) (testToSchwartz n ℂ (whole u + whole v)) = _
    rw [map_add,map_add]; rfl
  map_smul' c u := by
    change (SchwartzMap.toLpCLM ℂ ℂ 2 volume) (testToSchwartz n ℂ (c • whole u)) = _
    rw [map_smul,map_smul]; rfl
private lemma ae_embed (u : TestSpace X) : ⇑(embed X u) =ᵐ[volume] ⇑u :=
  (testToSchwartz n ℂ (whole u)).coeFn_toLp 2 volume

private lemma dense : DenseRange (embed (⊤ : Opens (E n))) := by
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure (E n))) :=
    SchwartzMap.denseRange_toLpCLM (by norm_num)
  exact hd.comp (P102.U4.testToSchwartz_denseRange n ℂ)
    (SchwartzMap.toLpCLM ℝ ℂ 2 volume).continuous

private lemma opBound {a : Sym n} (ha : IsSymbol Set.univ 0 a)
    {S : Set (E n)} (hc : IsCompact S) (hs : ∀ x ∉ S, ∀ ξ, a (x,ξ) = 0) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ u : Global n, ∃ v : Global n, ⇑v = Op a u ∧
      ‖embed ⊤ v‖ ≤ D * ‖embed ⊤ u‖ := by
  obtain ⟨N,C,hC,H⟩ := WeightedMapping.mapping n 0 0 S hc
  obtain ⟨B,hB,b⟩ := C01_02.finite_bounds (ha.2.2 _ (Set.subset_univ _) hc) N
  have H0 := H 0 a ha (fun x ξ hx => hs x (by simpa using hx) ξ)
  rw [sub_zero (0 : ℝ)] at H0
  simp only [sub_zero] at H0
  obtain ⟨T,_,_,bound,act⟩ := H0
  obtain ⟨L,hL,_⟩ := FourierScale.plancherel n
  obtain ⟨e,he⟩ := SobolevCore.core n
  obtain ⟨_,_,rep,normeq,_⟩ := he 0
  have normTest (u : Global n) (z : SobolevSpace n 0)
      (hz : ∀ ψ : SchwartzTests n, z.val ψ = testPairing u ψ) :
      sobolevNorm z = factor n * ‖L (embed ⊤ u)‖ := by
    let f := testToSchwartz n ℂ u
    obtain ⟨v,hv,hf⟩ := SobolevDensity.inclusion n 0 f
    have eq : v = z.val := by ext ψ; exact (hv ψ).trans (hz ψ).symm
    rw [eq,TemperedTransform.forward_apply] at hf
    have h : (e 0).symm z = factor n • L (embed ⊤ u) := by
      apply Lp.ext
      refine (rep z _ hf).trans ?_
      filter_upwards [(hL f (f.memLp 2 volume) f.integrable).1,
        Lp.coeFn_smul (factor n) (L (embed ⊤ u))] with x hx hy
      rw [hy,Pi.smul_apply]
      change L (embed ⊤ u) x = fourier f x at hx
      simp [hx,sobolevWeight]
    rw [normeq,h,norm_smul,Real.norm_of_nonneg (show 0 ≤ factor n by unfold factor; positivity)]
  refine ⟨‖L.symm.toContinuousLinearMap‖ * (C*B) * ‖L.toContinuousLinearMap‖,by positivity,fun u => ?_⟩
  have sub : tsupport (Op a u) ⊆ S := by
    apply closure_minimal _ hc.isClosed
    intro x hx
    by_contra h
    apply hx
    simp [Op,inverseFourier,hs x h]
  let v : Global n := ⟨_,smooth_op ha u,hc.of_isClosed_subset (isClosed_tsupport _) sub,
    Set.subset_univ _⟩
  refine ⟨v,rfl,?_⟩
  obtain ⟨t,ht,hr⟩ := SobolevDensity.inclusion n 0 (testToSchwartz n ℂ u)
  let z : SobolevSpace n 0 := ⟨t,_,hr⟩
  have h := bound B hB b z
  rw [normTest v (T z) (fun ψ => (act u z ht ψ).2),normTest u z ht,mul_left_comm] at h
  have h' := le_of_mul_le_mul_left h (show 0 < factor n by unfold factor; positivity)
  rw [mul_assoc,mul_assoc]
  apply le_trans (show ‖embed ⊤ v‖ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖L (embed ⊤ v)‖ by
    simpa using L.symm.toContinuousLinearMap.le_opNorm (L (embed ⊤ v)))
  exact mul_le_mul_of_nonneg_left (h'.trans (mul_le_mul_of_nonneg_left
    (L.toContinuousLinearMap.le_opNorm _) (mul_nonneg hC hB))) (norm_nonneg _)

private lemma inner_embed (u v : TestSpace X) :
    inner ℂ (embed X u) (embed X v) = testPairing v (bar u) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ae_embed u,ae_embed v] with x hx hy
  rw [hx,hy]
  exact RCLike.inner_apply _ _

private lemma estimate {K : Kernel X} (hk : IsPsi 0 K) (T : FioLimits.Op Y X)
    (ht : ∀ u v w : TestSpace X, (∀ x, w x = star (v x)) →
      kernelAction K u w = ∫ y, star (T v y) * T u y) (χ : TestSpace X) :
    ∃ M : ℝ, ∀ u : Global n, ‖embed Y (T (cut χ u))‖ ≤ M * ‖embed ⊤ u‖ := by
  obtain ⟨p,L,hp,hL,e⟩ := local_rectangle hk (bar χ) χ
  obtain ⟨a,ha,hs,act⟩ := localized_amplitude hp hL (bar χ) χ
  obtain ⟨D,hD,b⟩ := opBound ha (bar χ).hasCompactSupport hs
  refine ⟨Real.sqrt D,fun u => ?_⟩
  obtain ⟨v,hv,hb⟩ := b u
  let t := T (cut χ u)
  have eq : inner ℂ (embed Y t) (embed Y t) = inner ℂ (embed ⊤ u) (embed ⊤ v) := by
    rw [inner_embed,inner_embed,hv,← act u (bar u),← (e u (bar u)).1]
    have hc : ∀ x, cut (bar χ) (bar u) x = star (cut χ u x) := by
      intro x
      change star (u x) * star (χ x) = star (u x * χ x)
      rw [star_mul,mul_comm]
    change _ = kernelAction K (cut χ u) (cut (bar χ) (bar u))
    rw [ht _ (cut χ u) _ hc]
    exact integral_congr_ae (.of_forall fun x => mul_comm (t x) (star (t x)))
  have h := congrArg norm eq
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _)] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hD]
  change ‖embed Y t‖ ^ 2 ≤ _
  rw [h]
  apply (norm_inner_le_norm _ _).trans
  exact (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_eq (by ring)

private lemma phase_cut {N : ℕ} (P : FioLimits.Patch Y X N)
    (χ : TestSpace X) (hχ : ∀ q ∈ tsupport P.a, χ q.1.2 = 1)
    (u : TestSpace X) (v : TestSpace Y) :
    phaseAction P.K (cut χ (whole u)) v = phaseAction P.K u v := by
  let b : ContDiffBump (0 : E N) := ⟨1,2,one_pos,one_lt_two⟩
  let ρ := fun x => (b x : ℂ)
  have hc : FrequencyCutoff ρ := by
    refine ⟨Complex.ofRealCLM.contDiff.comp b.contDiff,
      b.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp),?_⟩
    filter_upwards [b.eventuallyEq_one] with x hx
    simp [ρ,show b x = 1 from hx]
  have lim := P.rep.2.2.2.2 ρ hc
  apply tendsto_nhds_unique (lim (productTest v (cut χ (whole u))))
  apply (lim (productTest v u)).congr'
  filter_upwards with ε
  apply integral_congr_ae
  filter_upwards with z
  by_cases h : χ z.2 = 1
  · congr 1
    change v z.1 * u z.2 = v z.1 * (u z.2 * χ z.2)
    rw [h,mul_one]
  · have hz (t : E N) : P.a (z,t) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun he => h (hχ (z,t) he))
    simp [phaseCutoffKernel,hz]

private lemma commonCut (F : Bolker.Family Y X r) (T : FioLimits.Op Y X)
    (h : ∀ u v, FioLimits.pair v (T u) = ∑ j, phaseAction (F.P j).K u v) :
    ∃ χ : TestSpace X, ∀ u : TestSpace X, T (cut χ (whole u)) = T u := by
  have supp (j : Fin r) : ∃ S : Set (E n), IsCompact S ∧ S ⊆ X ∧
      ∀ q ∈ tsupport (F.P j).a, q.1.2 ∈ S := by
    obtain ⟨_,S,_,_,hc,hs,he⟩ := (F.P j).properSupport
    exact ⟨S,hc,hs,fun _ hq => (he hq).1.2⟩
  choose S hc hs he using supp
  obtain ⟨χ,hχ⟩ := compact_cutoff (isCompact_iUnion hc) (Set.iUnion_subset hs)
  refine ⟨χ,fun u => ?_⟩
  apply pair_ext
  intro v
  rw [pair_apply,pair_apply]
  have eq : FioLimits.pair v (T (cut χ (whole u))) = FioLimits.pair v (T u) := by
    rw [h,h]
    exact Finset.sum_congr rfl fun j _ => phase_cut (F.P j) χ
      (fun q hq => (hχ _ (Set.mem_iUnion.mpr ⟨j,he j q hq⟩)).self_of_nhds) u v
  have comm (w : TestSpace Y) : testPairing w v = FioLimits.pair v w :=
    integral_congr_ae (.of_forall fun x => mul_comm (w x) (v x))
  rw [comm,comm,eq]

theorem bounded_conditional (normal : Bolker.Expected.normal) : Expected.bounded := by
  intro n r X Y F C h
  obtain ⟨K,⟨T,hT⟩,hk,_⟩ := normal F C 0 h
  have hp : IsPsi 0 K := by simpa using hk.1
  obtain ⟨χ,hχ⟩ := commonCut F T (fun u => (hT u).1)
  let f := (embed Y).comp (T.comp (cut χ))
  have b : ∃ M : ℝ, ∀ u, ‖f u‖ ≤ M * ‖embed ⊤ u‖ :=
    estimate hp T (fun u => (hT u).2) χ
  refine ⟨T,f.extendOfNorm (embed ⊤),fun u => ⟨(hT u).1,fun g hg => ?_⟩⟩
  have eq : g = embed ⊤ (whole u) := Lp.ext (hg.trans (ae_embed (whole u)).symm)
  rw [eq,LinearMap.extendOfNorm_eq dense b]
  change ⇑(embed Y (T (cut χ (whole u)))) =ᵐ[volume] _
  rw [hχ]
  exact ae_embed _

end JointExpansions.AN19.GraphL2

theorem _root_.«JointExpansions».«AN19».«GraphL2».«bounded» : _root_.«JointExpansions».«AN19».«GraphL2».«Expected».«bounded» :=
  @_root_.«JointExpansions».«AN19».«GraphL2».«bounded_conditional» (@_root_.«JointExpansions».«AN19».«Bolker».«normal»)
