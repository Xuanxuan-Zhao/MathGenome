import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.TrivialDetects
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C04.GroupCstar
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.Reiter
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.CStarAlgebra.Spectrum

noncomputable section
namespace IndexGeometry.AN10.TrivialDetects
open MeasureTheory Haar Amenability C04.GroupCstar
open Amenability.Spec (ccToLp)
open scoped Topology ComplexOrder
universe u v
local instance {G : Type u} [TopologicalSpace G] : MeasurableSpace G := borel G
local instance {G : Type u} [TopologicalSpace G] : BorelSpace G := ⟨rfl⟩
open private translated mass from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.Reiter
open private left from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.MeanApproximation

/-- Near attainment for the sum forces every summand to nearly attain its bound. -/
private lemma simultaneous {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) (U : I → H ≃ₗᵢ[ℂ] H) (T : I → H →L[ℂ] H)
    (hA : ‖A‖ ≤ 1) (hT : ∀ s x, T s x = U s (A x) + A x)
    (S : Finset I) (hn : 1 + ∑ _s ∈ S, (2 : ℝ) ≤ ‖A + ∑ s ∈ S, T s‖)
    (η : ℝ) (hp : 0 < η) (hl : η < 1) :
    ∃ x : H, ‖x‖ = 1 ∧ 1 - η < ‖A x‖ ^ 2 ∧ ∀ s ∈ S, ‖U s (A x) - A x‖ ^ 2 < η := by
  let c := 1 + ∑ _s ∈ S, (2 : ℝ)
  have hc : 1 ≤ c := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by norm_num)
  obtain ⟨x,hx,hm⟩ : ∃ x : H, ‖x‖ = 1 ∧ c - η/4 < ‖(A + ∑ s ∈ S, T s) x‖ := by
    by_contra! h
    have h' := ContinuousLinearMap.opNorm_le_of_unit_norm (f := A + ∑ s ∈ S, T s)
      (show 0 ≤ c - η/4 by linarith) h
    change c ≤ _ at hn
    linarith
  have ha : ‖A x‖ ≤ 1 := by simpa [hx] using A.le_of_opNorm_le hA x
  have ht (s : I) : ‖T s x‖ ≤ 2 := by
    rw [hT]
    refine (norm_add_le _ _).trans ?_
    rw [(U s).norm_map]
    linarith
  rw [add_apply, sum_apply] at hm
  have hd := hm.trans_le ((norm_add_le _ _).trans
    (add_le_add le_rfl (norm_sum_le S (fun s => T s x))))
  have gap : (1 - ‖A x‖) + ∑ s ∈ S, (2 - ‖T s x‖) < η/4 := by
    rw [Finset.sum_sub_distrib]
    unfold c at hd
    linarith
  have nn : ∀ s ∈ S, 0 ≤ 2 - ‖T s x‖ := fun s _ => sub_nonneg.mpr (ht s)
  refine ⟨x,hx,?_,?_⟩
  · nlinarith [Finset.sum_nonneg nn, sq_nonneg (1 - ‖A x‖)]
  intro s hs
  have low : 2 - ‖T s x‖ < η/4 := by
    linarith [Finset.single_le_sum nn hs]
  rw [hT] at low
  have e := parallelogram_law_with_norm ℂ (U s (A x)) (A x)
  rw [(U s).norm_map] at e
  nlinarith [sq_nonneg (2 - ‖U s (A x) + A x‖), norm_nonneg (A x)]

variable {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ : Measure G) (hμ : LeftHaar μ)

private lemma approximate (x : ScalarLp μ 2) (hx : ‖x‖ = 1) (δ : ℝ) (hd : 0 < δ) :
    ∃ f : Cc G, ‖ccToLp μ hμ 2 f‖ = 1 ∧ ‖ccToLp μ hμ 2 f - x‖ < δ := by
  let N := fun y : ScalarLp μ 2 => (↑‖y‖ : ℂ)⁻¹ • y
  have hn : ContinuousAt N x := by
    unfold N
    exact ((Complex.continuous_ofReal.comp continuous_norm).continuousAt.inv₀
      (by simp [hx])).smul continuousAt_id
  have hn' : N x = x := by simp [N,hx]
  obtain ⟨r,hr,h⟩ := Metric.continuousAt_iff.mp hn δ hd
  obtain ⟨y,⟨f,hf⟩,hy⟩ := Metric.mem_closure_iff.mp
    (HaarIntegration.scalarDense μ hμ 2 (by simp) x) (min r 1) (by positivity)
  rw [dist_comm] at hy
  have ny : ‖y‖ ≠ 0 := by
    intro e
    rw [norm_eq_zero.mp e,dist_zero_left,hx] at hy
    exact (lt_min_iff.mp hy).2.false
  have eq : ccToLp μ hμ 2 ((↑‖y‖ : ℂ)⁻¹ • f) = N y := by
    apply Lp.ext
    refine (ccToLp_ae μ hμ 2 _).trans (Filter.EventuallyEq.symm ?_)
    exact (Lp.coeFn_smul _ y).trans (hf.fun_comp (fun z => (↑‖y‖ : ℂ)⁻¹ • z))
  refine ⟨(↑‖y‖ : ℂ)⁻¹ • f, ?_, ?_⟩ <;> rw [eq]
  · simp [N,norm_smul,inv_mul_cancel₀ ny]
  · have ht := h (lt_min_iff.mp hy).1
    rwa [hn',dist_eq_norm] at ht

omit [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] in
private lemma compactBound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : G → H ≃ₗᵢ[ℂ] H) (A : G → H →L[ℂ] H) (B : H →L[ℂ] H)
    (ha : ∀ s x, U s (B x) = A s x)
    (K : Set G) (S : Finset G) (δ η : ℝ) (hd : 0 < δ) (hp : 0 < η) (hl : η < 1)
    (net : ∀ s ∈ K, ∃ t ∈ S, ‖A s - A t‖ ≤ δ)
    (x : H) (hx : ‖x‖ = 1) (hb : 1 - η < ‖B x‖ ^ 2)
    (hs : ∀ s ∈ S, ‖U s (B x) - B x‖ ^ 2 < η) :
    let y := (↑‖B x‖ : ℂ)⁻¹ • B x
    ‖y‖ = 1 ∧ ∀ s ∈ K, ‖U s y - y‖ ≤ (Real.sqrt η + δ) / Real.sqrt (1-η) := by
  have lo : Real.sqrt (1-η) ≤ ‖B x‖ := (Real.sqrt_le_iff.mpr ⟨norm_nonneg _,hb.le⟩)
  have pos : 0 < Real.sqrt (1-η) := by positivity
  constructor
  · simp [norm_smul,inv_mul_cancel₀ (pos.trans_le lo).ne']
  intro s hsk
  obtain ⟨t,ht,he⟩ := net s hsk
  have d : ‖U s (B x) - U t (B x)‖ ≤ δ := by
    rw [ha,ha,← sub_apply]
    simpa [hx] using (A s - A t).le_of_opNorm_le he x
  rw [map_smul,← smul_sub,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_norm,inv_mul_eq_div]
  refine div_le_div₀ (by positivity) ?_ pos lo
  rw [add_comm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (U t (B x)) _).trans
    (add_le_add d (Real.le_sqrt_of_sq_le (hs t ht).le))

set_option maxHeartbeats 1800000 in
theorem almostInvariant : Spec.almostInvariant.{u,v} := by
  classical
  intro G _ _ _ _ _ μ hμ m j L B _ b red χ hχ K hK ε he
  let U := leftRegular μ hμ
  obtain ⟨R,hr,_,tr,_,_,bound,_⟩ := IntegrateUnitary.integrate μ hμ L.i L.c L.a m j
    L.hd L.rep L.cv L.ad L.mi L.ji U (C04.convolution.1 μ hμ 2 (by simp)).2
  have lower (f : ScalarLp μ 1) : ‖χ (b.emb f)‖ ≤ ‖R f‖ := by
    obtain ⟨T,hT,hn⟩ := red f
    have eq : T = R f := ContinuousLinearMap.ext fun x => (hT x).trans (hr f x).2.symm
    rw [← eq,← hn]
    exact NonUnitalStarAlgHom.norm_apply_le χ _
  obtain ⟨w,hw⟩ := Translations.cutoffs μ hμ
  let V := OrderDual.toDual (⟨Set.univ,Filter.univ_mem⟩ : {s : Set G // s ∈ 𝓝 (1 : G)})
  let k := w V
  have hk : ∫ x, k x ∂μ = 1 := (hw V).2.2
  have hk' (x) : 0 ≤ k x := by
    obtain ⟨a,ha,e⟩ := (hw V).2.1 x
    exact e.symm ▸ Complex.zero_le_real.mpr ha
  let p := L.i k
  have eq : p = ccToLp μ hμ 1 k := Lp.ext ((L.rep k).trans (ccToLp_ae μ hμ 1 k).symm)
  have hp : ‖R p‖ ≤ 1 := (bound p).trans (by
    rw [eq,mass μ hμ k hk',hk,Complex.one_re])
  let F := fun s => leftTranslation μ hμ 1 s p
  have val (s : G) : χ (b.emb (F s)) = 1 := by
    have e : F s = L.i (left s k) := by
      unfold F
      rw [eq]
      exact Lp.ext ((translated μ hμ 1 s k).trans (L.rep (left s k)).symm)
    rw [e,hχ]
    exact ((HaarIntegration.changes μ hμ k).1 s⁻¹).trans hk
  let δ := min (ε/16) (1/4)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1/4 := min_le_right _ _
  have hdε : δ ≤ ε/16 := min_le_left _ _
  have hl : δ^2 < 1 := by nlinarith
  have hc : Continuous F := (C04.convolution.1 μ hμ 1 (by simp)).2 _
  let W := fun t => F ⁻¹' Metric.ball (F t) δ
  obtain ⟨S,hS⟩ := hK.elim_finite_subcover W (fun _ => Metric.isOpen_ball.preimage hc)
    (fun s _ => Set.mem_iUnion.mpr ⟨s,Metric.mem_ball_self hd⟩)
  let T := fun s => R (F s) + R p
  have big : 1 + ∑ _s ∈ S, (2 : ℝ) ≤ ‖R p + ∑ s ∈ S, T s‖ := by
    have q := lower (p + ∑ s ∈ S, (F s + p))
    have ep : χ (b.emb p) = 1 := (hχ k).trans hk
    simp only [map_add,map_sum,val,ep] at q
    have ec : (1 : ℂ) + ∑ _s ∈ S, ((1 : ℂ) + 1) = ↑(1 + ∑ _s ∈ S, (2 : ℝ) : ℝ) := by
      simp [one_add_one_eq_two]
    rw [ec,Complex.norm_of_nonneg (by positivity)] at q
    exact q
  obtain ⟨x,hx,hb,hs⟩ := simultaneous (R p) U T hp
    (fun s x => by rw [tr]; rfl) S big (δ^2) (by positivity) hl
  have net : ∀ s ∈ K, ∃ t ∈ S, ‖R (F s) - R (F t)‖ ≤ δ := by
    intro s hsk
    obtain ⟨t,ht,hst⟩ := Set.mem_iUnion₂.mp (hS hsk)
    change dist (F s) (F t) < δ at hst
    rw [dist_eq_norm] at hst
    exact ⟨t,ht,by rw [← map_sub]; exact (bound _).trans hst.le⟩
  let y := (↑‖R p x‖ : ℂ)⁻¹ • R p x
  obtain ⟨hy,err⟩ := compactBound U (fun s => R (F s)) (R p) (fun s => tr s p)
    K S δ (δ^2) hd (by positivity) hl net x hx hb hs
  obtain ⟨f,hf,hfy⟩ := approximate μ hμ y hy δ hd
  refine ⟨f,hf,6*δ,by linarith,?_⟩
  intro s hsk
  let z := ccToLp μ hμ 2 f
  have e : ‖U s y - y‖ ≤ 4*δ := by
    refine (err s hsk).trans ?_
    rw [Real.sqrt_sq hd.le]
    have lo : 1/2 ≤ Real.sqrt (1-δ^2) := Real.le_sqrt_of_sq_le (by nlinarith)
    apply (div_le_iff₀ (by linarith : 0 < Real.sqrt (1-δ^2))).mpr
    nlinarith
  change ‖U s z - z‖ ≤ _
  have d : ‖U s z - U s y‖ < δ := by rw [← map_sub,(U s).norm_map]; exact hfy
  have d' : ‖y-z‖ < δ := by rw [norm_sub_rev]; exact hfy
  linarith [norm_sub_le_norm_sub_add_norm_sub (U s z) (U s y) z,
    norm_sub_le_norm_sub_add_norm_sub (U s y) y z]

end IndexGeometry.AN10.TrivialDetects
