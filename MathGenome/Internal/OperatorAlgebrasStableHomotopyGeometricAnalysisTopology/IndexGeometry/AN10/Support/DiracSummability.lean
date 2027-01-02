import Mathlib.Data.Pi.Interval
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.FlatDirac
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.LogIdeal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.DiracSummability
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.D04_01
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.PSeries

noncomputable section
open MeasureTheory Filter Topology FourVolumeAnalysis.AN09 ExpandedFA.SpectralMeasure
open ExpandedFA.Unbounded.MeasurableSpectralCalculus ExpandedFA.Unbounded.SpectralProductAndSumDomains
open ExpandedFA.CompactSpectral.SingularApproximation ContinuousLinearMap Module
namespace IndexGeometry.AN10.DiracSummability
open FlatDirac Torus
open ExpandedFA.Unbounded.UnboundedNormalSpectralTheorem
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

private lemma bsub {f g : ℝ → ℂ} (hf : ExpandedFA.SpectralMeasure.Spec.IsBoundedMeasurable f)
    (hg : ExpandedFA.SpectralMeasure.Spec.IsBoundedMeasurable g) :
    ExpandedFA.SpectralMeasure.Spec.IsBoundedMeasurable (f - g) := by
  simpa [sub_eq_add_neg] using hf.add (hg.smul (-1))

/-- The truncated eigenvector identities force the scalar spectral measure to be
concentrated at the eigenvalue. -/
private lemma evalEigen {E : ProjectionValuedMeasure ℝ V} (x : V) (a : ℝ)
    (hx : (x, (a : ℂ) • x) ∈ (PVMSpec.pvmIntegralValue E Complex.ofReal).graph)
    {f : ℝ → ℂ} (hf : ExpandedFA.SpectralMeasure.Spec.IsBoundedMeasurable f) :
    E.spectralIntegral f x = f a • x := by
  obtain ⟨C⟩ := (realizationLaws E).1
  have law := ((realizationLaws E).2 C).2
  have hi : Measurable Complex.ofReal := by fun_prop
  rw [← law.2 _ hi] at hx
  have az (n : ℕ) : ∀ᵐ (t : ℝ) ∂C.measure x, ‖(t : ℂ)‖ ≤ (n : ℝ) → t = a := by
    have hp := boundedMeasurable_cutoffIndicator hi n
    have ht := bounded_piece hi hi (fun _ => le_rfl) n
    have he := (mem_graph_iff_piece C hi hi (fun _ => le_rfl) _ _).mp hx n
    have hz := C.norm_sq _ (bsub ht (hp.smul (a : ℂ))) x
    rw [C.sub _ _ ht (hp.smul _), C.smul _ _ hp, sub_apply, smul_apply, he,
      map_smul, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hz
    have h := (integral_eq_zero_iff_of_nonneg (fun t => sq_nonneg _)
      (C.integrable_norm_sq _ (bsub ht (hp.smul (a : ℂ))) x)).mp hz.symm
    filter_upwards [h] with t h tbound
    have eq := norm_eq_zero.mp (sq_eq_zero_iff.mp h)
    simp only [Complex.norm_real, Real.norm_eq_abs] at tbound
    simpa [piece,cutoffIndicator, tbound, sub_eq_zero] using eq
  have hone : ExpandedFA.SpectralMeasure.Spec.IsBoundedMeasurable (fun _ : ℝ => (1 : ℂ)) :=
    ⟨measurable_const,1,by simp⟩
  have hz := C.norm_sq _ (bsub hf (hone.smul (f a))) x
  rw [C.sub _ _ hf (hone.smul _), C.smul _ _ hone, C.one, sub_apply, smul_apply,
    one_apply_eq_self, law.1 _ hf] at hz
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [hz]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_all_iff.mpr az] with t ht
  obtain ⟨n, hn⟩ := exists_nat_ge ‖(t : ℂ)‖
  simp [ht n hn]

variable {d : ℕ} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [CompleteSpace S]

private def symbol (p t : ℝ) := Complex.ofReal ((1+t^2)^(-p/2))

private lemma powerSingle {c : Fin d → S →L[ℂ] S} (hc : Clifford c)
    {E : ProjectionValuedMeasure ℝ (H d S)}
    (hE : Acts (PVMSpec.pvmIntegralValue E Complex.ofReal) (block c))
    {p : ℝ} (hp : 0 < p) (k : Freq d) (v : S) :
    power E p (lp.single 2 k v) = symbol p (weight k) • lp.single 2 k v := by
  have hf : ExpandedFA.SpectralMeasure.Spec.IsBoundedMeasurable (symbol p) := by
    refine ⟨by unfold symbol; fun_prop, 1, fun t => ?_⟩
    rw [symbol, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) (by linarith)
  let x : H d S := lp.single 2 k v
  let y : H d S := lp.single 2 k (block c k v)
  let a := weight k
  let G := (PVMSpec.pvmIntegralValue E Complex.ofReal).graph
  have hs (w : S) : (lp.single 2 k w, lp.single 2 k (block c k w)) ∈ G :=
    (hE _ _).mpr ((diagonal_acts _ _ _).mp (diag_single _ _ _))
  have hx : (x,y) ∈ G := hs v
  have hy : (y,(a : ℂ)^2 • x) ∈ G := by
    unfold x a
    rw [← lp.single_smul, ← Complex.ofReal_pow, Complex.coe_smul, ← block_sq hc]
    exact hs _
  change E.spectralIntegral (symbol p) x = symbol p a • x
  by_cases he : a = 0
  · have hn := block_norm hc k v
    rw [show weight k = 0 from he, zero_pow (by decide : 2 ≠ 0), zero_mul] at hn
    have e : y = (a : ℂ) • x := by simp [y, he, norm_eq_zero.mp (sq_eq_zero_iff.mp hn)]
    rw [e] at hx
    exact evalEigen x a hx hf
  have h₁ : ((a : ℂ) • x + y, (a : ℂ) • ((a : ℂ) • x + y)) ∈ G := by
    rw [smul_add, smul_smul, ← pow_two, add_comm ((a : ℂ)^2 • x)]
    exact G.add_mem (G.smul_mem (a : ℂ) hx) hy
  have h₂ : ((a : ℂ) • x - y, ((-a : ℝ) : ℂ) • ((a : ℂ) • x - y)) ∈ G := by
    rw [Complex.ofReal_neg, neg_smul, smul_sub, smul_smul, ← pow_two, neg_sub]
    exact G.sub_mem (G.smul_mem (a : ℂ) hx) hy
  have e := congrArg₂ (· + ·) (evalEigen _ a h₁ hf) (evalEigen _ (-a) h₂ hf)
  rw [show symbol p (-a) = symbol p a by simp [symbol], ← map_add, ← smul_add,
    add_add_sub_cancel, ← two_smul ℂ, ← mul_smul, map_smul, smul_comm (symbol p a)] at e
  exact smul_right_injective _ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr he)) e

lemma power_eval {c : Fin d → S →L[ℂ] S} (hc : Clifford c)
    {E : ProjectionValuedMeasure ℝ (H d S)}
    (hE : Acts (PVMSpec.pvmIntegralValue E Complex.ofReal) (block c))
    {p : ℝ} (hp : 0 < p) (x : H d S) (k : Freq d) :
    power E p x k = Complex.ofReal ((1+weight k^2)^(-p/2)) • x k := by
  let L := lp.evalCLM ℂ (fun _ : Freq d => S) 2 k
  have h := ((lp.hasSum_single (by simp) x).mapL (power E p)).mapL L
  apply h.unique
  convert hasSum_ite_eq k (symbol p (weight k) • x k) using 1
  funext j
  change power E p (lp.single 2 j (x j)) k = _
  rw [powerSingle hc hE hp]
  by_cases e : j = k <;> simp [lp.single_apply, e, Ne.symm]
  rfl

omit [CompleteSpace S] in
lemma cutoff_rank [FiniteDimensional ℂ S] (s : Finset (Freq d)) :
    (cutoff (S := S) s).toLinearMap.rank ≤ (s.card : Cardinal) * finrank ℂ S := by
  rw [cutoff, toLinearMap_sum]
  refine (LinearMap.rank_finsetSum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro k _
  rw [Module.finrank_eq_rank]
  exact (LinearMap.rank_comp_le_left (lp.evalCLM ℂ (fun _ : Freq d => S) 2 k).toLinearMap
    (lp.singleContinuousLinearMap ℂ (fun _ : Freq d => S) 2 k).toLinearMap).trans
      (LinearMap.rank_le_domain _)

private def cube (d : ℕ) (R : ℝ) : Finset (Freq d) :=
  if 1 ≤ R then Finset.Icc (fun _ => -(⌊R⌋₊ : ℤ)) (fun _ => (⌊R⌋₊ : ℤ)) else ∅

private lemma card_cube (d : ℕ) {R : ℝ} (hr : 0 < R) :
    ((cube d R).card : ℝ) ≤ 3^d * R^d := by
  unfold cube
  split
  · rename_i h
    rw [Pi.card_Icc]
    simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      show ((⌊R⌋₊ : ℤ)+1 - -(⌊R⌋₊ : ℤ)).toNat = 2*⌊R⌋₊+1 by omega]
    push_cast
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.floor_le hr.le]) _
  · simp only [Finset.card_empty, Nat.cast_zero]; positivity

private lemma outside {R : ℝ} {k : Freq d} (hk : k ∉ cube d R) :
    1 ≤ R → R ≤ weight k := by
  intro h
  apply le_trans _ (length_ge k)
  by_contra! hn
  apply hk
  rw [cube, ite_eq_left h, Finset.mem_Icc]
  have b (i : Fin d) : (k i).natAbs ≤ ⌊R⌋₊ := by
    apply Nat.le_floor
    simpa [Int.norm_eq_abs] using ((norm_le_pi_norm k i).trans hn.le)
  exact ⟨fun i => by have := b i; dsimp; omega, fun i => by have := b i; dsimp; omega⟩

omit [CompleteSpace S] in
private lemma errorBound {A : H d S →L[ℂ] H d S} {p : ℝ} (hp : 0 < p)
    (ha : ∀ (x : H d S) k, A x k = symbol p (weight k) • x k)
    {R : ℝ} (hr : 0 < R) : ‖A - (cutoff (cube d R)).comp A‖ ≤ R ^ (-p) := by
  apply opNorm_le_bound _ (by positivity)
  intro x
  apply norm_bound _ _ (by positivity)
  intro k
  rw [sub_apply, comp_apply, lp.coeFn_sub, Pi.sub_apply, cutoff_eval]
  split
  · rw [sub_self, norm_zero]; positivity
  rename_i hk
  rw [sub_zero, ha, norm_smul, symbol, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have h : R^2 ≤ 1 + weight k ^ 2 := by
    by_cases e : 1 ≤ R
    · nlinarith [outside hk e]
    · nlinarith [sq_nonneg (weight k)]
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) h (by linarith : -p/2 ≤ 0)).trans_eq ?_
  rw [← Real.rpow_natCast_mul hr.le]
  norm_num
  congr 1
  ring

/-- Choose the cube radius so its rank, including all spin coordinates, is
strictly below n + 1. The approximation error gives the full p/d decay. -/
private lemma decay [FiniteDimensional ℂ S] (hd : 1 ≤ d)
    {A : H d S →L[ℂ] H d S} {p : ℝ} (hp : 0 < p)
    (ha : ∀ (x : H d S) k, A x k = symbol p (weight k) • x k) :
    IsCompactOperator A ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, singularSeq A n ≤ C / ((n : ℝ)+1) ^ (p / d) := by
  have hc : IsCompactOperator A := by
    have ht : Tendsto (fun R : ℝ => (cutoff (cube d R)).comp A) atTop (𝓝 A) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [eventually_gt_atTop (0 : ℝ),
        (tendsto_rpow_neg_atTop hp).eventually (gt_mem_nhds hε)] with R hr h
      rw [dist_comm, dist_eq_norm]
      exact (errorBound hp ha hr).trans_lt h
    exact isCompactOperator_of_tendsto ht (Eventually.of_forall fun R =>
      (cutoff_compact (cube d R)).comp_clm A)
  let M : ℝ := 3^d * finrank ℂ S + 1
  have hm : 0 < M := by unfold M; positivity
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  refine ⟨hc, M^(p/d), by positivity, fun n => ?_⟩
  let R := (((n : ℝ)+1)/M) ^ (1/(d : ℝ))
  have hr : 0 < R := by unfold R; positivity
  have he : R^d = ((n : ℝ)+1)/M := by
    unfold R
    rw [← Real.rpow_mul_natCast (by positivity), one_div, inv_mul_cancel₀ hd'.ne', Real.rpow_one]
  have hcard : (cube d R).card * finrank ℂ S < n+1 := by
    have h : ((cube d R).card : ℝ) * finrank ℂ S < (n : ℝ)+1 := calc
      _ ≤ 3^d * R^d * finrank ℂ S :=
        mul_le_mul_of_nonneg_right (card_cube d hr) (by positivity)
      _ < M * R^d := by unfold M; nlinarith [show 0 < R^d by positivity]
      _ = _ := by rw [he, mul_div_cancel₀ _ hm.ne']
    exact_mod_cast h
  have hRank : ((cutoff (cube d R)).comp A).toLinearMap.rank < ((n+1 : ℕ) : Cardinal) := by
    refine (LinearMap.rank_comp_le_left A.toLinearMap
      (cutoff (S := S) (cube d R)).toLinearMap).trans_lt
      ((cutoff_rank _).trans_lt ?_)
    exact_mod_cast hcard
  change Specs.singularSeqValue A n ≤ _
  rw [singularSeq_best A hc]
  refine (approximationNumber_le_error ℂ _ _ A _ _ hRank).trans
    ((errorBound hp ha hr).trans_eq ?_)
  unfold R
  rw [← Real.rpow_mul (by positivity), show 1/(d : ℝ) * -p = -(p/d) by ring,
    Real.rpow_neg (by positivity), Real.div_rpow (by positivity) hm.le, inv_div]

private lemma logBound (A : V →L[ℂ] V) (hc : IsCompactOperator A)
    (C : ℝ) (hC : 0 ≤ C) (h : ∀ n : ℕ, singularSeq A n ≤ C / (n+1 : ℝ)) :
    LogIdeal.MemLogIdeal A := by
  refine ⟨hc, 3*C, ?_⟩
  rintro _ ⟨N, rfl⟩
  have hn : 1 ≤ (N.val : ℝ) := by exact_mod_cast N.pos
  have hl : 1/2 ≤ Real.log (1 + (N.val : ℝ)) := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hh
    exact le_trans (by linarith : (1:ℝ)/2 ≤ Real.log 2)
      (Real.log_le_log (by norm_num) (by linarith))
  change (∑ i ∈ Finset.range N.val, singularSeq A (i+1-1)) /
    Real.log (1 + (N.val : ℝ)) ≤ _
  apply (div_le_iff₀ (by linarith : 0 < Real.log (1 + (N.val : ℝ)))).mpr
  calc
    _ ≤ ∑ i ∈ Finset.range N.val, C / (i+1 : ℝ) := Finset.sum_le_sum fun i _ => h i
    _ = C * (harmonic N.val : ℝ) := by
      simp [harmonic, Finset.mul_sum, div_eq_mul_inv]
    _ ≤ C * (1 + Real.log N.val) :=
      mul_le_mul_of_nonneg_left (harmonic_le_one_add_log _) hC
    _ ≤ _ := by
      rw [mul_comm 3, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hC
      linarith [Real.log_le_log (by linarith : 0 < (N.val : ℝ))
        (by linarith : (N.val : ℝ) ≤ 1 + N.val)]

/-- Summability for any spectral resolution of the Fourier Dirac blocks. -/
theorem summability : Spec.summability := by
  intro d hd S _ _ _ _
  letI : CompleteSpace S := FiniteDimensional.complete ℂ S
  intro c hc E hE
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  constructor
  · intro p hp
    have hp' := hd'.trans hp
    obtain ⟨hA,C,_,h⟩ := decay hd hp' (A := power E p) (power_eval hc hE hp')
    refine ⟨(isCompactOperator_iff_isCompact_closure_image_closedBall
      (power E p).toLinearMap zero_lt_one).mp hA, ?_⟩
    have hs := Real.summable_one_div_nat_rpow.mpr ((one_lt_div hd').mpr hp)
    have ht := ((summable_nat_add_iff 1).mpr hs).mul_left C
    change Summable (singularSeq (power E p))
    apply Summable.of_nonneg_of_le (singularSeq_properties _ hA).1 _ ht
    intro n
    simpa only [singularSeq, Nat.cast_add, Nat.cast_one, mul_one_div] using h n
  · obtain ⟨hA,C,hC,h⟩ := decay hd hd' (A := power E d) (power_eval hc hE hd')
    simp only [div_self hd'.ne', Real.rpow_one] at h
    exact ⟨logBound _ hA C hC h, C, h⟩

end IndexGeometry.AN10.DiracSummability
