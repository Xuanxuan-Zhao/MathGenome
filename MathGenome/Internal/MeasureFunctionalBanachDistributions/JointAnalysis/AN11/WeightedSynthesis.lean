import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.WeightedSynthesis
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.WeightedSeries
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.WeightedBlocks
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace FourierTransform
open P102.Specs.U3 (Euclidean Test WeakTempered)
open Specs.JointAnalysis.AN11.Diagonal Specs.JointAnalysis.AN11.ScaledKernels
open Specs.JointAnalysis.AN11.Peetre Specs.JointAnalysis.AN11.WeightedBlocks
open Specs.JointAnalysis.AN11.WeightedSynthesis
open AN06.Fourier hiding Euclidean
namespace JointAnalysis.AN11.WeightedSynthesis
open private profile from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.WeightedSeries
open private combined from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.ScaledKernels
variable {d : ℕ} {a : Axis d} {φ : ℕ → Symbol d}

private def band (a : Axis d) (c C : ℝ) (j : ℕ) :=
  {x | rho a x ≤ C * 2^j ∧ (j ≠ 0 → c * 2^j ≤ rho a x)}

private lemma bounds [NeZero d] (ha : Valid a) (hφ : Admissible a φ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ j, tsupport (φ j).val ⊆ band a c C j := by
  obtain ⟨m,hm,he⟩ := profile hφ
  have hr : Continuous (rho a) := by
    unfold rho
    simp_rw [← Finset.sup'_univ_eq_ciSup]
    apply Continuous.finset_sup'_apply (f := fun i (x : Euclidean d) => |x i| ^ (1 / a i))
    intro i _
    have hi : 0 < a i := zero_lt_one.trans_le (ha i)
    exact (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).abs.rpow_const
      (fun _ => Or.inr (by positivity))
  have hc : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ tsupport m.val, c ≤ rho a x := by
    rcases (tsupport m.val).eq_empty_or_nonempty with h|h
    · exact ⟨1,one_pos,by simp [h]⟩
    obtain ⟨x,hx,hmin⟩ := m.property.2.exists_isMinOn h hr.continuousOn
    have hx0 : x ≠ 0 := fun e => (notMem_tsupport_iff_eventuallyEq.mpr hm) (e ▸ hx)
    obtain ⟨i,hi⟩ := not_forall.mp (mt (fun H => show x = 0 by ext i; exact H i)
      hx0 : ¬ ∀ i, x i = 0)
    refine ⟨rho a x, ?_, fun y hy => hmin hy⟩
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos (abs_pos.mpr hi) _)
      (le_ciSup (Set.finite_range (fun k => |x k| ^ (1 / a k))).bddAbove i)
  obtain ⟨c,hc,hmin⟩ := hc
  obtain ⟨R,hR⟩ := (((φ 0).property.2.union m.property.2).image hr).bddAbove
  refine ⟨c,max R 1,hc,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro j x hx
  cases j with
  | zero =>
    exact ⟨by simpa using (hR (Set.mem_image_of_mem _ (Or.inl hx))).trans (le_max_left R 1),
      fun h => (h rfl).elim⟩
  | succ k =>
    rw [he] at hx
    let t := (2:ℝ)^(k+1)
    have ht : 0 < t := by unfold t; positivity
    have hy : dilation a t⁻¹ x ∈ tsupport m.val := by
      by_contra hn
      refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
      exact ((dilation a t⁻¹).continuous_of_finiteDimensional.tendsto x).eventually
        (notMem_tsupport_iff_eventuallyEq.mp hn)
    have h1 := (hR (Set.mem_image_of_mem _ (Or.inr hy))).trans (le_max_left R 1)
    have h2 := hmin _ hy
    rw [Diagonal.homogeneous ha (inv_pos.mpr ht),inv_mul_le_iff₀ ht,mul_comm t] at h1
    rw [Diagonal.homogeneous ha (inv_pos.mpr ht),le_inv_mul_iff₀ ht,mul_comm t] at h2
    exact ⟨h1,fun _ => h2⟩

-- Pair the derivative tensor at zero with arbitrary directions, including n = 0.
private lemma moment (m : Symbol d) (hm : ∀ᶠ x in 𝓝 0, m.val x = 0)
    (n : ℕ) (v : Fin n → Euclidean d) :
    (∫ x : Euclidean d, (∏ i, ⟪x, v i⟫) • kernel m x) = 0 := by
  let f := kernel m
  have he : 𝓕 (⇑f) =ᶠ[𝓝 0] 0 := by
    rw [← SchwartzMap.fourier_coe]
    change ⇑(schwartzFourier d ((schwartzFourier d).symm _)) =ᶠ[𝓝 0] 0
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hm
  have h := congrArg (fun T => T v) (he.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds
  have hf := f.continuous.aestronglyMeasurable (μ := volume)
  rw [iteratedFDeriv_zero, Real.iteratedFDeriv_fourier (N := ⊤)
    (fun k _ => f.integrable_pow_mul volume k) hf le_top,
    Real.fourier_continuousMultilinearMap_apply
      (VectorFourier.integrable_fourierPowSMulRight _ (f.integrable_pow_mul volume n) hf),
    Real.fourier_eq] at h
  simp [VectorFourier.fourierPowSMulRight_apply] at h
  rw [integral_const_mul] at h
  have hn : (-(2 * (Real.pi : ℂ) * Complex.I)) ^ n ≠ 0 := by
    exact pow_ne_zero _ (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero))
  simpa [f, innerSL_apply_apply ℝ] using (mul_eq_zero.mp h).resolve_left hn

theorem kernels : kernelsType := by
  intro d hd a ha φ hφ
  refine ⟨fun u j => (ScaledKernels.action φ u j).2.2,?_⟩
  obtain ⟨m,hm,he⟩ := profile hφ
  refine ⟨kernel m,?_⟩
  rintro (_|j) hj
  · exact (hj rfl).elim
  rw [he]
  refine ⟨ScaledKernels.scaling _ _ _,moment _ ?_⟩
  have ht : Tendsto (dilation a ((2:ℝ)^(j+1))⁻¹) (𝓝 0) (𝓝 0) := by
    simpa using ((dilation a ((2:ℝ)^(j+1))⁻¹).continuous_of_finiteDimensional.tendsto 0)
  exact ht.eventually hm

private lemma growth (m : Symbol d) : m.val.HasTemperateGrowth :=
  (m.property.2.toSchwartzMap m.property.1).hasTemperateGrowth

private lemma mulBlock (ψ φ : ℕ → Symbol d) (j k : ℕ) (u : WeakTempered d) (x : Euclidean d) :
    blockFun φ (block ψ j u) k x =
      blockFun (fun _ => product (ψ j) (φ k)) u 0 x := by
  unfold blockFun block
  rw [Tempered.multiplier_apply, ContinuousLinearEquiv.apply_symm_apply, Tempered.multiply_apply]
  apply congrArg (Tempered.fourier d u)
  ext y : 1
  rw [Tempered.schwartzMultiply_apply (growth _)]
  change (ψ j).val y * (_ * (φ k).val y) = _ * ((ψ j).val y * (φ k).val y)
  exact mul_left_comm _ _ _

private lemma overlap {c C e E : ℝ} (hc : 0 < c) (he : 0 < e) :
    ∃ N : ℕ, ∀ j k, ∀ x : Euclidean d, x ∈ band a c C j → x ∈ band a e E k →
      k - j + (j - k) ≤ N := by
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (max (E/c) (C/e)) (by norm_num : (1:ℝ) < 2)
  have aux {r R : ℝ} (hr : 0 < r) (h : R/r < 2^N) (j k : ℕ)
      (hle : j ≠ 0 → r * 2^j ≤ R * 2^k) : j ≤ N+k := by
    by_contra! hj
    have hh := mul_lt_mul_of_pos_right (div_lt_iff₀ hr |>.mp h) (by positivity : (0:ℝ) < 2^k)
    have hb := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj.le) hr.le
    rw [pow_add] at hb
    linarith [hle (by omega)]
  refine ⟨N,fun j k x hx hy => ?_⟩
  have := aux hc ((le_max_left _ _).trans_lt hN) j k (fun h => (hx.2 h).trans hy.1)
  have := aux he ((le_max_right _ _).trans_lt hN) k j (fun h => (hy.2 h).trans hx.1)
  omega

private lemma profiles (a : Axis d) (ψ : ℕ → Symbol d) (m : Symbol d)
    (h : ∀ j, ψ (j+1) = rescale a (j+1) m) :
    ∃ A : ℕ → Symbol d, (Set.range A).Finite ∧ ψ = fun j => rescale a j (A j) := by
  let A : ℕ → Symbol d := fun j => if j = 0 then ψ 0 else m
  refine ⟨A,(Set.finite_singleton m |>.insert (ψ 0)).subset ?_,?_⟩
  · rintro _ ⟨j,rfl⟩
    by_cases hj : j = 0 <;> simp [A,hj]
  funext j
  cases j with
  | zero =>
    apply Subtype.ext
    funext x
    change (ψ 0).val x = (ψ 0).val (dilation a ((2:ℝ)^0)⁻¹ x)
    apply congrArg (ψ 0).val
    ext i
    simp [dilation]
  | succ j => simpa [A] using h j

private lemma blockSum (φ : ℕ → Symbol d) (v : WeakTempered d) (u : ℕ → WeakTempered d)
    (hs : ∀ η : Test d, HasSum (fun j => u j η) (v η)) (k : ℕ) (x : Euclidean d) :
    HasSum (fun j => blockFun φ (u j) k x) (blockFun φ v k x) := by
  unfold blockFun
  simp only [Tempered.fourier_apply]
  exact hs _

private lemma evalFilter (a : Axis d) (m : Symbol d) (j : ℕ)
    {u : WeakTempered d} {g : Euclidean d → ℂ} (hg : Represents u g) (x : Euclidean d) :
    blockFun (fun _ => rescale a j m) u 0 x = filtered a (kernel m) j g x := by
  obtain ⟨η,hη,he⟩ := (ScaledKernels.action (fun _ => rescale a j m) u 0).2.2 x
  obtain ⟨hg,rfl⟩ := hg
  rw [he, Tempered.regularFunction_apply, ← integral_sub_left_eq_self _ volume x]
  apply integral_congr_ae
  filter_upwards with y
  rw [hη, sub_sub_cancel, ScaledKernels.scaling]

private lemma outside {u : WeakTempered d} {S : Set (Euclidean d)}
    (hu : Supported u S) (m n : Symbol d) (hn : ∀ y ∈ S, y ∉ tsupport n.val)
    (x : Euclidean d) : blockFun (fun _ => product m n) u 0 x = 0 := by
  unfold blockFun
  apply hu
  intro y hy
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (hn y hy)] with z hz
  change _ * (m.val z * n.val z) = 0
  change n.val z = 0 at hz
  rw [hz,mul_zero,mul_zero]

variable [NeZero d] {w : Euclidean d → ℝ} {p q : ℝ≥0∞} {t : Bool}

-- At scale j the product kernel depends only on the two profiles and j-k.
-- Thus the rescaled kernels in the overlap window form a finite family.
private lemma estimate (ha : Valid a) (hφ : Admissible a φ) (hw : Allowed a w)
    (s : ℝ) (hp : 0 < p) (hq : 0 < q) (ht : t = true → p ≠ ∞)
    {c : ℝ} (hc : 0 < c) (C : ℝ) (A : ℕ → Symbol d) (hA : (Set.range A).Finite) :
    ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ (u : ℕ → WeakTempered d) (g : ℕ → Euclidean d → ℂ),
    (∀ j, Represents (u j) (g j)) → (∀ j, Supported (u j) (band a c C j)) →
    size t w s p q g < ∞ → ∀ v : WeakTempered d,
    (∀ η : Test d, HasSum (fun j => block (fun i => rescale a i (A i)) j (u j) η) (v η)) →
    size t w s p q (blockFun φ v) ≤ K * size t w s p q g := by
  obtain ⟨e,E,he,_,hb⟩ := bounds ha hφ
  obtain ⟨N,hN⟩ := overlap (a := a) (C := C) (E := E) hc he
  obtain ⟨m,_,hm⟩ := profile hφ
  obtain ⟨B,hB,hφB⟩ := profiles a φ m hm
  let S := fun k : ℕ => (Finset.range (k+N+1)).filter (fun j => k-j+(j-k) ≤ N)
  have mem (k j : ℕ) : j ∈ S k ↔ k-j+(j-k) ≤ N := by
    simp only [S,Finset.mem_filter,Finset.mem_range]
    omega
  let H := fun r : (Symbol d × Symbol d) × ℤ => kernel (combined a r.1.1 r.1.2 r.2)
  let F := H '' ((Set.range A ×ˢ Set.range B) ×ˢ Set.Icc (-(N:ℤ)) N)
  have hF : F.Finite := ((hA.prod hB).prod (Set.finite_Icc _ _)).image _
  let L := fun k j : ℕ => H ((A j,B k),(j:ℤ)-k)
  obtain ⟨r,b,hpar⟩ := WeightedBlocks.choose ha hw hp hq
  obtain ⟨K,hK,hest⟩ := WeightedBlocks.shifted ha hpar t ht C s N F (by
    intro k n
    obtain ⟨D,hD⟩ := (hF.image (SchwartzMap.seminorm ℂ k n)).bddAbove
    exact ⟨D,fun l hl => hD (Set.mem_image_of_mem _ hl)⟩)
  refine ⟨K,hK,?_⟩
  intro u g hg hu hs v hv
  have balls : Balls a C g :=
    fun j => ⟨u j,fun η h => hu j η (fun x hx => h x hx.1),hg j⟩
  have hL (k) (j) (hj : j ∈ S k) : k-j+(j-k) ≤ N ∧ L k j ∈ F := by
    have h := (mem k j).mp hj
    exact ⟨h, ((A j,B k),(j:ℤ)-k), ⟨⟨⟨j,rfl⟩,⟨k,rfl⟩⟩,by change -(N:ℤ) ≤ (j:ℤ)-k ∧ (j:ℤ)-k ≤ N; constructor <;> omega⟩,rfl⟩
  suffices blockFun φ v = fun k x => ∑ j ∈ S k, filtered a (L k j) j (g j) x by
    rw [this]
    exact hest g balls hs S L hL
  funext k x
  have ht' := blockSum φ v (fun j => block (fun i => rescale a i (A i)) j (u j)) hv k x
  simp_rw [mulBlock] at ht'
  apply ht'.unique
  rw [Finset.sum_congr (s₁ := S k) (s₂ := S k) rfl (g := fun j =>
    blockFun (fun _ => product (rescale a j (A j)) (φ k)) (u j) 0 x)
    (f := fun j => filtered a (L k j) j (g j) x) (by
      intro j _
      rw [hφB]
      dsimp only
      rw [ScaledKernels.composition]
      exact (evalFilter _ _ _ (hg j) _).symm)]
  apply hasSum_sum_of_ne_finset_zero
  intro j hj
  exact outside (hu j) _ _ (fun y hy hy' => hj ((mem k j).mpr (hN j k y hy (hb k hy')))) x

theorem synthesis : synthesisType := by
  intro d hd a ha φ hφ w hw s p q hp hq t ht c C hc _ ψ hψ
  obtain ⟨m,_,hm⟩ := hψ
  obtain ⟨A,hA,rfl⟩ := profiles a ψ m hm
  obtain ⟨K,hK,hf⟩ := estimate ha hφ hw s hp hq ht hc C A hA
  -- The constant profile reproduces the unfiltered input on its frequency balls.
  obtain ⟨χ,hχ⟩ := ScaledKernels.cutoff ha C
  obtain ⟨D,hD,hr⟩ := estimate ha hφ hw s hp hq ht hc C (fun _ => χ)
    (by simp)
  refine ⟨max D K,max_lt hD hK,?_⟩
  intro u g hg hu hs v hv
  rcases hv with h|h
  · have he (j : ℕ) : block (fun i => rescale a i χ) j (u j) = u j :=
      ScaledKernels.reproduce ha C j χ hχ _ (fun η hη => hu j η (fun x hx => hη x hx.1))
    exact (hr u g hg hu hs v (by simp_rw [he]; exact h)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) bot_le)
  · exact (hf u g hg hu hs v h).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) bot_le)

omit [NeZero d] in
private lemma supportedBlock (θ : ℕ → Symbol d) (u : WeakTempered d) (j : ℕ)
    {S : Set (Euclidean d)} (hs : tsupport (θ j).val ⊆ S) :
    Supported (block θ j u) S := by
  intro η hη
  unfold block
  rw [Tempered.multiplier_apply, ContinuousLinearEquiv.apply_symm_apply, Tempered.multiply_apply]
  suffices SchwartzMap.smulLeftCLM ℂ (θ j).val η = 0 by rw [this,map_zero]
  ext x : 1
  rw [Tempered.schwartzMultiply_apply (growth _)]
  by_cases hx : x ∈ tsupport (θ j).val
  · rw [(hη x (hs hx)).self_of_nhds,mul_zero]; rfl
  · rw [image_eq_zero_of_notMem_tsupport hx,zero_mul]; rfl

private lemma compareSize (ha : Valid a) {θ : ℕ → Symbol d} (hφ : Admissible a φ)
    (hθ : Admissible a θ) (hw : Allowed a w) (s : ℝ)
    (hp : 0 < p) (hq : 0 < q) (ht : t = true → p ≠ ∞) :
    ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ u : WeakTempered d,
      size t w s p q (blockFun φ u) ≤ K * size t w s p q (blockFun θ u) := by
  obtain ⟨c,C,hc,hC,hb⟩ := bounds ha hθ
  obtain ⟨K,hK,h⟩ := synthesis ha hφ hw s hp hq t ht c C hc hC θ (profile hθ)
  refine ⟨max K 1,max_lt hK ENNReal.one_lt_top,fun u => ?_⟩
  rcases lt_or_eq_of_le (le_top : size t w s p q (blockFun θ u) ≤ ∞) with hu|hu
  · exact (h (fun j => block θ j u) (blockFun θ u)
      (fun j => (ScaledKernels.action θ u j).1)
      (fun j => supportedBlock θ u j (hb j)) hu u
      (Or.inl (WeightedSeries.resolution ha hθ u))).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) bot_le)
  · rw [hu, ENNReal.mul_top (ne_of_gt (zero_lt_one.trans_le (le_max_right _ _)))]
    exact le_top

theorem independence : independenceType := by
  intro d hd a ha φ θ hφ hθ w hw s p q hp hq t ht
  obtain ⟨D,hD,h⟩ := compareSize ha hφ hθ hw s hp hq ht
  obtain ⟨K,hK,h'⟩ := compareSize ha hθ hφ hw s hp hq ht
  exact ⟨max D K,max_lt hD hK,fun u =>
    ⟨(h u).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) bot_le),
     (h' u).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) bot_le)⟩⟩

end JointAnalysis.AN11.WeightedSynthesis
