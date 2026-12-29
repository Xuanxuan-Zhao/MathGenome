import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.HarmonicKernel
import MathGenome.Internal.LinearPDE.P201.Potential.Weyl
import MathGenome.Internal.LinearPDE.P201.Potential.DerivativesLiouville

noncomputable section
open Set Metric MeasureTheory Filter
open scoped ContDiff Topology
namespace A056.HarmonicKernel
open Disk P201.MeanValues
variable {m q : ℕ}

abbrev region (D : Disk m) : P201Specs.Domain m := ⟨D.domain, isOpen_ball⟩

lemma lap (f : E m → ℝ) (x : E m) :
    P201Specs.laplacian f x = ∑ i, partialD (partialD f i) i x := by
  apply Finset.sum_congr rfl
  intro i _
  have hs : ({i, i} : Multiset (Fin m)).sort (· ≤ ·) = [i, i] := by
    rw [Multiset.insert_eq_cons, Multiset.sort_cons i {i} (· ≤ ·) (by simp), Multiset.sort_singleton]
  simp only [P201Specs.multiPartial, P102.U4.multiPartial, hs, P102.U4.partialWord]
  simp [partialD, P102.U4.coordinateVector]
  rfl

lemma component {D : Disk m} {u : E m → E q} (hu : D.IsHarmonic u) (j : Fin q) :
    P201Specs.MeanValues.IsHarmonic (region D) (fun x => u x j) :=
  ⟨(contDiffOn_euclidean.mp hu.1 j).of_le (by simp), fun x hx =>
    (lap _ _).trans (hu.2 x hx j)⟩

theorem sphereMean : HarmonicKernelSpec.sphereMean := by
  intro m q D u hu a r hr hb j
  exact (mean_values D.dim_pos (region D) _ (component hu j) a r hr hb).1

theorem radialMean : HarmonicKernelSpec.radialMean := by
  intro m q D u hu a r hr hb K hk hrad _ hs hmass
  have hzero (z : E m) (hz : r < ‖z‖) : K z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hz.not_ge (by
      simpa [mem_closedBall] using hs h))
  have hki : Integrable K volume := hk.continuous.integrable_of_hasCompactSupport
    ((isCompact_closedBall 0 r).of_isClosed_subset (isClosed_tsupport _) hs)
  let g := fun z : E m => K z • u (a + z)
  have hg : Integrable g := by
    have hc : ContinuousOn g (closedBall 0 r) := hk.continuous.continuousOn.smul
      (hu.1.continuousOn.comp (continuous_const.add continuous_id).continuousOn
        (fun z hz => hb (by simpa [mem_closedBall, dist_eq_norm] using hz)))
    have he : g = (closedBall 0 r).indicator g := by
      ext z
      by_cases hz : z ∈ closedBall (0 : E m) r
      · rw [indicator_of_mem hz]
      · rw [indicator_of_notMem hz]
        simp [g, hzero z (by simpa [mem_closedBall] using hz)]
    rw [he]
    exact (integrable_indicator_iff measurableSet_closedBall).mpr (hc.integrableOn_compact (isCompact_closedBall _ _))
  have he : Smoothing.byFunction D.domain u (fun y => K (a - y)) = ∫ z, g z := by
    unfold Smoothing.byFunction
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, ← integral_add_left_eq_self
      (fun y => K (a - y) • u y) a]
    · simp only [g, sub_add_cancel_left, show ∀ z, K (-z) = K z from
        fun z => hrad _ _ (norm_neg _)]
    · intro y hy
      dsimp only
      rw [hzero, zero_smul]
      rw [← dist_eq_norm, dist_comm]
      exact lt_of_not_ge fun h => hy (hb (mem_closedBall.mpr h))
  rw [he]
  ext j
  let L : E q →L[ℝ] ℝ := EuclideanSpace.proj j
  change u a j = L (∫ z, g z)
  rw [← L.integral_comp_comm hg]
  symm
  calc
    _ = (∫ z, K z) * u a j := by
      rw [integral_polar D.dim_pos (L.integrable_comp hg), integral_polar D.dim_pos hki,
        ← integral_mul_const]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hsp
      have hp : 0 < s := hsp
      let e := EuclideanSpace.single (⟨0,D.dim_pos⟩ : Fin m) (1 : ℝ)
      have heq : ∀ᵐ θ ∂P201Specs.unitSurface m, K (s • θ) = K (s • e) := by
        filter_upwards [unitSurface_ae_mem m] with θ hθ
        apply hrad
        simp [norm_smul, e, show ‖θ‖ = 1 by simpa [mem_sphere] using hθ]
      dsimp only [g]
      simp only [map_smul]
      rw [integral_congr_ae (heq.mono (fun θ h => congrArg
        (fun k => k • L (u (a + s • θ))) h)), integral_smul, integral_congr_ae heq,
        integral_const]
      by_cases hsr : s ≤ r
      · have hm := sphereMean D u hu a s hp ((closedBall_subset_closedBall hsr).trans hb) j
        rw [sphere_mean_normalization D.dim_pos _ a s hp] at hm
        have hh : (∫ θ, L (u (a + s • θ)) ∂P201Specs.unitSurface m) =
            P201Specs.omega m • u a j := by
          conv_rhs => rw [hm]
          simp [P201Specs.MeanValues.unitSphereMean, ← mul_assoc,
            mul_inv_cancel₀ (omega_pos D.dim_pos).ne', L]
        rw [hh]
        simp only [P201Specs.omega, smul_eq_mul]
        ring
      · rw [hzero (s • e) (by simp [norm_smul, e, abs_of_pos hp, lt_of_not_ge hsr])]
        simp
    _ = _ := by rw [hmass, one_mul]

open P102.U4 in
lemma derivativeTest (D : Disk m) (f : E m → ℝ)
    (hf : LocallyIntegrableOn f D.domain volume) (i : Fin m)
    (φ : TestSpace ℝ (region D)) :
    distributionPartial {i} (regularDistribution (region D) f) φ =
      -(∫ x, f x * partialD φ i x ∂D.measure) := by
  change (-1 : ℝ) ^ ({i} : Multiset _).card * regularDistribution (region D) f
    (testPartialWord (region D) (({i} : Multiset _).sort (· ≤ ·)) φ) = _
  rw [regular_pairing m ℝ (region D) f hf]
  simp [testPartialWord_coe, partialWord, coordinateVector, partialD, Disk.measure, region]
  rfl

local instance diskFinite (D : Disk m) : IsFiniteMeasure D.measure :=
  isFiniteMeasure_restrict.mpr (measure_ball_lt_top.ne)

lemma singlePartial (f : E m → ℝ) (i : Fin m) :
    P102.U4.multiPartial f {i} = partialD f i := by
  funext x
  simp [P102.U4.multiPartial, P102.U4.partialWord, P102.U4.coordinateVector, partialD]

open P102.U4 in
lemma scalarRep (D : Disk m) (f : E m → ℝ) (g : Fin m → E m → ℝ)
    (hf : LocallyIntegrableOn f D.domain volume)
    (hg : ∀ i, LocallyIntegrableOn (g i) D.domain volume)
    (hw : ∀ i φ, D.IsTest φ →
      (∫ x, f x * partialD φ i x ∂D.measure) = -(∫ x, g i x * φ x ∂D.measure))
    (hz : ∀ φ : E m → ℝ, D.IsTest φ →
      ∑ i, (∫ x, g i x * partialD φ i x ∂D.measure) = 0) :
    ∃ v : E m → ℝ, ContDiffOn ℝ ∞ v D.domain ∧
      (∀ x ∈ D.domain, P201Specs.laplacian v x = 0) ∧ f =ᵐ[D.measure] v ∧
      ∀ i, g i =ᵐ[D.measure] partialD v i := by
  let Ω := region D
  let T := regularDistribution Ω f
  have ht (φ : TestSpace ℝ Ω) : D.IsTest (⇑φ) :=
    ⟨φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset⟩
  have hd (i : Fin m) : distributionPartial {i} T = regularDistribution Ω (g i) := by
    ext φ
    rw [derivativeTest D f hf i φ, hw i φ (ht φ), neg_neg,
      regular_pairing m ℝ Ω _ (hg i)]
    rfl
  have hT : P201Specs.distributionLaplacian T = 0 := by
    ext φ
    simp only [P201Specs.distributionLaplacian, P201Specs.distributionDerivative,
      sum_apply, zero_apply]
    rw [← neg_zero, ← hz φ (ht φ), ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [show ({i,i} : Multiset (Fin m)) = {i} + {i} by rfl,
      derivative_add m ℝ Ω, hd i, derivativeTest D _ (hg i)]
  obtain ⟨v, hv, hl, he, _⟩ := P201.Weyl.weyl D.dim_pos Ω T hT
  have hv' : ContDiffOn ℝ ∞ v D.domain := hv
  refine ⟨v, hv', hl.2, (regular_injectivity m ℝ Ω f v hf
    (hv'.continuousOn.locallyIntegrableOn isOpen_ball.measurableSet)).mp he.symm, ?_⟩
  intro i
  have hc : ContDiffOn ℝ ∞ (partialD v i) D.domain :=
    (hv'.fderiv_of_isOpen isOpen_ball (by simp)).clm_apply contDiffOn_const
  apply (regular_injectivity m ℝ Ω _ _ (hg i)
    (hc.continuousOn.locallyIntegrableOn isOpen_ball.measurableSet)).mp
  rw [← hd i]
  change regularDistribution Ω v = T at he
  rw [← he, derivative_classicalCompatibility m ℝ Ω _ _ (hv'.of_le (by simp)), singlePartial]

lemma projection {u : E m → E q} {x : E m} (h : DifferentiableAt ℝ u x)
    (i : Fin m) (j : Fin q) :
    partialD (fun y => u y j) i x = partialD u i x j := by
  let L : E q →L[ℝ] ℝ := EuclideanSpace.proj j
  change fderiv ℝ (L ∘ u) x _ = _
  rw [fderiv_comp x L.differentiableAt h, L.fderiv]
  rfl

theorem weakRepresentative : HarmonicKernelSpec.weakRepresentative := by
  intro m q D w hw hz
  have hf := (Lp.memLp w.fst).integrable (by norm_num)
  have hg := (Lp.memLp w.snd).integrable (by norm_num)
  have H (j : Fin q) := scalarRep D (fun x => w.fst x j) (fun i x => w.snd x i j)
    (IntegrableOn.locallyIntegrableOn ((EuclideanSpace.proj j : E q →L[ℝ] ℝ).integrable_comp hf))
    (fun i => IntegrableOn.locallyIntegrableOn ((EuclideanSpace.proj j : E q →L[ℝ] ℝ).integrable_comp
      ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin m => E q) i).integrable_comp hg)))
    (fun i => hw i j) (hz j)
  choose v hv hl he hd using H
  let u : E m → E q := fun x => WithLp.toLp 2 fun j => v j x
  have hc : ContDiffOn ℝ ∞ u D.domain := contDiffOn_euclidean.mpr hv
  refine ⟨u, ⟨hc, fun x hx j => (lap (v j) x).symm.trans (hl j x hx)⟩, ?_, ?_⟩
  · filter_upwards [ae_all_iff.mpr he] with x hx
    ext j
    exact hx j
  · have ha : ∀ᵐ x ∂D.measure, ∀ j i, w.snd x i j = partialD (v j) i x :=
      ae_all_iff.mpr fun j => ae_all_iff.mpr (hd j)
    filter_upwards [ha, ae_restrict_mem (isOpen_ball.measurableSet :
      MeasurableSet D.domain) (μ := euclideanVolume m)] with x hx hmem
    ext i j
    exact (hx j i).trans (projection ((hc.contDiffAt (isOpen_ball.mem_nhds hmem)).differentiableAt
      (by simp)) i j)


lemma smoothPartial {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Disk m} {f : E m → F} (hf : ContDiffOn ℝ ∞ f D.domain) (i : Fin m) :
    ContDiffOn ℝ ∞ (partialD f i) D.domain :=
  (hf.fderiv_of_isOpen isOpen_ball (by simp)).clm_apply contDiffOn_const

lemma swapPartial {D : Disk m} {f : E m → ℝ} (hf : ContDiffOn ℝ ∞ f D.domain)
    (i k : Fin m) {x : E m} (hx : x ∈ D.domain) :
    partialD (partialD f i) k x = partialD (partialD f k) i x := by
  have h := hf.contDiffAt (isOpen_ball.mem_nhds hx)
  have hd := (h.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  unfold partialD
  rw [fderiv_clm_apply hd (differentiableAt_const _),
      fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using h.isSymmSndFDerivAt (by simp) (EuclideanSpace.single k 1)
    (EuclideanSpace.single i 1)

lemma harmonicPartial {D : Disk m} {f : E m → ℝ} (hf : ContDiffOn ℝ ∞ f D.domain)
    (hl : ∀ x ∈ D.domain, P201Specs.laplacian f x = 0) (k : Fin m) :
    P201Specs.MeanValues.IsHarmonic (region D) (partialD f k) := by
  refine ⟨(smoothPartial hf k).of_le (by simp), ?_⟩
  intro x hx
  have hn : D.domain ∈ 𝓝 x := isOpen_ball.mem_nhds hx
  let A := fun i => partialD (partialD f i) i
  have he : (fun y => ∑ i, A i y) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hn] with y hy
    exact (lap f y).symm.trans (hl y hy)
  have hd (i : Fin m) (_ : i ∈ Finset.univ) : DifferentiableAt ℝ (A i) x :=
    ((smoothPartial (smoothPartial hf i) i).contDiffAt hn).differentiableAt (by simp)
  have hh := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_fun_sum hd, fderiv_const_apply] at hh
  rw [lap]
  calc
    _ = ∑ i, partialD (A i) k x := by
      apply Finset.sum_congr rfl
      intro i _
      have hs : partialD (partialD f k) i =ᶠ[𝓝 x] partialD (partialD f i) k := by
        filter_upwards [hn] with y hy using swapPartial hf k i hy
      exact (congrArg (fun L : E m →L[ℝ] ℝ => L (EuclideanSpace.single i 1))
        (hs.fderiv_eq (𝕜 := ℝ))).trans (swapPartial (smoothPartial hf i) k i hx)
    _ = 0 := by
      simpa only [sum_apply, zero_apply, partialD]
        using congrArg (fun L : E m →L[ℝ] ℝ => L (EuclideanSpace.single k 1)) hh

lemma normBound {F : Type} [NormedAddCommGroup F] (v : PiLp 2 (fun _ : Fin m => F))
    {B : ℝ} (hb : 0 ≤ B) (h : ∀ i, ‖v i‖ ≤ B) : ‖v‖ ≤ Real.sqrt m * B := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (by positivity)]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => pow_le_pow_left₀
    (norm_nonneg _) (h i) 2)

def massRoot (m : ℕ) (b : ℝ) := Real.sqrt ((volume : Measure (E m)).real (ball 0 b))

lemma l1Bound {F : Type} [NormedAddCommGroup F] (D : Disk m) {G : E m → F}
    (hG : MemLp G 2 D.measure) :
    (∫ y, ‖G y‖ ∂D.measure) ≤ massRoot m D.radius *
      Real.sqrt (∫ y, ‖G y‖ ^ 2 ∂D.measure) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (μ := D.measure) (f := fun _ => (1 : ℝ)) (g := fun y => ‖G y‖)
    (Eventually.of_forall fun _ => zero_le_one)
    (Eventually.of_forall fun _ => norm_nonneg _)
    (memLp_const _) (by simpa using hG.norm)
  have he : D.measure.real univ = (volume : Measure (E m)).real (ball 0 D.radius) := by
    simp [Measure.real, Disk.measure, domain, euclideanVolume, Measure.addHaar_ball_center]
  simpa only [one_mul, one_pow, integral_const, smul_eq_mul, mul_one, he,
    Real.rpow_two, ← Real.sqrt_eq_rpow, massRoot] using h

lemma scalarBound (hm : 1 ≤ m) {b : ℝ} (hb : 0 < b) (α : Multiset (Fin m)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D : Disk m, D.radius = b →
      ∀ x ∈ ball D.center (b / 2), ∀ f : E m → ℝ,
      P201Specs.MeanValues.IsHarmonic (region D) f →
      ∀ {F : Type} [NormedAddCommGroup F] (G : E m → F), MemLp G 2 D.measure →
      (∀ y ∈ D.domain, ‖f y‖ ≤ ‖G y‖) →
      ‖P102.U4.multiPartial f α x‖ ≤ C * Real.sqrt (∫ y, ‖G y‖ ^ 2 ∂D.measure) := by
  obtain ⟨K, hk, h⟩ := P201.DerivativesLiouville.interior_derivative_estimate hm α
  refine ⟨K / (b / 2) ^ (m + α.card) * massRoot m b, by unfold massRoot; positivity, ?_⟩
  intro D hr x hx f hf F _ G hG hle
  have hs : closedBall x (b / 2) ⊆ D.domain := by
    intro y hy
    rw [domain, hr, mem_ball]
    exact (dist_triangle y x D.center).trans_lt (by
      linarith [mem_ball.mp hx, mem_closedBall.mp hy])
  have hs' := ball_subset_closedBall.trans hs
  refine (h (region D) f hf x _ (half_pos hb) hs).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hi : IntegrableOn (fun y => ‖G y‖) D.domain volume :=
    (hG.integrable (by norm_num)).norm
  have hi' : IntegrableOn (fun y => ‖f y‖) (ball x (b / 2)) volume :=
    ((hf.1.continuousOn.norm.mono hs).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  refine (integral_mono_ae hi' (hi.mono_set hs') ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_ball] with y hy using hle y (hs' hy)
  · refine (setIntegral_mono_set hi (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun _ hy => hs' hy)).trans ?_
    rw [← hr]
    exact l1Bound D hG

lemma emptyPartial (f : E m → ℝ) :
    P102.U4.multiPartial f 0 = f := by
  simp [P102.U4.multiPartial, P102.U4.partialWord]

theorem interiorBounds : HarmonicKernelSpec.interiorBounds := by
  intro m q b hb
  by_cases hm : 1 ≤ m
  swap
  · exact ⟨1, one_pos, fun D => (hm D.dim_pos).elim⟩
  obtain ⟨K, hk, h0⟩ := scalarBound hm hb 0
  choose L hl h1 using fun i : Fin m => scalarBound hm hb {i}
  let M := ∑ i, L i
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => hl i
  let A := Real.sqrt q * K
  let B := Real.sqrt m * A
  let H := Real.sqrt m * (Real.sqrt m * (Real.sqrt q * M))
  have ha : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hH : 0 ≤ H := by unfold H; positivity
  refine ⟨1 + A + B + H, by positivity, ?_⟩
  intro D hr u hu x hx
  have hmem : x ∈ D.domain := by
    rw [domain, hr]
    exact ball_subset_ball (half_le_self hb.le) hx
  have hn : D.domain ∈ 𝓝 x := isOpen_ball.mem_nhds hmem
  constructor
  · intro hu2
    refine le_trans (b := A * Real.sqrt (∫ y, ‖u y‖ ^ 2 ∂D.measure)) ?_
      (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
    unfold A
    rw [mul_assoc]
    apply normBound _ (by positivity)
    intro j
    have ht := h0 D hr x hx _ (component hu j) u hu2
      (fun y _ => PiLp.norm_apply_le (u y) j)
    rwa [emptyPartial] at ht
  intro hg
  let N := Real.sqrt (∫ y, ‖jacobian u y‖ ^ 2 ∂D.measure)
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  let f := fun (i : Fin m) (j : Fin q) => partialD (fun y => u y j) i
  have hf (i j) : P201Specs.MeanValues.IsHarmonic (region D) (f i j) :=
    harmonicPartial (contDiffOn_euclidean.mp hu.1 j) (component hu j).2 i
  have hp (i j) (y) (hy : y ∈ D.domain) : f i j y = partialD u i y j :=
    projection ((hu.1.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt
      (by simp)) i j
  have hle (i j) (y) (hy : y ∈ D.domain) : ‖f i j y‖ ≤ ‖jacobian u y‖ := by
    rw [hp i j y hy]
    exact (PiLp.norm_apply_le (partialD u i y) j).trans (PiLp.norm_apply_le (jacobian u y) i)
  refine le_trans (b := (B + H) * N) ?_
    (mul_le_mul_of_nonneg_right (by linarith) hN)
  rw [add_mul]
  apply add_le_add
  · unfold B A
    rw [mul_assoc, mul_assoc]
    apply normBound _ (by positivity)
    intro i
    apply normBound _ (by positivity)
    intro j
    have ht := h0 D hr x hx _ (hf i j) (jacobian u) hg (hle i j)
    rw [emptyPartial, hp i j x hmem] at ht
    exact ht
  · unfold H
    rw [mul_assoc, mul_assoc, mul_assoc]
    apply normBound _ (by positivity)
    intro i
    apply normBound _ (by positivity)
    intro k
    apply normBound _ (by positivity)
    intro j
    have ht := h1 k D hr x hx _ (hf i j) (jacobian u) hg (hle i j)
    rw [singlePartial] at ht
    have he : f i j =ᶠ[𝓝 x] fun y => partialD u i y j := by
      filter_upwards [hn] with y hy using hp i j y hy
    have hd : partialD (f i j) k x = partialD (partialD u i) k x j := by
      exact (congrArg (fun T : E m →L[ℝ] ℝ => T (EuclideanSpace.single k 1))
        (he.fderiv_eq (𝕜 := ℝ))).trans (projection
          (((smoothPartial hu.1 i).contDiffAt hn).differentiableAt (by simp)) k j)
    rw [hd] at ht
    have hkm : L k ≤ M := Finset.single_le_sum (fun i _ => hl i) (Finset.mem_univ k)
    exact ht.trans (mul_le_mul_of_nonneg_right hkm hN)

end A056.HarmonicKernel
