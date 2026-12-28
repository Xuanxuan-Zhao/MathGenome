import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.InnerProductSpace.Calculus
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.PearsonVariation
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.PearsonTail
import Batteries.Tactic.OpenPrivate
noncomputable section
open ExpandedFA.Unbounded ExpandedFA.Semigroups.Stone MeasureTheory Filter Set
open scoped ENNReal Topology InnerProductSpace Real
namespace FourVolumeAnalysis.AN09
open WaveSpec SymmetricSpec FourVolumeAnalysis.AN09.Specs PearsonSpec
universe u v
variable {H₀ : Type u} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open private weightedIntegrals sumIntegrable from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.PearsonTail

private theorem shiftIntegral (f : ℝ → ℝ) (p : ℝ) :
    (∫ u in Ioi (0:ℝ), f (p+u)) = ∫ t in Ioi p, f t := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_left_eq_self ((Ioi p).indicator f) p]
  congr 1
  ext u
  simp [indicator, show p < p + u ↔ 0 < u by simp]

private theorem energies {ι : Type} [Countable ι] {σ : ι → ℝ} {N K B : ℝ}
    (hσ : ∀ i, 0 ≤ σ i) (hn : HasSum σ N) (f : ι → ℝ → ℝ)
    (hi : ∀ j, Integrable (f j)) (hp : ∀ j t, 0 ≤ f j t)
    (hb : ∀ j, (∫ t, f j t) ≤ K) (hB : ∀ j t, f j t ≤ B) (p : ℝ) :
    let G := fun u => ∑' j, σ j * f j (p+u)
    (∀ u, Summable fun j => σ j * f j (p+u)) ∧ IntegrableOn G (Ioi 0) ∧
    (∫ u in Ioi 0, G u) = ∑' j, σ j * ∫ t in Ioi p, f j t ∧
    (∫ u in Ioi 0, G u) ≤ K * N := by
  have ht := weightedIntegrals hσ hn hi hp hb
  have hs (t : ℝ) : Summable fun j => σ j * f j t :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (hσ j) (hp j t))
      (fun j => mul_le_mul_of_nonneg_left (hB j t) (hσ j)) (hn.mul_right B).summable
  let g := fun t => ∑' j, σ j * f j t
  have hg : Integrable g := by
    apply sumIntegrable (fun j => (hi j).const_mul (σ j))
      (fun j t => mul_nonneg (hσ j) (hp j t)) hs
    simpa only [Measure.restrict_univ, integral_const_mul] using (ht univ).1.summable
  refine ⟨fun u => hs _, ((measurePreserving_add_left volume p).integrable_comp_of_integrable hg).integrableOn,
    (shiftIntegral g p).trans (ht (Ioi p)).1.tsum_eq.symm,
    (shiftIntegral g p).trans_le (ht (Ioi p)).2⟩

private theorem quadraticBound {g f h : ℝ → ℝ} (cg : Continuous g) (pg : ∀ t, 0 ≤ g t)
    (hf : IntegrableOn f (Ioi 0)) (hh : IntegrableOn h (Ioi 0))
    (hb : ∀ t u : ℝ, 2*t*g u ≤ t^2*f u + h u) :
    IntegrableOn g (Ioi 0) ∧ (∫ u in Ioi 0, g u)^2 ≤
      (∫ u in Ioi 0, f u) * ∫ u in Ioi 0, h u := by
  have hi : IntegrableOn g (Ioi 0) := (hf.add hh).mono' cg.aestronglyMeasurable
    (Eventually.of_forall fun u => by
      rw [Real.norm_of_nonneg (pg u)]
      change g u ≤ f u + h u
      linarith [hb 1 u, pg u])
  refine ⟨hi, ?_⟩
  have hd : discrim (∫ u in Ioi 0, f u) (-2 * ∫ u in Ioi 0, g u)
      (∫ u in Ioi 0, h u) ≤ 0 := by
    apply discrim_le_zero
    intro t
    have ht := integral_mono (hi.const_mul (2*t)) ((hf.const_mul (t^2)).add hh) (hb t)
    simp only [Pi.add_apply] at ht
    rw [integral_add (hf.const_mul _) hh, integral_const_mul, integral_const_mul] at ht
    linarith
  unfold discrim at hd
  linarith

private theorem pointBound {C : H₀ →L[ℂ] H} {a : Index C → H₀} {b : Index C → H}
    (z w : H₀)
    (he : HasSum (fun j : Index C => ((singularSeqValue C j : ℂ) * ⟪a j, z⟫_ℂ) • b j) (C z))
    (U : UnitaryGroup H) (J : H₀ →L[ℂ] H) (p k u t : ℝ)
    (hs : Summable fun j : Index C => singularSeqValue C j * ‖⟪a j,z⟫_ℂ‖^2)
    (ht : Summable fun j : Index C => singularSeqValue C j *
      ‖⟪ContinuousLinearMap.adjoint J (U.operators (p-k) (b j)),w⟫_ℂ‖^2) :
    2*t*‖⟪U.operators (k+u) (J w), Complex.I • U.operators (p+u) (C z)⟫_ℂ‖ ≤
      t^2*(∑' j : Index C, singularSeqValue C j * ‖⟪a j,z⟫_ℂ‖^2) +
      ∑' j : Index C, singularSeqValue C j *
      ‖⟪ContinuousLinearMap.adjoint J (U.operators (p-k) (b j)),w⟫_ℂ‖^2 := by
  rw [inner_smul_right, norm_mul, Complex.norm_I, one_mul,
    show p+u = (k+u)+(p-k) by ring, U.add_time (k+u) (p-k), LinearIsometryEquiv.inner_map_map]
  let L := (innerSL ℂ (J w)).comp (U.operators (p-k)).toLinearIsometry.toContinuousLinearMap
  have hL := L.hasSum he
  apply le_of_tendsto_of_tendsto (hL.norm.const_mul (2*t))
    ((hs.hasSum.const_mul (t^2)).add ht.hasSum)
  filter_upwards [] with s
  refine (mul_le_mul_of_nonneg_right (show 2*t ≤ 2*|t| by linarith [le_abs_self t])
    (norm_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity : 0 ≤ 2*|t|)).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  simp only [L, ContinuousLinearMap.comp_apply, map_smul, norm_smul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg j.property.le, innerSL_apply_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    ContinuousLinearMap.adjoint_inner_left, norm_inner_symm (U.operators (p-k) (b j)) (J w)]
  have h := mul_nonneg j.property.le
    (sq_nonneg (|t| * ‖⟪a j,z⟫_ℂ‖ - ‖⟪J w,U.operators (p-k) (b j)⟫_ℂ‖))
  rw [sub_sq, mul_pow, sq_abs] at h
  linarith

omit [CompleteSpace H] in
private theorem variationBound (Z : ℝ → H) (hd : ∀ t, HasDerivAt Z (deriv Z t) t)
    (cd : Continuous (deriv Z)) (q r B : ℝ)
    (ht : Tendsto (fun u => ‖Z (q+u) - Z (r+u)‖^2) atTop (𝓝 0))
    (hp : ∀ p k : ℝ, min q r ≤ p →
      let g := fun u : ℝ => ‖⟪Z (k+u), deriv Z (p+u)⟫_ℂ‖
      IntegrableOn g (Ioi 0) ∧ (∫ u in Ioi 0, g u) ≤ B) :
    ‖Z q - Z r‖ ^ 2 ≤ 8 * B := by
  let := InnerProductSpace.rclikeToReal ℂ H
  let D := fun u => Z (q+u) - Z (r+u)
  let E := fun u => deriv Z (q+u) - deriv Z (r+u)
  let F := fun u => ‖D u‖^2
  let d := fun u => 2 * ⟪D u,E u⟫_ℝ
  have hD (u : ℝ) : HasDerivAt D (E u) u :=
    (HasDerivAt.comp_const_add q u (hd _)).sub (HasDerivAt.comp_const_add r u (hd _))
  have hF (u : ℝ) : HasDerivAt F (d u) u := (hD u).norm_sq
  have cD : Continuous D := continuous_iff_continuousAt.mpr fun u => (hD u).continuousAt
  have cE : Continuous E := by unfold E; fun_prop
  have c : Continuous d := by unfold d; fun_prop
  let g := fun p k u : ℝ => ‖⟪Z (k+u), deriv Z (p+u)⟫_ℂ‖
  let G := fun u => 2 * ((g q q u + g r q u) + (g q r u + g r r u))
  have hb (u : ℝ) : ‖d u‖ ≤ G u := by
    unfold d G g
    rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (Complex.abs_re_le_norm ⟪D u,E u⟫_ℂ).trans ?_
    unfold D E
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_sub_le _ _))
  obtain ⟨i₁,b₁⟩ := hp q q (min_le_left _ _)
  obtain ⟨i₂,b₂⟩ := hp r q (min_le_right _ _)
  obtain ⟨i₃,b₃⟩ := hp q r (min_le_left _ _)
  obtain ⟨i₄,b₄⟩ := hp r r (min_le_right _ _)
  have iG : IntegrableOn G (Ioi 0) :=
    ((i₁.add i₂).add (i₃.add i₄)).const_mul 2
  have id' : IntegrableOn d (Ioi 0) := iG.mono' c.aestronglyMeasurable (Eventually.of_forall hb)
  have h := (norm_integral_le_integral_norm (μ := volume.restrict (Ioi 0)) d).trans
    (integral_mono id'.norm iG hb)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ => hF u) id' ht, zero_sub, norm_neg,
    Real.norm_of_nonneg (show 0 ≤ F 0 from sq_nonneg _)] at h
  simp only [F,D,add_zero,G,g] at h
  have hadd := integral_add (i₁.add i₂) (i₃.add i₄)
  simp only [Pi.add_apply] at hadd
  rw [integral_const_mul, hadd,
    integral_add i₁ i₂, integral_add i₃ i₄] at h
  linarith

set_option maxHeartbeats 1200000 in
theorem pearsonVariation : PearsonSpec.variation.{u,v} := by
  intro H₀ _ _ _ H _ _ _ A₀ A h₀ h J C hd hc
  obtain ⟨a,b,ha,hb,he,hn,ht⟩ := pearsonTail A₀ A h₀ h J C hd hc
  refine ⟨a,b,ha,hb,he,hn,?_⟩
  intro x w hw hp hm hwx
  obtain ⟨hs,hM,hT,hF⟩ := ht x w hw hp hm hwx
  refine ⟨hs,hM,hT,?_⟩
  let y := fun t : ℝ => waveEvolutionValue A₀ h₀ (-t) x
  let Z := fun t : ℝ => waveEvolutionValue A h t (J (y t))
  let σ := fun j : Index C => singularSeqValue C j
  let K := 2 * π * lpNorm w ∞ volume
  let M := K * schattenNormValue 1 C
  let T := tail C a y
  have hσ (j : Index C) : 0 ≤ σ j := j.property.le
  have pos (p : ℝ) : 0 ≤ T p := tsum_nonneg fun j =>
    mul_nonneg (hσ j) (integral_nonneg fun _ => sq_nonneg _)
  have pm : 0 ≤ M := (pos 0).trans (hM 0)
  obtain ⟨V,hV,eV⟩ := waveStoneGroup A₀ h₀
  obtain ⟨U,hU,eU⟩ := waveStoneGroup A h
  obtain ⟨_,_,cont,d⟩ := (duhamelForIdentification A₀ A h₀ h J C).2 hd V U hV hU x
  have eZ : DuhamelSpec.orbit V U J x = Z := by
    ext t
    simp only [DuhamelSpec.orbit, eU, eV, Z, y]
  rw [eZ] at d
  have dz : deriv Z = fun t => Complex.I • DuhamelSpec.orbit V U C x t :=
    funext fun t => (d t).deriv
  have cd : Continuous (deriv Z) := dz.symm ▸ cont
  have cz : Continuous Z := continuous_iff_continuousAt.mpr fun t => (d t).continuousAt
  let f := fun (v : H₀) (t : ℝ) => ‖⟪v,y t⟫_ℂ‖^2
  have spec (v : H₀) : Integrable (f v) ∧ (∫ t, f v t) ≤ K * ‖v‖^2 :=
    spectralPairing_bound A₀ h₀ x v w hw hp hm hwx
  have vf (v : H₀) (t : ℝ) : f v t ≤ (‖v‖ * ‖x‖)^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    unfold y
    rw [← eV]
    simpa using norm_inner_le_norm (𝕜 := ℂ) v (V.operators (-t) x)
  have pair (p k : ℝ) :
      let g := fun u : ℝ => ‖⟪Z (k+u), deriv Z (p+u)⟫_ℂ‖
      IntegrableOn g (Ioi 0) ∧
      (∫ u in Ioi 0, g u) ≤ ‖J‖ * Real.sqrt M * Real.sqrt (T p) := by
    let g := fun u : ℝ => ‖⟪Z (k+u), deriv Z (p+u)⟫_ℂ‖
    let v := fun j => ContinuousLinearMap.adjoint J (U.operators (p-k) (b j))
    have hv (j : Index C) : ‖v j‖ ≤ ‖J‖ := by
      simpa only [LinearIsometryEquiv.norm_map, hb.1 j, mul_one] using
        (ContinuousLinearMap.adjoint J).le_opNorm (U.operators (p-k) (b j))
    obtain ⟨sa,ia,ea,_⟩ := energies (K := K) (B := ‖x‖^2) hσ hn (fun j => f (a j))
      (fun j => (spec _).1) (fun _ _ => sq_nonneg _)
      (fun j => by simpa only [ha.1 j, one_pow, mul_one] using (spec (a j)).2)
      (fun j t => by simpa only [ha.1 j, one_mul] using vf (a j) t) p
    have pk : 0 ≤ K := mul_nonneg (by positivity) lpNorm_nonneg
    obtain ⟨sb,ib,_,eb⟩ := energies (K := K * ‖J‖^2) (B := (‖J‖ * ‖x‖)^2)
      hσ hn (fun j => f (v j)) (fun j => (spec _).1) (fun _ _ => sq_nonneg _)
      (fun j => (spec _).2.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hv j) 2) pk))
      (fun j t => (vf _ _).trans (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (hv j) (norm_nonneg _)) 2)) k
    have cg : Continuous g := by unfold g; fun_prop
    obtain ⟨ig,bg⟩ := quadraticBound cg (fun _ => norm_nonneg _) ia ib (by
      intro t u
      unfold g
      rw [dz]
      simp only [DuhamelSpec.orbit, eV, Z, y, ← eU]
      exact pointBound (y (p+u)) (y (k+u)) (he _) U J p k u t (sa u) (sb u))
    refine ⟨ig, ?_⟩
    rw [ea] at bg
    have hsq := bg.trans (mul_le_mul_of_nonneg_left eb (pos p))
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt pm, Real.sq_sqrt (pos p)]
    exact hsq.trans_eq (by change T p * (K * ‖J‖ ^ 2 * schattenNormValue 1 C) =
                             ‖J‖ ^ 2 * M * T p
                           unfold M
                           ring)
  refine ⟨pair, ?_⟩
  intro q r
  have lim : Tendsto (fun u => ‖Z (q+u) - Z (r+u)‖^2) atTop (𝓝 0) := by
    have l := (hT.comp (tendsto_atTop_add_const_right atTop (min q r) tendsto_id)).const_mul
      (|q-r| * ‖C‖)
    rw [mul_zero] at l
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l
      (fun _ => sq_nonneg _) (hF q r)
  dsimp only
  rw [mul_assoc 8, mul_assoc 8]
  apply variationBound Z (fun t => (d t).differentiableAt.hasDerivAt) cd q r _ lim
  intro p k hmin
  refine ⟨(pair p k).1, (pair p k).2.trans ?_⟩
  apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
  apply Summable.tsum_le_tsum _ (hs p) (hs (min q r))
  intro j
  apply mul_le_mul_of_nonneg_left _ (hσ j)
  exact setIntegral_mono_set (spec (a j)).1.integrableOn
    (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ hx => hmin.trans_lt hx)

end FourVolumeAnalysis.AN09
