import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.VectorTorus
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.TorusDecay
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.VectorTests
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.BilinearBound
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.SeparateBilinear

open ExpandedFA.PartIV.Periodic JointAnalysis.AN07 JointAnalysis.AN07.TorusProductSpec
open Filter TopologicalSpace
open scoped Topology
noncomputable section
namespace JointAnalysis.AN11.VectorTorus

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
    [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E]
    [T2Space E] [LocallyConvexSpace ℝ E] [CompleteSpace E]
    {a b : ℕ}

-- Control finitely many seminorm tails simultaneously by taking their union.
private lemma absSum {ι : Type} (u : ι → E)
    (h : ∀ q : Seminorm ℂ E, Continuous q → Summable (fun i => q (u i))) :
    Summable u := by
  classical
  obtain ⟨_, hb, _⟩ := C02_01.converse ℂ E ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  apply summable_iff_vanishing.mpr
  intro V hV
  obtain ⟨⟨s, r⟩, hr, hs⟩ := hb.mem_iff.mp hV
  have H (q : {q : Seminorm ℂ E // Continuous q}) (hq : q ∈ s) :
      ∃ t : Finset ι, ∀ w : Finset ι, Disjoint w t → (∑ i ∈ w, q.val (u i)) < r q :=
    (h q.val q.property).vanishing (Iio_mem_nhds (hr q hq))
  choose! t ht using H
  refine ⟨s.biUnion t, fun w hw => hs ?_⟩
  intro q hq
  exact lt_of_le_of_lt (w.le_sum_of_subadditive q.val (map_zero q.val).le
    (map_add_le_add q.val) u) (ht q hq w (hw.mono_right (Finset.subset_biUnion_of_mem t hq)))

variable (B : Smooth ℂ a →ₗ[ℂ] Smooth ℂ b →ₗ[ℂ] E)

private def term (h : Smooth ℂ (a+b)) (p : Lattice a × Lattice b) : E :=
  testFourierCoeffCLM ((blocks a b ℤ).symm p) h • B (character p.1) (character p.2)

omit [Module ℝ E] [IsScalarTower ℝ ℂ E] [IsUniformAddGroup E] [ContinuousSMul ℂ E]
    [T2Space E] [LocallyConvexSpace ℝ E] [CompleteSpace E] in
private lemma estimateSum (hc : Continuous (fun z : Smooth ℂ a × Smooth ℂ b => B z.1 z.2))
    (q : Seminorm ℂ E) (hq : Continuous q) :
    ∃ (M : ℝ) (m : ℕ), ∀ h : Smooth ℂ (a+b),
      Summable (fun p => q (term B h p)) ∧
      ∑' p, q (term B h p) ≤ M * smoothPartialSeminorm ℂ (a+b) m h := by
  obtain ⟨_, ha, pa⟩ := D04_04.smoothTopology a
  obtain ⟨_, hb, pb⟩ := D04_04.smoothTopology b
  obtain ⟨i,j,C,hC,H⟩ := BilinearBound.increasingBound pa pb ha hb B hc q hq
  obtain ⟨D,m,_,hD⟩ := TorusDecay.decay a b (i+j)
  let A := C * (1 + 2 * Real.pi)^i * (1 + 2 * Real.pi)^j
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨A * D, m, fun h => ?_⟩
  let w := fun p : Lattice a × Lattice b => 1 + frequencyNorm p.1 + frequencyNorm p.2
  let v := fun p => w p ^ (i+j) * ‖testFourierCoeff h ((blocks a b ℤ).symm p)‖
  have hv : Summable v := (hD h).1
  have H' (p) : q (term B h p) ≤ A * v p := by
    have hx := frequencyNorm_nonneg p.1
    have hy := frequencyNorm_nonneg p.2
    have h1 : 1 + frequencyNorm p.1 ≤ w p := by unfold w; linarith
    have h2 : 1 + frequencyNorm p.2 ≤ w p := by unfold w; linarith
    have h3 := (TorusDecay.characterBound a i p.1).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 i) (by positivity))
    have h4 := (TorusDecay.characterBound b j p.2).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 j) (by positivity))
    unfold term
    rw [map_smul_eq_mul, testFourierCoeffCLM_apply]
    refine (mul_le_mul_of_nonneg_left ((H _ _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left h3 hC.le) h4 (apply_nonneg _ _)
        (by have hw := (show 0 ≤ 1 + frequencyNorm p.1 by positivity).trans h1; positivity)))
      (norm_nonneg _)).trans ?_
    unfold A v
    rw [pow_add]
    exact le_of_eq (by ring)
  have hs := Summable.of_nonneg_of_le (fun p => apply_nonneg q (term B h p)) H' (hv.mul_left A)
  refine ⟨hs, (hs.tsum_le_tsum H' (hv.mul_left A)).trans ?_⟩
  rw [tsum_mul_left, mul_assoc A D]
  exact mul_le_mul_of_nonneg_left (hD h).2.1 hA

private lemma extendCharacters
    (hc : Continuous (fun z : Smooth ℂ a × Smooth ℂ b => B z.1 z.2)) :
    ∃ K : Smooth ℂ (a+b) →L[ℂ] E, ∀ n : Lattice (a+b),
      K (character n) = B (character (blocks a b ℤ n).1) (character (blocks a b ℤ n).2) := by
  have hs (h) : Summable (term B h) := by
    apply absSum
    intro q hq
    obtain ⟨_,_,H⟩ := estimateSum B hc q hq
    exact (H h).1
  let L : Smooth ℂ (a+b) →ₗ[ℂ] E :=
    { toFun := fun h => ∑' p, term B h p
      map_add' := by
        intro f g
        rw [← (hs f).tsum_add (hs g)]
        apply tsum_congr
        intro p
        simp only [term, map_add, add_smul]
      map_smul' := by
        intro c f
        simp only [RingHom.id_apply, ← (hs f).tsum_const_smul c]
        apply tsum_congr
        intro p
        simp only [term, map_smul, smul_assoc] }
  have hl : Continuous L := by
    obtain ⟨he,_⟩ := C02_01.converse ℂ E ⟨⟨inferInstance,inferInstance⟩,inferInstance⟩
    rw [continuous_iff_continuousAt]
    intro x
    apply (he.tendsto_nhds L (L x)).mpr
    intro q ε hε
    obtain ⟨M,m,H⟩ := estimateSum B hc q.val q.property
    let p := smoothPartialSeminorm ℂ (a+b) m
    have hp : Continuous p := (D04_04.smoothTopology (a+b)).2.2.continuous_seminorm m
    have hcont : Continuous (fun y => M * p (y - x)) :=
      continuous_const.mul (hp.comp (continuous_id.sub continuous_const))
    have hx : M * p (x - x) < ε := by simpa using hε
    filter_upwards [hcont.continuousAt (Iio_mem_nhds hx)] with y hy
    rw [← map_sub]
    refine lt_of_le_of_lt (le_trans ?_ (H (y-x)).2) hy
    exact le_of_tendsto_of_tendsto'
      (q.property.continuousAt.tendsto.comp (hs (y-x)).hasSum)
      (H (y-x)).1.hasSum (fun s =>
        s.le_sum_of_subadditive q.val (map_zero q.val).le (map_add_le_add q.val) _)
  refine ⟨⟨L,hl⟩, fun n => ?_⟩
  change ∑' p, term B (character n) p = _
  rw [← (hasSum_ite_eq (blocks a b ℤ n)
    (B (character (blocks a b ℤ n).1) (character (blocks a b ℤ n).2))).tsum_eq]
  apply tsum_congr
  intro p
  simp only [term, testFourierCoeffCLM_apply, testFourierCoeff_character, Equiv.symm_apply_eq]
  split_ifs with hp
  · subst p
    rw [one_smul]
  · rw [zero_smul]

omit [Module ℝ E] [IsScalarTower ℝ ℂ E] [IsUniformAddGroup E] [ContinuousSMul ℂ E]
    [LocallyConvexSpace ℝ E] [CompleteSpace E] in
private lemma extChars {d : ℕ} (L K : Smooth ℂ d →L[ℂ] E)
    (h : ∀ n, L (character n) = K (character n)) : L = K := by
  apply ContinuousLinearMap.ext
  intro x
  have hs := (D04_04.fourierExpansion d x).2
  apply (L.hasSum hs).unique
  simpa only [Function.comp_def, map_smul, h] using K.hasSum hs

private def leftTensor (g : Smooth ℂ b) : Smooth ℂ a →L[ℂ] Smooth ℂ (a+b) where
  toFun f := tensor f g
  map_add' f f' := by
    apply Subtype.ext
    funext x
    exact add_mul (f.val (blocks a b _ x).1) (f'.val (blocks a b _ x).1) (g.val (blocks a b _ x).2)
  map_smul' c f := by
    apply Subtype.ext
    funext x
    exact mul_assoc c (f.val (blocks a b _ x).1) (g.val (blocks a b _ x).2)
  cont := (TorusProduct.joint a b).comp (continuous_id.prodMk continuous_const)

private def rightTensor (f : Smooth ℂ a) : Smooth ℂ b →L[ℂ] Smooth ℂ (a+b) where
  toFun g := tensor f g
  map_add' g g' := by
    apply Subtype.ext
    funext x
    exact mul_add (f.val (blocks a b _ x).1) (g.val (blocks a b _ x).2) (g'.val (blocks a b _ x).2)
  map_smul' c g := by
    apply Subtype.ext
    funext x
    exact mul_left_comm (f.val (blocks a b _ x).1) c (g.val (blocks a b _ x).2)
  cont := (TorusProduct.joint a b).comp (continuous_const.prodMk continuous_id)

theorem correspondence : VectorTorusSpec.correspondence := by
  intro E _ _ _ _ _ _ _ _ _ _ a b B
  dsimp only
  have joint := ExpandedFA.P1.separately_continuous_bilinear_continuous
    (D04_04.smoothTopology a).1.1 B
  constructor
  · constructor
    · rintro ⟨hl,hr⟩
      obtain ⟨K,hK⟩ := extendCharacters B (joint hl hr)
      refine ⟨K, ?_, ?_⟩
      · intro f g
        -- Fourier uniqueness in each variable reduces the identity to a pair of characters.
        suffices h : K.comp (leftTensor g) = (⟨B.flip g, hl g⟩ : Smooth ℂ a →L[ℂ] E) from
          DFunLike.congr_fun h f
        apply extChars
        intro i
        suffices h : K.comp (rightTensor (character i)) =
            (⟨B (character i), hr _⟩ : Smooth ℂ b →L[ℂ] E) from DFunLike.congr_fun h g
        apply extChars
        intro j
        change K (tensor (character i) (character j)) = B (character i) (character j)
        let n := (blocks a b ℤ).symm (i,j)
        have hn : blocks a b ℤ n = (i,j) := Equiv.apply_symm_apply _ _
        have hh := hK n
        rw [TorusProduct.chars a b n, hn] at hh
        exact hh
      · intro L hL
        apply extChars
        intro n
        rw [hK, TorusProduct.chars a b n, hL]
    · rintro ⟨K,hK,_⟩
      constructor
      · intro g
        simp_rw [← hK]
        exact (K.comp (leftTensor g)).continuous
      · intro f
        rw [show ⇑(B f) = ⇑(K.comp (rightTensor f)) from funext fun g => (hK f g).symm]
        exact (K.comp (rightTensor f)).continuous
  · constructor
    · rintro ⟨hl,hr⟩
      let A : Smooth ℂ a →ₗ[ℂ] Smooth ℂ b →L[ℂ] E :=
        { toFun := fun f => ⟨B f, hr f⟩
          map_add' := fun f g => ContinuousLinearMap.ext fun x => by
            change B (f + g) x = B f x + B g x
            rw [map_add, LinearMap.add_apply]
          map_smul' := fun c f => ContinuousLinearMap.ext fun x => by
            change B (c • f) x = c • B f x
            rw [map_smul, LinearMap.smul_apply] }
      refine ⟨⟨A, ContinuousLinearMap.continuous_of_continuous_uncurry A (joint hl hr)⟩,
        fun _ _ => rfl, fun T hT => ?_⟩
      exact ContinuousLinearMap.ext fun f => ContinuousLinearMap.ext fun g => hT f g
    · rintro ⟨A,hA,_⟩
      constructor
      · intro g
        simp_rw [← hA]
        exact (continuous_eval_const g).comp A.continuous
      · intro f
        rw [show ⇑(B f) = ⇑(A f) from funext fun g => (hA f g).symm]
        exact (A f).continuous

end JointAnalysis.AN11.VectorTorus
