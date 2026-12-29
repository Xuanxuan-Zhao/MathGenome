import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.FluxProduct
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Spatial
import MathGenome.Internal.LinearPDE.P201.Elliptic.InteriorH2

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory P201 P201.InteriorTesting
open scoped ENNReal
namespace FourVolumes.EQ01.FluxProduct

theorem fluxL2 : Spec.fluxL2 := by
  intro n Ω A u hA
  apply MemLp.of_eval_piLp
  intro i
  change MemLp (fun x => ∑ j, A x i j * hFirstDerivative u j x) 2 _
  exact memLp_finsetSum _ fun j _ => (hA i j).mul (Lp.memLp _)

theorem testing : Spec.testing := by
  intro n hn Ω F f hF
  constructor
  · intro h v
    have he (φ : Test ℝ Ω) (w : H10 ℝ Ω)
        (hw : hZeroUnderlying Ω w = P102.U4.testToDomainLp Ω 2 φ) :
        P201Specs.negativeDivergenceDistribution Ω (hF.toLp F) φ = f w := by
      rw [negativeDivergenceDistribution_pairing, ← h φ w hw]
      apply integral_congr_ae
      filter_upwards [hF.coeFn_toLp] with x hx
      rw [hx]
    rw [← energyTesting hn Ω (hF.toLp F) f he v]
    apply integral_congr_ae
    filter_upwards [hF.coeFn_toLp] with x hx
    rw [hx]
  · intro h φ w hw
    rw [← h w]
    apply integral_congr_ae
    filter_upwards [smooth_gradient_ae Ω w.val φ hw] with x hx
    rw [hx]

variable {n : ℕ} {Ω : Domain n}
local notation "R" => P102.U4.regularDistribution
local notation "D" => P102.U4.distributionPartial
local notation "μ" => domainMeasure

private lemma pair {a : Space n → ℝ} {p : ℝ≥0∞} (ha : MemLp a p (μ Ω)) (hp : 1 ≤ p)
    (φ : Test ℝ Ω) : R Ω a φ = ∫ x in Ω, a x * φ x :=
  P102.U4.regular_pairing n ℝ Ω a
    (locallyIntegrableOn_of_locallyIntegrable_restrict (ha.locallyIntegrable hp)) φ

private lemma regCongr {a b : Space n → ℝ} (ha : MemLp a 2 (μ Ω))
    (h : a =ᵐ[μ Ω] b) : R Ω a = R Ω b := by
  ext φ
  rw [pair ha (by norm_num), pair (ha.ae_eq h) (by norm_num)]
  exact integral_congr_ae (h.mono fun _ hx => congrArg (· * _) hx)

private lemma testLp (φ : Test ℝ Ω) : MemLp φ 2 (μ Ω) :=
  φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport

private lemma regAdd {a b : Space n → ℝ} (ha : MemLp a 2 (μ Ω))
    (hb : MemLp b 2 (μ Ω)) : R Ω (fun x => a x + b x) = R Ω a + R Ω b := by
  ext φ
  change R Ω (a + b) φ = R Ω a φ + R Ω b φ
  rw [pair (ha.add hb) (by norm_num), pair ha (by norm_num), pair hb (by norm_num)]
  simp only [Pi.add_apply, add_mul]
  exact integral_add (ha.integrable_mul (testLp φ)) (hb.integrable_mul (testLp φ))

private lemma regSum (a : Fin n → Space n → ℝ) (ha : ∀ i, MemLp (a i) 2 (μ Ω)) :
    R Ω (fun x => ∑ i, a i x) = ∑ i, R Ω (a i) := by
  ext φ
  simp only [sum_apply]
  rw [pair (memLp_finsetSum _ fun i _ => ha i) (by norm_num)]
  simp_rw [pair (ha _) (by norm_num), Finset.sum_mul]
  exact integral_finsetSum _ fun i _ => (ha i).integrable_mul (testLp φ)

private lemma Dpair (i : Fin n) (T : Distribution ℝ Ω) (φ : Test ℝ Ω) :
    D {i} T φ = -T (P102.U4.testPartialWord Ω [i] φ) := by
  simp [P102.U4.distributionPartial]

private lemma localized (φ : Test ℝ Ω) (a : Space n → ℝ) (b : Fin n → Space n → ℝ)
    (ha : MemLp a ∞ (μ Ω)) (hb : ∀ i, MemLp (b i) ∞ (μ Ω))
    (hd : ∀ i, D {i} (R Ω a) = R Ω (b i)) :
    ∃ w : H10 ℝ Ω, (hUnderlying Ω 1 w.val : Space n → ℝ) =ᵐ[μ Ω] (a * ⇑φ) ∧
      ∀ i, (hFirstDerivative w.val i : Space n → ℝ) =ᵐ[μ Ω]
        (a * ⇑(P102.U4.testPartialWord Ω [i] φ) + b i * ⇑φ) := by
  have mult (ψ : Test ℝ Ω) (f : Space n → ℝ) (hf : MemLp f ∞ (μ Ω)) :
      R Ω (f * ⇑ψ) = P102.U4.distributionMultiplier
        ⟨ψ, ψ.contDiff.contDiffOn⟩ (R Ω f) := by
    ext η
    change R Ω (f * ⇑ψ) η =
      R Ω f (P102.U4.coefficientTestProduct ⟨ψ, ψ.contDiff.contDiffOn⟩ η)
    rw [pair (hf.mul (testLp ψ) : MemLp _ 2 _) (by norm_num), pair hf le_top]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => mul_assoc (f x) (ψ x) (η x)
  let ψ i := P102.U4.testPartialWord Ω [i] φ
  have hu : MemLp (a * ⇑φ) 2 (μ Ω) := ha.mul (testLp φ)
  have hv (i) : MemLp (a * ⇑(ψ i) + b i * ⇑φ) 2 (μ Ω) :=
    (ha.mul (testLp _)).add ((hb i).mul (testLp _))
  have he (i) : D {i} (R Ω (hu.toLp _)) = R Ω ((hv i).toLp _) := by
    rw [← regCongr hu hu.coeFn_toLp.symm, ← regCongr (hv i) (hv i).coeFn_toLp.symm,
      mult φ a ha, P102.U4.distributionMultiplier_productRule, hd]
    have hc : P102.U4.coefficientPartial i ⟨φ, φ.contDiff.contDiffOn⟩ =
        (⟨ψ i, (ψ i).contDiff.contDiffOn⟩ : P102.U4.SmoothCoefficient ℝ Ω) := by
      apply Subtype.ext
      exact (P102.U4.testPartialWord_coe Ω [i] φ).symm
    rw [hc, ← mult (ψ i) a ha, ← mult φ _ (hb i)]
    exact (regAdd (ha.mul (testLp _)) ((hb i).mul (testLp _))).symm
  obtain ⟨v, hvu, hvd⟩ := InteriorH2.h1FromWeakDerivatives Ω (hu.toLp _)
    (fun i => (hv i).toLp _) he
  have heq : (hUnderlying Ω 1 v : Space n → ℝ) =ᵐ[μ Ω] a * ⇑φ := by
    rw [hvu]
    exact hu.coeFn_toLp
  have hs : P102.U4.HasCompactSupportIn (hUnderlying Ω 1 v) := by
    refine ⟨⟨tsupport φ, φ.hasCompactSupport⟩, φ.tsupport_subset, ?_⟩
    filter_upwards [heq] with x hx h
    rw [hx, Pi.mul_apply, image_eq_zero_of_notMem_tsupport h, mul_zero]
  refine ⟨⟨v, InteriorH2.compactSupport_mem_hZero Ω v hs⟩, heq, fun i => ?_⟩
  change (hFirstDerivative v i : Space n → ℝ) =ᵐ[μ Ω] _
  rw [hvd]
  exact (hv i).coeFn_toLp

private abbrev Scalar (Ω : Domain n) := P201.Lp ℝ Ω 2

private def value (g : Scalar Ω) (v : H ℝ Ω 1) := inner ℝ g (hUnderlying Ω 1 v)
private def derivPair (i : Fin n) (g : Scalar Ω) (v : H ℝ Ω 1) :=
  -inner ℝ g (firstDerivativeMap Ω i v)

private lemma scalarPair (g h : Scalar Ω) :
    inner ℝ g h = ∫ x in Ω, g x * h x := by
  rw [L2.inner_def]
  simp [RCLike.inner_apply, mul_comm, P201.domainMeasure, P201Specs.domainMeasure]

private def Represents (T : Distribution ℝ Ω) (l : H ℝ Ω 1 → ℝ) :=
  Continuous l ∧ ∀ (v : H ℝ Ω 1) (φ : Test ℝ Ω),
    hUnderlying Ω 1 v = P102.U4.testToDomainLp Ω 2 φ → l v = T φ

private lemma uniqueRep {T : Distribution ℝ Ω} {l m : H ℝ Ω 1 → ℝ}
    (hl : Represents T l) (hm : Represents T m) (w : H10 ℝ Ω) : l w.val = m w.val := by
  have hs : ((P102.U4.smoothSobolevSubmodule ℝ Ω 1 2).comap
      (P201Specs.hToW ℝ Ω 1).toLinearMap : Set (H ℝ Ω 1)) ⊆
      {v | l v = m v} := by
    rintro v ⟨φ, hφ⟩
    exact (hl.2 v φ hφ.symm).trans (hm.2 v φ hφ.symm).symm
  exact closure_minimal hs (isClosed_eq hl.1 hm.1) w.property

private lemma valueRep (g : Scalar Ω) : Represents (R Ω g) (value g) := by
  refine ⟨continuous_const.inner (hUnderlying Ω 1).continuous, ?_⟩
  intro v φ hv
  rw [value, scalarPair, hv, pair (Lp.memLp g) (by norm_num)]
  apply integral_congr_ae
  filter_upwards [P102.U4.testToDomainLp_ae Ω 2 φ] with x hx
  rw [hx]

private lemma derivRep (i : Fin n) (g : Scalar Ω) :
    Represents (D {i} (R Ω g)) (derivPair i g) := by
  refine ⟨(continuous_const.inner (firstDerivativeMap Ω i).continuous).neg, ?_⟩
  intro v φ hv
  rw [derivPair, scalarPair, firstDerivativeMap_apply, smooth_firstDerivative Ω v φ hv,
    Dpair, pair (Lp.memLp g) (by norm_num)]
  congr 1
  apply integral_congr_ae
  filter_upwards [P102.U4.testToDomainLp_ae Ω 2 (P102.U4.testPartialWord Ω [i] φ)] with x hx
  rw [hx]

private lemma transfer (i : Fin n) (g : Scalar Ω) (a : Space n → ℝ)
    (b : Fin n → Space n → ℝ) (ha : MemLp a ∞ (μ Ω)) (hb : ∀ k, MemLp (b k) ∞ (μ Ω))
    (φ : Test ℝ Ω) (w : H10 ℝ Ω)
    (hw : ∀ k, (hFirstDerivative w.val k : Space n → ℝ) =ᵐ[μ Ω]
        (a * ⇑(P102.U4.testPartialWord Ω [k] φ) + b k * ⇑φ)) :
    D {i} (R Ω (a * ⇑g)) φ - R Ω (b i * ⇑g) φ = derivPair i g w.val := by
  let ψ := P102.U4.testPartialWord Ω [i] φ
  have hu : MemLp (a * ⇑g) 2 (μ Ω) := ha.mul (Lp.memLp g)
  have hv : MemLp (b i * ⇑g) 2 (μ Ω) := (hb i).mul (Lp.memLp g)
  rw [Dpair, pair hu (by norm_num), pair hv (by norm_num), derivPair, scalarPair,
    firstDerivativeMap_apply, sub_eq_add_neg, ← neg_add]
  congr 1
  rw [← integral_add (f := fun x => (a * ⇑g) x * ψ x)
    (g := fun x => (b i * ⇑g) x * φ x) (hu.integrable_mul (testLp ψ))
    (hv.integrable_mul (testLp φ))]
  apply integral_congr_ae
  filter_upwards [hw i] with x hx
  rw [hx]
  simp only [Pi.mul_apply, Pi.add_apply, ψ]
  ring

private lemma scalarProduct (a : W ℝ Ω 1 ∞) (g k : Scalar Ω) (i : Fin n)
    (hk : D {i} (R Ω g) = R Ω k) :
    D {i} (R Ω (⇑(P102.U4.sobolevUnderlying a) * ⇑g)) =
      R Ω (⇑(Spec.da a i) * ⇑g + ⇑(P102.U4.sobolevUnderlying a) * ⇑k) := by
  let A := P102.U4.sobolevUnderlying a
  let b (j) := Spec.da a j
  have hd (j) : D {j} (R Ω A) = R Ω (b j) :=
    P102.U4.sobolev_derivative_distribution Ω 1 ∞ a ⟨{j}, by simp⟩
  have ha := Lp.memLp A
  have hb (j) := Lp.memLp (b j)
  have h1 : MemLp (⇑(b i) * ⇑g) 2 (μ Ω) := (hb i).mul (Lp.memLp g)
  have h2 : MemLp (⇑A * ⇑k) 2 (μ Ω) := ha.mul (Lp.memLp k)
  change D {i} (R Ω (⇑A * ⇑g)) = R Ω (fun x => (⇑(b i) * ⇑g) x + (⇑A * ⇑k) x)
  rw [regAdd h1 h2]
  ext φ
  obtain ⟨w, hw, hwd⟩ := localized φ A (fun j => b j) ha hb hd
  have he := derivRep i g
  rw [hk] at he
  change _ = R Ω (⇑(b i) * ⇑g) φ + R Ω (⇑A * ⇑k) φ
  rw [add_comm, ← sub_eq_iff_eq_add, transfer i g A (fun j => b j) ha hb φ w hwd,
    uniqueRep he (valueRep k) w, value, scalarPair, pair h2 (by norm_num)]
  apply integral_congr_ae
  filter_upwards [hw] with x hx
  rw [hx]
  simp only [Pi.mul_apply]
  ring

private lemma sumDerivative (i : Fin n) (a : Fin n → Space n → ℝ)
    (ha : ∀ j, MemLp (a j) 2 (μ Ω)) :
    D {i} (R Ω (fun x => ∑ j, a j x)) = ∑ j, D {i} (R Ω (a j)) := by
  rw [regSum a ha]
  ext φ
  simp only [Dpair, sum_apply, Finset.sum_neg_distrib]

theorem product : Spec.product := by
  intro n Ω A u r
  let a (j : Fin n) := P102.U4.sobolevUnderlying (A r j)
  let g (j : Fin n) := Spec.d1 u j
  let k (i j : Fin n) := Spec.d2 u i j
  let F (j : Fin n) := ⇑(a j) * ⇑(g j)
  let G (i j : Fin n) := ⇑(Spec.da (A r j) i) * ⇑(g j) + ⇑(a j) * ⇑(k i j)
  have hf (j) : MemLp (F j) 2 (μ Ω) := (Lp.memLp (a j)).mul (Lp.memLp (g j))
  have hg (i j) : MemLp (G i j) 2 (μ Ω) :=
    ((Lp.memLp (Spec.da (A r j) i)).mul (Lp.memLp (g j))).add
      ((Lp.memLp (a j)).mul (Lp.memLp (k i j)))
  have hF := memLp_finsetSum Finset.univ fun j _ => hf j
  have hG (i) := memLp_finsetSum Finset.univ fun j _ => hg i j
  have he (i j) : D {i} (R Ω (g j)) = R Ω (k i j) := by
    have h : D {j} (R Ω (hUnderlying Ω 2 u)) = R Ω (g j) :=
      hilbertDerivativeDistribution Ω 2 u ⟨{j}, by simp⟩
    rw [← h, ← P102.U4.derivative_add n ℝ Ω]
    exact hilbertDerivativeDistribution Ω 2 u ⟨{i} + {j}, by simp⟩
  have hd (i) : D {i} (R Ω (hF.toLp _)) = R Ω ((hG i).toLp _) := by
    rw [← regCongr hF hF.coeFn_toLp.symm, ← regCongr (hG i) (hG i).coeFn_toLp.symm,
      sumDerivative i F hf, regSum _ (hg i)]
    exact Finset.sum_congr rfl fun j _ => scalarProduct (A r j) (g j) (k i j) i (he i j)
  obtain ⟨v, hv, hvd⟩ := InteriorH2.h1FromWeakDerivatives Ω (hF.toLp _)
    (fun i => (hG i).toLp _) hd
  refine ⟨v, ?_, fun i => ?_⟩
  · rw [hv]
    exact hF.coeFn_toLp
  · rw [hvd]
    exact (hG i).coeFn_toLp

private lemma mixed (u : H ℝ Ω 1) (i j : Fin n) (w : H10 ℝ Ω) :
    derivPair i (hFirstDerivative u j) w.val = derivPair j (hFirstDerivative u i) w.val := by
  have h (k : Fin n) : D {k} (R Ω (hUnderlying Ω 1 u)) = R Ω (hFirstDerivative u k) :=
    hilbertDerivativeDistribution Ω 1 u ⟨{k}, by simp⟩
  have he := P102.U4.derivative_coordinateCommutation n ℝ Ω i j (R Ω (hUnderlying Ω 1 u))
  rw [h j, h i] at he
  have hr := derivRep i (hFirstDerivative u j)
  rw [he] at hr
  exact uniqueRep hr (derivRep j _) w

private lemma cancel (a : Fin n → Fin n → ℝ) (h : ∀ i j, a i j = -a j i) :
    ∑ i, ∑ j, a i j = 0 := by
  have he : ∑ i, ∑ j, a i j = -(∑ i, ∑ j, a i j) := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h j i
  linarith

theorem skew : Spec.skew := by
  intro n Ω B u hs hc ha hb
  let a (i j : Fin n) := fun x => B x i j
  let b (i j k : Fin n) := fun x => fderiv ℝ (a i j) x (coordinate n k)
  let g (j : Fin n) := hFirstDerivative u j
  let F (i j : Fin n) := a i j * ⇑(g j)
  let G (i j : Fin n) := b i j i * ⇑(g j)
  have hf (i j) : MemLp (F i j) 2 (μ Ω) := (ha i j).mul (Lp.memLp (g j))
  have hg (i j) : MemLp (G i j) 2 (μ Ω) := (hb i j i).mul (Lp.memLp (g j))
  have hG (i) := memLp_finsetSum Finset.univ fun j _ => hg i j
  refine ⟨memLp_finsetSum _ fun i _ => hG i, ?_⟩
  have hd (i j k) : D {k} (R Ω (a i j)) = R Ω (b i j k) := by
    rw [P102.U4.derivative_classicalCompatibility n ℝ Ω {k} (a i j)
      (by simpa using hc i j)]
    simp [P102.U4.multiPartial, P102.U4.partialWord, b, coordinate, P201Specs.coordinate]
  change -(-(∑ i, D {i} (R Ω (fun x => ∑ j, F i j x)))) =
    R Ω (fun x => ∑ i, ∑ j, G i j x)
  rw [neg_neg, regSum _ hG]
  simp_rw [sumDerivative _ _ (hf _), regSum _ (hg _)]
  ext φ
  simp only [sum_apply]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  choose w hw hwd using fun i j => localized φ (a i j) (b i j) (ha i j) (hb i j) (hd i j)
  have hwneg (i j) : (w i j).val = -(w j i).val := by
    apply hilbertUnderlyingInjective Ω 1
    rw [map_neg]
    apply Lp.ext
    filter_upwards [hw i j, hw j i, Lp.coeFn_neg (hUnderlying Ω 1 (w j i).val),
      ae_restrict_mem Ω.isOpen.measurableSet] with x hx hy hz hxΩ
    rw [hx, hz, Pi.neg_apply, hy]
    simp only [Pi.mul_apply, a, hs x hxΩ i j, neg_mul]
  have ht (i j) : D {i} (R Ω (F i j)) φ - R Ω (G i j) φ =
      derivPair i (g j) (w i j).val :=
    transfer i (g j) (a i j) (b i j) (ha i j) (hb i j) φ (w i j) (hwd i j)
  simp_rw [ht]
  apply cancel
  intro i j
  rw [show derivPair i (g j) (w i j).val = derivPair j (g i) (w i j).val from
    mixed u i j (w i j), hwneg i j]
  simp [derivPair]

end FourVolumes.EQ01.FluxProduct
