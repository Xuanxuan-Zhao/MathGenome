import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.SmoothIntegerProduct
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.D03_10
import MathGenome.Internal.FourierSobolev.P102.U4.SobolevSpace

noncomputable section
open P102.U4 MeasureTheory TopologicalSpace
open scoped ENNReal NNReal ContDiff
namespace JointAnalysis.AN11
namespace SmoothProduct
variable {d m a : ℕ} {𝕜 : Type} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
local notation "Ω" => (⊤ : Opens (Space d))
local notation "W" => P102.U4.Sobolev 𝕜 Ω
variable {f g : Space d → 𝕜}

lemma reg (u : DomainLp 𝕜 Ω p) (hf : ContDiff ℝ ∞ f) :
    regularDistribution Ω u = regularDistribution Ω f ↔ (u : Space d → 𝕜) =ᵐ[volume] f := by
  simpa using regular_injectivity d 𝕜 Ω u f (domainLp_locallyIntegrable Ω p u)
    (hf.continuous.continuousOn.locallyIntegrableOn (Ω).isOpen.measurableSet)

lemma deriv (u : W m p) (hf : ContDiff ℝ ∞ f)
    (he : (sobolevUnderlying u : Space d → 𝕜) =ᵐ[volume] f) (i : SobolevIndex d m) :
    (sobolevDerivative u i : Space d → 𝕜) =ᵐ[volume] multiPartial f i.val := by
  apply (reg _ (partialWord_contDiff hf _)).mp
  rw [← P102.U4.sobolev_derivative_distribution, (reg _ hf).mpr he]
  exact derivative_classicalCompatibility d 𝕜 Ω i.val f (hf.of_le (by simp)).contDiffOn

lemma build (hf : ContDiff ℝ ∞ f)
    (h : ∀ i : SobolevIndex d m, MemLp (multiPartial f i.val) p volume) :
    ∃ u : W m p, (sobolevUnderlying u : Space d → 𝕜) =ᵐ[volume] f := by
  have rep (g : Space d → 𝕜) (hg : MemLp g p volume) :
      ∃ v : DomainLp 𝕜 Ω p, (v : Space d → 𝕜) =ᵐ[volume] g := by
    have ht : MemLp g p (volume.restrict (Ω : Set (Space d))) := by simpa
    exact ⟨ht.toLp g, by simpa using ht.coeFn_toLp⟩
  obtain ⟨v,hv⟩ := rep f (by simpa [multiPartial, zeroSobolevIndex, partialWord] using h (zeroSobolevIndex d m))
  have hh : HasSobolevDerivatives Ω m p v := by
    intro α hα
    obtain ⟨w,hw⟩ := rep _ (h ⟨α,hα⟩)
    refine ⟨w, ?_⟩
    rw [(reg _ hf).mpr hv, (reg w (partialWord_contDiff hf (α.sort (· ≤ ·)))).mpr hw]
    exact derivative_classicalCompatibility d 𝕜 Ω α f (hf.of_le (by simp)).contDiffOn
  obtain ⟨u, rfl⟩ := (show v ∈ Set.range (@sobolevUnderlying d 𝕜 _ Ω m p _) by
    rw [P102.U4.sobolev_range]; exact hh)
  exact ⟨u,hv⟩

lemma normEq (u : W m p) (hf : ContDiff ℝ ∞ f)
    (he : (sobolevUnderlying u : Space d → 𝕜) =ᵐ[volume] f) :
    ‖u‖ₑ = ∑ i : SobolevIndex d m, eLpNorm (multiPartial f i.val) p volume := by
  rw [← ofReal_norm, P102.U4.sobolev_norm, ENNReal.ofReal_sum_of_nonneg
    (fun _ _ => norm_nonneg _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ofReal_norm, Lp.enorm_def]
  simpa using (eLpNorm_congr_ae (p := p) (deriv u hf he i))

lemma wordBound (u : W m p) (hf : ContDiff ℝ ∞ f)
    (he : (sobolevUnderlying u : Space d → 𝕜) =ᵐ[volume] f)
    (l : List (Fin d)) (hl : l.length ≤ m) :
    eLpNorm (partialWord f l) p volume ≤ ‖u‖ₑ := by
  let i : SobolevIndex d m := ⟨l, by simpa⟩
  have eq : partialWord f l = multiPartial f i.val :=
    partialWord_perm hf (Multiset.coe_eq_coe.mp (Multiset.sort_eq i.val (· ≤ ·)).symm)
  rw [eq, normEq u hf he]
  exact Finset.single_le_sum (f := fun j : SobolevIndex d m =>
    eLpNorm (multiPartial f j.val) p volume) (fun _ _ => bot_le) (Finset.mem_univ i)

lemma holder {q r s : ℝ≥0∞} [q.HolderTriple r s] (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) :
    eLpNorm (f*g) s volume ≤ eLpNorm f q volume * eLpNorm g r volume := by
  change eLpNorm (fun x => f x * g x) s volume ≤ _
  simpa using eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := q) (q := r) (r := s)
    (μ := volume) (· * ·) 1 continuous_mul hf.continuous.aestronglyMeasurable
    hg.continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by simp)

lemma lower (u : W m p) (hf : ContDiff ℝ ∞ f)
    (he : (sobolevUnderlying u : Space d → 𝕜) =ᵐ[volume] f) (ha : a ≤ m) :
    ∃ v : W a p, (sobolevUnderlying v : Space d → 𝕜) =ᵐ[volume] f ∧ ‖v‖ₑ ≤ ‖u‖ₑ := by
  let e : SobolevIndex d a ↪ SobolevIndex d m :=
    ⟨fun i => ⟨i.val,i.property.trans ha⟩, fun i j h => Subtype.ext (congrArg (fun x : SobolevIndex d m => x.val) h)⟩
  obtain ⟨v,hv⟩ := build (p := p) (m := a) hf fun i => by
    have h : MemLp (sobolevDerivative u (e i) : Space d → 𝕜) p volume := by
      simpa using Lp.memLp (sobolevDerivative u (e i))
    exact h.ae_eq (deriv u hf he (e i))
  refine ⟨v,hv,?_⟩
  rw [normEq u hf he, normEq v hf hv]
  let F := fun i : SobolevIndex d m => eLpNorm (multiPartial f i.val) p volume
  have h : ∑ i ∈ Finset.univ.map e, F i ≤ ∑ i, F i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => bot_le)
  rw [Finset.sum_map] at h
  exact h

lemma topBound (u : W m p) :
    eLpNorm (fun x => ∑ i : SobolevIndex d m with i.val.card = m,
      ‖sobolevDerivative u i x‖) p volume ≤ ‖u‖ₑ := by
  let F := fun i : SobolevIndex d m => fun x => ‖sobolevDerivative u i x‖
  let s := Finset.univ.filter (fun i : SobolevIndex d m => i.val.card = m)
  have he : (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, F i := by ext; simp
  change eLpNorm (fun x => ∑ i ∈ s, F i x) p volume ≤ _
  rw [he, ← ofReal_norm, P102.U4.sobolev_norm, ENNReal.ofReal_sum_of_nonneg
    (fun _ _ => norm_nonneg _)]
  refine (eLpNorm_sum_le Fact.out).trans ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ s) (fun _ _ _ => bot_le)).trans ?_)
  refine Finset.sum_le_sum fun i _ => ?_
  have hi : MemLp (sobolevDerivative u i : Space d → 𝕜) p volume := by
    simpa using Lp.memLp (sobolevDerivative u i)
  unfold F
  rw [eLpNorm_norm _ hi.aestronglyMeasurable, ofReal_norm, Lp.enorm_def]
  simp

local notation "P" r:max => ENNReal.ofReal r
lemma interp {r : ℝ} (hr : 1 < r) (l : List (Fin d)) (hl : 0 < l.length)
    (hla : l.length < a) (ha : a ≤ m) :
    ∃ C : ℝ≥0, ∀ {𝕜 : Type} [RCLike 𝕜] [Fact (1 ≤ P r)]
      (u : P102.U4.Sobolev 𝕜 Ω m (P r)) (f : Space d → 𝕜), ContDiff ℝ ∞ f →
      (sobolevUnderlying u : Space d → 𝕜) =ᵐ[volume] f → MemLp f ⊤ volume →
      eLpNorm (partialWord f l) (P (a*r/l.length)) volume ≤
        C * eLpNorm f ⊤ volume ^ (1 - (l.length : ℝ)/a) * ‖u‖ₑ ^ ((l.length : ℝ)/a) := by
  obtain ⟨C,-,hC⟩ := intermediateInterpolation d a l.length hl hla r hr
  refine ⟨C,?_⟩
  intro K _ _ u f hf he h
  obtain ⟨v,hv,hle⟩ := lower u hf he ha
  let i : SobolevIndex d a := ⟨l, by simpa using hla.le⟩
  have h' := hC v (h.ae_eq hv.symm) i (by simp [i])
  have eq : partialWord f l = multiPartial f i.val :=
    partialWord_perm hf (Multiset.coe_eq_coe.mp (Multiset.sort_eq i.val (· ≤ ·)).symm)
  rw [eLpNorm_congr_ae hv, eLpNorm_congr_ae (deriv v hf hv i), ← eq] at h'
  exact h'.trans (mul_le_mul_right (ENNReal.rpow_le_rpow
    ((topBound v).trans hle) (by positivity)) _)

lemma combine (A B X Y C D : ℝ≥0∞) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : s + t = 1) :
    C * A ^ (1-s) * X ^ s * (D * B ^ (1-t) * Y ^ t) ≤ C * D * (A*Y + B*X) := by
  rw [show 1-s = t by linarith, show 1-t = s by linarith]
  calc
    _ = C * D * ((A*Y)^t * (B*X)^s) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ ht, ENNReal.mul_rpow_of_nonneg _ _ hs]
      ac_rfl
    _ ≤ C * D * ((A*Y + B*X)^t * (A*Y + B*X)^s) := by
      exact mul_le_mul_right (mul_le_mul' (ENNReal.rpow_le_rpow le_self_add ht)
        (ENNReal.rpow_le_rpow le_add_self hs)) _
    _ = _ := by rw [← ENNReal.rpow_add_of_nonneg _ _ ht hs, add_comm t, h, ENNReal.rpow_one]

lemma exponents {b c : ℕ} {r : ℝ} (hb : 0 < b) (hc : 0 < c) (hr : 1 < r)
    (ha : a = b+c) :
    (P (a*r/b)).HolderTriple (P (a*r/c)) (P r) ∧ (b : ℝ)/a + (c : ℝ)/a = 1 := by
  have h : (a : ℝ) = b+c := by exact_mod_cast ha
  have ha' : 0 < (a : ℝ) := by rw [h]; positivity
  have hr' : 0 < r := by linarith
  constructor
  · constructor
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_inv_of_pos (by positivity),
      ← ENNReal.ofReal_inv_of_pos hr', ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    rw [inv_div, inv_div, ← add_div, ← h]
    field_simp
  · rw [← add_div, ← h, div_self ha'.ne']

def Estimate (m : ℕ) (r : ℝ) (l b c : List (Fin d)) (C : ℝ≥0) : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜] [Fact (1 ≤ P r)]
    (u v : P102.U4.Sobolev 𝕜 Ω m (P r)) (f g : Space d → 𝕜),
    ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
    (sobolevUnderlying u : Space d → 𝕜) =ᵐ[volume] f →
    (sobolevUnderlying v : Space d → 𝕜) =ᵐ[volume] g →
    MemLp f ⊤ volume → MemLp g ⊤ volume →
    eLpNorm (partialWord (partialWord f b * partialWord g c) l) (P r) volume ≤
      C * (eLpNorm f ⊤ volume * ‖v‖ₑ + eLpNorm g ⊤ volume * ‖u‖ₑ)

lemma term {r : ℝ} (hr : 1 < r) (b c : List (Fin d)) (hm : b.length + c.length ≤ m) :
    ∃ C, Estimate m r [] b c C := by
  by_cases hb : b.length = 0
  · obtain rfl := List.length_eq_zero_iff.mp hb
    refine ⟨1,?_⟩
    intro K _ _ u v f g hf hg hu hv _ _
    simp only [partialWord, ENNReal.coe_one, one_mul]
    exact (holder (q := ⊤) (r := P r) hf (partialWord_contDiff hg c)).trans
      ((mul_le_mul_right (wordBound v hg hv c (by simpa using hm)) _).trans le_self_add)
  by_cases hc : c.length = 0
  · obtain rfl := List.length_eq_zero_iff.mp hc
    refine ⟨1,?_⟩
    intro K _ _ u v f g hf hg hu hv _ _
    simp only [partialWord, ENNReal.coe_one, one_mul]
    rw [mul_comm (partialWord f b)]
    exact (holder (q := ⊤) (r := P r) hg (partialWord_contDiff hf b)).trans
      ((mul_le_mul_right (wordBound u hf hu b (by simpa using hm)) _).trans le_add_self)
  obtain ⟨C,hC⟩ := interp hr b (by omega) (by omega) hm
  obtain ⟨D,hD⟩ := interp hr c (by omega) (by omega) hm
  refine ⟨C*D,?_⟩
  intro K _ _ u v f g hf hg hu hv h k
  obtain ⟨ht,hs⟩ := exponents (a := b.length+c.length) (Nat.pos_of_ne_zero hb)
    (Nat.pos_of_ne_zero hc) hr rfl
  rw [partialWord, ENNReal.coe_mul]
  refine (holder (q := P ((↑(b.length+c.length : ℕ) : ℝ)*r/b.length))
    (r := P ((↑(b.length+c.length : ℕ) : ℝ)*r/c.length))
    (partialWord_contDiff hf b) (partialWord_contDiff hg c)).trans ?_
  exact (mul_le_mul' (hC u f hf hu h) (hD v g hg hv k)).trans
    (combine _ _ _ _ _ _ (by positivity) (by positivity) hs)

lemma wordAdd (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (l : List (Fin d)) :
    partialWord (f+g) l = partialWord f l + partialWord g l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext x
    simp only [partialWord, ih, Pi.add_apply]
    rw [fderiv_add ((partialWord_contDiff hf l).differentiable (by simp) x)
      ((partialWord_contDiff hg l).differentiable (by simp) x)]
    rfl

lemma leibniz {r : ℝ} (hr : 1 < r) (l b c : List (Fin d))
    (hm : l.length + b.length + c.length ≤ m) : ∃ C, Estimate m r l b c C := by
  induction l using List.reverseRecOn generalizing b c with
  | nil => exact term hr b c (by simpa using hm)
  | append_singleton l i ih =>
    simp only [List.length_append, List.length_singleton] at hm
    obtain ⟨C,hC⟩ := ih b (i::c) (by simp only [List.length_cons]; omega)
    obtain ⟨D,hD⟩ := ih (i::b) c (by simp only [List.length_cons]; omega)
    refine ⟨C+D,?_⟩
    intro K _ _ u v f g hf hg hu hv h k
    have hb := partialWord_contDiff hf b
    have hc := partialWord_contDiff hg c
    have eq : partialWord (partialWord f b * partialWord g c) [i] =
        partialWord f b * partialWord g (i::c) + partialWord f (i::b) * partialWord g c := by
      funext x
      simp only [partialWord, Pi.add_apply, Pi.mul_apply]
      rw [fderiv_mul (hb.differentiable (by simp) x) (hc.differentiable (by simp) x)]
      simp only [add_apply, smul_apply, smul_eq_mul]
      rw [mul_comm (partialWord g c x)]
    rw [partialWord_append, eq, wordAdd (f := partialWord f b * partialWord g (i::c))
      (g := partialWord f (i::b) * partialWord g c) (hb.mul (partialWord_contDiff hg _))
      ((partialWord_contDiff hf _).mul hc), ENNReal.coe_add, add_mul]
    exact (eLpNorm_add_le Fact.out).trans (add_le_add (hC u v f g hf hg hu hv h k)
      (hD u v f g hf hg hu hv h k))

end SmoothProduct
open SmoothProduct

theorem smoothIntegerProduct : Expected.smoothIntegerProduct := by
  intro d m _ p hp
  let L := fun i : SobolevIndex d m => i.val.sort (· ≤ ·)
  have H (i : SobolevIndex d m) : ∃ C, Estimate m p (L i) [] [] C :=
    leibniz hp _ _ _ (by simpa [L] using i.property)
  choose C hC using H
  refine ⟨(∑ i, C i) + 1, by positivity, ?_⟩
  intro K _ _ u v f g hf hg hu hv h k
  let B := eLpNorm f ⊤ volume * ‖v‖ₑ + eLpNorm g ⊤ volume * ‖u‖ₑ
  have hb (i : SobolevIndex d m) :
      eLpNorm (multiPartial (f*g) i.val) (ENNReal.ofReal p) volume ≤ C i * B :=
    hC i u v f g hf hg hu hv h k
  have hB : B ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top h.ne enorm_ne_top, ENNReal.mul_ne_top k.ne enorm_ne_top⟩
  obtain ⟨w,hw⟩ := build (f := f*g) (m := m) (p := ENNReal.ofReal p) (hf.mul hg) fun i =>
      (hb i).trans_lt (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.coe_ne_top hB))
  refine ⟨w, hw, ?_⟩
  rw [normEq (f := f*g) w (hf.mul hg) hw, ENNReal.coe_add, ENNReal.ofNNReal_finsetSum]
  refine (Finset.sum_le_sum (fun i _ => hb i)).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_left le_self_add _

end JointAnalysis.AN11
