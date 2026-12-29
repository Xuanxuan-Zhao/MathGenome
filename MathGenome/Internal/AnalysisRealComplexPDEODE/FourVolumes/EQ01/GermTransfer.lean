import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.GermTransfer
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

noncomputable section
open Filter Topology MvPowerSeries FourVolumes.EQ01.Series.Spec
open scoped Classical
namespace FourVolumes.EQ01.GermTransfer
variable {K D : Type} [RCLike K] [Fintype D] {x : D → K} {f g : (D → K) → K}

lemma analyticPartial (hf : AnalyticAt K f x) (i : D) : AnalyticAt K (partialAt i f) x :=
  ((ContinuousLinearMap.apply K K (Pi.single i (1 : K) : D → K)).analyticAt _).comp hf.fderiv

lemma partialCongr (h : f =ᶠ[𝓝 x] g) (i : D) :
    partialAt i f =ᶠ[𝓝 x] partialAt i g := by
  filter_upwards [h.fderiv (𝕜 := K)] with y hy
  simp only [partialAt, hy]

lemma partialComm (hf : AnalyticAt K f x) (i j : D) :
    partialAt i (partialAt j f) =ᶠ[𝓝 x] partialAt j (partialAt i f) := by
  filter_upwards [hf.eventually_analyticAt] with y hy
  have aux (k : D) : fderiv K (partialAt k f) y =
      (fderiv K (fderiv K f) y).flip (Pi.single k 1) := by
    simpa using fderiv_clm_apply hy.fderiv.differentiableAt
      (differentiableAt_const (Pi.single k (1 : K) : D → K))
  change fderiv K (partialAt j f) y _ = fderiv K (partialAt i f) y _
  rw [aux, aux]
  exact hy.contDiffAt.isSymmSndFDerivAt_of_omega _ _

lemma analyticFold (hf : AnalyticAt K f x) (l : List D) :
    AnalyticAt K (l.foldr partialAt f) x := by
  induction l with
  | nil => exact hf
  | cons i l ih => exact analyticPartial ih i

lemma foldPerm (hf : AnalyticAt K f x) {l m : List D} (p : l.Perm m) :
    l.foldr partialAt f =ᶠ[𝓝 x] m.foldr partialAt f := by
  induction p with
  | nil => exact .rfl
  | cons i _ ih => exact partialCongr ih i
  | swap i j l => exact partialComm (analyticFold hf l) j i
  | trans _ _ h k => exact h.trans k

lemma factorial_add (α : D →₀ ℕ) (i : D) (n : ℕ) :
    (∏ j, ((α + Finsupp.single i n) j).factorial) =
    (α i + n).factorial * ∏ j ∈ Finset.univ.erase i, (α j).factorial := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  · simp
  apply Finset.prod_congr rfl
  intro j hj
  simp [Finsupp.single_eq_of_ne (Finset.mem_erase.mp hj).1]

lemma taylorDiff (hf : AnalyticAt K f x) (i : D) :
    taylor x (partialAt i f) = diff i (taylor x f) := by
  ext α
  rw [diff, coeff_pderiv]
  have p : ((α + Finsupp.single i 1).toMultiset.toList).Perm
      (α.toMultiset.toList ++ [i]) := by
    apply Multiset.coe_eq_coe.mp
    simp [← Multiset.coe_add]
  have h : mixedPartial (α + Finsupp.single i 1) f x =
      mixedPartial α (partialAt i f) x := by
    simpa [List.foldr_append, mixedPartial] using (foldPerm hf p).eq_of_nhds
  simp only [coeff_apply, taylor, h, factorial_add, Nat.factorial_succ]
  rw [← Finset.mul_prod_erase _ (fun j => (α j).factorial) (Finset.mem_univ i)]
  push_cast
  rw [mul_assoc, mul_comm (↑(α i) + 1 : K), div_mul_eq_div_div _ _ (↑(α i) + 1 : K), div_mul_cancel₀]
  exact_mod_cast Nat.succ_ne_zero (α i)

theorem differentiate : Spec.differentiateType := by
  intro K D _ _ x f hf i
  exact ⟨analyticPartial hf i, taylorDiff hf i⟩


lemma coeffTaylorZero (x : D → K) (f : (D → K) → K) :
    constantCoeff (taylor x f) = f x := by
  rw [← coeff_zero_eq_constantCoeff]
  simp [taylor, coeff_apply, mixedPartial]

lemma taylorCongr (h : f =ᶠ[𝓝 x] g) : taylor x f = taylor x g := by
  have aux (l : List D) : l.foldr partialAt f =ᶠ[𝓝 x] l.foldr partialAt g := by
    induction l with
    | nil => exact h
    | cons i l ih => exact partialCongr ih i
  ext α
  simp only [taylor, coeff_apply, mixedPartial, (aux α.toMultiset.toList).eq_of_nhds]

omit [Fintype D] in
lemma coeffInduction {P : (D →₀ ℕ) → Prop} (hz : P 0)
    (hs : ∀ α i, P α → P (α + Finsupp.single i 1)) (α : D →₀ ℕ) : P α := by
  induction α using Finsupp.induction₂ with
  | zero => exact hz
  | add_single i n α _ _ ih =>
    suffices ∀ m : ℕ, P (α + Finsupp.single i m) from this n
    intro m
    induction m with
    | zero => simpa
    | succ m hm => simpa [Finsupp.single_add, add_assoc] using hs _ i hm

omit [Fintype D] in
lemma coeffStep {a b : Scalar D K} {α : D →₀ ℕ} (i : D)
    (h : coeff α (diff i a) = coeff α (diff i b)) :
    coeff (α + Finsupp.single i 1) a = coeff (α + Finsupp.single i 1) b := by
  simp only [diff, coeff_pderiv] at h
  exact mul_right_cancel₀ (by exact_mod_cast Nat.succ_ne_zero (α i)) h

lemma taylorAdd (hf : AnalyticAt K f x) (hg : AnalyticAt K g x) :
    taylor x (f + g) = taylor x f + taylor x g := by
  ext α
  induction α using coeffInduction generalizing f g with
  | hz => simp only [coeff_zero_eq_constantCoeff, map_add, coeffTaylorZero, Pi.add_apply]
  | hs α i ih =>
    apply coeffStep i
    have h : partialAt i (f + g) =ᶠ[𝓝 x] partialAt i f + partialAt i g := by
      filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with y a b
      simp [partialAt, fderiv_add a.differentiableAt b.differentiableAt]
    rw [← taylorDiff (hf.add hg), taylorCongr h, ih (analyticPartial hf i) (analyticPartial hg i)]
    simp only [taylorDiff hf, taylorDiff hg, diff, map_add]

lemma taylorMul (hf : AnalyticAt K f x) (hg : AnalyticAt K g x) :
    taylor x (f * g) = taylor x f * taylor x g := by
  ext α
  induction α using coeffInduction generalizing f g with
  | hz => simp only [coeff_zero_eq_constantCoeff, map_mul, coeffTaylorZero, Pi.mul_apply]
  | hs α i ih =>
    apply coeffStep i
    have h : partialAt i (f * g) =ᶠ[𝓝 x] f * partialAt i g + g * partialAt i f := by
      filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with y a b
      simp [partialAt, fderiv_mul a.differentiableAt b.differentiableAt]
    rw [← taylorDiff (hf.mul hg), taylorCongr h,
      taylorAdd (hf.mul (analyticPartial hg i)) (hg.mul (analyticPartial hf i)),
      map_add, ih hf (analyticPartial hg i), ih hg (analyticPartial hf i)]
    simp only [taylorDiff hf, taylorDiff hg, diff, Derivation.leibniz, smul_eq_mul, map_add]

theorem arithmetic : Spec.arithmeticType := by
  intro K D _ _ x f g hf hg
  exact ⟨⟨AnalyticAt.add hf hg, taylorAdd hf hg⟩, ⟨AnalyticAt.mul hf hg, taylorMul hf hg⟩⟩

def axis (y : D → K) (i : D) (z : K) := y + z • (Pi.single i 1 : D → K)

lemma axisDeriv (y : D → K) (i : D) (z : K) :
    HasDerivAt (axis y i) (Pi.single i 1) z := by
  simpa only [one_smul] using! ((hasDerivAt_id' z).smul_const
    (Pi.single i (1 : K) : D → K)).const_add y

lemma axisIterated (hf : AnalyticAt K f x) (i : D) (n : ℕ) :
    iteratedDeriv n (f ∘ axis x i) 0 = (List.replicate n i).foldr partialAt f x := by
  induction n generalizing f with
  | zero => simp [axis]
  | succ n ih =>
    have h : deriv (f ∘ axis x i) =ᶠ[𝓝 0] partialAt i f ∘ axis x i := by
      have ht : Tendsto (axis x i) (𝓝 0) (𝓝 x) := by
        simpa [ContinuousAt, axis] using (axisDeriv x i 0).continuousAt
      filter_upwards [ht.eventually hf.eventually_analyticAt] with z hz
      exact (hz.differentiableAt.hasFDerivAt.comp_hasDerivAt z (axisDeriv x i z)).deriv
    rw [iteratedDeriv_succ', h.iteratedDeriv_eq n, ih (analyticPartial hf i),
      List.replicate_succ', List.foldr_append]
    rfl

lemma mixedAxis (hf : AnalyticAt K f x) (i : D) (n : ℕ) (α : D →₀ ℕ) :
    mixedPartial (α + Finsupp.single i n) f x =
      iteratedDeriv n (mixedPartial α f ∘ axis x i) 0 := by
  have p : (α + Finsupp.single i n).toMultiset.toList.Perm
      (List.replicate n i ++ α.toMultiset.toList) := by
    apply Multiset.coe_eq_coe.mp
    simp [← Multiset.coe_add, add_comm, Multiset.nsmul_singleton, Multiset.coe_replicate]
  rw [axisIterated (analyticFold hf α.toMultiset.toList)]
  simpa [List.foldr_append, mixedPartial] using (foldPerm hf p).eq_of_nhds

open Metric in
lemma mixedBound {x : D → ℂ} {f : (D → ℂ) → ℂ} {R M : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall x R))
    (hb : ∀ y ∈ closedBall x R, ‖f y‖ ≤ M) (α : D →₀ ℕ)
    (y : D → ℂ) (hy : y ∈ closedBall x R) (fix : ∀ j ∈ α.support, y j = x j) :
    ‖mixedPartial α f y‖ ≤ (↑(∏ j, (α j).factorial) : ℝ) * M / R ^ (∑ j, α j) := by
  induction α using Finsupp.induction₂ generalizing y with
  | zero => simpa [mixedPartial] using hb y hy
  | add_single i n α hi hn ih =>
    have hz : α i = 0 := by simpa using hi
    have hyi : y i = x i := fix i (by simp [hz, hn])
    have hmem (z : ℂ) (h : z ∈ closedBall (0 : ℂ) R) : axis y i z ∈ closedBall x R := by
      apply (dist_pi_le_iff hR.le).mpr
      intro j
      by_cases e : j = i
      · subst j
        simpa [axis, hyi, mem_closedBall, dist_eq_norm] using h
      simpa [axis, Pi.single_eq_of_ne e] using (dist_pi_le_iff hR.le).mp hy j
    have ha : DifferentiableOn ℂ (mixedPartial α f ∘ axis y i) (closure (ball 0 R)) := by
      intro z h
      have a := analyticFold (hf _ (hmem z (closure_ball_subset_closedBall h))) α.toMultiset.toList
      exact (a.differentiableAt.comp z (axisDeriv y i z).differentiableAt).differentiableWithinAt
    have hval (z : ℂ) (h : z ∈ sphere (0 : ℂ) R) :=
      ih (axis y i z) (hmem z (sphere_subset_closedBall h)) (by
        intro j hj
        have e : j ≠ i := by rintro rfl; contradiction
        simpa [axis, Pi.single_eq_of_ne e] using fix j (by
          simpa [Finsupp.single_eq_of_ne e] using hj))
    rw [mixedAxis (hf y hy)]
    refine (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR
      ha.diffContOnCl hval).trans (le_of_eq ?_)
    have hd : (∑ j, (α + Finsupp.single i n) j) = (∑ j, α j) + n := by
      simp [Finset.sum_add_distrib, Finsupp.single_apply]
    rw [hd, pow_add, factorial_add,
      ← Finset.mul_prod_erase _ (fun j => (α j).factorial) (Finset.mem_univ i), hz]
    simp only [Nat.zero_add, Nat.factorial_zero, one_mul, Nat.cast_mul]
    ring

theorem estimate : Spec.estimateType := by
  intro D _ x f R M hR hf hb α
  have h := mixedBound hR hf hb α x (Metric.mem_closedBall_self hR.le) (fun _ _ => rfl)
  simp only [taylor, coeff_apply, norm_div, Complex.norm_natCast]
  have hpos : (0 : ℝ) < ↑(∏ j, (α j).factorial) := by
    exact_mod_cast Finset.prod_pos (fun j _ => Nat.factorial_pos (α j))
  rw [div_le_iff₀ hpos]
  exact h.trans (le_of_eq (by ring))
open scoped MvPowerSeries.WithPiTopology
open MvPowerSeries.WithPiTopology

omit [Fintype D] in
lemma continuousPartial {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    (i : D) : Continuous (pderiv (R := R) i) := by
  apply continuous_pi
  intro α
  change Continuous (fun a : MvPowerSeries D R => coeff α (pderiv i a))
  simp_rw [coeff_pderiv]
  exact (continuous_coeff R _).mul continuous_const

omit [Fintype D] in
lemma substChain {R I : Type} [CommRing R] [Fintype I] {a : I → MvPowerSeries D R}
    (ha : HasSubst a) (i : D) (p : MvPowerSeries I R) :
    pderiv i (subst a p) = ∑ j, subst a (pderiv j p) * pderiv i (a j) := by
  let : UniformSpace R := ⊥
  have hc : Continuous (subst a : MvPowerSeries I R → MvPowerSeries D R) := continuous_subst ha
  have h0 : subst a (0 : MvPowerSeries I R) = 0 := by rw [← substAlgHom_apply ha, map_zero]
  refine denseRange_toMvPowerSeries.induction_on p ?_ ?_
  · exact isClosed_eq ((continuousPartial i).comp hc) (continuous_finsetSum _ (fun j _ => (hc.comp (continuousPartial j)).mul continuous_const))
  · intro q
    induction q using MvPolynomial.induction_on with
    | C r => simp [subst_C, h0]
    | add p q hp hq =>
      simp only [MvPolynomial.coe_add, subst_add ha, map_add, hp, hq, add_mul, Finset.sum_add_distrib]
    | mul_X p k hp =>
      have hx : ∑ j : I, subst a (pderiv j (X k : MvPowerSeries I R)) * pderiv i (a j) =
          pderiv i (a k) := by
        rw [Finset.sum_eq_single k]
        · rw [pderiv_X_self, ← substAlgHom_apply ha, map_one, one_mul]
        · intro j _ hj
          rw [pderiv_X_of_ne (Ne.symm hj), ← substAlgHom_apply ha, map_zero, zero_mul]
        · simp
      simp only [MvPolynomial.coe_mul, MvPolynomial.coe_X, subst_mul ha, subst_X ha,
        Derivation.leibniz, smul_eq_mul, subst_add ha, hp, add_mul, Finset.sum_add_distrib,
        mul_assoc, ← Finset.mul_sum, hx]

lemma taylorZero (x : D → K) : taylor x (0 : (D → K) → K) = 0 := by
  have h := taylorAdd (x := x) (f := 0) (g := 0) analyticAt_const analyticAt_const
  rw [add_zero] at h
  exact (add_left_cancel ((add_zero _).trans h)).symm

lemma taylorSum {I : Type} (s : Finset I) (u : I → (D → K) → K)
    (h : ∀ j, AnalyticAt K (u j) x) :
    AnalyticAt K (∑ j ∈ s, u j) x ∧ taylor x (∑ j ∈ s, u j) = ∑ j ∈ s, taylor x (u j) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact ⟨analyticAt_const, taylorZero x⟩
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, taylorAdd (h j) ih.1, ih.2]
    exact ⟨(h j).add ih.1, rfl⟩

variable {I : Type} [Fintype I] {u : (D → K) → I → K} {v : (I → K) → K}

def inc (x : D → K) (u : (D → K) → I → K) (j : I) (y : D → K) := u y j - u x j

lemma analyticInc (hu : AnalyticAt K u x) (j : I) : AnalyticAt K (inc x u j) x :=
  (((ContinuousLinearMap.proj j : (I → K) →L[K] K).analyticAt _).comp hu).sub analyticAt_const

lemma analyticChain (hu : AnalyticAt K u x) (hv : AnalyticAt K v (u x)) (i : D) :
    partialAt i (v ∘ u) =ᶠ[𝓝 x] ∑ j, (partialAt j v ∘ u) * partialAt i (inc x u j) := by
  filter_upwards [hu.eventually_analyticAt, hu.continuousAt.eventually hv.eventually_analyticAt]
    with y a b
  let w := fderiv K u y (Pi.single i 1)
  have hw : w = ∑ j, w j • (Pi.single j 1 : I → K) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hd (j : I) : partialAt i (inc x u j) y = w j := by
    let L : (I → K) →L[K] K := ContinuousLinearMap.proj j
    exact congrArg (fun p : (D → K) →L[K] K => p (Pi.single i 1))
      (((L.hasFDerivAt.comp y a.differentiableAt.hasFDerivAt).sub_const (u x j)).fderiv)
  rw [Finset.sum_apply]
  simp only [Pi.mul_apply, hd, Function.comp_apply]
  unfold partialAt
  rw [fderiv_comp y b.differentiableAt a.differentiableAt, ContinuousLinearMap.comp_apply]
  change fderiv K v (u y) w = _
  conv_lhs => rw [hw, map_sum]
  simp only [map_smul, smul_eq_mul, mul_comm]

omit [Fintype D] in
lemma coeffStrong {P : (D →₀ ℕ) → Prop} (hz : P 0)
    (hs : ∀ α i, (∀ β : D →₀ ℕ, β ≤ α → P β) → P (α + Finsupp.single i 1))
    (α : D →₀ ℕ) : P α := by
  induction α using (measure (fun a : D →₀ ℕ => a.degree)).wf.induction with
  | h α ih =>
    induction α using coeffInduction with
    | hz => exact hz
    | hs α i _ =>
      apply hs
      intro β hβ
      apply ih
      change β.degree < (α + Finsupp.single i 1).degree
      rw [map_add, Finsupp.degree_single]
      exact Nat.lt_succ_of_le (Finsupp.degree_mono hβ)

lemma taylorSubst (hu : AnalyticAt K u x) (hv : AnalyticAt K v (u x)) :
    taylor x (v ∘ u) = subst (fun j => taylor x (inc x u j)) (taylor (u x) v) := by
  let a := fun j => taylor x (inc x u j)
  have h0 : ∀ j, constantCoeff (a j) = 0 := by
    intro j
    unfold a; rw [coeffTaylorZero]
    simp [inc]
  have ha := hasSubst_of_constantCoeff_zero h0
  ext α
  induction α using coeffStrong generalizing v with
  | hz =>
    have h := constantCoeff_subst_eq_zero ha h0 (f := taylor (u x) v - C (v (u x)))
      (by simp [coeffTaylorZero])
    rw [subst_sub ha, subst_C, map_sub, constantCoeff_C, sub_eq_zero] at h
    rw [coeff_zero_eq_constantCoeff, coeffTaylorZero]
    exact h.symm
  | hs α i ih =>
    apply coeffStep i
    have hd (j : I) := (analyticPartial hv j).comp hu
    have he (j : I) := analyticPartial (analyticInc hu j) i
    have hs := taylorSum Finset.univ _ (fun j => (hd j).mul (he j))
    rw [← taylorDiff (hv.comp hu), taylorCongr (analyticChain hu hv i), hs.2,
      diff, substChain ha, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    have ht := taylorDiff hv j
    unfold diff at ht
    rw [taylorMul (hd j) (he j), ← ht, taylorDiff (analyticInc hu j)]
    rw [coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    intro p hp
    have hle : p.1 ≤ α := by
      rw [← Finset.mem_antidiagonal.mp hp]; exact le_self_add
    exact congrArg (· * _) (ih _ hle (analyticPartial hv j))

theorem substitute : Spec.substituteType := by
  intro K D I _ _ _ x v u hu hv
  exact ⟨AnalyticAt.comp hv hu, taylorSubst hu hv⟩

lemma foldEq {y : D → K} (hf : AnalyticAt K f x) (hg : AnalyticAt K g y)
    (l : List D) (he : iteratedFDeriv K l.length f x = iteratedFDeriv K l.length g y) :
    l.foldr partialAt f x = l.foldr partialAt g y := by
  induction l using List.reverseRecOn generalizing f g with
  | nil =>
    simpa using congrArg (fun p => p (0 : Fin 0 → D → K)) he
  | append_singleton l i ih =>
    rw [List.foldr_append, List.foldr_append]
    apply ih (analyticPartial hf i) (analyticPartial hg i)
    let L := ContinuousLinearMap.apply K K (Pi.single i 1 : D → K)
    change iteratedFDeriv K l.length (L ∘ fderiv K f) x =
      iteratedFDeriv K l.length (L ∘ fderiv K g) y
    rw [L.iteratedFDeriv_comp_left hf.fderiv.contDiffAt le_rfl,
      L.iteratedFDeriv_comp_left hg.fderiv.contDiffAt le_rfl]
    suffices iteratedFDeriv K l.length (fderiv K f) x =
        iteratedFDeriv K l.length (fderiv K g) y by rw [this]
    have aux (n : ℕ) (h : iteratedFDeriv K n f x = iteratedFDeriv K n g y) (e : n = l.length + 1) : iteratedFDeriv K (l.length+1) f x = iteratedFDeriv K (l.length+1) g y := e ▸ h
    have he := aux _ he (by simp)
    ext v z
    have e := DFunLike.congr_fun he (Fin.snoc v z)
    simpa [iteratedFDeriv_succ_apply_right] using e

lemma diagonalCoeff {p : FormalMultilinearSeries K (D → K) K} {r}
    (hp : HasFPowerSeriesOnBall f p x r) {n : ℕ} {α : D →₀ ℕ} (hα : α.degree = n) :
    coeff α (taylor x f) = coeff α (taylor 0 (fun z => p n (fun _ => z))) := by
  let L : (D → K) →L[K] (Fin n → D → K) := ContinuousLinearMap.pi fun _ => .id K _
  have h := (p n).analyticAt.comp (L.analyticAt 0)
  have e : iteratedFDeriv K n f x = iteratedFDeriv K n (fun z => p n (fun _ => z)) 0 := by
    ext v
    rw [hp.iteratedFDeriv_eq_sum_of_completeSpace, ContinuousMultilinearMap.iteratedFDeriv_comp_diagonal]
  have hl : α.toMultiset.toList.length = n := by
    rw [Multiset.length_toList, Finsupp.card_toMultiset]
    exact hα
  have hh := foldEq hp.analyticAt h α.toMultiset.toList (by
    generalize α.toMultiset.toList.length = m at hl ⊢
    subst m
    exact e)
  exact congrArg (fun z : K => z / (↑(∏ j, (α j).factorial) : K)) hh

lemma taylorConst (x : D → K) (c : K) : taylor x (fun _ => c) = C c := by
  ext α
  induction α using coeffInduction with
  | hz => rw [coeff_zero_eq_constantCoeff, coeffTaylorZero, constantCoeff_C]
  | hs α i _ =>
    apply coeffStep i
    rw [← taylorDiff analyticAt_const]
    have h : partialAt i (fun _ : D → K => c) = 0 := by ext; simp [partialAt]
    rw [h, taylorZero, diff, pderiv_C]

lemma taylorProj (j : D) : taylor (0 : D → K) (fun z => z j) = X j := by
  let L : (D → K) →L[K] K := ContinuousLinearMap.proj j
  ext α
  induction α using coeffInduction with
  | hz => rw [coeff_zero_eq_constantCoeff, coeffTaylorZero, constantCoeff_X]; rfl
  | hs α i _ =>
    apply coeffStep i
    have h : partialAt i L = fun _ => (Pi.single i (1 : K) : D → K) j := by
      ext; simp [partialAt, L]
    change coeff α (diff i (taylor 0 L)) = _
    rw [← taylorDiff (L.analyticAt _), h, taylorConst, diff, pderiv_X]
    by_cases e : j = i <;> simp [e]

def term (c : K) (α : D →₀ ℕ) (z : D → K) := c * ∏ i, z i ^ α i

lemma termTaylor (c : K) (α : D →₀ ℕ) :
    AnalyticAt K (term c α) 0 ∧ taylor 0 (term c α) = monomial α c := by
  induction α using coeffInduction with
  | hz =>
    rw [show term c (0 : D →₀ ℕ) = fun _ => c by ext; simp [term], taylorConst]
    exact ⟨analyticAt_const, rfl⟩
  | hs α i ih =>
    have h : term c (α + Finsupp.single i 1) = term c α * (fun z => z i) := by
      ext z
      simp only [term, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib, Pi.mul_apply]
      simp [Finsupp.single_apply, apply_ite, mul_assoc]
    have a : AnalyticAt K (fun z : D → K => z i) 0 :=
      (ContinuousLinearMap.proj i : (D → K) →L[K] K).analyticAt _
    rw [h, taylorMul ih.1 a, ih.2, taylorProj, X, monomial_mul_monomial, mul_one]
    exact ⟨ih.1.mul a, rfl⟩

def counts {n : ℕ} (w : Fin n → D) : D →₀ ℕ := ∑ i, Finsupp.single (w i) 1

omit [Fintype D] in
lemma degreeCounts {n : ℕ} (w : Fin n → D) : (counts w).degree = n := by
  simp [counts, map_sum, Finsupp.degree_single]

lemma prodCounts {n : ℕ} (w : Fin n → D) (z : D → K) :
    (∏ j, z j ^ counts w j) = ∏ i, z (w i) := by
  simp only [counts, Finsupp.finsetSum_apply, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  simp [Finsupp.single_apply, apply_ite]

def wordCoeff (p : FormalMultilinearSeries K (D → K) K) {n : ℕ} (w : Fin n → D) :=
  p n (fun i => Pi.single (w i) 1)

lemma expandWord (p : FormalMultilinearSeries K (D → K) K) (n : ℕ) :
    (fun z => p n (fun _ => z)) =
    ∑ w : Fin n → D, term (wordCoeff p w) (counts w) := by
  ext z
  have hz : z = ∑ j, z j • (Pi.single j 1 : D → K) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hz]
  erw [(p n).map_sum (α := fun _ => D) (fun _ j => z j • Pi.single j 1), Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro w _
  rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, mul_comm, term, prodCounts]
  rfl

def block (D : Type) [Fintype D] (n : ℕ) :=
  (Finsupp.finite_of_degree_eq (σ := D) n).toFinset

@[simp] lemma memBlock {α : D →₀ ℕ} {n : ℕ} : α ∈ block D n ↔ α.degree = n :=
  Set.Finite.mem_toFinset _

lemma termWord {p : FormalMultilinearSeries K (D → K) K} {r}
    (hp : HasFPowerSeriesOnBall f p x r) {n : ℕ} {α : D →₀ ℕ} (hα : α.degree = n)
    (z : D → K) : term (coeff α (taylor x f)) α z =
      ∑ w : Fin n → D, if α = counts w then term (wordCoeff p w) (counts w) z else 0 := by
  rw [diagonalCoeff hp hα, expandWord, (taylorSum _ _ (fun w => (termTaylor _ _).1)).2,
    map_sum, term, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w _
  rw [(termTaylor _ _).2, coeff_monomial]
  split <;> simp_all [term]


lemma byDegree {E : Type} [NormedAddCommGroup E] [CompleteSpace E]
    {b : (D →₀ ℕ) → E} {c : E} (h : Summable b) :
    HasSum b c ↔ HasSum (fun n => ∑ α ∈ block D n, b α) c := by
  let e := Equiv.sigmaFiberEquiv (Finsupp.degree : (D →₀ ℕ) → ℕ)
  have hs := (e.summable_iff.mpr h)
  have he (n : ℕ) : (∑' α : {a : D →₀ ℕ // a.degree = n}, b α) =
      ∑ α ∈ block D n, b α := by
    erw [tsum_subtype (s := {a : D →₀ ℕ | a.degree = n}) (f := b), sum_eq_tsum_indicator]; simp [block]
  rw [← e.hasSum_iff, hs.hasSum_iff, hs.tsum_sigma]
  simp only [Function.comp_def, e, Equiv.sigmaFiberEquiv_apply, he]
  have hm := hs.sigma
  change Summable (fun n : ℕ => ∑' α : {a : D →₀ ℕ // a.degree = n}, b α) at hm
  have hm' : Summable (fun n => ∑ α ∈ block D n, b α) := hm.congr he
  exact hm'.hasSum_iff.symm

lemma summableDegree {b : (D →₀ ℕ) → ℝ} (h : ∀ α, 0 ≤ b α) :
    Summable b ↔ Summable (fun n => ∑ α ∈ block D n, b α) := by
  let e := Equiv.sigmaFiberEquiv (Finsupp.degree : (D →₀ ℕ) → ℕ)
  rw [← e.summable_iff, summable_sigma_of_nonneg (f := b ∘ e) (fun _ => h _)]
  have he (n : ℕ) : (∑' α : {a : D →₀ ℕ // a.degree = n}, b α) =
      ∑ α ∈ block D n, b α := by
    erw [tsum_subtype (s := {a : D →₀ ℕ | a.degree = n}) (f := b), sum_eq_tsum_indicator]; simp [block]
  refine (and_iff_right ?_).trans ?_
  · intro n
    let : Fintype {a : D →₀ ℕ // a.degree = n} := (Finsupp.finite_of_degree_eq (σ := D) n).fintype
    exact (hasSum_fintype _).summable
  · simp only [Function.comp_def, e, Equiv.sigmaFiberEquiv_apply, he]

lemma blockValue {p : FormalMultilinearSeries K (D → K) K} {r}
    (hp : HasFPowerSeriesOnBall f p x r) (z : D → K) (n : ℕ) :
    ∑ α ∈ block D n, term (coeff α (taylor x f)) α z = p n (fun _ => z) := by
  have h := congrFun (expandWord p n) z
  rw [h, Finset.sum_apply]
  rw [Finset.sum_congr rfl (fun α hα => termWord hp (memBlock.mp hα) z), Finset.sum_comm]
  simp [degreeCounts]

lemma blockBound {p : FormalMultilinearSeries K (D → K) K} {r}
    (hp : HasFPowerSeriesOnBall f p x r) (z : D → K) (n : ℕ) :
    ∑ α ∈ block D n, ‖term (coeff α (taylor x f)) α z‖ ≤
      ‖p n‖ * ((Fintype.card D : ℝ) * ‖z‖) ^ n := by
  calc
    _ ≤ ∑ α ∈ block D n, ∑ w : Fin n → D,
        if α = counts w then ‖term (wordCoeff p w) (counts w) z‖ else 0 := by
      apply Finset.sum_le_sum
      intro α hα
      rw [termWord hp (memBlock.mp hα)]
      exact (norm_sum_le _ _).trans (by simp [apply_ite norm])
    _ = ∑ w : Fin n → D, ‖term (wordCoeff p w) (counts w) z‖ := by
      rw [Finset.sum_comm]; simp [degreeCounts]
    _ ≤ ∑ _w : Fin n → D, ‖p n‖ * ‖z‖ ^ n := by
      apply Finset.sum_le_sum
      intro w _
      rw [term, prodCounts, norm_mul, norm_prod]
      apply mul_le_mul _ _ (by positivity) (norm_nonneg _)
      · apply ((p n).le_opNorm _).trans
        simp [Pi.norm_single]
      · simpa using Finset.prod_le_prod₀ (s := Finset.univ)
          (fun j _ => norm_nonneg (z (w j))) (fun j _ => norm_le_pi_norm z (w j))
    _ = _ := by simp [mul_pow]; ring

open scoped NNReal ENNReal

lemma analyticExpands (hf : AnalyticAt K f x) : Spec.Expands x f (taylor x f) := by
  obtain ⟨p, r, hp⟩ := hf
  obtain ⟨s, hs, hsr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hs' : (0 : ℝ) < s := by exact_mod_cast ENNReal.coe_pos.mp hs
  have ht : ∀ᶠ z : D → K in 𝓝 0, (Fintype.card D : ℝ) * ‖z‖ < s :=
    (continuousAt_const.mul continuousAt_id.norm).eventually (gt_mem_nhds (by simpa))
  filter_upwards [ht, Metric.eball_mem_nhds (0 : D → K) hp.r_pos] with z hz he
  have h : Summable (fun α => ‖term (coeff α (taylor x f)) α z‖) := by
    apply (summableDegree (fun _ => norm_nonneg _)).mpr
    let t : ℝ≥0 := ⟨(Fintype.card D : ℝ) * ‖z‖, by positivity⟩
    have ht' : t < s := hz
    have hrs : (t : ℝ≥0∞) < p.radius := (ENNReal.coe_lt_coe.mpr ht').trans_le (hsr.le.trans hp.r_le)
    have hsum := p.summable_norm_mul_pow (r := t) hrs
    refine Summable.of_nonneg_of_le ?_ ?_ hsum
    · exact fun _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    · exact blockBound hp z
  refine ⟨h, (byDegree h.of_norm).mpr ?_⟩
  simp_rw [blockValue hp]
  exact hp.hasSum he

omit [Fintype D] in
lemma existsCounts (α : D →₀ ℕ) (n : ℕ) (h : α.degree = n) :
    ∃ w : Fin n → D, counts w = α := by
  induction α using coeffInduction generalizing n with
  | hz =>
    simp at h
    subst n
    exact ⟨Fin.elim0, by simp [counts]⟩
  | hs α i ih =>
    subst n
    rw [map_add, Finsupp.degree_single]
    obtain ⟨w, hw⟩ := ih _ rfl
    refine ⟨Fin.cons i w, ?_⟩
    unfold counts at *
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, hw, add_comm]


def monoMap (c : K) (α : D →₀ ℕ) (n : ℕ) :
    ContinuousMultilinearMap K (fun _ : Fin n => D → K) K :=
  if h : α.degree = n then
    c • (ContinuousMultilinearMap.mkPiAlgebra K (Fin n) K).compContinuousLinearMap
      (fun i => ContinuousLinearMap.proj ((existsCounts α n h).choose i))
  else 0

lemma monoDiag (c : K) (α : D →₀ ℕ) (n : ℕ) (h : α.degree = n) (z : D → K) :
    monoMap c α n (fun _ => z) = term c α z := by
  rw [monoMap, dite_eq_left h, _root_.smul_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply, smul_eq_mul, term]
  exact congrArg (c * ·) (by
    simpa only [(existsCounts α n h).choose_spec] using!
      (prodCounts (existsCounts α n h).choose z).symm)

lemma monoNorm (c : K) (α : D →₀ ℕ) (n : ℕ) : ‖monoMap c α n‖ ≤ ‖c‖ := by
  unfold monoMap
  split
  · rw [norm_smul]
    apply mul_le_of_le_one_right (norm_nonneg _)
    apply ContinuousMultilinearMap.opNorm_le_bound zero_le_one
    intro m
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiAlgebra_apply, norm_prod, one_mul]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => norm_le_pi_norm (m i) _)
  · simp

def series (a : Scalar D K) : FormalMultilinearSeries K (D → K) K :=
  fun n => ∑ α ∈ block D n, monoMap (coeff α a) α n

lemma seriesDiag (a : Scalar D K) (n : ℕ) :
    (fun z => series a n (fun _ => z)) = ∑ α ∈ block D n, term (coeff α a) α := by
  ext z
  unfold series
  rw [_root_.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun α h => monoDiag _ _ _ (memBlock.mp h) z

lemma radiusBound (a : Scalar D K) (t : ℝ≥0)
    (h : Summable (fun α => ‖term (coeff α a) α (fun _ => (RCLike.ofReal (t : ℝ) : K))‖)) :
    (t : ℝ≥0∞) ≤ (series a).radius := by
  apply FormalMultilinearSeries.le_radius_of_summable
  have hs := (summableDegree (fun _ => norm_nonneg _)).mp h
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ hs
  intro n
  have hn : ‖series a n‖ ≤ ∑ α ∈ block D n, ‖coeff α a‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => monoNorm _ _ _)
  refine (mul_le_mul_of_nonneg_right hn (pow_nonneg t.coe_nonneg n)).trans (le_of_eq ?_)
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro α hα
  have hd : (∑ i, α i) = n :=
    (Finsupp.sum_fintype α (fun _ => id) (fun _ => rfl)).symm.trans (memBlock.mp hα)
  rw [term, Finset.prod_pow_eq_pow_sum, hd, norm_mul, norm_pow]
  simp

lemma ofExpansion {a : Scalar D K} (h : Spec.Expands x f a) :
    AnalyticAt K f x ∧ a = taylor x f := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp h
  let t : ℝ≥0 := ⟨ε / 2, by positivity⟩
  have ht : (0 : ℝ) < t := half_pos hε
  have ht' : (t : ℝ) < ε := half_lt_self hε
  have hz : (fun _ : D => (RCLike.ofReal (t : ℝ) : K)) ∈ Metric.ball (0 : D → K) ε := by
    rw [Metric.mem_ball, dist_zero_right]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg t.coe_nonneg).mpr ?_) ht'
    intro j
    simp
  have hp : HasFPowerSeriesOnBall f (series a) x t := by
    refine ⟨radiusBound a t (hb hz).1, ENNReal.coe_pos.mpr ht, ?_⟩
    intro y hy
    rw [Metric.eball_coe] at hy
    have hy' := hb (Metric.ball_subset_ball ht'.le hy)
    have hsum : HasSum (fun α => term (coeff α a) α y) (f (x + y)) := hy'.2
    refine ((byDegree hsum.summable).mp hsum).congr_fun ?_
    intro n
    simpa only [Finset.sum_apply] using (congrFun (seriesDiag a n) y)
  refine ⟨hp.analyticAt, ?_⟩
  ext α
  rw [diagonalCoeff hp (α := α) rfl, seriesDiag,
    (taylorSum _ _ (fun β => (termTaylor _ _).1)).2, map_sum]
  simp_rw [(termTaylor _ _).2, coeff_monomial]
  simp

theorem transfer : Spec.transferType := by
  intro K D _ _ x f a
  exact ⟨ofExpansion, fun ⟨h, e⟩ => e.symm ▸ analyticExpands h⟩

theorem complexify : Spec.complexifyType := by
  intro D _ x f hf
  let a := taylor x f
  let b := MvPowerSeries.map Complex.ofRealHom a
  let c : D → ℂ := fun j => x j
  let F : (D → ℂ) → ℂ := fun y => ∑' α, term (coeff α b) α (y - c)
  have h : Spec.Expands x f a := analyticExpands hf
  have ht : Tendsto (fun z : D → ℂ => fun i => ‖z i‖) (𝓝 0) (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa using (continuous_apply i : Continuous (fun z : D → ℂ => z i)).norm.continuousAt
      (x := 0) |>.tendsto
  have hc : Spec.Expands c F b := by
    filter_upwards [ht.eventually h] with z hz
    have hs : Summable (fun α => ‖term (coeff α b) α z‖) := by
      refine hz.1.congr ?_
      intro α
      simp [term, b, coeff_map, norm_mul, norm_prod, norm_pow]
    change _ ∧ HasSum (fun α => term (coeff α b) α z) (F (c + z))
    refine ⟨hs, ?_⟩
    simpa [F] using hs.of_norm.hasSum
  obtain ⟨ha, he⟩ := ofExpansion hc
  refine ⟨F, ha, ?_, he.symm⟩
  have hr : Tendsto (fun y : D → ℝ => y - x) (𝓝 x) (𝓝 0) := by
    simpa using! (continuousAt_id (x := x)).sub (continuousAt_const (y := x)) |>.tendsto
  filter_upwards [hr.eventually h] with y hy
  have hh : HasSum (fun α => term (coeff α a) α (y - x)) (f y) := by
    simpa only [add_sub_cancel] using! hy.2
  rw [← hh.tsum_eq, Complex.ofReal_tsum]
  apply tsum_congr
  intro α
  simp [term, b, c, coeff_map, Complex.ofReal_prod]

end FourVolumes.EQ01.GermTransfer
