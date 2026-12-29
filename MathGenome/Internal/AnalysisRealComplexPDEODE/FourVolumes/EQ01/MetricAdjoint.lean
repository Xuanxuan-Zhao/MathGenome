import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.MetricAdjoint
import MathGenome.Internal.FourierSobolev.P102.U4.RegularDerivatives
open MeasureTheory Matrix
open scoped ContDiff ComplexOrder
noncomputable section
namespace FourVolumes.EQ01.MetricAdjoint
open Spatial.Spec Symbols.Spec Spec
open P102.U4 (partialWord coordinateVector partialWord_append testPartialWord testPartialWord_coe)
set_option maxHeartbeats 800000
variable {n N M m : ℕ} {Ω : Domain n} {x : Space n}
private abbrev S (Ω : Domain n) (f : Space n → ℂ) := ContDiffOn ℝ ∞ f Ω

private lemma diff {f : Space n → ℂ} (h : S Ω f) (hx : x ∈ Ω) :
    DifferentiableAt ℝ f x :=
  (h.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp)

private lemma sw {f : Space n → ℂ} (h : S Ω f) (l : List (Fin n)) :
    S Ω (partialWord f l) := by
  induction l with
  | nil => exact h
  | cons i l ih =>
    exact (ih.fderiv_of_isOpen Ω.isOpen (by simp)).clm_apply contDiffOn_const

private lemma sc {f : Space n → ℂ} (h : S Ω f) : S Ω (fun y => star (f y)) :=
  Complex.conjCLE.contDiff.comp_contDiffOn h

private lemma wc {f : Space n → ℂ} (h : S Ω f) (l : List (Fin n)) :
    ∀ x ∈ Ω, partialWord (fun y => star (f y)) l x = star (partialWord f l x) := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons i l ih =>
    intro x hx
    have e : partialWord (fun y => star (f y)) l =ᶠ[nhds x] Complex.conjCLE ∘ partialWord f l :=
      Filter.mem_of_superset (Ω.isOpen.mem_nhds hx) fun y hy => ih y hy
    simp only [partialWord]
    rw [e.fderiv_eq, fderiv_comp x Complex.conjCLE.differentiableAt (diff (sw h l) hx),
      Complex.conjCLE.fderiv]
    rfl

private lemma wsum {ι : Type} [Fintype ι] {f : ι → Space n → ℂ}
    (h : ∀ i, S Ω (f i)) (l : List (Fin n)) :
    ∀ x ∈ Ω, partialWord (fun y => ∑ i, f i y) l x = ∑ i, partialWord (f i) l x := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons i l ih =>
    intro x hx
    have e : partialWord (fun y => ∑ i, f i y) l =ᶠ[nhds x]
        (fun y => ∑ i, partialWord (f i) l y) :=
      Filter.mem_of_superset (Ω.isOpen.mem_nhds hx) fun y hy => ih y hy
    simp only [partialWord]
    rw [e.fderiv_eq, fderiv_fun_sum (fun j _ => diff (sw (h j) l) hx)]
    simp only [_root_.sum_apply]

private lemma wadd {f g u : Space n → ℂ} (hf : S Ω f) (hg : S Ω g)
    (e : ∀ y ∈ Ω, u y = f y + g y) (l : List (Fin n)) :
    ∀ x ∈ Ω, partialWord u l x = partialWord f l x + partialWord g l x := by
  induction l with
  | nil => exact e
  | cons i l ih =>
    intro x hx
    have he : partialWord u l =ᶠ[nhds x] (partialWord f l + partialWord g l) :=
      Filter.mem_of_superset (Ω.isOpen.mem_nhds hx) fun y hy => ih y hy
    simp only [partialWord]
    rw [he.fderiv_eq, fderiv_add (diff (sw hf l) hx) (diff (sw hg l) hx)]
    rfl

private def idx (l : List (Fin n)) (h : l.length ≤ m) : Index n m :=
  ⟨⟨l.length, Nat.lt_succ_of_le h⟩, ⟨l, rfl⟩⟩

private lemma expandWord (hx : x ∈ Ω) (k : Fin M) (l b : List (Fin n))
    (hs : (l ++ b).Pairwise (· ≤ ·)) (hl : (l ++ b).length ≤ m)
    (c : Space n → ℂ) (hc : S Ω c) :
    ∃ L : Jet ℂ n M m →ₗ[ℂ] ℂ,
      (∀ v : Field n M, Smooth Ω v →
        partialWord (fun y => c y * partialWord (fun t => v t k) b y) l x = L (jet m v x)) ∧
      ∀ z, (∀ a : Index n m, a.1.val < m → z a = 0) →
        L z = c x * z (idx (l ++ b) hl) k := by
  induction l using List.reverseRecOn generalizing b c with
  | nil =>
    refine ⟨c x • ((LinearMap.proj k : (Fin M → ℂ) →ₗ[ℂ] ℂ).comp (LinearMap.proj (idx ([] ++ b) hl) : Jet ℂ n M m →ₗ[ℂ] (Fin M → ℂ))), ?_, fun _ _ => rfl⟩
    intro v hv
    have he : (b : Multiset (Fin n)).sort (· ≤ ·) = b := by
      rw [Multiset.coe_sort]
      apply List.mergeSort_of_pairwise
      simpa using hs
    change c x * partialWord _ b x = c x * partialWord _ ((b : Multiset (Fin n)).sort (· ≤ ·)) x
    rw [he]
  | append_singleton l i ih =>
    simp only [List.append_assoc, List.singleton_append] at hs hl ⊢
    have hb : (l ++ b).length < m := by simp at hl ⊢; omega
    obtain ⟨L,hL,tL⟩ := ih (i :: b) hs hl c hc
    obtain ⟨R,hR,tR⟩ := ih b (hs.sublist ((List.sublist_cons_self i b).append_left l))
      hb.le _ (sw hc [i])
    refine ⟨L + R, ?_, ?_⟩
    · intro v hv
      rw [partialWord_append, LinearMap.add_apply, ← hL v hv, ← hR v hv]
      apply wadd (hc.mul (sw (hv k) (i :: b))) ((sw hc [i]).mul (sw (hv k) b)) _ l x hx
      intro y hy
      simp only [partialWord, fderiv_fun_mul (diff hc hy) (diff (sw (hv k) b) hy),
        _root_.add_apply, _root_.smul_apply, smul_eq_mul]
      ring
    · intro z hz
      rw [LinearMap.add_apply, tL z hz, tR z hz, hz (idx (l ++ b) hb.le) hb]
      simp

private lemma expandTerm (hx : x ∈ Ω) (a : Index n m) (k : Fin M)
    (c : Space n → ℂ) (hc : S Ω c) :
    ∃ L : Jet ℂ n M m →ₗ[ℂ] ℂ,
      (∀ v : Field n M, Smooth Ω v →
        multiPartial (fun y => c y * v y k) a.2.val x = L (jet m v x)) ∧
      ∀ z, (∀ d : Index n m, d.1.val < m → z d = 0) → L z = c x * z a k := by
  let l := a.2.val.sort (· ≤ ·)
  have hl : (l ++ []).length ≤ m := by
    simp only [List.append_nil, l, Multiset.length_sort, a.2.property]
    exact Nat.le_of_lt_succ a.1.isLt
  have e : idx (l ++ []) hl = a := by
    apply Sigma.ext
    · apply Fin.ext
      simp [idx, l]
    · refine (Subtype.heq_iff_coe_eq (p := fun s : Multiset (Fin n) => s.card = (l ++ []).length) (q := fun s => s.card = a.1.val) (by simp [l])).mpr ?_
      simp [idx,l]
  obtain ⟨L,h,t⟩ := expandWord hx k l [] (by simp [l]) hl c hc
  rw [e] at t
  exact ⟨L,h,t⟩

private def leading (A : Coefficients ℂ n N M m) (U : MetricField n N)
    (W : MetricField n M) : Coefficients ℂ n M N m :=
  fun y a => (-1 : ℂ) ^ a.2.val.card • ((U y)⁻¹ * flux A W a y)

private lemma represent (A : Coefficients ℂ n N M m) (U : MetricField n N)
    (W : MetricField n M) (hf : ∀ a j k, S Ω (fun y => flux A W a y j k)) :
    Represents Ω (adjoint A U W) (leading A U W) := by
  intro x hx
  choose L hL tL using fun a j k => expandTerm hx a k _ (hf a j k)
  let D : Jet ℂ n M m →ₗ[ℂ] (Fin N → ℂ) := LinearMap.pi fun j =>
    ∑ a : Index n m, (-1 : ℂ) ^ a.2.val.card • (∑ k, L a j k)
  refine ⟨((U x)⁻¹).mulVecLin.comp D, ?_, ?_⟩
  · intro v hv
    change (U x)⁻¹ *ᵥ divergence A W v x = (U x)⁻¹ *ᵥ D (jet m v x)
    congr 1
    funext j
    simp only [divergence, D, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, ← hL _ _ _ v hv]
    refine Finset.sum_congr rfl fun a _ => congrArg (_ * ·) ?_
    exact wsum (fun k => (hf a j k).mul (hv k)) _ x hx
  · intro z hz
    have e : D z = ∑ a : Index n m with a.1.val = m,
        (-1 : ℂ) ^ a.2.val.card • (flux A W a x *ᵥ z a) := by
      funext j
      simp only [D, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        tL _ _ _ z hz, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro a ha hn
      have lt : a.1.val < m := lt_of_le_of_ne (Nat.le_of_lt_succ a.1.isLt)
        (fun eq => hn (Finset.mem_filter.mpr ⟨ha,eq⟩))
      simp [hz a lt, mulVec, dotProduct]
    change (U x)⁻¹ *ᵥ D z = _
    rw [e, Matrix.mulVec_sum]
    simp only [leading, smul_mulVec, mulVec_smul, mulVec_mulVec]

private lemma freq (α : MultiIndex n) (ξ : Space n) :
    star (frequencyPower α ξ) = (-1 : ℂ) ^ α.card * frequencyPower α ξ := by
  simp only [frequencyPower, Complex.star_def, map_prod, map_pow, map_mul, Complex.conj_I,
    Complex.conj_ofReal]
  rw [← Multiset.sum_count_eq_card (m := α) (s := Finset.univ) (by simp),
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← mul_pow, neg_one_mul, neg_mul]

private lemma unitWeight (ρ : Space n → ℝ) (H : MetricField n N)
    (hr : 0 < ρ x) (hh : (H x).PosDef) : IsUnit (weight ρ H x).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  have hu : IsUnit (ρ x : ℂ) := isUnit_iff_ne_zero.mpr (by exact_mod_cast hr.ne')
  exact hh.isUnit.smul hu.unit

private lemma cmap (A : Matrix (Fin M) (Fin N) ℂ) : A.map complexify = A := by
  ext i j : 1
  exact Complex.re_add_im _

private lemma symbol (A : Coefficients ℂ n N M m) (ρ : Space n → ℝ)
    (H : MetricField n N) (G : MetricField n M) (hr : 0 < ρ x) (hh : (H x).PosDef)
    (ξ : Space n) :
    principalSymbol (leading A (weight ρ H) (weight ρ G)) x ξ =
    (H x)⁻¹ * (principalSymbol A x ξ)ᴴ * G x := by
  have hu := unitWeight ρ H hr hh
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hh.isUnit
  have cancel (B : Matrix (Fin N) (Fin M) ℂ) :
      (weight ρ H x)⁻¹ * (B * weight ρ G x) = (H x)⁻¹ * B * G x := by
    calc
      _ = (weight ρ H x)⁻¹ * (weight ρ H x * ((H x)⁻¹ * B * G x)) := by
        congr 1
        simp only [weight, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc,
          Matrix.mul_nonsing_inv _ hd, Matrix.one_mul]
      _ = _ := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  simp only [principalSymbol, degreeSymbol, cmap, Matrix.conjTranspose_sum,
    Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  simp only [leading, flux, cancel, Matrix.conjTranspose_smul, freq, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, mul_comm (frequencyPower _ _)]

private lemma tint (φ : Test ℂ Ω) {f : Space n → ℂ} (hf : S Ω f) :
    IntegrableOn (fun y => φ y * f y) (Ω : Set (Space n)) volume :=
  (φ.integrable_bilin (ContinuousLinearMap.mul ℂ ℂ)
    (hf.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet (μ := volume))).integrableOn

private lemma ibp (φ : Test ℂ Ω) {f : Space n → ℂ} (hf : S Ω f) (α : MultiIndex n) :
    (∫ y in (Ω : Set (Space n)), multiPartial φ α y * star (f y)) =
      ∫ y in (Ω : Set (Space n)), φ y * star ((-1 : ℂ) ^ α.card * multiPartial f α y) := by
  let l := α.sort (· ≤ ·)
  let ψ := testPartialWord Ω l φ
  have ep : multiPartial φ α = ⇑ψ := (testPartialWord_coe Ω l φ).symm
  rw [ep]
  have hi := P102.U4.integral_test_mul_partialWord Ω l ((sc hf).of_le (by simp)) φ
  have r : (∫ y in (Ω : Set (Space n)), φ y * star ((-1 : ℂ) ^ α.card * multiPartial f α y)) =
      (-1 : ℂ) ^ α.card * ∫ y, φ y * partialWord (fun t => star (f t)) l y := by
    rw [← integral_const_mul, ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := (Ω : Set (Space n))) (f := fun y => (-1 : ℂ) ^ α.card * (φ y * partialWord (fun t => star (f t)) l y))
      (fun y hy => by simp [φ.zero_on_compl hy])]
    apply setIntegral_congr_fun Ω.isOpen.measurableSet
    intro y hy
    dsimp only
    rw [wc hf l y hy, star_mul, star_pow, star_neg, star_one]
    change φ y * (star (partialWord f l y) * _) = _
    ring
  rw [r, hi, setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by simp [ψ.zero_on_compl hy])]
  rw [← mul_assoc, show l.length = α.card from by simp [l], ← mul_pow]
  simp [ψ]

private lemma pairAction (A : Coefficients ℂ n N M m) (W : MetricField n M)
    (u : Field n N) (v : Field n M) (x : Space n) :
    pairing W (action A u) v x =
    ∑ j, ∑ a : Index n m, jet m u x a j * star ((flux A W a x *ᵥ v x) j) := by
  simp only [pairing, action, Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp only [flux, ← Matrix.mulVec_mulVec]
  let w := W x *ᵥ v x
  change ∑ i, (A x a *ᵥ jet m u x a) i * star (w i) =
    ∑ j, jet m u x a j * star (((A x a)ᴴ *ᵥ w) j)
  simp only [mulVec, dotProduct, Finset.sum_mul, star_sum, star_mul, conjTranspose_apply,
    star_star, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma integrateSum {ι : Type} [Fintype ι] {μ : Measure (Space n)}
    {f g : ι → Space n → ℂ}
    (h : ∀ i, Integrable (f i) μ ∧ Integrable (g i) μ ∧
      (∫ x, f i x ∂μ) = ∫ x, g i x ∂μ) :
    Integrable (fun x => ∑ i, f i x) μ ∧ Integrable (fun x => ∑ i, g i x) μ ∧
    (∫ x, ∑ i, f i x ∂μ) = ∫ x, ∑ i, g i x ∂μ := by
  have hf := fun i (_ : i ∈ Finset.univ) => (h i).1
  have hg := fun i (_ : i ∈ Finset.univ) => (h i).2.1
  refine ⟨integrable_finsetSum _ hf, integrable_finsetSum _ hg, ?_⟩
  rw [integral_finsetSum _ hf, integral_finsetSum _ hg]
  exact Finset.sum_congr rfl fun i _ => (h i).2.2

private lemma integrated (A : Coefficients ℂ n N M m) (U : MetricField n N)
    (W : MetricField n M) (hf : ∀ a j k, S Ω (fun y => flux A W a y j k))
    (hu : ∀ y ∈ Ω, IsUnit (U y).det) (φ : Fin N → Test ℂ Ω)
    (v : Field n M) (hv : Smooth Ω v) :
    let u : Field n N := fun x j => φ j x
    (∫ x in (Ω : Set (Space n)), pairing W (action A u) v x) =
      ∫ x in (Ω : Set (Space n)), pairing U u (adjoint A U W v) x := by
  intro u
  let F := fun (j : Fin N) (a : Index n m) (y : Space n) => (flux A W a y *ᵥ v y) j
  have hF (j a) : S Ω (F j a) :=
    ContDiffOn.sum (s := Finset.univ) (fun k _ => (hf a j k).mul (hv k))
  let L := fun j (a : Index n m) (y : Space n) => jet m u y a j * star (F j a y)
  let R := fun j (a : Index n m) (y : Space n) =>
    φ j y * star ((-1 : ℂ) ^ a.2.val.card * multiPartial (F j a) a.2.val y)
  let μ := domainMeasure Ω
  have h (j a) : Integrable (L j a) μ ∧ Integrable (R j a) μ ∧
      (∫ y, L j a y ∂μ) = ∫ y, R j a y ∂μ := by
    refine ⟨?_, ?_, ibp (φ j) (hF j a) a.2.val⟩
    · let l := a.2.val.sort (· ≤ ·)
      have hi := tint (testPartialWord Ω l (φ j)) (sc (hF j a))
      rw [testPartialWord_coe] at hi
      exact hi
    · exact tint (φ j) (sc (contDiffOn_const.mul (sw (hF j a) _)))
  have he := (integrateSum (fun j => integrateSum (h j))).2.2
  simp_rw [pairAction]
  refine he.trans ?_
  apply setIntegral_congr_fun Ω.isOpen.measurableSet
  intro y hy
  simp only [pairing, adjoint, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hu y hy),
    Matrix.one_mulVec, divergence, star_sum, Finset.mul_sum, R, F, u]

theorem metricAdjoint : Statement := by
  intro n N M m Ω A ρ H G hA hρ hr _ hh hG _
  let U := weight ρ H
  let W := weight ρ G
  have hs : S Ω (fun y => (ρ y : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hρ
  have hf : ∀ a j k, S Ω (fun y => flux A W a y j k) := by
    intro a j k
    simp only [flux, Matrix.mul_apply, Matrix.conjTranspose_apply, W, weight, Matrix.smul_apply,
      smul_eq_mul]
    exact ContDiffOn.sum (fun i _ => (sc (hA a i j)).mul (hs.mul (hG i k)))
  exact ⟨integrated A U W hf (fun x hx => unitWeight ρ H (hr x hx) (hh x hx)),
    leading A U W, represent A U W hf, fun x hx => symbol A ρ H G (hr x hx) (hh x hx)⟩

end FourVolumes.EQ01.MetricAdjoint
