import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Box
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.FaceBasis
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.HarmonicMaximum
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Algebra.Module.ZLattice.Summable

noncomputable section
open Set Real MeasureTheory
open P102.U4 (partialWord coordinateVector)
open scoped ContDiff Topology
namespace FourVolumes.EQ01.Box
open Spatial.Spec FaceBasis
variable {D : ℕ} {𝕜 : Type} [RCLike 𝕜] {A : Fin D → ℝ} {L : ℝ} {d : Space D → 𝕜}

theorem interval : Box.Spec.interval := by
  intro L hL 𝕜 _ a b
  have ha (z : ℝ) : HasDerivAt (affine L a b) ((0 - 1/L) • a + (1/L) • b) z := by
    have h := (hasDerivAt_id' z).div_const L
    exact (((hasDerivAt_const z (1:ℝ)).sub h).smul_const a).add (h.smul_const b)
  constructor
  · refine ⟨(show Continuous (affine L a b) from continuous_iff_continuousAt.mpr fun z => (ha z).continuousAt).continuousOn,
      by simp [affine], by simp [affine,hL.ne'], fun z _ => (ha z).differentiableAt.differentiableWithinAt, ?_⟩
    intro z _
    rw [show deriv (affine L a b) = _ from funext fun t => (ha t).deriv]
    exact hasDerivAt_const _ _
  rintro u ⟨hc,h0,h1,hu,hd⟩
  obtain ⟨c,hc'⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt) (fun x hx => (hd x hx).deriv)
  have hg (x : ℝ) : HasDerivAt (fun t : ℝ => t • c) c x := by
    simpa using (hasDerivAt_id' x).smul_const c
  obtain ⟨k,hk⟩ := isOpen_Ioo.exists_eq_add_of_deriv_eq isPreconnected_Ioo hu
    (fun x _ => (hg x).differentiableAt.differentiableWithinAt)
    (fun x hx => (hc' x hx).trans (hg x).deriv.symm)
  have e := hk.of_subset_closure hc (by fun_prop) Ioo_subset_Icc_self
    (by rw [closure_Ioo hL.ne])
  have ek : a = k := by simpa [h0] using e (left_mem_Icc.mpr hL.le)
  subst k
  have eb : b = L • c + a := by simpa [h1] using e (right_mem_Icc.mpr hL.le)
  intro z hz
  rw [e hz, affine, eb, smul_add, smul_smul, div_mul_cancel₀ _ hL.ne', sub_smul, one_smul]
  abel_nf

theorem doubleSine : Box.Spec.doubleSine := by
  intro A B L hA hB hL 𝕜 _ d x
  unfold extension
  rw [← (finTwoArrowEquiv ℕ+).symm.tsum_eq]
  apply tsum_congr
  rintro ⟨p,q⟩
  have hf : frequency ![A,B] ![p,q] = π * √(((p:ℝ)/A)^2 + ((q:ℝ)/B)^2) := by
    rw [frequency, Fin.sum_univ_two, ← Real.sqrt_sq pi_pos.le, ← Real.sqrt_mul (sq_nonneg _)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.sqrt_sq pi_pos.le]
    congr 1
    ring
  have hw : wave ![A,B] ![p,q] (base x) = 2 / √(A*B) * sin ((p:ℝ)*π/A*x 1) * sin ((q:ℝ)*π/B*x 2) := by
    have e : √(2/A) * √(2/B) = 2 / √(A*B) := by
      rw [← Real.sqrt_mul (by positivity), div_mul_div_comm, Real.sqrt_div (by norm_num)]
      rw [← sq (2:ℝ), Real.sqrt_sq (by norm_num)]
    rw [wave, Fin.prod_univ_two, ← e]
    change (√(2/A) * sin ((p:ℝ)*π/A*x 1)) * (√(2/B) * sin ((q:ℝ)*π/B*x 2)) = _
    ring
  change (wave ![A,B] ![p,q] (base x) * (Real.sinh (frequency ![A,B] ![p,q]*x 0) /
    Real.sinh (frequency ![A,B] ![p,q]*L))) • coeff ![A,B] ![p,q] d = _
  rw [hf, hw]

lemma component_le (p : Mode D) (i : Fin D) :
    |(p i : ℝ)*π/A i| ≤ frequency A p := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => ((p i : ℝ)*π/A i)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

/-- Embed positive modes in the integer lattice with the sup norm. The comparison
constant depends only on the side lengths. -/
lemma mode_summable (hD : 1 ≤ D) (hA : ∀ i, 0 < A i) (k : ℕ) (hk : D < k)
    (C : ℝ) : Summable (fun p => C / frequency A p ^ k) := by
  let b := Pi.basisFun ℝ (Fin D)
  let M := Submodule.span ℤ (range b)
  let f : Mode D → M := fun p => ⟨fun i => (p i : ℝ), by
    apply (b.mem_span_iff_repr_mem ℤ _).mpr
    intro i
    exact ⟨(p i : ℕ), by simp [b]⟩⟩
  have hi : Function.Injective f := by
    intro p q h
    funext i
    have e : (p i : ℝ) = (q i : ℝ) := congrArg (fun z : M => z.val i) h
    exact_mod_cast e
  have hs := (ZLattice.summable_norm_zpow M (-(k:ℤ)) (by
    rw [ZLattice.rank ℝ M, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    omega)).comp_injective hi
  simp only [Function.comp_def, zpow_neg, zpow_natCast] at hs
  simp_rw [div_eq_mul_inv]
  apply Summable.mul_left
  refine Summable.of_nonneg_of_le (fun p => by have := frequency_pos hD hA p; positivity) ?_ (hs.mul_left ((‖A‖/π)^k))
  intro p
  have hpos := frequency_pos hD hA p
  have hn : 0 < ‖f p‖ := by
    apply norm_pos_iff.mpr
    intro h
    let i : Fin D := ⟨0,hD⟩
    have e : (p i : ℝ) = 0 := congrArg (fun z : M => z.val i) h
    exact (show 0 < (p i : ℝ) by positivity).ne' e
  have hb : ‖f p‖ ≤ (‖A‖/π)*frequency A p := by
    change ‖fun i => (p i : ℝ)‖ ≤ _
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have ha := hA i
    rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
    calc
      _ = (A i/π) * |(p i : ℝ)*π/A i| := by
        rw [abs_of_pos (by positivity)]
        field_simp
      _ ≤ _ := by
        have h := (le_abs_self (A i)).trans (norm_le_pi_norm A i)
        gcongr
        exact component_le p i
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul, ← mul_pow]
  exact pow_le_pow_left₀ hn.le hb k

def tensor (g : Fin D → ℝ → ℝ) (v : 𝕜) (x : Space D) : 𝕜 :=
  (∏ j, g j (x j)) • v

lemma smooth_tensor {g : Fin D → ℝ → ℝ} (hg : ∀ i, ContDiff ℝ ∞ (g i)) (v : 𝕜) :
    ContDiff ℝ ∞ (tensor g v) := by
  unfold tensor
  fun_prop

lemma tensor_part {g : Fin D → ℝ → ℝ} (hg : ∀ i, ContDiff ℝ ∞ (g i)) (v : 𝕜)
    (i : Fin D) {b : ℝ → ℝ} {r : ℝ} (h : ∀ t, HasDerivAt (g i) (r * b t) t) :
    part i (tensor g v) = tensor (Function.update g i b) (r • v) := by
  funext x
  apply (((smooth_tensor hg v).differentiable (by simp) x).hasFDerivAt.hasLineDerivAt
    (coordinateVector D i)).unique
  change HasDerivAt (fun t : ℝ => tensor g v (x + t • coordinateVector D i)) _ 0
  let P := ∏ j ∈ Finset.univ.erase i, g j (x j)
  have he : (fun t : ℝ => tensor g v (x + t • coordinateVector D i)) =
      fun t => (g i (x i + t) * P) • v := by
    funext t
    unfold tensor
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 2
    · simp [coordinateVector]
    · apply Finset.prod_congr rfl
      intro j hj
      simp [coordinateVector, (Finset.mem_erase.mp hj).1]
  have hu : tensor (Function.update g i b) (r • v) x = ((r*b (x i))*P) • v := by
    unfold tensor
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self,
      smul_smul, mul_comm _ r, mul_assoc]
    congr 3
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [he,hu]
  have H := (h (x i + 0)).comp 0 ((hasDerivAt_id' (0:ℝ)).const_add (x i))
  simpa [Function.comp_def] using (H.mul_const P).smul_const v

/-- The two factors exchange roles under differentiation, with signed rates r and s. -/
structure Pair (μ C a : ℝ) (g b : ℝ → ℝ) (r s : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ g
  smooth' : ContDiff ℝ ∞ b
  diff : ∀ t, HasDerivAt g (r*b t) t
  diff' : ∀ t, HasDerivAt b (s*g t) t
  bound : ∀ t ∈ Icc 0 a, |g t| ≤ C
  bound' : ∀ t ∈ Icc 0 a, |b t| ≤ C
  rate : |r| ≤ μ
  rate' : |s| ≤ μ

def Good (μ C a : ℝ) (g : ℝ → ℝ) := ∃ b r s, Pair μ C a g b r s

/-- Each coordinate derivative changes one factor and transfers its rate to the coefficient. -/
lemma word_tensor {μ : ℝ} (hm : 0 < μ) {C : Fin D → ℝ} (w : List (Fin D))
    (g : Fin D → ℝ → ℝ) (v : 𝕜) (hg : ∀ i, Good μ (C i) (A i) (g i)) :
    ∃ f u, (∀ i, Good μ (C i) (A i) (f i)) ∧
      partialWord (tensor g v) w = tensor f u ∧ ‖u‖ ≤ μ^w.length * ‖v‖ := by
  induction w with
  | nil => exact ⟨g,v,hg,rfl,by simp⟩
  | cons i w ih =>
    obtain ⟨f,u,hf,e,hu⟩ := ih
    obtain ⟨b,r,s,h⟩ := hf i
    have hs (j) : ContDiff ℝ ∞ (f j) := by
      obtain ⟨_,_,_,hj⟩ := hf j
      exact hj.smooth
    refine ⟨Function.update f i b,r • u,?_,?_,?_⟩
    · intro j
      by_cases he : j = i
      · subst j
        rw [Function.update_self]
        exact ⟨f i,s,r,h.smooth',h.smooth,h.diff',h.diff,h.bound',h.bound,h.rate',h.rate⟩
      rw [Function.update_of_ne he]
      exact hf j
    · change part i (partialWord (tensor g v) w) = _
      rw [e,tensor_part hs u i h.diff]
    · rw [norm_smul, Real.norm_eq_abs,List.length_cons,pow_succ',mul_assoc]
      exact mul_le_mul h.rate hu (norm_nonneg _) hm.le

def factors (A : Fin D → ℝ) (L : ℝ) (p : Mode D) : Fin (D+1) → ℝ → ℝ :=
  Fin.cons (fun t => Real.sinh (frequency A p*t) / Real.sinh (frequency A p*L))
    (fun i => factor (A i) (p i))

def bounds (A : Fin D → ℝ) (L : ℝ) : Fin (D+1) → ℝ :=
  Fin.cons (1 + 1 / Real.sinh (frequency A 1*L)) (fun i => √(2/A i))

def rateSq (A : Fin D → ℝ) (p : Mode D) : Fin (D+1) → ℝ :=
  Fin.cons (frequency A p ^ 2) (fun i => -((p i : ℝ)*π/A i)^2)

lemma term_eq (A : Fin D → ℝ) (L : ℝ) (p : Mode D) (d : Space D → 𝕜) :
    term A L d p = tensor (factors A L p) (coeff A p d) := by
  funext x
  simp [term,kernel,tensor,Fin.prod_univ_succ,factors,base,wave,mul_comm]

lemma factor_pair (hD : 1 ≤ D) (hA : ∀ i, 0 < A i) (hL : 0 < L) (p : Mode D)
    (i : Fin (D+1)) :
    ∃ b r s, Pair (frequency A p) (bounds A L i) (lengths A L i) (factors A L p i) b r s ∧
      s*r = rateSq A p i := by
  let μ := frequency A p
  have hm : 0 < μ := frequency_pos hD hA p
  cases i using Fin.cases with
  | zero =>
    simp only [factors,bounds,lengths,rateSq,Fin.cons_zero]
    have h0 := frequency_pos hD hA 1
    have hle : frequency A 1 ≤ μ := by
      apply Real.sqrt_le_sqrt
      apply Finset.sum_le_sum
      intro i _
      have hi := hA i
      have hp : (1:ℝ) ≤ (p i : ℝ) := by exact_mod_cast (p i).pos
      simp only [Pi.one_apply,PNat.val_ofNat,Nat.cast_one]
      gcongr
    have hden := Real.sinh_pos_iff.mpr (mul_pos hm hL)
    have hden0 := Real.sinh_pos_iff.mpr (mul_pos h0 hL)
    have hdenle := Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_right hle hL.le)
    refine ⟨fun t => Real.cosh (μ*t) / Real.sinh (μ*L),μ,μ,?_,(sq μ).symm⟩
    constructor
    · fun_prop
    · fun_prop
    · intro t
      convert (((hasDerivAt_id' t).const_mul μ).sinh.div_const (Real.sinh (μ*L))) using 1
      dsimp [μ]; ring
    · intro t
      convert (((hasDerivAt_id' t).const_mul μ).cosh.div_const (Real.sinh (μ*L))) using 1
      dsimp [μ]; ring
    · intro t ht
      have ht0 := Real.sinh_nonneg_iff.mpr (mul_nonneg hm.le ht.1)
      rw [abs_of_nonneg (div_nonneg ht0 hden.le)]
      exact (div_le_one_of_le₀ (Real.sinh_le_sinh.mpr
        (mul_le_mul_of_nonneg_left ht.2 hm.le)) hden.le).trans (le_add_of_nonneg_right (by positivity))
    · intro t ht
      rw [abs_of_pos (div_pos (Real.cosh_pos _) hden)]
      have e := Real.cosh_sub_sinh (μ*t)
      have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hm.le ht.1))
      have hs := Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left ht.2 hm.le)
      calc
        _ ≤ (Real.sinh (μ*L)+1) / Real.sinh (μ*L) :=
          div_le_div_of_nonneg_right (by linarith) hden.le
        _ ≤ _ := by rw [add_div,div_self hden.ne']; gcongr
    · exact (abs_of_pos hm).le
    · exact (abs_of_pos hm).le
  | succ i =>
    simp only [factors,bounds,lengths,rateSq,Fin.cons_succ]
    let c := (p i : ℝ)*π/A i
    let a := √(2/A i)
    refine ⟨fun t => a * cos (c*t),c,-c,?_,by dsimp [c]; ring⟩
    constructor
    · unfold factor; fun_prop
    · fun_prop
    · intro t
      unfold factor
      convert (((hasDerivAt_id' t).const_mul c).sin.const_mul a) using 1
      dsimp [a,c]; ring
    · intro t
      unfold factor
      convert (((hasDerivAt_id' t).const_mul c).cos.const_mul a) using 1
      dsimp [a,c]; ring
    · intro t _
      rw [factor,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)
    · intro t _
      rw [abs_mul,abs_of_nonneg (show 0 ≤ a from Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (abs_cos_le_one _)
    · exact component_le p i
    · rw [abs_neg]; exact component_le p i

variable (hD : 1 ≤ D) (hA : ∀ i, 0 < A i) (hL : 0 < L)
  (hd : ContDiff ℝ ∞ d) (hc : HasCompactSupport d) (hs : tsupport d ⊆ face A)

include hD hA hL in
lemma smooth_factors (p : Mode D) (i : Fin (D+1)) : ContDiff ℝ ∞ (factors A L p i) := by
  obtain ⟨_,_,_,h,_⟩ := factor_pair hD hA hL p i
  exact h.smooth

include hD hA hL in
lemma term_harmonic (p : Mode D) (x : Space (D+1)) :
    ∑ i, partialWord (term A L d p) [i,i] x = 0 := by
  have e (i : Fin (D+1)) : partialWord (term A L d p) [i,i] x =
      rateSq A p i • term A L d p x := by
    obtain ⟨b,r,s,h,hr⟩ := factor_pair hD hA hL p i
    have hg := smooth_factors hD hA hL p
    have hu (j) : ContDiff ℝ ∞ (Function.update (factors A L p) i b j) := by
      by_cases hj : j = i
      · subst j; rw [Function.update_self]; exact h.smooth'
      rw [Function.update_of_ne hj]; exact hg j
    have hb : ∀ t, HasDerivAt (Function.update (factors A L p) i b i)
        (s * factors A L p i t) t := by rw [Function.update_self]; exact h.diff'
    change part i (part i (term A L d p)) x = _
    rw [term_eq,tensor_part hg _ i h.diff,tensor_part hu _ i hb,
      Function.update_idem, Function.update_eq_self, smul_smul,hr]
    exact smul_comm _ _ _
  simp_rw [e]
  rw [← Finset.sum_smul,Fin.sum_univ_succ]
  simp [rateSq,frequency, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),
    Finset.sum_neg_distrib]

def words (A : Fin D → ℝ) (L : ℝ) (d : Space D → 𝕜) (w : List (Fin (D+1)))
    (p : Mode D) := partialWord (term A L d p) w

include hD hA hL in
lemma smooth_words (w : List (Fin (D+1))) (p : Mode D) :
    ContDiff ℝ ∞ (words A L d w p) := by
  induction w with
  | nil => rw [words,partialWord,term_eq]; exact smooth_tensor (smooth_factors hD hA hL p) _
  | cons i w ih => exact smooth_part i ih

include hD hA hL hd hc hs
lemma estimate (w : List (Fin (D+1))) (N : ℕ) (hN : w.length + D < 2*N) :
    ∃ C : ℝ, 0 ≤ C ∧ Summable (fun p => C / frequency A p ^ (2*N - w.length)) ∧
      ∀ p x, x ∈ closedBox (lengths A L) →
        ‖words A L d w p x‖ ≤ C / frequency A p ^ (2*N - w.length) := by
  let B := ∏ i, bounds A L i
  let M := lpNorm (negLap^[N] d) 2 (measure A)
  have hb : 0 ≤ B := by
    apply Finset.prod_nonneg
    intro i _
    cases i using Fin.cases with
    | zero =>
      have := Real.sinh_pos_iff.mpr (mul_pos (frequency_pos hD hA 1) hL)
      simp only [bounds,Fin.cons_zero]; positivity
    | succ i => simp only [bounds,Fin.cons_succ]; positivity
  have hm : 0 ≤ M := lpNorm_nonneg
  refine ⟨B*M,mul_nonneg hb hm,mode_summable hD hA _ (by omega) _,?_⟩
  intro p x hx
  have hp := frequency_pos hD hA p
  have hg (i) : Good (frequency A p) (bounds A L i) (lengths A L i) (factors A L p i) := by
    obtain ⟨b,r,s,h,_⟩ := factor_pair hD hA hL p i
    exact ⟨b,r,s,h⟩
  obtain ⟨f,u,hf,e,hu⟩ := word_tensor hp w _ (coeff A p d) hg
  rw [words,term_eq,e,tensor,norm_smul,Real.norm_eq_abs,Finset.abs_prod]
  have ht : ∏ j, |f j (x j)| ≤ B := by
    refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) ?_
    intro j _
    obtain ⟨b,r,s,h⟩ := hf j
    exact h.bound _ (hx j)
  have he := decay hD A hA d hd hc hs p N
  refine (mul_le_mul ht (hu.trans (mul_le_mul_of_nonneg_left he (by positivity)))
    (norm_nonneg _) hb).trans_eq ?_
  change B * (frequency A p ^ w.length * ((frequency A p ^ (2*N))⁻¹ * M)) = _
  rw [pow_sub₀ _ hp.ne' (show w.length ≤ 2*N by omega)]
  field_simp

def total (A : Fin D → ℝ) (L : ℝ) (d : Space D → 𝕜) (w : List (Fin (D+1)))
    (x : Space (D+1)) := ∑' p, words A L d w p x

lemma majorant (w : List (Fin (D+1))) :
    ∃ u : Mode D → ℝ, Summable u ∧ ∀ p x, x ∈ closedBox (lengths A L) →
      ‖words A L d w p x‖ ≤ u p := by
  obtain ⟨_,_,h,h'⟩ := estimate hD hA hL hd hc hs w (w.length + D+1) (by omega)
  exact ⟨_,h,h'⟩

lemma word_sum (w : List (Fin (D+1))) {x : Space (D+1)} (hx : x ∈ closedBox (lengths A L)) :
    HasSum (fun p => words A L d w p x) (total A L d w x) := by
  obtain ⟨u,h,h'⟩ := majorant hD hA hL hd hc hs w
  exact (h.of_norm_bounded (fun p => h' p x hx)).hasSum

lemma total_cont (w : List (Fin (D+1))) :
    ContinuousOn (total A L d w) (closedBox (lengths A L)) := by
  obtain ⟨u,h,h'⟩ := majorant hD hA hL hd hc hs w
  exact continuousOn_tsum (fun p => (smooth_words hD hA hL w p).continuous.continuousOn) h h'

omit hD hA hL hd hc hs in
lemma face_convex (B : Fin D → ℝ) : Convex ℝ (face B) := by
  intro x hx y hy a b ha hb hab i
  exact (convex_Ioo (0:ℝ) (B i)) (hx i) (hy i) ha hb hab

omit hD hA hL hd hc hs in
lemma expand (T : Space D →L[ℝ] 𝕜) :
    T = ∑ i, (EuclideanSpace.proj i).smulRight (T (coordinateVector D i)) := by
  ext x
  have e : ∑ i, x i • coordinateVector D i = x := by
    simpa [coordinateVector] using (EuclideanSpace.basisFun (Fin D) ℝ).sum_repr x
  simpa [map_sum] using congrArg T e.symm

/-- Reassemble the coordinate series as a series of continuous linear maps. -/
lemma total_diff (w : List (Fin (D+1))) {x : Space (D+1)} (hx : x ∈ face (lengths A L)) :
    HasFDerivAt (total A L d w)
      (∑ i, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (total A L d (i::w) x)) x := by
  choose u hu hb using fun i => majorant hD hA hL hd hc hs (i::w)
  let P (i : Fin (D+1)) : StrongDual ℝ (Space (D+1)) := EuclideanSpace.proj i
  let F (p : Mode D) (y : Space (D+1)) := ∑ i, (P i).smulRight (words A L d (i::w) p y)
  have hf (p y) (_ : y ∈ face (lengths A L)) :
      HasFDerivAt (words A L d w p) (F p y) y := by
    have h := ((smooth_words (d := d) hD hA hL w p).differentiable (by simp) y).hasFDerivAt
    rw [expand (fderiv ℝ (words A L d w p) y)] at h
    exact h
  have hv : Summable (fun p => ∑ i, ‖P i‖ * u i p) :=
    summable_sum fun i _ => (hu i).mul_left _
  have hF (p y) (hy : y ∈ face (lengths A L)) : ‖F p y‖ ≤ ∑ i, ‖P i‖ * u i p := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    exact (ContinuousLinearMap.norm_smulRight_apply _ _).le.trans
      (mul_le_mul_of_nonneg_left (hb i p y (face_subset hy)) (norm_nonneg _))
  have ht := hasFDerivAt_tsum_of_isPreconnected hv open_face (face_convex _).isPreconnected
    hf hF hx (word_sum hD hA hL hd hc hs w (face_subset hx)).summable hx
  have he : HasSum (fun p => F p x) (∑ i, (P i).smulRight (total A L d (i::w) x)) := by
    apply hasSum_sum
    intro i _
    exact (word_sum hD hA hL hd hc hs (i::w) (face_subset hx)).map
      (ContinuousLinearMap.smulRightL ℝ _ _ (P i)) (by fun_prop)
  rw [he.tsum_eq] at ht
  exact ht

lemma total_part (w : List (Fin (D+1))) :
    EqOn (total A L d w) (partialWord (extension A L d) w) (face (lengths A L)) := by
  induction w with
  | nil => exact fun _ _ => rfl
  | cons i w ih =>
    intro x hx
    change _ = fderiv ℝ (partialWord (extension A L d) w) x (coordinateVector _ i)
    rw [← (ih.eventuallyEq_of_mem (open_face.mem_nhds hx)).fderiv_eq,
      (total_diff hD hA hL hd hc hs w hx).fderiv]
    simp [coordinateVector]

lemma total_smooth (n : ℕ) (w : List (Fin (D+1))) :
    ContDiffOn ℝ n (total A L d w) (face (lengths A L)) := by
  induction n generalizing w with
  | zero =>
    simpa using (total_cont hD hA hL hd hc hs w).mono face_subset
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen open_face]
    refine ⟨fun x hx => (total_diff hD hA hL hd hc hs w hx).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    refine (ContDiffOn.sum (s := Finset.univ) (fun (i : Fin (D+1)) _ =>
      (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) i)).smulRight (ih (i::w)))).congr ?_
    exact fun x hx => (total_diff hD hA hL hd hc hs w hx).fderiv

omit hD hA hL hd hc hs in
theorem series : Box.Spec.series := by
  intro D hD A hA L hL 𝕜 _ d hd hc hs w
  exact ⟨estimate hD hA hL hd hc hs w,_, total_cont hD hA hL hd hc hs w,
    total_part hD hA hL hd hc hs w,fun _ hx => word_sum hD hA hL hd hc hs w hx⟩

lemma harmonic {x : Space (D+1)} (hx : x ∈ face (lengths A L)) :
    laplacian (extension A L d) x = 0 := by
  have he := congrFun (lap_eq (extension A L d)) x
  change -laplacian (extension A L d) x = -(∑ i, partialWord (extension A L d) [i,i] x) at he
  rw [neg_inj.mp he]
  have h : HasSum (fun p => ∑ i, words A L d [i,i] p x)
      (∑ i, partialWord (extension A L d) [i,i] x) := by
    apply hasSum_sum
    intro i _
    rw [← total_part hD hA hL hd hc hs [i,i] hx]
    exact word_sum hD hA hL hd hc hs [i,i] (face_subset hx)
  simp only [words, term_harmonic hD hA hL] at h
  exact h.unique hasSum_zero

def traceTerm (A : Fin D → ℝ) (d : Space D → 𝕜) (p : Mode D) (x : Space D) :=
  wave A p x • coeff A p d

omit hd hc hs in
lemma at_top (p : Mode D) (x : Space (D+1)) (hx : x 0 = L) :
    term A L d p x = traceTerm A d p (base x) := by
  have hp := Real.sinh_pos_iff.mpr (mul_pos (frequency_pos hD hA p) hL)
  simp [term,kernel,hx,div_self hp.ne',traceTerm]

/-- Compute the Fourier coefficients of the top trace by dominated convergence. -/
lemma recover : EqOn (fun x => ∑' p, traceTerm A d p x) d (face A) := by
  let g := fun x => ∑' p, traceTerm A d p x
  obtain ⟨u,hu,hb⟩ := majorant hD hA hL hd hc hs []
  have ht (p : Mode D) (x : Space D) (hx : x ∈ box A) : ‖traceTerm A d p x‖ ≤ u p := by
    let y : Space (D+1) := WithLp.toLp 2 (Fin.cons L x.ofLp)
    have hy : y ∈ closedBox (lengths A L) := by
      intro i
      cases i using Fin.cases with
      | zero => exact ⟨hL.le,le_rfl⟩
      | succ j => simpa [y,lengths] using hx j
    have e : base y = x := by ext i; simp [base,y]
    have hh : ‖term A L d p y‖ ≤ u p := hb p y hy
    rwa [at_top hD hA hL p y rfl,e] at hh
  have htc (p) : Continuous (traceTerm A d p) :=
    (smooth_wave p).continuous.smul continuous_const
  have hgc : ContinuousOn g (box A) := continuousOn_tsum (fun p => (htc p).continuousOn) hu ht
  have hgf := hgc.mono face_subset
  have hg : MemLp g 2 (measure A) := by
    obtain ⟨C,hC⟩ := compact_box.exists_bound_of_continuousOn hgc
    refine (memLp_const (μ := measure A) C).mono
      (hgf.aestronglyMeasurable open_face.measurableSet) ?_
    filter_upwards [ae_face] with x hx
    exact (hC x (face_subset hx)).trans (le_abs_self C)
  have he (q : Mode D) : coeff A q g = coeff A q d := by
    let F := fun p x => wave A q x • traceTerm A d p x
    have hw := (smooth_wave (A := A) q).continuous
    obtain ⟨C,hC⟩ := (compact_box (A := A)).exists_bound_of_continuousOn hw.continuousOn
    have hi : HasSum (fun p => ∫ x, F p x ∂measure A) (coeff A q g) := by
      refine hasSum_integral_of_dominated_convergence (F := F) (f := fun x => wave A q x • g x)
        (fun p _ => C * u p) (fun p => (hw.smul (htc p)).aestronglyMeasurable) ?_
        (Filter.Eventually.of_forall fun _ => hu.mul_left C) (integrable_const _) ?_
      · intro p
        filter_upwards [ae_face] with x hx
        rw [show F p x = _ from rfl, norm_smul]
        have hx' := face_subset hx
        exact mul_le_mul (hC x hx') (ht p x hx') (norm_nonneg _)
          ((norm_nonneg _).trans (hC x hx'))
      · filter_upwards [ae_face] with x hx
        exact (hu.of_norm_bounded (fun p => ht p x (face_subset hx))).hasSum.const_smul _
    rw [← hi.tsum_eq]
    have hI (p) : (∫ x, F p x ∂measure A) = if q = p then coeff A q d else 0 := by
      simp only [F,traceTerm,smul_smul,integral_smul_const]
      have e := (orthogonality hD A hA q p).2
      simp only [coeff,smul_eq_mul] at e
      rw [e]
      split_ifs with h
      · simp [h]
      · simp
    simp_rw [hI]
    simp
  have hm := continuous_mem (A := A) hd.continuous
  have hz : g - d =ᵐ[measure A] 0 := by
    apply completeness hD A hA _ (hg.sub hm)
    intro p
    have hw := (smooth_wave (A := A) p).continuous
    simp only [coeff,Pi.sub_apply,smul_sub,integral_sub
      (int_smul (hg.integrable (by norm_num)) hw) (int_smul (hm.integrable (by norm_num)) hw)]
    exact sub_eq_zero.mpr (he p)
  apply Measure.eqOn_open_of_ae_eq (μ := volume) _ open_face hgf hd.continuous.continuousOn
  filter_upwards [hz] with x hx
  exact sub_eq_zero.mp hx

omit hD hd hc hs hL in
lemma side_zero {x : Space (D+1)} (hx : x ∈ closedBox (lengths A L))
    (h : x 0 = 0 ∨ base x ∉ face A) : extension A L d x = 0 := by
  unfold extension
  rw [← tsum_zero (α := 𝕜) (β := Mode D)]
  apply tsum_congr
  intro p
  rcases h with h|h
  · simp [term,kernel,h]
  obtain ⟨i,hi⟩ := not_forall.mp h
  have he : base x i ∈ Icc 0 (A i) := by simpa [base,lengths] using hx i.succ
  have hz : wave A p (base x) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rcases he.1.eq_or_lt with e|e
    · simp [factor,← e]
    have e' := he.2.eq_or_lt.resolve_right (fun h => hi ⟨e,h⟩)
    simp [factor,e',div_mul_cancel₀ _ (hA i).ne',Real.sin_nat_mul_pi]
  simp [term,kernel,hz]

lemma extension_solves : solves A L d (extension A L d) := by
  refine ⟨total_cont hD hA hL hd hc hs [],?_,fun _ hx => harmonic hD hA hL hd hc hs hx,
    ?_,fun _ hx h => side_zero hA hx h⟩
  · simpa only [Nat.cast_ofNat] using! total_smooth hD hA hL hd hc hs 2 []
  intro x hx h
  by_cases hb : base x ∈ face A
  · unfold extension
    simp_rw [at_top hD hA hL _ x h]
    exact recover hD hA hL hd hc hs hb
  rw [side_zero hA hx (.inr hb), image_eq_zero_of_notMem_tsupport (fun hy => hb (hs hy))]

omit hD hA hL hd hc hs

lemma lap_sum {u : Space D → 𝕜} {x : Space D} (h : laplacian u x = 0) :
    ∑ i, part i (part i u) x = 0 := by
  have e := congrFun (lap_eq u) x
  change -laplacian u x = -(∑ i, part i (part i u) x) at e
  exact (neg_inj.mp e).symm.trans h

lemma diff_part {u : Space D → 𝕜} (hu : ContDiffOn ℝ 2 u (face A))
    (i : Fin D) {x : Space D} (hx : x ∈ face A) : DifferentiableAt ℝ (part i u) x := by
  have hf : ContDiffOn ℝ 1 (fderiv ℝ u) (face A) :=
    hu.fderiv_of_isOpen open_face (by norm_num)
  exact (hf.clm_apply (contDiffOn_const (c := coordinateVector D i))).differentiableOn
    one_ne_zero |>.differentiableAt (open_face.mem_nhds hx)

lemma scalar_part (T : 𝕜 →L[ℝ] ℝ) {u v : Space D → 𝕜} (i : Fin D)
    {x : Space D} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    part i (fun y => T (u y - v y)) x = T (part i u x - part i v x) := by
  have h := T.hasFDerivAt.comp x (hu.hasFDerivAt.sub hv.hasFDerivAt)
  exact congrArg (fun F : Space D →L[ℝ] ℝ => F (coordinateVector D i)) h.fderiv

lemma scalar_harmonic (T : 𝕜 →L[ℝ] ℝ) {u v : Space D → 𝕜}
    (hu : ContDiffOn ℝ 2 u (face A)) (hv : ContDiffOn ℝ 2 v (face A))
    {x : Space D} (hx : x ∈ face A) (h1 : laplacian u x = 0) (h2 : laplacian v x = 0) :
    laplacian (fun y => T (u y - v y)) x = 0 := by
  let f := fun y => T (u y - v y)
  have e (i) : part i (part i f) x = T (part i (part i u) x - part i (part i v) x) := by
    have he : EqOn (part i f) (fun y => T (part i u y - part i v y)) (face A) :=
      fun y hy => scalar_part T i
        ((hu.differentiableOn (by norm_num)).differentiableAt (open_face.mem_nhds hy))
        ((hv.differentiableOn (by norm_num)).differentiableAt (open_face.mem_nhds hy))
    change fderiv ℝ (part i f) x _ = _
    rw [(he.eventuallyEq_of_mem (open_face.mem_nhds hx)).fderiv_eq]
    exact scalar_part T i (diff_part hu i hx) (diff_part hv i hx)
  have h := congrFun (lap_eq f) x
  change -laplacian f x = -(∑ i, part i (part i f) x) at h
  rw [show laplacian (fun y => T (u y - v y)) x = _ from neg_inj.mp h]
  simp_rw [e,← map_sum,Finset.sum_sub_distrib,lap_sum h1,lap_sum h2, sub_zero,map_zero]

/-- Only interior points require the maximum principle. On the frontier both traces agree. -/
lemma unique {u v : Space (D+1) → 𝕜} (hu : solves A L d u) (hv : solves A L d v) :
    EqOn u v (closedBox (lengths A L)) := by
  let B := lengths A L
  have hb : ∀ x ∈ closedBox B, x ∉ face B → u x = v x := by
    intro x hx h
    by_cases ht : x 0 = L
    · rw [hu.2.2.2.1 x hx ht,hv.2.2.2.1 x hx ht]
    have he : x 0 = 0 ∨ base x ∉ face A := by
      by_contra! hn
      apply h
      intro i
      cases i using Fin.cases with
      | zero =>
        have h0 : x 0 ∈ Icc 0 L := hx 0
        exact ⟨h0.1.lt_of_ne hn.1.symm,h0.2.lt_of_ne ht⟩
      | succ j => simpa [B,lengths,base] using hn.2 j
    rw [hu.2.2.2.2 x hx he,hv.2.2.2.2 x hx he]
  intro x hx
  by_cases hi : x ∈ face B
  case neg => exact hb x hx hi
  let Ω : Domain (D+1) := ⟨face B,open_face⟩
  have hsub : closure (face B) ⊆ closedBox B :=
    closure_minimal face_subset compact_box.isClosed
  have he (T : 𝕜 →L[ℝ] ℝ) : T (u x - v x) = 0 := by
    let f := fun y => T (u y - v y)
    have hf : ContDiffOn ℝ 2 f (face B) :=
      T.contDiff.comp_contDiffOn (hu.2.1.sub hv.2.1)
    have hl (y) (hy : y ∈ face B) : laplacian f y = 0 :=
      scalar_harmonic T hu.2.1 hv.2.1 hy (hu.2.2.1 y hy) (hv.2.2.1 y hy)
    have hc : ContinuousOn f (closure (face B)) :=
      T.continuous.comp_continuousOn ((hu.1.sub hv.1).mono hsub)
    have hz (y) (hy : y ∈ frontier (face B)) : f y = 0 := by
      rw [frontier,open_face.interior_eq] at hy
      simp [f,hb y (hsub hy.1) hy.2]
    obtain ⟨⟨a,ha,hmax⟩,b,hb',hmin⟩ := HarmonicMaximum.boundaryExtrema (by omega) Ω f
      (compact_box.isBounded.subset face_subset) ⟨x,hi⟩ hf hl hc
    exact le_antisymm ((hmax x (subset_closure hi)).trans_eq (hz a ha))
      ((hz b hb').symm.trans_le (hmin x (subset_closure hi)))
  apply sub_eq_zero.mp
  apply RCLike.ext
  · rw [RCLike.zero_re]; exact he RCLike.reCLM
  · rw [RCLike.zero_im]; exact he RCLike.imCLM

theorem dirichlet : Box.Spec.dirichlet := by
  intro D hD A hA L hL 𝕜 _ d hd hc hs
  have h := extension_solves hD hA hL hd hc hs
  exact ⟨h,fun _ hu => unique hu h⟩

end FourVolumes.EQ01.Box
