import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.MomentSingleton
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.FormsDefs
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Data.Fintype.EquivFin

open scoped BigOperators Topology
open Filter

namespace OrdinaryV89

theorem moment_modulus_exists : MomentSingletonSpec.modulusExistsStatement := by
  intro k L
  classical
  choose bound hbound using
    fun p : Fin k × Fin k => exists_nat_gt |(L p.1).ratio - (L p.2).ratio|
  let d := Finset.univ.sup bound
  refine ⟨d + 1, Nat.succ_pos _, fun i j => ?_⟩
  have hle : bound (i, j) ≤ d := Finset.le_sup (Finset.mem_univ (i, j))
  exact (hbound (i, j)).trans_le (by exact_mod_cast hle.trans (Nat.le_succ d))

theorem shifted_ratio_injective : MomentSingletonSpec.shiftedRatioInjectiveStatement := by
  intro k L hL d hd s t i j hres hratio
  have heq : ((t - s : ℤ) : ℚ) = (L i).ratio - (L j).ratio := by
    push_cast
    linarith
  have hsmall : |t - s| < (d : ℤ) := by
    exact_mod_cast (heq ▸ hd i j : |((t - s : ℤ) : ℚ)| < (d : ℚ))
  have hst : s = t := by
    have := Int.eq_zero_of_abs_lt_dvd hres.dvd hsmall
    omega
  exact ⟨hst, hL (add_right_cancel (hst ▸ hratio))⟩

private def conjugateIf (c : Bool) (z : ℂ) : ℂ :=
  if c then star z else z

private theorem conjugateIf_prod {ι : Type*} (S : Finset ι) (c : Bool) (f : ι → ℂ) :
    conjugateIf c (∏ i ∈ S, f i) = ∏ i ∈ S, conjugateIf c (f i) := by
  cases c <;> simp [conjugateIf, star_prod]

private theorem conjugateIf_oneBounded (c : Bool) {f : ArithmeticSequence}
    (hf : OneBounded f) : OneBounded (fun n => conjugateIf c (f n)) := by
  intro n hn
  cases c <;> simpa [conjugateIf, Complex.norm_conj] using hf n hn

private theorem conjugateIf_multiplicative (c : Bool) {f : ArithmeticSequence}
    (hf : Multiplicative f) : Multiplicative (fun n => conjugateIf c (f n)) := by
  constructor
  · cases c <;> simp [conjugateIf, hf.1]
  · intro u v hu hv huv
    cases c <;> simp [conjugateIf, hf.2 u v hu hv huv, star_mul, mul_comm]

private theorem prod_oneBounded {ι : Type*} [Fintype ι] {f : ι → ArithmeticSequence}
    (hf : ∀ i, OneBounded (f i)) : OneBounded (fun n => ∏ i, f i n) := by
  intro n hn
  rw [Complex.norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hf i n hn

private theorem prod_multiplicative {ι : Type*} [Fintype ι] {f : ι → ArithmeticSequence}
    (hf : ∀ i, Multiplicative (f i)) : Multiplicative (fun n => ∏ i, f i n) := by
  constructor
  · simp [fun i => (hf i).1]
  · intro u v hu hv huv
    simp_rw [fun i => (hf i).2 u v hu hv huv, Finset.prod_mul_distrib]

private theorem zeroExtend_prod {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → ArithmeticSequence) (z : ℤ) :
    zeroExtend (fun n => ∏ i, f i n) z = ∏ i, zeroExtend (f i) z := by
  by_cases hz : 0 < z
  · simp [LocalUniformity.zeroExtend, hz]
  · rw [zeroExtend_nonpositive _ _ (le_of_not_gt hz)]
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact (Finset.prod_eq_zero (Finset.mem_univ i)
      (zeroExtend_nonpositive _ _ (le_of_not_gt hz))).symm

private theorem zeroExtend_conjugateIf (c : Bool) (f : ArithmeticSequence) (z : ℤ) :
    zeroExtend (fun n => conjugateIf c (f n)) z = conjugateIf c (zeroExtend f z) := by
  by_cases hz : 0 < z <;> cases c <;> simp [LocalUniformity.zeroExtend, hz, conjugateIf]

private def shiftForm (L : AffineForm) (s : ℤ) : AffineForm :=
  ⟨L.a, (L.a : ℤ) * s + L.c, L.a_pos⟩

private theorem shiftForm_eval (L : AffineForm) (s n : ℤ) :
    (shiftForm L s).eval n = L.eval (n + s) := by
  simp [shiftForm, AffineForm.eval, mul_add, add_assoc]

private theorem shiftForm_ratio (L : AffineForm) (s : ℤ) :
    (shiftForm L s).ratio = L.ratio + (s : ℚ) := by
  have hne : (L.a : ℚ) ≠ 0 := by exact_mod_cast L.a_pos.ne'
  simp only [AffineForm.ratio, shiftForm, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    add_div, mul_div_cancel_left₀ _ hne, add_comm]

private theorem singleton_product_tendsto {P : Type} [Fintype P] {b : ArithmeticSequence}
    (hb : E b) {k : ℕ} (F : MixedAffineFamily b k) (d : ℕ)
    (hd : ∀ i j, |(F.forms i).ratio - (F.forms j).ratio| < (d : ℚ))
    (t : P → ℤ) (hres : ∀ p q, t p ≡ t q [ZMOD (d : ℤ)])
    (c : P → Bool) (p₀ p₁ : P) (hne : p₁ ≠ p₀) (hc : c p₀ = false)
    (hsingle : ∀ p, t p = t p₀ → p = p₀) :
    Tendsto (fun X : ℝ => prefixAverage X (fun n => ∏ p,
      conjugateIf (c p) (affineProduct F.forms F.factors ((n : ℤ) + t p))))
      atTop (𝓝 (0 : ℂ)) := by
  classical
  -- Each merged factor uses the nonempty fiber over one realized shift.
  let S := Finset.univ.image t
  let g (p : P) : S := ⟨t p, Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩⟩
  have hg : Function.Surjective g := by
    intro s
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp s.property
    exact ⟨p, Subtype.ext hp⟩
  let (s : S) : Nonempty {p // g p = s} :=
    ⟨⟨(hg s).choose, (hg s).choose_spec⟩⟩
  let i₀ : Fin k := ⟨0, F.arity_pos⟩
  let L (x : S × Fin k) := shiftForm (F.forms x.2) x.1.val
  let f (x : S × Fin k) : ArithmeticSequence :=
    fun n => ∏ p : {p // g p = x.1}, conjugateIf (c p.val) (F.factors x.2 n)
  let x₀ : S × Fin k := (g p₀, i₀)
  let x₁ : S × Fin k := (g p₁, i₀)
  have hxx : x₁ ≠ x₀ := by
    intro hx
    exact hne (hsingle p₁ (congrArg (fun x : S × Fin k => x.1.val) hx))
  let K := Fintype.card (S × Fin k)
  have hK : 2 ≤ K := Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨x₁, x₀, hxx⟩⟩
  let j₀ : Fin K := ⟨0, by omega⟩
  -- Put the original first factor at the singleton shift in slot zero.
  let e₀ : Fin K ≃ S × Fin k := (Fintype.equivFin _).symm
  let e : Fin K ≃ S × Fin k := e₀.trans (Equiv.swap (e₀ j₀) x₀)
  have he : e j₀ = x₀ := Equiv.swap_apply_left _ _
  have hf₀ : f x₀ = b := by
    funext n
    let q₀ : {p // g p = g p₀} := ⟨p₀, rfl⟩
    change (∏ p : {p // g p = g p₀}, conjugateIf (c p.val) (F.factors i₀ n)) = b n
    rw [Finset.prod_eq_single_of_mem q₀ (Finset.mem_univ q₀)]
    swap
    · intro p _ hp
      exact (hp (Subtype.ext (hsingle p.val (congrArg Subtype.val p.property)))).elim
    change conjugateIf (c p₀) (F.factors i₀ n) = b n
    rw [hc, F.first_factor]
    rfl
  have hL : Function.Injective (fun x => (L x).ratio) := by
    intro x y hxy
    have hmod : x.1.val ≡ y.1.val [ZMOD (d : ℤ)] := by
      obtain ⟨p, hp⟩ := hg x.1
      obtain ⟨q, hq⟩ := hg y.1
      rw [← hp, ← hq]
      exact hres p q
    have h := shifted_ratio_injective F.forms F.distinct_ratios d hd
      x.1.val y.1.val x.2 y.2 hmod (by simpa only [L, shiftForm_ratio] using hxy)
    exact Prod.ext (Subtype.ext h.1) h.2
  let G : MixedAffineFamily b K :=
    { arity_pos := j₀.isLt
      forms := L ∘ e
      factors := f ∘ e
      first_factor := by
        change f (e j₀) = b
        rw [he, hf₀]
      oneBounded := fun j => prod_oneBounded (fun p =>
        conjugateIf_oneBounded (c p.val) (F.oneBounded (e j).2))
      multiplicative := fun j => prod_multiplicative (fun p =>
        conjugateIf_multiplicative (c p.val) (F.multiplicative (e j).2))
      distinct_ratios := hL.comp e.injective }
  have hproduct (n : ℤ) : affineProduct G.forms G.factors n =
      ∏ p, conjugateIf (c p) (affineProduct F.forms F.factors (n + t p)) := by
    calc
      _ = ∏ x : S × Fin k, zeroExtend (f x) ((L x).eval n) :=
        e.prod_comp (fun x => zeroExtend (f x) ((L x).eval n))
      _ = ∏ s : S, ∏ i : Fin k, ∏ p : {p // g p = s},
          conjugateIf (c p.val) (zeroExtend (F.factors i) ((F.forms i).eval (n + t p.val))) := by
        rw [Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun s _ => ?_
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [show f (s, i) = (fun m => ∏ p : {p // g p = s},
          conjugateIf (c p.val) (F.factors i m)) from rfl, zeroExtend_prod]
        refine Finset.prod_congr rfl fun p _ => ?_
        rw [zeroExtend_conjugateIf]
        have hp : t p.val = s.val := congrArg Subtype.val p.property
        rw [hp]
        exact congrArg (fun z => conjugateIf (c p.val) (zeroExtend (F.factors i) z))
          (shiftForm_eval (F.forms i) s.val n)
      _ = ∏ s : S, ∏ p : {p // g p = s},
          conjugateIf (c p.val) (affineProduct F.forms F.factors (n + t p.val)) := by
        refine Finset.prod_congr rfl fun s _ => ?_
        rw [Finset.prod_comm]
        simp only [affineProduct, conjugateIf_prod]
      _ = _ := Fintype.prod_fiberwise g (fun p : P =>
        conjugateIf (c p) (affineProduct F.forms F.factors (n + t p)))
  refine (hb K hK G).congr' (Eventually.of_forall fun X => ?_)
  exact congrArg (prefixAverage X) (funext fun n => hproduct (n : ℤ))

private theorem star_prefixAverage (X : ℝ) (u : ArithmeticSequence) :
    star (prefixAverage X u) = prefixAverage X (fun n => star (u n)) := by
  simp only [prefixAverage, star_div₀, star_sum, Complex.star_def, Complex.conj_ofReal]

theorem moment_singleton : MomentSingletonSpec.momentSingletonStatement := by
  intro b hb k r F hr d _ hd t hres hsing
  obtain ⟨p₀, hp₀⟩ := hsing
  let c : Fin r ⊕ Fin r → Bool := Sum.elim (fun _ => false) (fun _ => true)
  obtain ⟨p₁, hp₁⟩ : ∃ p₁, p₁ ≠ p₀ := by
    cases p₀ with
    | inl p => exact ⟨.inr p, by simp⟩
    | inr p => exact ⟨.inl p, by simp⟩
  have hmoment :
      Tendsto (fun X : ℝ => prefixAverage X (fun n => ∏ p,
        conjugateIf (c p) (affineProduct F.forms F.factors ((n : ℤ) + t p))))
        atTop (𝓝 (0 : ℂ)) := by
    by_cases hc : c p₀ = false
    · exact singleton_product_tendsto hb F d hd t hres c p₀ p₁ hp₁ hc hp₀
    · -- Conjugating the entire term makes the singleton unstarred.
      have hflip : (!c p₀) = false := by simpa using hc
      have h := singleton_product_tendsto hb F d hd t hres
        (fun p => !c p) p₀ p₁ hp₁ hflip hp₀
      have hstar : Tendsto (star : ℂ → ℂ) (𝓝 0) (𝓝 0) := by
        have h := (Complex.continuous_conj.continuousAt :
          ContinuousAt (star : ℂ → ℂ) 0).tendsto
        change Tendsto (star : ℂ → ℂ) (𝓝 0) (𝓝 (star (0 : ℂ))) at h
        rwa [star_zero] at h
      have hcancel (v : Bool) (z : ℂ) : star (conjugateIf (!v) z) = conjugateIf v z := by
        cases v <;> simp [conjugateIf]
      simpa only [Function.comp_def, star_prefixAverage, star_prod, hcancel] using hstar.comp h
  simpa only [Fintype.prod_sum_type, c, Sum.elim_inl, Sum.elim_inr, conjugateIf,
    Bool.false_eq_true, ite_false, ite_true] using hmoment

end OrdinaryV89
