import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZReciprocal
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZZeta
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZFixed
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.Tannery
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.MuZ
namespace LocalUniformity.Eisenstein.ZReciprocal

open Classical Set Filter FixedSpec RowsSpec ZZetaSpec ZReciprocalSpec
open scoped BigOperators ContDiff Topology

noncomputable section

open private principal_nonzero norm_eq from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis
open private norm_of_generator normCard_mul normCard_one from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount
open private mobius_norm_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZZeta

private abbrev ResidueAlgebra (q : ℕ) :=
  QuadraticAlgebra (ZMod q) ((Int.castRingHom (ZMod q)) (-1)) ((Int.castRingHom (ZMod q)) (-1))

private def reduceCoords (q : ℕ) : Integer →+* ResidueAlgebra q :=
  QuadraticAlgebra.mapRingHom (Int.castRingHom (ZMod q)) (-1) (-1)

private lemma reduceCoords_conductor (q : ℕ) : reduceCoords q (q : Integer) = 0 := by
  ext <;> simp [reduceCoords, QuadraticAlgebra.mapRingHom]

/-- Coordinate reduction factors through every modulus contained in the conductor ideal. -/
private def quotientCoords {q : ℕ} {M : NonzeroIdeal} (h : M.val ≤ principal (q : Integer)) :
    Integer ⧸ M.val →+* ResidueAlgebra q :=
  Ideal.Quotient.lift M.val (reduceCoords q) fun x hx => by
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp (h hx)
    rw [map_mul, reduceCoords_conductor, zero_mul]

private def residueNormCharacter {q : ℕ} (χ : DirichletCharacter ℂ q)
    {M : NonzeroIdeal} {hm : M.val ≤ principal 3} (h : M.val ≤ principal (q : Integer)) :
    Character M hm where
  toFun v := χ (QuadraticAlgebra.norm (quotientCoords h (v.val : Integer ⧸ M.val)))
  map_zero_eq_one' := by
    change χ (QuadraticAlgebra.norm (quotientCoords h 1)) = 1
    rw [map_one, map_one, map_one]
  map_add_eq_mul' v u := by
    change χ (QuadraticAlgebra.norm (quotientCoords h
      ((v.val : Integer ⧸ M.val) * (u.val : Integer ⧸ M.val)))) = _
    rw [map_mul, map_mul, map_mul]

theorem normCharacter_conditional : normCharacterStatement := by
  intro q _ χ moduli S hv hS
  let moduli' := insert (principal (q : Integer)) moduli
  have hq0 : (q : Integer) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hv' : ValidExclusions moduli' S := by
    refine ⟨?_, hv.2.1, hv.2.2.1, ?_⟩
    · intro I hI
      rcases Finset.mem_insert.mp hI with rfl | hI
      · exact (principal_nonzero _).mpr hq0
      · exact hv.1 I hI
    · intro P hP hp hs
      rcases hs with h | h | ⟨I, hI, hle⟩
      · exact hv.2.2.2 P hP hp (Or.inl h)
      · exact hv.2.2.2 P hP hp (Or.inr (Or.inl h))
      · rcases Finset.mem_insert.mp hI with rfl | hI
        · exact hS P hP hp hle
        · exact hv.2.2.2 P hP hp (Or.inr (Or.inr ⟨I, hI, hle⟩))
  obtain ⟨M, hM, hm⟩ := ZFixed.modulus moduli' S hv'
  have hMq := hM.2.2.2.1 _ (Finset.mem_insert_self ..)
  refine ⟨M, hm, ⟨hM.1, hM.2.1, hM.2.2.1,
    fun I hI => hM.2.2.2.1 I (Finset.mem_insert_of_mem hI), hM.2.2.2.2⟩,
    hMq, residueNormCharacter χ hMq, ?_⟩
  intro I hI
  have hrep := Classical.epsilon_spec ((ZFixed.representatives moduli' S M hm hv' hM).2.1 I hI)
  change Ideal.Quotient.mk M.val (normalizedGenerator I) =
    ((Classical.epsilon (Represents (M := M) (h := hm) I)).val : Integer ⧸ M.val) at hrep
  change χ (QuadraticAlgebra.norm (quotientCoords hMq
    ((Classical.epsilon (Represents (M := M) (h := hm) I)).val : Integer ⧸ M.val))) =
      normWeight χ I
  rw [← hrep]
  simp only [quotientCoords, Ideal.Quotient.lift_mk, reduceCoords, QuadraticAlgebra.norm_mapRingHom,
    normWeight]
  have hn := norm_of_generator I (Eis.normalized_generator_spec I).1.1
  change (idealNorm I : ℝ) = normSquared (embedding (normalizedGenerator I)) at hn
  rw [norm_eq] at hn
  have hcast : ((normalizedGenerator I).norm : ℤ) = (idealNorm I : ℤ) := by exact_mod_cast hn.symm
  rw [hcast]
  change χ (((idealNorm I : ℤ) : ZMod q)) = _
  rw [Int.cast_natCast]

private lemma normWeight_complete {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (S : Set (Ideal Integer)) (hp : ∀ P ∈ S, P.IsPrime) :
    IsCompleteWeight (goodNormWeight S χ) := by
  refine ⟨?_, ?_, 1, ?_⟩
  · intro I hI
    have hg : IsGood S I.val := fun P hP h => (hp P hP).ne_top (top_le_iff.mp (hI ▸ h))
    have hn : idealNorm I = 1 := by
      change Nat.card (Integer ⧸ I.val) = 1
      rw [hI, ← Ideal.one_eq_top]
      exact normCard_one
    simp [goodNormWeight, hg, normWeight, hn]
  · intro I J K hK
    have hg : IsGood S K.val ↔ IsGood S I.val ∧ IsGood S J.val := by
      rw [hK]
      refine ⟨fun h => ⟨fun P hP hI => h P hP (Ideal.mul_le_left.trans hI),
        fun P hP hJ => h P hP (Ideal.mul_le_right.trans hJ)⟩, ?_⟩
      exact fun ⟨hI, hJ⟩ P hP h => ((hp P hP).mul_le.mp h).elim (hI P hP) (hJ P hP)
    have hn : idealNorm K = idealNorm I * idealNorm J := by
      change Nat.card (Integer ⧸ K.val) = _
      rw [hK]
      exact normCard_mul I.property J.property
    simp only [goodNormWeight, hg, normWeight, hn, Nat.cast_mul, map_mul]
    by_cases hi : IsGood S I.val <;> by_cases hj : IsGood S J.val <;> simp [hi, hj]
  · intro I
    by_cases h : IsGood S I.val
    · simpa [goodNormWeight, h, normWeight] using χ.norm_le_one (idealNorm I : ZMod q)
    · simp [goodNormWeight, h]

theorem eulerReciprocal_conditional : eulerReciprocalStatement := by
  intro q _ χ S s hS hs
  let w := goodNormWeight S χ
  have hw := normWeight_complete χ S hS
  obtain ⟨hp, hn⟩ := ZZeta.euler_product w s hw hs
  refine ⟨?_, hn, ?_⟩
  · change HasProd (fun P : {P : PrimeIdeal | P.val.val ∉ S} =>
      (1 - dirichletTerm (normWeight χ) s P.val.val)⁻¹) _
    let f : PrimeIdeal → ℂ := fun P => (1 - dirichletTerm (normWeight χ) s P.val)⁻¹
    apply (hasProd_subtype_iff_mulIndicator (f := f) (s := {P : PrimeIdeal | P.val.val ∉ S})).mpr
    refine hp.congr_fun fun P => ?_
    by_cases hP : P.val.val ∈ S
    · have hbad : ¬ IsGood S P.val.val := fun h => h _ hP le_rfl
      simp [hP, w, goodNormWeight, hbad, dirichletTerm, mulIndicator]
    · have hg : IsGood S P.val.val := by
        intro Q hQ hle
        have hm : P.val.val.IsMaximal :=
          P.property.isMaximal (by exact P.val.property)
        exact hP (hm.eq_of_le (hS Q hQ).ne_top hle ▸ hQ)
      simp [f, hP, w, goodNormWeight, hg, dirichletTerm, mulIndicator]
  · rw [← ZZeta.reciprocal w s hw hs]
    unfold mobiusSeries idealSeries
    change (∑' I : {I : NonzeroIdeal | GoodSquarefree S I},
      dirichletTerm (fun J => (idealMobius J : ℂ) * normWeight χ J) s I.val) = _
    rw [tsum_subtype]
    apply tsum_congr
    intro I
    by_cases hg : IsGood S I.val
    · by_cases hf : CoeffSpec.Squarefree I
      · simp [Set.indicator, hg, hf, w, goodNormWeight, dirichletTerm]
      · have hz : idealMobius I = 0 := by
          unfold idealMobius
          split_ifs with h
          · exact (hf h).elim
          · rfl
        simp [Set.indicator, hg, hz, w, goodNormWeight, dirichletTerm]
    · simp [Set.indicator, hg, w, goodNormWeight, dirichletTerm]

theorem cutoff_conditional : cutoffStatement := by
  refine ⟨fun x => Real.smoothTransition (2 - x), ?_, ?_, ?_⟩
  · exact Real.smoothTransition.contDiff.comp (by fun_prop)
  · exact fun x hx => Real.smoothTransition.one_of_one_le (by linarith)
  · exact fun x hx => Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma dyadicTest_zero_below {w : ℝ → ℝ} (hw : IsCutoff w) (s : ℂ)
    {x : ℝ} (hx : x ≤ 1 / 2) : dyadicTest w s x = 0 := by
  simp [dyadicTest, hw.2.1 x (by linarith), hw.2.1 (2 * x) (by linarith)]

private lemma dyadicTest_zero_above {w : ℝ → ℝ} (hw : IsCutoff w) (s : ℂ)
    {x : ℝ} (hx : 2 ≤ x) : dyadicTest w s x = 0 := by
  simp [dyadicTest, hw.2.2 x hx, hw.2.2 (2 * x) (by linarith)]

/-- The cutoff vanishes near zero, where the complex power may be singular. -/
private lemma dyadicTest_joint_smooth {w : ℝ → ℝ} (hw : IsCutoff w) :
    ContDiff ℝ ∞ (fun z : ℂ × ℝ => dyadicTest w z.1 z.2) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : 0 < z.2
  · have hlog : ContDiffAt ℝ ∞ (fun y : ℂ × ℝ => Real.log y.2) z :=
      (Real.contDiffAt_log.mpr hz.ne').comp z (by fun_prop)
    have hw₁ : ContDiffAt ℝ ∞ (fun y : ℂ × ℝ => w y.2) z :=
      hw.1.contDiffAt.comp z (by fun_prop)
    have hw₂ : ContDiffAt ℝ ∞ (fun y : ℂ × ℝ => w (2 * y.2)) z :=
      hw.1.contDiffAt.comp z (by fun_prop)
    have hcast (f : ℂ × ℝ → ℝ) (h : ContDiffAt ℝ ∞ f z) :
        ContDiffAt ℝ ∞ (fun p => (f p : ℂ)) z :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp z h
    have hlog' := hcast _ hlog
    have hw₁' := hcast _ hw₁
    have hw₂' := hcast _ hw₂
    have hf : ContDiffAt ℝ ∞ (fun y : ℂ × ℝ =>
        Complex.exp ((Real.log y.2 : ℂ) * -y.1) *
          ((w y.2 : ℂ) - (w (2 * y.2) : ℂ))) z := by fun_prop
    apply hf.congr_of_eventuallyEq
    have he : ∀ᶠ y : ℂ × ℝ in 𝓝 z, 0 < y.2 :=
      (isOpen_lt continuous_const continuous_snd).mem_nhds hz
    filter_upwards [he] with y hy
    rw [dyadicTest, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hy)),
      ← Complex.ofReal_log (le_of_lt hy)]
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    have he : ∀ᶠ y : ℂ × ℝ in 𝓝 z, y.2 < 1 / 2 :=
      (isOpen_lt continuous_snd continuous_const).mem_nhds (show z.2 < 1 / 2 by linarith)
    filter_upwards [he] with y hy
    exact dyadicTest_zero_below hw y.1 (le_of_lt hy)

private lemma dyadicTest_supported {w : ℝ → ℝ} (hw : IsCutoff w) (s : ℂ) :
    smoothSupported window (dyadicTest w s) := by
  have hslice : ContDiff ℝ ∞ (fun x : ℝ => (s, x)) := by fun_prop
  refine ⟨(dyadicTest_joint_smooth hw).comp hslice, ?_⟩
  intro x hx
  exact ⟨le_of_not_gt fun h => hx (dyadicTest_zero_below hw s h.le),
    le_of_not_gt fun h => hx (dyadicTest_zero_above hw s h.le)⟩

private lemma dyadicTest_bound {w : ℝ → ℝ} (hw : IsCutoff w)
    (j : ℕ) {K : Set ℂ} (hK : IsCompact K) :
    ∃ B : ℝ, 0 < B ∧ ∀ s ∈ K, HasCjBound j univ (dyadicTest w s) B := by
  let F : ℂ × ℝ → ℂ := fun z => dyadicTest w z.1 z.2
  have hf : ContDiff ℝ ∞ F := dyadicTest_joint_smooth hw
  have hb (k : ℕ) : ∃ A : ℝ, ∀ z ∈ K ×ˢ Icc window.lower window.upper,
      ‖iteratedFDeriv ℝ k F z‖ ≤ A :=
    (hK.prod isCompact_Icc).exists_bound_of_continuousOn
      (hf.continuous_iteratedFDeriv (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))).continuousOn
  choose A hA using hb
  let B := 1 + ∑ k ∈ Finset.range (j + 1), |A k|
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B, hB, fun s hs x _ => ⟨((dyadicTest_supported hw s).1.of_le (by simp)).contDiffAt,
    fun k hk => ?_⟩⟩
  by_cases hx : x ∈ Icc window.lower window.upper
  · let g : ℝ →L[ℝ] ℂ × ℝ := ContinuousLinearMap.inr ℝ ℂ ℝ
    let a : ℂ × ℝ := (s, 0)
    let G : ℂ × ℝ → ℂ := fun y => F (a + y)
    have hG : ContDiff ℝ ∞ G := hf.comp (by fun_prop)
    have e : dyadicTest w s = G ∘ g := by
      funext t
      change dyadicTest w s t = dyadicTest w (s + 0) (0 + t)
      simp
    rw [e, g.iteratedFDeriv_comp_right hG x (by simp),
      iteratedFDeriv_comp_add_left k a (g x)]
    have ht : a + g x = (s, x) := by simp [a, g]
    rw [ht]
    have hn : ∀ i : Fin k, ‖g‖ ≤ 1 := fun _ =>
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t => by simp [g, Prod.norm_def]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    calc
      _ ≤ ‖iteratedFDeriv ℝ k F (s, x)‖ * 1 := by
        gcongr
        exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hn i)
      _ ≤ A k := by simpa using hA k (s, x) ⟨hs, hx⟩
      _ ≤ B := by
        have hh := Finset.single_le_sum (f := fun k => |A k|)
          (fun k _ => abs_nonneg (A k)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
        dsimp [B]
        linarith [le_abs_self (A k)]
  · have he : dyadicTest w s =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [(isClosed_Icc.isOpen_compl.mem_nhds hx :
        (Icc window.lower window.upper)ᶜ ∈ 𝓝 x)] with t ht
      by_contra h
      exact ht ((dyadicTest_supported hw s).2 h)
    rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]
    simpa using hB.le

private lemma norm_dyadicPower (l : ℕ) (s : ℂ) :
    ‖((2 : ℂ) ^ l) ^ (-s)‖ = ((2 : ℝ) ^ l) ^ (-s.re) := by
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_pow,
    Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.neg_re]

private lemma dyadic_normal_bound {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    {S : Set (Ideal Integer)} (ξ : Character M hm) {w : ℝ → ℝ} (hw : IsCutoff w)
    {j : ℕ} {C : ℝ} (hC : 0 < C)
    (hsave : ∀ W : ℝ → ℂ, smoothSupported window W →
      ∀ B D : ℝ, 0 ≤ B → HasCjBound j univ W B → 1 ≤ D →
        ‖MuZSpec.mobiusSum S ξ W window.upper D‖ ≤ C * D ^ ((47 : ℝ) / 48) * B)
    {K : Set ℂ} (hK : IsCompact K) (hsub : K ⊆ halfPlane (47 / 48)) :
    ∃ A ρ : ℝ, 0 < A ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ l s, s ∈ K → ‖dyadicTerm S ξ w l s‖ ≤ A * ρ ^ l := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, 0, zero_lt_one, le_rfl, zero_lt_one, fun _ _ h => h.elim⟩
  obtain ⟨s₀, hs₀, hmin⟩ := hK.exists_isMinOn hne Complex.continuous_re.continuousOn
  obtain ⟨B, hB, hb⟩ := dyadicTest_bound hw j hK
  let ρ := (2 : ℝ) ^ ((47 : ℝ) / 48 - s₀.re)
  have hσ := hsub hs₀
  change 47 / 48 < s₀.re at hσ
  refine ⟨C * B, ρ, mul_pos hC hB, by positivity,
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hσ), ?_⟩
  intro l s hs
  let D := (2 : ℝ) ^ l
  have hD : 1 ≤ D := one_le_pow₀ (by norm_num)
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  rw [dyadicTerm, norm_mul, norm_dyadicPower]
  calc
    _ ≤ D ^ (-s.re) * (C * D ^ ((47 : ℝ) / 48) * B) :=
      mul_le_mul_of_nonneg_left
        (hsave _ (dyadicTest_supported hw s) B D hB.le (hb s hs) hD) (by positivity)
    _ = C * B * D ^ ((47 : ℝ) / 48 - s.re) := by rw [sub_eq_add_neg, Real.rpow_add hD0]; ring
    _ ≤ C * B * D ^ ((47 : ℝ) / 48 - s₀.re) := by
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hD (sub_le_sub_left (hmin hs) _)) (by positivity)
    _ = C * B * ρ ^ l := by rw [Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2)]

private abbrev GoodColumns (S : Set (Ideal Integer)) :=
  {I : NonzeroIdeal // GoodSquarefree S I}

private lemma double_dyadic (x : ℝ) (l : ℕ) :
    2 * (x / (2 : ℝ) ^ (l + 1)) = x / (2 : ℝ) ^ l := by
  rw [pow_succ]
  ring

private lemma dyadicTerm_finite {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (S : Set (Ideal Integer)) (ξ : Character M hm) (w : ℝ → ℝ) (l : ℕ) (s : ℂ) :
    dyadicTerm S ξ w l s =
      ∑ᶠ I : columnIndices S (window.upper * (2 : ℝ) ^ l) (fun _ => True),
        ((idealMobius I.val : ℂ) * fixedValue ξ I.val * (idealNorm I.val : ℂ) ^ (-s)) *
          ((w ((idealNorm I.val : ℝ) / (2 : ℝ) ^ l) : ℂ) -
            (w (2 * ((idealNorm I.val : ℝ) / (2 : ℝ) ^ l)) : ℂ)) := by
  let D := (2 : ℝ) ^ l
  let V := columnIndices S (window.upper * D) (fun _ => True)
  let := ((ZCount.ideals_up_to_finite (window.upper * D)).subset
    (show V ⊆ idealsUpTo (window.upper * D) from fun _ h => h.2.1)).fintype
  unfold dyadicTerm MuZSpec.mobiusSum
  simp only [finsum_eq_sum_of_fintype, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I _
  have hD : 0 < D := by dsimp [D]; positivity
  have hq : 0 ≤ (idealNorm I.val : ℝ) / D := by positivity
  have hp : ((2 : ℂ) ^ l) ^ (-s) *
      (((idealNorm I.val : ℝ) / D : ℝ) : ℂ) ^ (-s) = (idealNorm I.val : ℂ) ^ (-s) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_pow]
    change (D : ℂ) ^ (-s) * _ = _
    rw [← Complex.mul_cpow_ofReal_nonneg hD.le hq, ← Complex.ofReal_mul,
      mul_div_cancel₀ _ hD.ne', Complex.ofReal_natCast]
  unfold dyadicTest
  rw [← hp]
  ring

private lemma dyadicTerm_entire {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (S : Set (Ideal Integer)) (ξ : Character M hm) (w : ℝ → ℝ) (l : ℕ) :
    Differentiable ℂ (dyadicTerm S ξ w l) := by
  let D := (2 : ℝ) ^ l
  let V := columnIndices S (window.upper * D) (fun _ => True)
  let := ((ZCount.ideals_up_to_finite (window.upper * D)).subset
    (show V ⊆ idealsUpTo (window.upper * D) from fun _ h => h.2.1)).fintype
  simp only [funext (dyadicTerm_finite S ξ w l), finsum_eq_sum_of_fintype]
  apply Differentiable.fun_sum
  intro I _
  have hpow : Differentiable ℂ (fun s : ℂ => (idealNorm I.val : ℂ) ^ (-s)) :=
    differentiable_id.neg.const_cpow (Or.inl (by exact_mod_cast (ZCount.ideal_norm_pos I.val).ne'))
  fun_prop

private def squarefreeTerm {q : ℕ} (χ : DirichletCharacter ℂ q) {S}
    (s : ℂ) (I : GoodColumns S) : ℂ :=
  (idealMobius I.val : ℂ) * normWeight χ I.val * (idealNorm I.val : ℂ) ^ (-s)

private def smoothedTerm {q : ℕ} (χ : DirichletCharacter ℂ q) {S}
    (w : ℝ → ℝ) (s : ℂ) (l : ℕ) (I : GoodColumns S) : ℂ :=
  squarefreeTerm χ s I * (w (2 * ((idealNorm I.val : ℝ) / (2 : ℝ) ^ l)) : ℂ)

private lemma smooth_sum_summable {q : ℕ} (χ : DirichletCharacter ℂ q) {S}
    {w : ℝ → ℝ} (hw : IsCutoff w) (s : ℂ) (l : ℕ) :
    Summable (smoothedTerm (S := S) χ w s l) := by
  apply summable_of_hasFiniteSupport
  refine ((ZCount.ideals_up_to_finite ((2 : ℝ) ^ l)).preimage
    ((show Function.Injective (Subtype.val : GoodColumns S → NonzeroIdeal) from
      Subtype.val_injective).injOn)).subset ?_
  intro I hI
  by_contra! h
  have hD : 0 < (2 : ℝ) ^ l := by positivity
  have hq : (2 : ℝ) ^ l < idealNorm I.val := lt_of_not_ge h
  have hquot : 1 ≤ (idealNorm I.val : ℝ) / (2 : ℝ) ^ l :=
    (le_div_iff₀ hD).mpr (by simpa only [one_mul] using hq.le)
  have hcut : 2 ≤ 2 * ((idealNorm I.val : ℝ) / (2 : ℝ) ^ l) := by linarith
  exact hI (by simp only [smoothedTerm, hw.2.2 _ hcut, Complex.ofReal_zero, mul_zero])

/-- Express a dyadic block as the difference of consecutive smoothed initial sums. -/
private lemma dyadicTerm_telescopes {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    {q : ℕ} (χ : DirichletCharacter ℂ q) (S : Set (Ideal Integer))
    (ξ : Character M hm) (hξ : ∀ I : NonzeroIdeal, IsGood S I.val →
      fixedValue ξ I = normWeight χ I)
    {w : ℝ → ℝ} (hw : IsCutoff w) (l : ℕ) (s : ℂ) :
    dyadicTerm S ξ w l s =
      (∑' I : GoodColumns S, smoothedTerm χ w s (l + 1) I) -
        ∑' I : GoodColumns S, smoothedTerm χ w s l I := by
  let D := (2 : ℝ) ^ l
  let V := columnIndices S (window.upper * D) (fun _ => True)
  let A : Set (GoodColumns S) := {I | (idealNorm I.val : ℝ) ≤ window.upper * D}
  let e : A ≃ V :=
    { toFun := fun I => ⟨I.val.val, I.val.property, I.property, trivial⟩
      invFun := fun I => ⟨⟨I.val, I.property.1⟩, I.property.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let := ((ZCount.ideals_up_to_finite (window.upper * D)).subset
    (show V ⊆ idealsUpTo (window.upper * D) from fun _ h => h.2.1)).fintype
  let f : GoodColumns S → ℂ := smoothedTerm χ w s (l + 1) - smoothedTerm χ w s l
  have hsub : (∑' I, f I) =
      (∑' I : GoodColumns S, smoothedTerm χ w s (l + 1) I) -
        ∑' I : GoodColumns S, smoothedTerm χ w s l I :=
    (smooth_sum_summable (S := S) χ hw s (l + 1)).tsum_sub
      (smooth_sum_summable (S := S) χ hw s l)
  rw [dyadicTerm_finite, ← hsub, finsum_eq_sum_of_fintype, ← tsum_fintype (L := .unconditional V)]
  have hf : Function.support f ⊆ A := by
    intro I hI
    by_contra! h
    have hD : 0 < D := by dsimp [D]; positivity
    have hq : (2 : ℝ) < (idealNorm I.val : ℝ) / D :=
      (lt_div_iff₀ hD).mpr (by exact lt_of_not_ge h)
    exact hI (by
      dsimp [f, smoothedTerm]
      rw [double_dyadic, hw.2.2 _ hq.le, hw.2.2 _ (by linarith)]
      simp)
  rw [← e.tsum_eq]
  calc
    _ = ∑' I : A, f I.val := by
      apply tsum_congr
      intro I
      change _ = smoothedTerm χ w s (l + 1) I.val - smoothedTerm χ w s l I.val
      simp only [smoothedTerm, squarefreeTerm, double_dyadic, ← mul_sub]
      have he : (e I).val = I.val.val := rfl
      rw [he, hξ I.val.val I.val.property.1]
    _ = _ := tsum_subtype_eq_of_support_subset hf

private lemma smooth_partial_tendsto {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (S : Set (Ideal Integer)) {w : ℝ → ℝ} (hw : IsCutoff w)
    {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun l : ℕ => ∑' I : GoodColumns S, smoothedTerm χ w s l I) atTop
      (𝓝 (mobiusSeries S χ s)) := by
  have habs :
      Summable (fun I : GoodColumns S => ‖squarefreeTerm χ s I‖) := by
    apply (ZZeta.absolute_convergence (fun I => (idealMobius I : ℂ) * normWeight χ I) s ?_ hs).subtype
    refine ⟨1, fun I => ?_⟩
    rw [norm_mul]
    exact (mul_le_mul (mobius_norm_le I) (χ.norm_le_one _) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hw.1.continuous.continuousOn
  have hb (x : ℝ) : ‖w x‖ ≤ max 1 B := by
    by_cases h₁ : x ≤ 1
    · simp [hw.2.1 x h₁]
    by_cases h₂ : 2 ≤ x
    · simp [hw.2.2 x h₂, zero_le_one.trans (le_max_left (1 : ℝ) B)]
    exact (hB x ⟨le_of_not_ge h₁, le_of_not_ge h₂⟩).trans (le_max_right _ _)
  apply tendsto_tsum_of_dominated_convergence (habs.mul_right (max 1 B))
  · intro I
    have ht : ∀ᶠ l : ℕ in atTop, 2 * (idealNorm I.val : ℝ) ≤ (2 : ℝ) ^ l :=
      (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).eventually_ge_atTop _
    apply tendsto_const_nhds.congr'
    filter_upwards [ht] with l hl
    have hD : 0 < (2 : ℝ) ^ l := by positivity
    have hle : 2 * ((idealNorm I.val : ℝ) / (2 : ℝ) ^ l) ≤ 1 := by
      rw [← mul_div_assoc, div_le_one hD]
      exact hl
    simp [smoothedTerm, squarefreeTerm, hw.2.1 _ hle]
  · exact Eventually.of_forall fun l I => by
      rw [smoothedTerm, norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)

theorem continuation_conditional (hmu : MuZSpec.mobiusSavingStatement) :
    ZReciprocalSpec.continuationStatement := by
  intro q _ χ moduli S hS hq w hw
  obtain ⟨M, hm, hM, hMq, ξ, hξ⟩ := normCharacter_conditional q χ moduli S hS hq
  obtain ⟨j, hj⟩ := hmu
  obtain ⟨C, hC, hc⟩ := hj window moduli S M hm hS hM
  have hb := fun K hK hsub => dyadic_normal_bound ξ hw hC (hc ξ) (K := K) hK hsub
  have hopen : IsOpen (halfPlane (47 / 48)) := isOpen_lt continuous_const Complex.continuous_re
  refine ⟨M, hm, ξ, hM, hMq, hξ, hb, ?_, ?_⟩
  · apply DifferentiableOn.analyticOnNhd _ hopen
    intro s hs
    obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hopen.mem_nhds hs)
    obtain ⟨A, ρ, _, hρ₀, hρ₁, hbound⟩ := hb _ (isCompact_closedBall s r) hball
    have hd := Complex.differentiableOn_tsum_of_summable_norm
      ((summable_geometric_of_lt_one hρ₀ hρ₁).mul_left A)
      (fun l => (dyadicTerm_entire S ξ w l).differentiableOn)
      (Metric.isOpen_ball (x := s) (ε := r))
      (fun l z hz => hbound l z (Metric.ball_subset_closedBall hz))
    exact ((hd s (Metric.mem_ball_self hr)).differentiableAt
      (Metric.ball_mem_nhds s hr)).differentiableWithinAt
  · intro s hs
    have hs' : s ∈ halfPlane (47 / 48) := by change 47 / 48 < s.re; linarith
    obtain ⟨A, ρ, _, hρ₀, hρ₁, hbound⟩ := hb {s} isCompact_singleton (singleton_subset_iff.mpr hs')
    have hsum : Summable (fun l => dyadicTerm S ξ w l s) :=
      ((summable_geometric_of_lt_one hρ₀ hρ₁).mul_left A).of_norm_bounded
        (fun l => hbound l s (mem_singleton s))
    have htel (N : ℕ) :
        (∑ l ∈ Finset.range N, dyadicTerm S ξ w l s) =
          ∑' I : GoodColumns S, smoothedTerm χ w s N I := by
      induction N with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty]
        symm
        have hz (I : GoodColumns S) : smoothedTerm χ w s 0 I = 0 := by
          have hi : (1 : ℝ) ≤ idealNorm I.val := by exact_mod_cast ZCount.ideal_norm_pos I.val
          have h : 2 ≤ 2 * ((idealNorm I.val : ℝ) / 2 ^ (0 : ℕ)) := by
            rw [pow_zero, div_one]
            linarith
          simp only [smoothedTerm, hw.2.2 _ h, Complex.ofReal_zero, mul_zero]
        simp_rw [hz, tsum_zero]
      | succ N ih =>
        rw [Finset.sum_range_succ, ih, dyadicTerm_telescopes χ S ξ hξ hw]
        abel
    exact tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat
      ((smooth_partial_tendsto χ S hw hs).congr (fun n => (htel n).symm))

end
end LocalUniformity.Eisenstein.ZReciprocal

theorem _root_.«LocalUniformity».«Eisenstein».«ZReciprocal».«continuation» : _root_.«LocalUniformity».«Eisenstein».«ZReciprocalSpec».«continuationStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZReciprocal».«continuation_conditional» (@_root_.«LocalUniformity».«Eisenstein».«MuZ».«mobiusSaving»)
theorem _root_.«LocalUniformity».«Eisenstein».«ZReciprocal».«cutoff» : _root_.«LocalUniformity».«Eisenstein».«ZReciprocalSpec».«cutoffStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZReciprocal».«cutoff_conditional»
theorem _root_.«LocalUniformity».«Eisenstein».«ZReciprocal».«eulerReciprocal» : _root_.«LocalUniformity».«Eisenstein».«ZReciprocalSpec».«eulerReciprocalStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZReciprocal».«eulerReciprocal_conditional»
theorem _root_.«LocalUniformity».«Eisenstein».«ZReciprocal».«normCharacter» : _root_.«LocalUniformity».«Eisenstein».«ZReciprocalSpec».«normCharacterStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZReciprocal».«normCharacter_conditional»
