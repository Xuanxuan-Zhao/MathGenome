import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CombinationSums
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.IntegralDecay
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Oscillation
import Batteries.Tactic.OpenPrivate

open Filter Set
open scoped Topology BigOperators Polynomial

namespace ComplexShiftLimits

open OscillationSpec

open private phaseDerivative hasDerivAt_combinationPhase from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.IntegralDecay

private noncomputable def derivativeWeight : ℕ → ℕ → ℝ
  | 0, a => (-1) ^ a
  | j + 1, a => derivativeWeight j a * (-(a + j + 1 : ℕ) : ℝ)

private theorem derivativeWeight_ne (j a : ℕ) : derivativeWeight j a ≠ 0 := by
  induction j with
  | zero => exact pow_ne_zero _ (by norm_num)
  | succ j ih =>
    exact mul_ne_zero ih (neg_ne_zero.mpr (by positivity))

/-- The derivative of order `j + 1` on the positive axis. -/
private noncomputable def higherPhase {K : ℕ} (L : Fin (K + 1) → ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  ∑ a : Fin (K + 1), derivativeWeight j a.val * L a * (x⁻¹) ^ (a.val + j + 1)

private noncomputable def phaseFamily {K : ℕ} (L : Fin (K + 1) → ℝ) : ℕ → ℝ → ℝ
  | 0 => combinationPhase K L
  | j + 1 => higherPhase L j

open private hasDerivAt_inversePower from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Oscillation

private theorem hasDerivAt_phaseFamily {K : ℕ} (L : Fin (K + 1) → ℝ)
    (j : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (phaseFamily L j) (phaseFamily L (j + 1) x) x := by
  cases j with
  | zero =>
    simpa [phaseFamily, higherPhase, derivativeWeight, phaseDerivative] using
      hasDerivAt_combinationPhase L hx
  | succ j =>
    change HasDerivAt (higherPhase L j) (higherPhase L (j + 1) x) x
    unfold higherPhase
    apply HasDerivAt.fun_sum
    intro a _
    convert (hasDerivAt_inversePower (a.val + j + 1) hx).const_mul
      (derivativeWeight j a.val * L a) using 1
    · funext y
      rw [inv_pow]
    · simp only [derivativeWeight]
      rw [show a.val + (j + 1) + 1 = a.val + j + 1 + 1 by omega, div_eq_mul_inv, inv_pow]
      ring

private theorem continuousAt_higherPhase {K : ℕ} (j : ℕ) (L : Fin (K + 1) → ℝ)
    {x : ℝ} (hx : x ≠ 0) :
    ContinuousAt (fun p : (Fin (K + 1) → ℝ) × ℝ => higherPhase p.1 j p.2) (L, x) := by
  unfold higherPhase
  let V : Set ((Fin (K + 1) → ℝ) × ℝ) := Prod.snd ⁻¹' ({0} : Set ℝ)ᶜ
  have hV : IsOpen V := isClosed_singleton.isOpen_compl.preimage continuous_snd
  have hmem : (L, x) ∈ V := hx
  apply ContinuousWithinAt.continuousAt _ (hV.mem_nhds hmem)
  exact continuousOn_finsetSum _ (fun a _ =>
    (continuousOn_const.mul ((continuous_apply a).comp continuous_fst).continuousOn).mul
      ((continuousOn_snd.inv₀ fun _ hy => hy).pow _)) _ hmem

private theorem finite_higherPhase_zeros {K : ℕ} {L : Fin (K + 1) → ℝ} (hL : L ≠ 0)
    (j : ℕ) : {x : ℝ | 0 < x ∧ higherPhase L j x = 0}.Finite := by
  let P : ℝ[X] := ∑ a : Fin (K + 1), Polynomial.monomial a.val (derivativeWeight j a.val * L a)
  have hcoeff (a : Fin (K + 1)) : P.coeff a.val = derivativeWeight j a.val * L a := by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba
      rw [ite_eq_right (fun he => hba (Fin.ext he))]
    · simp
  have hP : P ≠ 0 := by
    intro hzero
    apply hL
    ext a
    have h := hcoeff a
    rw [hzero, Polynomial.coeff_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (derivativeWeight_ne _ _)
  refine ((Polynomial.finite_setOfPred_isRoot hP).preimage
    (Equiv.inv ℝ).injective.injOn).subset ?_
  intro x hx
  have heval : higherPhase L j x = (x⁻¹) ^ (j + 1) * P.eval x⁻¹ := by
    simp only [higherPhase, P, Polynomial.eval_finsetSum, Polynomial.eval_monomial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [← mul_left_comm, ← pow_add]; congr 2; omega
  have hz := hx.2
  rw [heval] at hz
  exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (inv_ne_zero hx.1.ne'))

private noncomputable def scaledPhase {K : ℕ} (L : Fin (K + 1) → ℝ) (N : ℝ)
    (j : ℕ) (x : ℝ) : ℝ :=
  (N ^ j)⁻¹ * phaseFamily L j (x / N)

private theorem hasDerivAt_scaledPhase {K : ℕ} (L : Fin (K + 1) → ℝ) {N x : ℝ}
    (hx : 0 < x / N) (j : ℕ) :
    HasDerivAt (scaledPhase L N j) (scaledPhase L N (j + 1) x) x := by
  have h := (((hasDerivAt_phaseFamily L j hx.ne').comp x
    ((hasDerivAt_id x).div_const N))).const_mul (N ^ j)⁻¹
  convert h using 1
  · rfl
  · simp only [scaledPhase, pow_succ, mul_inv_rev, div_eq_mul_inv, one_mul]
    ring

private theorem scaledPhase_succ_smul {K : ℕ} (L : Fin (K + 1) → ℝ)
    (T N x : ℝ) (j : ℕ) :
    scaledPhase (T • L) N (j + 1) x = (T / N ^ (j + 1)) * higherPhase L j (x / N) := by
  have h : higherPhase (T • L) j (x / N) = T * higherPhase L j (x / N) := by
    simp only [higherPhase, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp only [scaledPhase, phaseFamily, h]
  rw [div_eq_mul_inv]
  ring

private theorem eventual_higher_bounds {K : ℕ} {U : ℕ → Fin (K + 1) → ℝ} {L : Fin (K + 1) → ℝ}
    (hU : Tendsto U atTop (𝓝 L)) {S : Set ℝ} (hS : IsCompact S)
    (hpos : ∀ x ∈ S, 0 < x) (A : Finset ℕ)
    (hne : ∀ j ∈ A, ∀ x ∈ S, higherPhase L j x ≠ 0) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᶠ n in atTop, ∀ j ∈ A, ∀ x ∈ S, c ≤ |higherPhase (U n) j x| ∧
        |higherPhase (U n) j x| ≤ C := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    exact ⟨1, 1, zero_lt_one, le_rfl, Eventually.of_forall (by simp)⟩
  | @insert j A hj ih =>
    obtain ⟨c, C, hc, hcC, hA⟩ := ih (fun l hl => hne l (Finset.mem_insert_of_mem hl))
    let f (x : ℝ) := |higherPhase L j x|
    have hcont : ContinuousOn f S := fun x hx =>
      ((continuousAt_higherPhase j L (hpos x hx).ne').comp
        (continuousAt_const.prodMk continuousAt_id)).abs.continuousWithinAt
    obtain ⟨a, ha, haS⟩ := hS.exists_forall_le' hcont (fun x hx =>
      abs_pos.mpr (hne j (Finset.mem_insert_self j A) x hx))
    obtain ⟨b, hb⟩ := (hS.image_of_continuousOn hcont).bddAbove
    have hj' : ∀ᶠ W in 𝓝 L, ∀ x ∈ S, a / 2 < |higherPhase W j x| ∧
        |higherPhase W j x| < max (a / 2) (b + 1) := by
      apply hS.eventually_forall_of_forall_eventually
      intro x hx
      have h := (continuousAt_higherPhase j L (hpos x hx).ne').abs
      exact h.eventually ((lt_mem_nhds (show a / 2 < f x by linarith [haS x hx])).and
        (gt_mem_nhds ((lt_add_one (f x)).trans_le
          ((show f x + 1 ≤ b + 1 by linarith [hb (mem_image_of_mem f hx)]).trans
            (le_max_right _ _)))))
    refine ⟨min c (a / 2), max C (max (a / 2) (b + 1)), lt_min hc (half_pos ha),
      (min_le_left _ _).trans (hcC.trans (le_max_left _ _)), ?_⟩
    filter_upwards [hA, hU.eventually hj'] with n hn hn' l hl x hx
    rcases Finset.mem_insert.mp hl with rfl | hl
    · exact ⟨(min_le_right _ _).trans (hn' x hx).1.le,
        (hn' x hx).2.le.trans (le_max_right _ _)⟩
    · exact ⟨(min_le_left _ _).trans (hn l hl x hx).1,
        (hn l hl x hx).2.trans (le_max_left _ _)⟩

private theorem scaled_interval_cancellation {K q k : ℕ} {r : ℤ} {ε B P : ℝ}
    {N T : ℕ → ℝ} {U : ℕ → Fin (K + 1) → ℝ} {L : Fin (K + 1) → ℝ} {S : Set ℝ}
    (hq : 0 < q) (hε : 0 < ε) (hB : 0 < B) (hk : P + 2 < ((k + 1 : ℕ) : ℝ))
    (hN : Tendsto N atTop atTop) (hT : Tendsto T atTop atTop)
    (hpoly : ∀ᶠ n in atTop, T n ≤ B * (N n) ^ P)
    (hU : Tendsto U atTop (𝓝 L)) (hS : IsCompact S) (hconv : Set.OrdConnected S)
    (hsub : S ⊆ Icc ε 1)
    (hne : ∀ j ∈ ({0, 1, k, k + 1} : Finset ℕ), ∀ x ∈ S, higherPhase L j x ≠ 0) :
    UniformCancellation q r N (fun n x => combinationPhase K (T n • U n) (x / N n))
      (fun n => (fun x : ℝ => x / N n) ⁻¹' S) := by
  obtain ⟨c, C, hc, hcC, hbound⟩ := eventual_higher_bounds hU hS
    (fun _ hx => hε.trans_le (hsub hx).1) _ hne
  let D (n : ℕ) := scaledPhase (T n • U n) (N n)
  let J (n : ℕ) := (fun x : ℝ => x / N n) ⁻¹' S
  have h := progressionCancellation q r ε B P c C (k + 1) N T D J hq hε hB hc hcC
    (by omega) hk hN hT
  have hd (n x) : D n 0 x = combinationPhase K (T n • U n) (x / N n) := by
    simp [D, scaledPhase, phaseFamily]
  simp_rw [show (fun n => D n 0) = (fun n x => combinationPhase K (T n • U n) (x / N n)) from
    funext fun n => funext (hd n)] at h
  apply h
  filter_upwards [hpoly, hbound, hN.eventually_gt_atTop 0, hT.eventually_gt_atTop 0]
    with n hp hb hn ht
  have hcJ : Set.OrdConnected (J n) :=
    hconv.preimage_mono fun _ _ hxy => div_le_div_of_nonneg_right hxy hn.le
  have hjS {x : ℝ} (hx : x ∈ J n) : x / N n ∈ S := hx
  have hpJ {x : ℝ} (hx : x ∈ J n) : 0 < x / N n := hε.trans_le (hsub (hjS hx)).1
  have hderiv (j : ℕ) (x : ℝ) (hx : x ∈ J n) :
      HasDerivAt (D n j) (D n (j + 1) x) x :=
    hasDerivAt_scaledPhase _ (hpJ hx) j
  have hcont (j : ℕ) : ContinuousOn (D n j) (J n) :=
    fun x hx => (hderiv j x hx).continuousAt.continuousWithinAt
  have habs (j : ℕ) (hj : j ∈ ({0, 1, k, k + 1} : Finset ℕ)) (x : ℝ) (hx : x ∈ J n) :
      c * (T n / N n ^ (j + 1)) ≤ |D n (j + 1) x| ∧
        |D n (j + 1) x| ≤ C * (T n / N n ^ (j + 1)) := by
    have hn' : 0 ≤ T n / N n ^ (j + 1) := by positivity
    change _ ≤ |scaledPhase (T n • U n) (N n) (j + 1) x| ∧
      |scaledPhase (T n • U n) (N n) (j + 1) x| ≤ _
    rw [scaledPhase_succ_smul, abs_mul, abs_of_nonneg hn']
    exact ⟨mul_le_mul_of_nonneg_right (hb j hj _ (hjS hx)).1 hn' |>.trans_eq (mul_comm _ _),
      mul_le_mul_of_nonneg_left (hb j hj _ (hjS hx)).2 hn' |>.trans_eq (mul_comm _ _)⟩
  have hmono (j : ℕ) (hj : j + 1 ∈ ({0, 1, k, k + 1} : Finset ℕ)) :
      MonotoneOn (D n (j + 1)) (interior (J n)) ∨
        AntitoneOn (D n (j + 1)) (interior (J n)) := by
    have hcv := convex_iff_ordConnected.mpr hcJ
    have hd' : ∀ x ∈ interior (J n),
        HasDerivWithinAt (D n (j + 1)) (D n (j + 1 + 1) x) (interior (J n)) x :=
      fun x hx => (hderiv _ x (interior_subset hx)).hasDerivWithinAt
    have hne' : ∀ x ∈ interior (J n), D n (j + 1 + 1) x ≠ 0 := by
      intro x hx hz
      have hl := (habs (j + 1) hj x (interior_subset hx)).1
      rw [hz, abs_zero] at hl
      exact (not_le_of_gt (by positivity : 0 < c * (T n / N n ^ (j + 1 + 1)))) hl
    rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne hcv.interior hd' hne' with hs | hs
    · exact Or.inr ((antitoneOn_of_hasDerivWithinAt_nonpos hcv (hcont _) hd'
        (fun x hx => (hs x hx).le)).mono interior_subset)
    · exact Or.inl ((monotoneOn_of_hasDerivWithinAt_nonneg hcv (hcont _) hd'
        (fun x hx => (hs x hx).le)).mono interior_subset)
  refine ⟨hp, hcJ, ?_, ⟨hcont 0, fun j _ x hx => hderiv j x (interior_subset hx)⟩,
    ⟨hmono 0 (by simp), fun x hx => habs 0 (by simp) x (interior_subset hx)⟩,
    ⟨hmono k (by simp), fun x hx => habs k (by simp) x (interior_subset hx)⟩⟩
  intro x hx
  exact ⟨(le_div_iff₀ hn).mp (hsub (hjS hx)).1,
    by simpa using (div_le_iff₀ hn).mp (hsub (hjS hx)).2⟩

open private card_integer_interval from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Derivative

private theorem card_near_point {q : ℕ} {r : ℤ} {N δ z : ℝ} (hq : 0 < q)
    (hN : 0 < N) (hδ : 0 < δ) (s : Finset ℤ)
    (hs : ∀ n ∈ s, |progression q r n / N - z| < δ) :
    (s.card : ℝ) ≤ 2 * δ * N + 1 := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqp : (0 : ℝ) < q := by positivity
  let l := ((z - δ) * N - r) / (q : ℝ)
  let u := ((z + δ) * N - r) / (q : ℝ)
  have hlen : u - l ≤ 2 * δ * N := by
    have he : u - l = (2 * δ * N) / (q : ℝ) := by dsimp [u, l]; ring
    rw [he]
    exact (div_le_iff₀ hqp).mpr (le_mul_of_one_le_right (by positivity) hq')
  have hsub : s ⊆ Finset.Icc ⌈l⌉ ⌊u⌋ := by
    intro n hn
    obtain ⟨hlo, hhi⟩ := abs_lt.mp (hs n hn)
    have hlo' := (lt_div_iff₀ hN).mp (show z - δ < progression q r n / N by linarith)
    have hhi' := (div_lt_iff₀ hN).mp (show progression q r n / N < z + δ by linarith)
    simp only [progression] at hlo' hhi'
    exact Finset.mem_Icc.mpr
      ⟨Int.ceil_le.mpr ((div_le_iff₀ hqp).mpr (by linarith)),
        Int.le_floor.mpr ((le_div_iff₀ hqp).mpr (by linarith))⟩
  exact (show (s.card : ℝ) ≤ ((Finset.Icc ⌈l⌉ ⌊u⌋).card : ℝ) by
    exact_mod_cast Finset.card_le_card hsub).trans (card_integer_interval (by positivity) hlen)

private noncomputable def remainingInterval (Z A : Finset ℝ) (δ ε : ℝ) : Set ℝ :=
  by
    classical
    exact Icc ε 1 ∩ ⋂ z ∈ (Z : Set ℝ), if z ∈ A then Iic (z - δ) else Ici (z + δ)

private theorem mem_remainingInterval {Z A : Finset ℝ} {δ ε x : ℝ} :
    x ∈ remainingInterval Z A δ ε ↔
      x ∈ Icc ε 1 ∧ ∀ z ∈ Z, (z ∈ A → x ≤ z - δ) ∧ (z ∉ A → z + δ ≤ x) := by
  classical
  simp only [remainingInterval, mem_inter_iff, mem_iInter, Finset.mem_coe]
  apply and_congr_right
  intro _
  apply forall₂_congr
  intro z _
  by_cases hz : z ∈ A <;> simp [hz]

private theorem isCompact_remainingInterval (Z A : Finset ℝ) (δ ε : ℝ) :
    IsCompact (remainingInterval Z A δ ε) := by
  classical
  apply isCompact_Icc.inter_right
  refine isClosed_iInter fun z => isClosed_iInter fun _ => ?_
  split_ifs
  · exact isClosed_Iic
  · exact isClosed_Ici

private theorem ordConnected_remainingInterval (Z A : Finset ℝ) (δ ε : ℝ) :
    Set.OrdConnected (remainingInterval Z A δ ε) := by
  classical
  apply ordConnected_Icc.inter
  refine ordConnected_iInter fun z => ordConnected_iInter fun _ => ?_
  split_ifs
  · exact ordConnected_Iic
  · exact ordConnected_Ici

private theorem combine_interval_bounds {q : ℕ} {r : ℤ} {ε η : ℝ} {N : ℕ → ℝ}
    {F : ℕ → ℝ → ℝ} (hq : 0 < q) (hη : 0 < η) (hN : Tendsto N atTop atTop)
    (Z : Finset ℝ) (δ : ℝ) (hδ : 0 < δ) (hsmall : 3 * δ * (Z.card : ℝ) < η / 2)
    (hlocal : ∀ A ∈ Z.powerset, UniformCancellation q r N F
      (fun i => (fun x : ℝ => x / N i) ⁻¹' remainingInterval Z A δ ε)) :
    ∀ᶠ i in atTop, ∀ s : Finset ℤ, Admissible q r (Icc (ε * N i) (N i)) s →
      normalizedSum q r (N i) (F i) s < η := by
  classical
  let e := η / (2 * ((Z.powerset.card : ℝ) + 1))
  have he : 0 < e := by dsimp [e]; positivity
  have hgood := Z.powerset.eventually_all.mpr (fun A hA => hlocal A hA e he)
  filter_upwards [hgood, hN.eventually_gt_atTop 0, hN.eventually_ge_atTop δ⁻¹]
    with i hi hn hlarge s hs
  let x (n : ℤ) := progression q r n / N i
  let f (n : ℤ) := Complex.exp ((F i (progression q r n) : ℂ) * Complex.I)
  let good (n : ℤ) : Prop := ∀ z ∈ Z, δ ≤ |x n - z|
  let cls (n : ℤ) := Z.filter (fun z => x n ≤ z - δ)
  let g := s.filter good
  let b := s.filter (fun n => ¬ good n)
  let piece (A : Finset ℝ) := s.filter (fun n => x n ∈ remainingInterval Z A δ ε)
  have hx (n : ℤ) (hn' : n ∈ s) : x n ∈ Icc ε 1 :=
    ⟨(le_div_iff₀ hn).mpr (hs.2 n hn').1, (div_le_iff₀ hn).mpr (by simpa using (hs.2 n hn').2)⟩
  have hpiece (A : Finset ℝ) (hA : A ∈ Z.powerset) :
      g.filter (fun n => cls n = A) = piece A := by
    have hAZ := Finset.mem_powerset.mp hA
    ext n
    simp only [g, piece, Finset.mem_filter, mem_remainingInterval, and_assoc]
    refine and_congr_right fun hn' => ⟨?_, ?_⟩
    · rintro ⟨hg, heq⟩
      refine ⟨hx n hn', fun z hz => ⟨?_, ?_⟩⟩
      · rw [← heq]
        exact fun h => (Finset.mem_filter.mp h).2
      · intro hz'
        have hnot : ¬ x n ≤ z - δ := fun hh =>
          hz' (heq ▸ Finset.mem_filter.mpr ⟨hz, hh⟩)
        have h := hg z hz
        rcases le_abs.mp h with hp | hp <;> linarith
    · rintro ⟨_, hside⟩
      refine ⟨fun z hz => le_abs.mpr ?_, ?_⟩
      · by_cases hz' : z ∈ A
        · right
          linarith [(hside z hz).1 hz']
        · left
          linarith [(hside z hz).2 hz']
      · ext z
        simp only [cls, Finset.mem_filter]
        refine ⟨fun ⟨hz, hh⟩ => ?_, fun hz => ⟨hAZ hz, (hside z (hAZ hz)).1 hz⟩⟩
        by_contra hnot
        linarith [(hside z hz).2 hnot]
  have hadm (A : Finset ℝ) : Admissible q r
      ((fun y : ℝ => y / N i) ⁻¹' remainingInterval Z A δ ε) (piece A) := by
    have hm : Monotone x := fun a b hab => div_le_div_of_nonneg_right
      (add_le_add_left (mul_le_mul_of_nonneg_left (by exact_mod_cast hab) (by positivity)) _) hn.le
    have hord := hs.1.inter ((ordConnected_remainingInterval Z A δ ε).preimage_mono hm)
    refine ⟨?_, fun n hn' => (Finset.mem_filter.mp hn').2⟩
    convert hord using 1
    ext n
    simp [piece]
  have hsums :
      (∑ n ∈ s, f n) = (∑ A ∈ Z.powerset, ∑ n ∈ piece A, f n) + ∑ n ∈ b, f n := by
    rw [← Finset.sum_filter_add_sum_filter_not s good f]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (s := g) (t := Z.powerset)
      (g := cls) (fun n _ => Finset.mem_powerset.mpr (Finset.filter_subset _ _)) f]
    exact Finset.sum_congr rfl fun A hA => by rw [hpiece A hA]
  have hgood_bound : ‖∑ A ∈ Z.powerset, ∑ n ∈ piece A, f n‖ ≤ (Z.powerset.card : ℝ) * (e * N i) :=
    (norm_sum_le _ _).trans (by
      simpa using Finset.sum_le_sum (s := Z.powerset) (fun A hA =>
        le_of_lt ((div_lt_iff₀ hn).mp (hi A hA (piece A) (hadm A)))))
  have hbad_card : (b.card : ℝ) ≤ (Z.card : ℝ) * (2 * δ * N i + 1) := by
    let near (z : ℝ) := s.filter (fun n => |x n - z| < δ)
    have hcov : b ⊆ Z.biUnion near := by
      intro n hn'
      obtain ⟨hns, hbad⟩ := Finset.mem_filter.mp hn'
      have : ∃ z ∈ Z, |x n - z| < δ := by simpa [good, not_le] using hbad
      obtain ⟨z, hz, hdist⟩ := this
      exact Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_filter.mpr ⟨hns, hdist⟩⟩
    calc
      (b.card : ℝ) ≤ ((Z.biUnion near).card : ℝ) := by exact_mod_cast Finset.card_le_card hcov
      _ ≤ ∑ z ∈ Z, ((near z).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ (Z.card : ℝ) * (2 * δ * N i + 1) := by
        calc
          _ ≤ ∑ _z ∈ Z, (2 * δ * N i + 1) := Finset.sum_le_sum fun z _ =>
            card_near_point hq hn hδ (near z) (fun n hn' => (Finset.mem_filter.mp hn').2)
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hbad_bound : ‖∑ n ∈ b, f n‖ ≤ (Z.card : ℝ) * (2 * δ * N i + 1) := by
    have hnorm (n : ℤ) : ‖f n‖ = 1 := by simp [f, Complex.norm_exp]
    exact (norm_sum_le _ _).trans (by simpa [hnorm] using hbad_card)
  have hgood' : (Z.powerset.card : ℝ) * (e * N i) ≤ (η / 2) * N i := by
    have hh : (Z.powerset.card : ℝ) * e ≤ η / 2 := by
      rw [mul_comm, show e = η / (2 * ((Z.powerset.card : ℝ) + 1)) by rfl]
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (by positivity : 0 < 2 * ((Z.powerset.card : ℝ) + 1))).2
      nlinarith
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hh hn.le
  have hbad' : (Z.card : ℝ) * (2 * δ * N i + 1) < (η / 2) * N i := by
    have hh := (inv_le_iff_one_le_mul₀ hδ).mp hlarge
    calc
      _ ≤ (Z.card : ℝ) * (3 * δ * N i) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (3 * δ * (Z.card : ℝ)) * N i := by ring
      _ < _ := mul_lt_mul_of_pos_right hsmall hn
  apply (div_lt_iff₀ hn).2
  change ‖∑ n ∈ s, f n‖ < η * N i
  rw [hsums]
  exact (norm_add_le _ _).trans_lt
    ((add_lt_add_of_le_of_lt (hgood_bound.trans hgood') (hbad_bound.trans_lt hbad')).trans_eq (by ring))

private theorem cancellation_of_normalized_convergence {K q : ℕ} {r : ℤ} {ε B P : ℝ}
    {N T : ℕ → ℝ} {U : ℕ → Fin (K + 1) → ℝ} {L : Fin (K + 1) → ℝ}
    (hq : 0 < q) (hε : 0 < ε) (hB : 0 < B)
    (hN : Tendsto N atTop atTop) (hT : Tendsto T atTop atTop)
    (hpoly : ∀ᶠ n in atTop, T n ≤ B * (N n) ^ P)
    (hU : Tendsto U atTop (𝓝 L)) (hL : L ≠ 0) :
    UniformCancellation q r N (fun n x => combinationPhase K (T n • U n) (x / N n))
      (fun n => Icc (ε * N n) (N n)) := by
  classical
  obtain ⟨k, hk⟩ := exists_nat_gt (P + 3)
  have hk' : P + 2 < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  let orders : Finset ℕ := {0, 1, k, k + 1}
  let roots (j : ℕ) := (finite_higherPhase_zeros hL j).toFinset
  let Z := orders.biUnion roots
  intro η hη
  let δ := η / (8 * ((Z.card : ℝ) + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hsmall : 3 * δ * (Z.card : ℝ) < η / 2 := by
    dsimp [δ]
    rw [← mul_div_assoc, div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by positivity : 0 < 8 * ((Z.card : ℝ) + 1))).mpr
    nlinarith
  apply combine_interval_bounds hq hη hN Z δ hδ hsmall
  intro A _
  refine scaled_interval_cancellation hq hε hB hk' hN hT hpoly hU
    (isCompact_remainingInterval Z A δ ε) (ordConnected_remainingInterval Z A δ ε)
    (fun _ hx => (mem_remainingInterval.mp hx).1) ?_
  intro j hj x hx hzero
  obtain ⟨hx', hsep⟩ := mem_remainingInterval.mp hx
  have hz : x ∈ Z := Finset.mem_biUnion.mpr ⟨j, hj,
    (finite_higherPhase_zeros hL j).mem_toFinset.mpr ⟨hε.trans_le hx'.1, hzero⟩⟩
  by_cases hxA : x ∈ A
  · linarith [(hsep x hz).1 hxA]
  · linarith [(hsep x hz).2 hxA]

/-- Logarithmic and inverse-power phases with diverging, polynomially bounded
coefficients have cancellation on every subinterval of a fixed progression. -/
theorem combinationSumCancellation : Specs.combinationSumCancellationProp := by
  intro K q r ε B P N Λ hq hε hB hN hΛ hpoly η hη
  change ∀ᶠ i in atTop, ∀ s : Finset ℤ, Admissible q r (Icc (ε * N i) (N i)) s →
    normalizedSum q r (N i) (fun x => combinationPhase K (Λ i) (x / N i)) s < η
  by_contra hf
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop
    ((not_eventually.mp hf).and_eventually (hΛ.eventually_gt_atTop 0))
  let T (n : ℕ) := ‖Λ (φ n)‖
  let U (n : ℕ) := (T n)⁻¹ • Λ (φ n)
  have hpos (n : ℕ) : 0 < T n := (hbad n).2
  have hunit (n : ℕ) : ‖U n‖ = 1 := by
    change ‖(T n)⁻¹ • Λ (φ n)‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hpos n))]
    exact inv_mul_cancel₀ (hpos n).ne'
  have hrecover (n : ℕ) : T n • U n = Λ (φ n) := by
    simp [U, smul_smul, mul_inv_cancel₀ (hpos n).ne']
  obtain ⟨L, hL, ψ, hψ, hlim⟩ := (isCompact_sphere (0 : Fin (K + 1) → ℝ) 1).tendsto_subseq
    (x := U) (fun n => by simpa [Metric.mem_sphere, dist_zero_right] using hunit n)
  have hLne : L ≠ 0 := by
    intro hz
    simp [hz] at hL
  have hcomp := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have hcancel := cancellation_of_normalized_convergence (r := r) hq hε hB
    (hN.comp hcomp) ((hΛ.comp hφ.tendsto_atTop).comp hψ.tendsto_atTop)
    (hcomp.eventually hpoly) hlim hLne η hη
  obtain ⟨n, hn⟩ := hcancel.exists
  simp only [Function.comp_apply] at hn
  rw [show ‖Λ (φ (ψ n))‖ • U (ψ n) = Λ (φ (ψ n)) from hrecover (ψ n)] at hn
  exact (hbad (ψ n)).1 hn

end ComplexShiftLimits
