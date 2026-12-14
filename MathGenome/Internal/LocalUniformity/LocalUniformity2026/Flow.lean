import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Flow
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpSelect
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpInvariant
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Transport
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Sum

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpKernel
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpSelect
open Filter
open scoped Topology ContDiff

namespace LocalUniformity.Flow

open FlowSpec SpInvariantSpec SpKernelSpec SpRecordsSpec

universe a u v w z

noncomputable section

private def ScalarJet (t : ℝ) (n : ℕ) (Q : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ j ≤ n, ContDiffAt ℝ j f t ∧ |iteratedDeriv j f t| ≤ Q

private theorem ScalarJet.mono {t Q Q' : ℝ} {n : ℕ} {f : ℝ → ℝ}
    (hf : ScalarJet t n Q f) (hQ : Q ≤ Q') : ScalarJet t n Q' f :=
  fun j hj => ⟨(hf j hj).1, (hf j hj).2.trans hQ⟩

private theorem scalarJet_one {t : ℝ} {n : ℕ} : ScalarJet t n 1 (fun _ => 1) := by
  intro j hj
  refine ⟨contDiffAt_const, ?_⟩
  cases j <;> simp [iteratedDeriv_const]

private theorem ScalarJet.mul {t Q₁ Q₂ : ℝ} {n : ℕ} {f g : ℝ → ℝ}
    (hf : ScalarJet t n Q₁ f) (hg : ScalarJet t n Q₂ g) :
    ScalarJet t n ((2 : ℝ) ^ n * (Q₁ * Q₂)) (fun s => f s * g s) := by
  intro j hj
  have hf₀ : 0 ≤ Q₁ := (abs_nonneg _).trans (hf 0 (Nat.zero_le _)).2
  have hg₀ : 0 ≤ Q₂ := (abs_nonneg _).trans (hg 0 (Nat.zero_le _)).2
  refine ⟨(hf j hj).1.mul (hg j hj).1, ?_⟩
  rw [iteratedDeriv_fun_mul (hf j hj).1 (hg j hj).1]
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), |(j.choose i : ℝ) * iteratedDeriv i f t *
        iteratedDeriv (j - i) g t| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (Q₁ * Q₂) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul ((hf i ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hj)).2)
          ((hg (j - i) ((Nat.sub_le j i).trans hj)).2) (abs_nonneg _) hf₀)
        (Nat.cast_nonneg _)
    _ = (2 : ℝ)^j * (Q₁ * Q₂) := by
      rw [← Finset.sum_mul]
      exact congrArg (· * (Q₁ * Q₂)) (by exact_mod_cast Nat.sum_range_choose j)
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (mul_nonneg hf₀ hg₀)

private theorem scalarJet_prod {α : Type*} {t Q : ℝ} {n : ℕ}
    (s : Finset α) (f : α → ℝ → ℝ) (h : ∀ i ∈ s, ScalarJet t n Q (f i)) :
    ScalarJet t n (((2 : ℝ) ^ n * Q) ^ s.card) (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using scalarJet_one (t := t) (n := n)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    rw [pow_succ]
    convert (h i (Finset.mem_insert_self _ _)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))) using 1
    ring

private theorem scalarJet_pow {t Q : ℝ} {n : ℕ} {f : ℝ → ℝ}
    (h : ScalarJet t n Q f) (m : ℕ) :
    ScalarJet t n (((2 : ℝ)^n * Q)^m) (fun x => f x ^ m) := by
  simpa using scalarJet_prod (Finset.range m) (fun _ => f) (fun _ _ => h)

private theorem scalarJet_sum {α : Type*} {t Q : ℝ} {n : ℕ} (s : Finset α) (f : α → ℝ → ℝ)
    (h : ∀ i ∈ s, ScalarJet t n Q (f i)) :
    ScalarJet t n ((s.card : ℝ) * Q) (fun x => ∑ i ∈ s, f i x) := by
  intro j hj
  have hDiff : ∀ i ∈ s, ContDiffAt ℝ j (f i) t := fun i hi => (h i hi j hj).1
  refine ⟨ContDiffAt.sum hDiff, ?_⟩
  rw [iteratedDeriv_fun_sum hDiff]
  calc
    _ ≤ ∑ i ∈ s, |iteratedDeriv j (f i) t| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _ ∈ s, Q := Finset.sum_le_sum fun i hi => (h i hi j hj).2
    _ = _ := by simp

private theorem scalarJet_const_mul {t c Q : ℝ} {n : ℕ} {f : ℝ → ℝ}
    (h : ScalarJet t n Q f) : ScalarJet t n (|c| * Q) (fun x => c * f x) := by
  intro j hj
  refine ⟨contDiffAt_const.mul (h j hj).1, ?_⟩
  rw [iteratedDeriv_const_mul_field, abs_mul]
  exact mul_le_mul_of_nonneg_left (h j hj).2 (abs_nonneg _)

private theorem polynomial_jet {α : Type} [Fintype α] {t Q M : ℝ} {n D : ℕ}
    (p : MvPolynomial α ℚ) (f : α → ℝ → ℝ) (hD : p.totalDegree ≤ D)
    (hM : 0 ≤ M) (hQ : 1 ≤ Q) (hcoeff : ∀ a, |(p.coeff a : ℝ)| ≤ M)
    (hf : ∀ i, ScalarJet t n Q (f i)) :
    ScalarJet t n
      (((D + 1 : ℕ) ^ Fintype.card α : ℕ) * (M * ((2 : ℝ)^n * ((2 : ℝ)^n * Q)^D) ^
        Fintype.card α))
      (fun x => ChartSpec.eval p (fun i => f i x)) := by
  classical
  let Q₁ := ((2 : ℝ)^n * Q)^D
  let Q₂ := ((2 : ℝ)^n * Q₁)^Fintype.card α
  have hdeg (a : α →₀ ℕ) (ha : a ∈ p.support) (i : α) : a i ≤ D :=
    (MvPolynomial.le_degreeOf_of_mem_support i ha).trans ((p.degreeOf_le_totalDegree i).trans hD)
  let enc (a : p.support) (i : α) : Fin (D + 1) := ⟨a.val i, Nat.lt_succ_of_le (hdeg _ a.2 i)⟩
  have henc : Function.Injective enc := by
    intro a b he
    apply Subtype.ext
    ext i
    exact congrArg Fin.val (congrFun he i)
  have hc : p.support.card ≤ (D + 1)^Fintype.card α := by
    simpa using Fintype.card_le_of_injective enc henc
  have heq : (fun x => ChartSpec.eval p (fun i => f i x)) =
      fun x => ∑ a ∈ p.support, (p.coeff a : ℝ) * ∏ i, f i x ^ a i := by
    funext x
    exact MvPolynomial.eval₂_eq' (Rat.castHom ℝ) (fun i => f i x) p
  rw [heq]
  have hterm (a : α →₀ ℕ) (ha : a ∈ p.support) :
      ScalarJet t n (M * Q₂) (fun x => (p.coeff a : ℝ) * ∏ i, f i x ^ a i) := by
    have hpow (i : α) : ScalarJet t n Q₁ (fun x => f i x ^ a i) :=
      (scalarJet_pow (hf i) (a i)).mono
        (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hQ)
          (hdeg a ha i))
    have hprod : ScalarJet t n Q₂ (fun x => ∏ i, f i x ^ a i) := by
      simpa only [Q₂, Finset.card_univ] using
        scalarJet_prod Finset.univ (fun i x => f i x ^ a i) (fun i _ => hpow i)
    exact (scalarJet_const_mul hprod).mono (mul_le_mul_of_nonneg_right (hcoeff a) (by positivity))
  refine (scalarJet_sum p.support _ hterm).mono ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (mul_nonneg hM (by positivity))

private theorem rat_abs_le_height (q : ℚ) : |(q : ℝ)| ≤ (RationalOpsSpec.height q : ℝ) := by
  have hd : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
  rw [Rat.cast_def, abs_div, abs_of_nonneg (a := (q.den : ℝ)) (Nat.cast_nonneg _), ← Int.cast_abs, ← Nat.cast_natAbs]
  exact (div_le_self (Nat.cast_nonneg _) hd).trans (by
    exact_mod_cast le_max_left q.num.natAbs q.den)

private theorem product_log_jet (mulChart : ChartSpec.multiplicationStatement.{u,v}) (k d : ℕ) :
    ∃ q₀ : ℝ, 2 ≤ q₀ ∧ ∃ A : ℕ → ℕ, Monotone A ∧
    ∀ (L : NilpotentLieGroup.{u,v}) (b : Module.Basis (Fin d) ℝ L.Algebra)
      (f g : ℝ → L.G) (t Q : ℝ) (n : ℕ),
      L.lowerCentral (k + 1) = ⊥ → q₀ ≤ Q →
      (∀ i j l, RationalEntryHeightAtMost (b.repr ⁅b i, b j⁆ l) Q) →
      (∀ j, ScalarJet t n Q (fun x => ChartSpec.logCoords b (f x) j)) →
      (∀ j, ScalarJet t n Q (fun x => ChartSpec.logCoords b (g x) j)) →
      (∀ z, L.exp (L.log z) = z) →
      ∀ j, ScalarJet t n (Q ^ A n) (fun x => ChartSpec.logCoords b (f x * g x) j) := by
  obtain ⟨D, C, hchart⟩ := mulChart k
  let heightPower := 3 * (d + 2) ^ (3 * C)
  let A := fun n : ℕ => 2 * d + (heightPower + (n + (n + 1) * D) * (2 * d))
  refine ⟨max (d + 2 : ℝ) (D + 1 : ℝ), (show (2 : ℝ) ≤ (d : ℝ) + 2 by linarith [Nat.cast_nonneg (α := ℝ) d]).trans (le_max_left ..), A, ?_, ?_⟩
  · intro i j hij
    dsimp [A]
    gcongr
  · intro L b f g t Q n hk hQ hB hf hg hexp j
    have hdQ : (d + 2 : ℝ) ≤ Q := (le_max_left ..).trans hQ
    have hDQ : (D + 1 : ℝ) ≤ Q := (le_max_right ..).trans hQ
    have hQ₂ : 2 ≤ Q := (show (2 : ℝ) ≤ (d : ℝ) + 2 by linarith [Nat.cast_nonneg (α := ℝ) d]).trans hdQ
    have hQ₁ : 1 ≤ Q := by linarith
    let M := ⌈Q⌉₊
    let B := RationalOpsSpec.iteratedBudget d M C
    have hM : 1 ≤ M := Nat.one_le_ceil_iff.mpr (by linarith)
    have hRat : ChartSpec.RationalBasis b M := by
      intro i j l
      obtain ⟨q, he, hq⟩ := hB i j l
      exact ⟨q, he, hq.trans (Nat.le_ceil _)⟩
    obtain ⟨p, hD, hcoeff, _, heval, _⟩ := (hchart L d M b hk hM hRat).1
    let z : (Fin 2 × Fin d) → ℝ → ℝ := fun a x =>
      Fin.cases (ChartSpec.logCoords b (f x)) (fun _ => ChartSpec.logCoords b (g x)) a.1 a.2
    have hz (a : Fin 2 × Fin d) : ScalarJet t n Q (z a) := by
      rcases a with ⟨a, j⟩
      fin_cases a
      · exact hf j
      · exact hg j
    have hfrom (y : L.G) : ChartSpec.fromCoords b (ChartSpec.logCoords b y) = L.log y := by
      unfold ChartSpec.fromCoords ChartSpec.logCoords
      simpa only [smul_eq_mul] using b.sum_repr (L.log y)
    have hfg : (fun x => ChartSpec.logCoords b (f x * g x) j) =
        fun x => ChartSpec.eval (p j) (fun a => z a x) := by
      funext x
      have he := heval (fun a => z a x) j
      change ChartSpec.logCoords b (L.exp (ChartSpec.fromCoords b (ChartSpec.logCoords b (f x))) *
        L.exp (ChartSpec.fromCoords b (ChartSpec.logCoords b (g x)))) j = _ at he
      rwa [hfrom, hfrom, hexp, hexp] at he
    rw [hfg]
    have hp := polynomial_jet (p j) z (hD j) (M := (B : ℝ)) (Nat.cast_nonneg _)
      hQ₁ (fun a => (rat_abs_le_height ((p j).coeff a)).trans (by exact_mod_cast hcoeff j a)) hz
    refine hp.mono ?_
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    have hBpow : (B : ℝ) ≤ Q ^ heightPower := by
      have hceil : (M : ℝ) ≤ Q + 1 := (Nat.ceil_lt_add_one (by linarith)).le
      have hbase : ((d + 2 : ℕ) : ℝ) * (M : ℝ) ≤ Q ^ 3 := by
        push_cast
        calc
          _ ≤ Q * (Q + 1) := mul_le_mul hdQ hceil (Nat.cast_nonneg _) (by positivity)
          _ ≤ _ := by
            rw [pow_succ']
            exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (Q - 2)]) (by positivity)
      unfold B RationalOpsSpec.iteratedBudget heightPower
      push_cast
      rw [pow_mul Q]
      simpa only [Nat.cast_add, Nat.cast_ofNat] using pow_le_pow_left₀ (by positivity) hbase ((d + 2) ^ (3 * C))
    have hin : (2 : ℝ)^n * Q ≤ Q ^ (n + 1) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hQ₂ n) (by positivity)
    have hinner : (2 : ℝ)^n * ((2 : ℝ)^n * Q)^D ≤ Q ^ (n + (n + 1) * D) := by
      rw [pow_add, pow_mul]
      exact mul_le_mul (pow_le_pow_left₀ (by norm_num) hQ₂ n)
        (pow_le_pow_left₀ (by positivity) hin D) (by positivity) (by positivity)
    unfold A
    rw [pow_add, pow_add, pow_mul Q (n + (n + 1) * D)]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hDQ _)
      (mul_le_mul hBpow (pow_le_pow_left₀ (by positivity) hinner _) (by positivity) (by positivity))
      (by positivity) (by positivity)
private theorem list_log_jet (mulChart : ChartSpec.multiplicationStatement.{u,v}) (k d : ℕ) :
    ∃ q₀ : ℝ, 2 ≤ q₀ ∧ ∃ A : ℕ → ℕ → ℕ,
    ∀ (L : NilpotentLieGroup.{u,v}) (b : Module.Basis (Fin d) ℝ L.Algebra)
      (f : List (ℝ → L.G)) (t Q : ℝ) (n : ℕ),
      L.lowerCentral (k + 1) = ⊥ → q₀ ≤ Q →
      (∀ i j l, RationalEntryHeightAtMost (b.repr ⁅b i, b j⁆ l) Q) →
      (∀ a ∈ f, ∀ j, ScalarJet t n Q (fun x => ChartSpec.logCoords b (a x) j)) →
      (∀ z, L.exp (L.log z) = z) → L.log 1 = 0 →
      ∀ j, ScalarJet t n (Q ^ A n f.length)
        (fun x => ChartSpec.logCoords b ((f.map fun a => a x).prod) j) := by
  obtain ⟨q₀, hq₀, C, _, hMul⟩ := product_log_jet mulChart k d
  let A (n len : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 1 (fun _ a => max 1 a * C n) len
  refine ⟨q₀, hq₀, A, ?_⟩
  intro L b f t Q n hk hQ hHeight hControl hExp hLog
  have hQ₁ : 1 ≤ Q := (by norm_num : (1 : ℝ) ≤ 2).trans (hq₀.trans hQ)
  induction f with
  | nil =>
    intro j m hm
    simp [ChartSpec.logCoords, hLog, contDiffAt_const, pow_nonneg (zero_le_one.trans hQ₁)]
  | cons a as ih =>
    intro j
    let P := Q ^ max 1 (A n as.length)
    have hQP : Q ≤ P := by
      simpa only [pow_one] using
        (pow_le_pow_right₀ hQ₁ (le_max_left 1 (A n as.length)))
    have hPP : Q ^ A n as.length ≤ P :=
      pow_le_pow_right₀ hQ₁ (le_max_right 1 (A n as.length))
    have hHead (l : Fin d) : ScalarJet t n P (fun x => ChartSpec.logCoords b (a x) l) :=
      (hControl a (List.mem_cons_self ..) l).mono hQP
    have hTail (l : Fin d) : ScalarJet t n P
        (fun x => ChartSpec.logCoords b ((as.map fun y => y x).prod) l) :=
      (ih (fun y hy => hControl y (List.mem_cons_of_mem _ hy)) l).mono hPP
    have hHeight' (i j l : Fin d) : RationalEntryHeightAtMost (b.repr ⁅b i, b j⁆ l) P := by
      obtain ⟨q, he, hq⟩ := hHeight i j l
      exact ⟨q, he, hq.trans hQP⟩
    have h := hMul L b a (fun x => (as.map fun y => y x).prod) t P n hk
      (hQ.trans hQP) hHeight' hHead hTail hExp j
    simpa only [P, ← pow_mul, List.length_cons, List.map_cons, List.prod_cons, A] using h

private theorem controlled_factor_product (mulChart : ChartSpec.multiplicationStatement.{u,v})
    (k d f : ℕ) (b : ℕ → ℕ) (hb : Monotone b) (hb₀ : 1 ≤ b 0) :
    ∃ b' : ℕ → ℕ, ∀ {ι : Type a} {l : Filter ι} {R : RootData.{a,u,v} ι} (A : DescentData R),
      R.dimension = d → A.factorCount = f → Tendsto R.scale l atTop →
      (∀ i, (R.group i).lowerCentral (k + 1) = ⊥ ∧
        (∀ x, (R.group i).exp ((R.group i).log x) = x) ∧ (R.group i).log 1 = 0) →
      (∀ᶠ i in l, (R.basis i).structureConstantsHeightAtMost (logScale R i ^ b 0)) →
      ControlledWith l R b A.factor →
      ControlledWith l R b' (fun i (_ : Unit) t => (List.ofFn fun j => A.factor i j t).prod) := by
  obtain ⟨q₀, hq₀, C, hprod⟩ := list_log_jet mulChart k d
  refine ⟨fun j => b j * C j f, ?_⟩
  rintro ι l R A rfl rfl hN hGeom hHeight hFactor C₀ hC₀ j
  classical
  have hS : ∀ᶠ i in l, q₀ ≤ logScale R i :=
    (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop q₀
  have hJets : ∀ᶠ i in l, ∀ n : Fin (j + 1),
      ∀ a : Fin A.factorCount, ∀ t ∈ window R i C₀, ∀ m : Fin R.dimension,
        let F := fun x => ChartSpec.logCoords (R.basis i).basis (A.factor i a x) m
        ContDiffAt ℝ (n : ℕ) F t ∧ |iteratedDeriv n F t| ≤ logScale R i ^ b n :=
    (eventually_all.2 fun n => hFactor C₀ hC₀ n)
  filter_upwards [hS, hHeight, hJets] with i hS hHeight hJets
  intro _ t ht m
  have hS₁ : 1 ≤ logScale R i := (by norm_num : (1 : ℝ) ≤ 2).trans (hq₀.trans hS)
  let Q := logScale R i ^ b j
  have hSQ : logScale R i ≤ Q := by
    simpa only [pow_one] using pow_le_pow_right₀ hS₁ (hb₀.trans (hb (Nat.zero_le _)))
  have hHeight' (x y z : Fin R.dimension) :
      RationalEntryHeightAtMost ((R.basis i).basis.repr ⁅(R.basis i).basis x, (R.basis i).basis y⁆ z) Q := by
    obtain ⟨q, he, hq⟩ := hHeight x y z
    exact ⟨q, he, hq.trans (pow_le_pow_right₀ hS₁ (hb (Nat.zero_le _)))⟩
  have hList (g : ℝ → (R.group i).G) (hg : g ∈ List.ofFn (A.factor i)) (m : Fin R.dimension) :
      ScalarJet t j Q (fun x => ChartSpec.logCoords (R.basis i).basis (g x) m) := by
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hg
    intro n hn
    have h := hJets ⟨n, Nat.lt_succ_of_le hn⟩ a t ht m
    exact ⟨h.1, h.2.trans (pow_le_pow_right₀ hS₁ (hb hn))⟩
  have h := hprod (R.group i) (R.basis i).basis (List.ofFn (A.factor i)) t Q j
    (hGeom i).1 (hS.trans hSQ) hHeight' hList (hGeom i).2.1 (hGeom i).2.2 m j le_rfl
  simpa only [List.length_ofFn, List.map_ofFn, Function.comp_def, Q, ← pow_mul] using h

/-- The remaining absolute count after the prescribed numbers of the two losses. -/
private def remainingMass (B S M : ℝ) (j k : ℕ) : ℝ :=
  (S⁻¹ * M) / ((B * Real.log S) ^ j * (B * (1 + Real.sqrt (Real.log S))) ^ k)

private theorem remainingMass_scale {B S M x y : ℝ} {j k : ℕ}
    (hB : 1 ≤ B) (hS : 1 < S) (h : remainingMass B S M j k ≤ x)
    (hloss : x ≤ (B * Real.log S) * y) :
    remainingMass B S M (j + 1) k ≤ y := by
  have hpos : 0 < B * Real.log S := mul_pos (by linarith) (Real.log_pos hS)
  unfold remainingMass at *
  rw [pow_succ, mul_right_comm, ← div_div]
  exact (div_le_iff₀ hpos).2 (h.trans (by simpa [mul_comm] using hloss))

private theorem remainingMass_kernel {B S M x y : ℝ} {j k : ℕ}
    (hB : 1 ≤ B) (h : remainingMass B S M j k ≤ x)
    (hloss : x ≤ (B * (1 + Real.sqrt (Real.log S))) * y) :
    remainingMass B S M j (k + 1) ≤ y := by
  have hB' : 0 < B := by linarith
  have hpos : 0 < B * (1 + Real.sqrt (Real.log S)) := by positivity
  unfold remainingMass at *
  rw [pow_succ, ← mul_assoc, ← div_div]
  exact (div_le_iff₀ hpos).2 (h.trans (by simpa [mul_comm] using hloss))

private theorem remainingMass_threshold
    (budget : SpSelectSpec.descentBudgetStatement)
    {ι : Type a} {l : Filter ι} (R : RootData.{a,u,v} ι)
    (hN : Tendsto R.scale l atTop) {D : ℕ} {B : ℝ} (hD : 1 ≤ D) (hB : 1 ≤ B) :
    ∀ᶠ i in l, ∀ j k : ℕ, j ≤ D + 1 → k ≤ D →
      SpGapsSpec.densityThreshold D (R.scale i) (R.primeScale i) (R.vertices i) ≤
        remainingMass B (logScale R i)
          ((R.vertices i : ℝ) * (SpGapsSpec.primeCount (R.primeScale i) : ℝ)^2) j k := by
  have hlog : Tendsto (logScale R) l atTop := Real.tendsto_log_atTop.comp hN
  filter_upwards [hlog.eventually (budget D B hD hB)] with i hi
  intro j k hj hk
  let M := (R.vertices i : ℝ) * (SpGapsSpec.primeCount (R.primeScale i) : ℝ)^2
  have hM : 0 ≤ M := by positivity
  have h := mul_le_mul_of_nonneg_right (hi j k hj hk).le hM
  unfold SpGapsSpec.densityThreshold remainingMass
  change (logScale R i ^ (-(SpScaleSpec.a0 D : ℝ)) * (R.vertices i : ℝ)) *
    (SpGapsSpec.primeCount (R.primeScale i) : ℝ)^2 ≤
      ((logScale R i)⁻¹ * M) / _
  simpa only [mul_assoc, div_mul_eq_mul_div] using h

private theorem retainedList_mono {n : ℕ} {Cg K N T r : ℝ}
    {z : Fin n → ℝ} {E F : Finset (SpGapsSpec.Record n)}
    (h : SpGapsSpec.IsRetainedList Cg N T r z E) (hK : Cg ≤ K) (hF : F ⊆ E) :
    SpGapsSpec.IsRetainedList K N T r z F := by
  rcases h with ⟨hCg, hN, hT, hn, hr, hrad, hcard, hpos, hocc, hlabels, hgap⟩
  have hN' : 0 < N := by linarith
  have hK' : 0 < K := by linarith
  have hr' : 0 ≤ r := by linarith
  refine ⟨hCg.trans hK, hN, hT, hn, hr, ?_, ?_, ?_, ?_, hF.trans hlabels, ?_⟩
  · exact hrad.trans (mul_le_mul_of_nonneg_right hK (Real.log_nonneg hN.le))
  · exact hcard.trans (mul_le_mul_of_nonneg_right hK hN'.le)
  · intro x
    refine ⟨?_, (hpos x).2.trans (mul_le_mul_of_nonneg_right hK hN'.le)⟩
    exact (div_le_div_of_nonneg_left hN'.le (by linarith) hK).trans (hpos x).1
  · intro x
    exact (hocc x).trans (mul_le_mul_of_nonneg_right hK hr')
  · exact fun e he => (hgap e (hF he)).trans (mul_le_mul_of_nonneg_right hK hr')

private theorem admissibleScale_mono {D : ℕ} {C K N r c ε U : ℝ}
    (h : SpGapsSpec.IsSelectionScale D C N r c ε U) (hK : C ≤ K) (hr : 0 ≤ r) :
    SpGapsSpec.IsSelectionScale D K N r c ε U :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_right hK hr), h.2.1, h.2.2.1,
    h.2.2.2.trans (mul_le_mul_of_nonneg_right hK hr)⟩

/-- Both constants produced by scale selection can be set before the root family.
Every selected list retains its original labels and its strict small-gap exclusion. -/
private theorem select_records.{i,u',v'}
    (selectScale : SpSelectSpec.selectScaleStatement.{i})
    {D : ℕ} {Δ Cg C₀ : ℝ}
    (hD : 1 ≤ D) (hΔ : 0 < Δ) (hΔ' : Δ ≤ WidthSpec.delta) (hCg : 1 ≤ Cg) (hC₀ : 0 ≤ C₀) :
    ∃ K b : ℝ, 1 ≤ K ∧ 0 < b ∧
      ∀ {ι : Type i} {l : Filter ι} {R : RootData.{i,u',v'} ι} (A : DescentData R),
        Tendsto R.scale l atTop →
        SpScaleSpec.GramRequirement l D Δ (logScale R) R.primeScale →
        (∀ᶠ x in l, SpGapsSpec.IsRetainedList Cg (R.scale x) (R.primeScale x)
          (R.radius x) (R.positions x) (R.records x)) →
        (∀ᶠ x in l, A.retained x ⊆ R.records x ∧
          SpGapsSpec.densityThreshold D (R.scale x) (R.primeScale x) (R.vertices x) ≤
            ((A.retained x).card : ℝ) ∧ |A.center x| ≤ C₀ * R.radius x) →
        ∃ (ε U : ι → ℝ) (F : (x : ι) → Finset (SpGapsSpec.Record (R.vertices x))),
          ∀ᶠ x in l,
            SpGapsSpec.IsRetainedList K (R.scale x) (R.primeScale x) (R.radius x) (R.positions x) (F x) ∧
            SpGapsSpec.IsSelectionScale D K (R.scale x) (R.radius x) (A.center x) (ε x) (U x) ∧
            F x ⊆ A.retained x ∧
            (∀ e ∈ F x, SpGapsSpec.smallGapCutoff D (R.scale x) <
              |SpGapsSpec.gap (R.scale x) (R.positions x) e - A.center x| ∧
                SpGapsSpec.normalizedGap (R.scale x) (R.positions x) (A.center x) (ε x) (U x) e
                  ∈ Set.Icc (1 : ℝ) 2) ∧
            b / Real.log (logScale R x) * ((A.retained x).card : ℝ) ≤ ((F x).card : ℝ) := by
  classical
  obtain ⟨C, b, _, hb, hs⟩ := selectScale D Δ Cg C₀ hD hΔ hΔ' hCg hC₀
  let K := max Cg C
  refine ⟨K, b, hCg.trans (le_max_left ..), hb, ?_⟩
  intro ι l R A hN hGram hRoot hA
  have hselection := hs l R.scale R.primeScale R.radius R.vertices R.positions R.records
    hN hGram hRoot
  let P (x : ι) (ε U : ℝ) (F : Finset (SpGapsSpec.Record (R.vertices x))) : Prop :=
    SpGapsSpec.IsRetainedList K (R.scale x) (R.primeScale x) (R.radius x) (R.positions x) F ∧
    SpGapsSpec.IsSelectionScale D K (R.scale x) (R.radius x) (A.center x) ε U ∧
    F ⊆ A.retained x ∧
    (∀ e ∈ F, SpGapsSpec.smallGapCutoff D (R.scale x) <
      |SpGapsSpec.gap (R.scale x) (R.positions x) e - A.center x| ∧
        SpGapsSpec.normalizedGap (R.scale x) (R.positions x) (A.center x) ε U e
          ∈ Set.Icc (1 : ℝ) 2) ∧
    b / Real.log (logScale R x) * ((A.retained x).card : ℝ) ≤ (F.card : ℝ)
  have hExist : ∀ᶠ x in l, ∃ ε U F, P x ε U F := by
    filter_upwards [hselection, hRoot, hA] with x hx hList hCurrent
    obtain ⟨ε, U, F, hScale, hSub, hGaps, hLoss⟩ :=
      hx (A.retained x) hCurrent.1 hCurrent.2.1 (A.center x) hCurrent.2.2
    have hr : 0 ≤ R.radius x := by linarith [hList.2.2.2.2.1]
    exact ⟨ε, U, F, retainedList_mono hList (le_max_left ..) (hSub.trans hCurrent.1),
      admissibleScale_mono hScale (le_max_right ..) hr, hSub, hGaps, hLoss⟩
  have hChoice (x : ι) : ∃ ε U F, (∃ ε' U' F', P x ε' U' F') → P x ε U F := by
    by_cases h : ∃ ε' U' F', P x ε' U' F'
    · obtain ⟨ε, U, F, hp⟩ := h
      exact ⟨ε, U, F, fun _ => hp⟩
    · exact ⟨1, 1, ∅, fun h' => (h h').elim⟩
  choose ε U F h using hChoice
  exact ⟨ε, U, F, hExist.mono h⟩

/-- Join pointwise eventual conclusions from the two branches of a split. -/
private theorem eventually_split {ι : Type a} {l : Filter ι} {I : Set ι} {p : ι → Prop}
    (h₁ : ∀ᶠ i in l ⊓ 𝓟 I, p i) (h₂ : ∀ᶠ i in l ⊓ 𝓟 Iᶜ, p i) :
    ∀ᶠ i in l, p i := by
  classical
  filter_upwards [eventually_inf_principal.mp h₁, eventually_inf_principal.mp h₂] with i hi hj
  by_cases h : i ∈ I
  · exact hi h
  · exact hj h

private theorem rootFlow_split {ι : Type a} {l : Filter ι} {I : Set ι}
    {R : RootData.{a,u,v} ι} {Cgroup Cvector : ℕ} {Cleft : ℕ → ℕ}
    (h₁ : RootFlow (l ⊓ 𝓟 I) R Cgroup Cvector Cleft)
    (h₂ : RootFlow (l ⊓ 𝓟 Iᶜ) R Cgroup Cvector Cleft) :
    RootFlow l R Cgroup Cvector Cleft := by
  classical
  rcases h₁ with ⟨K₁, V₁, L₁, hL₁, hK₁, hEq₁⟩
  rcases h₂ with ⟨K₂, V₂, L₂, hL₂, hK₂, hEq₂⟩
  refine ⟨fun i => if i ∈ I then K₁ i else K₂ i,
    fun i => if i ∈ I then V₁ i else V₂ i,
    fun i => if i ∈ I then L₁ i else L₂ i, ?_, ?_, ?_⟩
  · intro C hC j
    apply eventually_split (I := I)
    · apply eventually_inf_principal.mpr
      filter_upwards [eventually_inf_principal.mp (hL₁ C hC j)] with i hi hI
      simpa only [ite_eq_left hI] using hi hI
    · apply eventually_inf_principal.mpr
      filter_upwards [eventually_inf_principal.mp (hL₂ C hC j)] with i hi hI
      simpa only [ite_eq_right hI] using hi hI
  · let satisfies (i : ι) (K : Subgroup (R.group i).G) (V : (R.group i).Algebra) : Prop :=
      (R.basis i).subgroupHeightAtMost K (logScale R i ^ Cgroup) ∧
      (∀ x y : K, x * y = y * x) ∧
      (∀ x : ℝ, (R.group i).exp (x • V) ∈ K) ∧
      ‖(R.basis i).basis.equivFun V‖ ≤ R.scale i ^ Cvector
    change ∀ᶠ i in l, satisfies i (if i ∈ I then K₁ i else K₂ i) (if i ∈ I then V₁ i else V₂ i)
    apply eventually_split (I := I)
    · apply eventually_inf_principal.mpr
      filter_upwards [eventually_inf_principal.mp hK₁] with i hi hI
      simpa only [ite_eq_left hI] using (show satisfies i (K₁ i) (V₁ i) from hi hI)
    · apply eventually_inf_principal.mpr
      filter_upwards [eventually_inf_principal.mp hK₂] with i hi hI
      simpa only [ite_eq_right hI] using (show satisfies i (K₂ i) (V₂ i) from hi hI)
  · intro C hC
    apply eventually_split (I := I)
    · apply eventually_inf_principal.mpr
      filter_upwards [eventually_inf_principal.mp (hEq₁ C hC)] with i hi hI
      simpa only [ite_eq_left hI] using hi hI
    · apply eventually_inf_principal.mpr
      filter_upwards [eventually_inf_principal.mp (hEq₂ C hC)] with i hi hI
      simpa only [ite_eq_right hI] using hi hI

private theorem central_rootFlow {ι : Type a} {l : Filter ι}
    {R : RootData.{a,u,v} ι} {A : DescentData R} {U : ι → ℝ} {b : ℕ → ℕ} {H : ℕ}
    (h : CentralOutcome l R A U b H) :
    RootFlow l R (b 0) H b := by
  rcases h with ⟨V, K, L, hL, hK, heq⟩
  refine ⟨K, V, L, hL, ?_, heq⟩
  exact hK.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

private theorem rootFlow_weaken {ι : Type a} {l : Filter ι}
    {R : RootData.{a,u,v} ι} {Cgroup Cvector G' V' : ℕ} {Cleft L' : ℕ → ℕ}
    (hN : Tendsto R.scale l atTop) (hg : Cgroup ≤ G') (hv : Cvector ≤ V')
    (hl : ∀ j, Cleft j ≤ L' j) (h : RootFlow l R Cgroup Cvector Cleft) :
    RootFlow l R G' V' L' := by
  obtain ⟨K, V, L, hControl, hK, hEq⟩ := h
  have hlog : ∀ᶠ i in l, 1 ≤ logScale R i :=
    (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop 1
  refine ⟨K, V, L, ?_, ?_, hEq⟩
  · intro C hC j
    filter_upwards [hlog, hControl C hC j] with i hi h
    intro a t ht m
    exact ⟨(h a t ht m).1, (h a t ht m).2.trans (pow_le_pow_right₀ hi (hl j))⟩
  · filter_upwards [hlog, hN.eventually_ge_atTop 1, hK] with i hS hN h
    obtain ⟨⟨hrat, W, e, b, he, hbound⟩, hcomm, hline, hnorm⟩ := h
    refine ⟨⟨hrat, W, e, b, he, ?_⟩, hcomm, hline, hnorm.trans (pow_le_pow_right₀ hN hv)⟩
    intro j m
    obtain ⟨q, heq, hq⟩ := hbound j m
    exact ⟨q, heq, hq.trans (pow_le_pow_right₀ hS hg)⟩

private theorem controlledWith_mono {ι : Type a} {l l' : Filter ι}
    {R : RootData.{a,u,v} ι} {J : ι → Type*} {f : (i : ι) → J i → ℝ → (R.group i).G}
    {b : ℕ → ℕ} (h : ControlledWith l R b f) (hl : l' ≤ l) :
    ControlledWith l' R b f :=
  fun C hC j => (h C hC j).filter_mono hl

private def appendFactor {ι : Type a} {R : RootData.{a,u,v} ι}
    (A B : DescentData R) (a : (i : ι) → ℝ → (R.group i).G) : DescentData R :=
  { B with
    factorCount := A.factorCount + 1
    factor := fun i j => Fin.lastCases (a i) (A.factor i) j }

private theorem appendFactor_control {ι : Type a} {l : Filter ι} {R : RootData.{a,u,v} ι}
    {A B : DescentData R} {a : (i : ι) → ℝ → (R.group i).G} {b₁ b₂ : ℕ → ℕ}
    (h₁ : ControlledWith l R b₁ A.factor)
    (h₂ : ControlledWith l R b₂ (fun i (_ : Unit) => a i))
    (hS : ∀ᶠ i in l, 1 ≤ logScale R i) :
    ControlledWith l R (fun j => max (b₁ j) (b₂ j)) (appendFactor A B a).factor := by
  intro C hC j
  filter_upwards [h₁ C hC j, h₂ C hC j, hS] with i h₁ h₂ hS
  refine Fin.lastCases ?_ (fun x => ?_)
  · intro t ht m
    change (_ ∧ _ ≤ _)
    have h := h₂ () t ht m
    simpa only [appendFactor, Fin.lastCases_last] using And.intro h.1
      (h.2.trans (pow_le_pow_right₀ hS (le_max_right (b₁ j) (b₂ j))))
  · intro t ht m
    have h := h₁ x t ht m
    simpa only [appendFactor, Fin.lastCases_castSucc] using And.intro h.1
      (h.2.trans (pow_le_pow_right₀ hS (le_max_left (b₁ j) (b₂ j))))

private theorem appendFactor_state {ι : Type a} {l : Filter ι} {R : RootData.{a,u,v} ι}
    {A B : DescentData R} {a : (i : ι) → ℝ → (R.group i).G} {b : ℕ → ℕ}
    (hA : IsDescentState l R A) (hB : IsDescentState l R B)
    (hControl : ControlledWith l R b (appendFactor A B a).factor)
    (heq : ∀ᶠ i in l, ∀ t, B.g i t = (a i t)⁻¹ * A.g i t) :
    IsDescentState l R (appendFactor A B a) := by
  obtain ⟨hRoot, hHeight, hPoly, hVal, _, hErr, hcenter, hPoint⟩ := hB
  refine ⟨hRoot, hHeight, hPoly, hVal, fun C hC j => ⟨b j, hControl C hC j⟩, hErr, hcenter, ?_⟩
  filter_upwards [hA.2.2.2.2.2.2.2, hPoint, heq] with i hA hB heq
  refine ⟨hB.1, hB.2.1, ?_, hB.2.2.2⟩
  intro t
  refine ⟨(hB.2.2.1 t).1, ?_⟩
  have hg := (hA.2.2.1 t).2
  change R.trajectory i t =
    (List.ofFn (fun j => Fin.lastCases (a i) (A.factor i) j t)).prod * B.g i t
  rw [List.ofFn_succ', heq, hg]
  simp [List.concat_eq_append, mul_assoc]

/-- The integer attached to the subgroup is determined by its exponential image. -/
private theorem lieDimension_unique {ι : Type a} {R : RootData.{a,u,v} ι} {i : ι}
    {K : Subgroup (R.group i).G} {d e : ℕ}
    (hd : HasLieDimension R i K d) (he : HasLieDimension R i K e)
    (hinj : Function.Injective (R.group i).exp) : d = e := by
  obtain ⟨V, hV, hd⟩ := hd
  obtain ⟨W, hW, he⟩ := he
  have hVW : V = W :=
    LieSubalgebra.coe_injective ((Set.image_injective.mpr hinj) (hV.symm.trans hW))
  subst W
  exact hd.symm.trans he

private theorem subgroup_eq_bot_of_dimension_zero
    {ι : Type a} {R : RootData.{a,u,v} ι} {i : ι} {K : Subgroup (R.group i).G}
    (h : HasLieDimension R i K 0) (hExp : (R.group i).exp 0 = 1) :
    K = ⊥ := by
  obtain ⟨W, hW, hdim⟩ := h
  have hW₀ : Subsingleton W := Module.finrank_zero_iff.mp hdim
  apply SetLike.coe_injective
  rw [hW]
  ext g
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : (⟨x, hx⟩ : W) = 0 := Subsingleton.elim _ _
    have hxZero : x = 0 := congrArg Subtype.val hx'
    simp [hxZero, hExp]
  · intro hg
    have hg₁ : g = 1 := Subgroup.mem_bot.mp hg
    exact ⟨0, W.zero_mem, hExp.trans hg₁.symm⟩

private theorem trivial_height {ι : Type a} (R : RootData.{a,u,v} ι) (i : ι)
    (h₀ : (R.group i).exp 0 = 1) (hinj : Function.Injective (R.group i).exp) (Q : ℝ) :
    (R.basis i).subgroupHeightAtMost ⊥ Q := by
  refine ⟨⟨?_, ?_⟩, ⊥, 0, Module.Basis.empty _, ?_, fun j => Fin.elim0 j⟩
  · rw [Subgroup.coe_bot]
    exact isConnected_singleton
  · have : Subsingleton (↥(⊥ : Subgroup (R.group i).G)) := by infer_instance
    exact ⟨inferInstance, inferInstance⟩
  · ext x
    change x ∈ (⊥ : Submodule ℝ (R.group i).Algebra) ↔
      (R.group i).exp x ∈ (⊥ : Subgroup (R.group i).G)
    simp only [Submodule.mem_bot, Subgroup.mem_bot, ← h₀, hinj.eq_iff]

private theorem zero_rootFlow {ι : Type a} {l : Filter ι} {R : RootData.{a,u,v} ι}
    {A : DescentData R} {b : ℕ → ℕ}
    (hA : IsDescentState l R A)
    (hExp : ∀ i, (R.group i).exp 0 = 1 ∧ Function.Injective (R.group i).exp)
    (hDim : ∀ᶠ i in l, HasLieDimension R i (A.subgroup i) 0)
    (hFactor : ControlledWith l R b (fun i (_ : Unit) t =>
      (List.ofFn fun j => A.factor i j t).prod)) :
    RootFlow l R 0 0 b := by
  refine ⟨fun _ => ⊥, fun _ => 0, fun i t => (List.ofFn fun j => A.factor i j t).prod,
    hFactor, ?_, ?_⟩
  · exact Eventually.of_forall fun i =>
      ⟨trivial_height R i (hExp i).1 (hExp i).2 _, fun _ _ => Subsingleton.elim _ _,
        by simp [(hExp i).1], by simp⟩
  · intro C hC
    filter_upwards [hA.2.2.2.2.2.2.2, hDim] with i hi hdim
    intro t ht
    have htriv := subgroup_eq_bot_of_dimension_zero hdim (hExp i).1
    obtain ⟨hg, heq⟩ := hi.2.2.1 t
    rw [htriv, Subgroup.mem_bot] at hg
    simpa only [hg, smul_zero, (hExp i).1] using heq

/-- Keep the existing controlled factors and append the character correction.
The kernel statement controls its own factors but does not prescribe their number. -/
private theorem advance_kernel {ι : Type a} {l : Filter ι} {R : RootData.{a,u,v} ι}
    {A : DescentData R} {U : ι → ℝ} {b b' : ℕ → ℕ} {m H : ℕ} {ρ K₁ K₂ : ℝ}
    (hA : IsDescentState l R A) (hF : ControlledWith l R b A.factor)
    (hbb' : ∀ j, b j ≤ b' j)
    (h : KernelOutcome l R A U b' m H ρ K₁ K₂) :
    ∃ B : DescentData R, B.factorCount = A.factorCount + 1 ∧
      IsDescentState l R B ∧ StateBounds l R B b' m H ∧
      ∀ᶠ i in l, B.retained i ⊆ A.retained i ∧
        ρ * (A.retained i).card ≤ (B.retained i).card * (1 + Real.sqrt (Real.log (logScale R i))) ∧
        (∃ d, HasLieDimension R i (A.subgroup i) (d + 1) ∧
          HasLieDimension R i (B.subgroup i) d) ∧
        ∃ e ∈ B.retained i, B.center i = SpGapsSpec.gap (R.scale i) (R.positions i) e := by
  obtain ⟨B, χ, r₁, hB, hBounds, ha, _, hPoint⟩ := h
  let a := fun i t => (R.group i).exp (χ i ((R.group i).log (A.g i t)) • r₁ i)
  have hS : ∀ᶠ i in l, 1 ≤ logScale R i :=
    (Real.tendsto_log_atTop.comp hA.1.1).eventually_ge_atTop 1
  have hFactor := appendFactor_control (B := B) hF ha hS
  have hmax : (fun j => max (b j) (b' j)) = b' :=
    funext fun j => max_eq_right (hbb' j)
  rw [hmax] at hFactor
  have heq : ∀ᶠ i in l, ∀ t, B.g i t = (a i t)⁻¹ * A.g i t := by
    filter_upwards [hPoint] with i hi
    rcases hi with ⟨_, _, _, _, _, _, _, _, _, _, heq, _⟩
    exact heq
  refine ⟨appendFactor A B a, rfl, appendFactor_state hA hB hFactor heq,
    ⟨hBounds.1, hFactor, hBounds.2.2⟩, ?_⟩
  filter_upwards [hPoint] with i hi
  rcases hi with ⟨hsub, _, hloss, _, _, _, _, _, _, hdim, _, _, e, _, _, _, he, _⟩
  exact ⟨hsub, hloss, hdim, e.val, e.property, he⟩

/-- Apply the frozen character-descent interface to an already selected
positive-dimensional state. The next factor count is fixed before choosing the family. -/
private theorem descent_step
    (kernel : kernelDescentStatement.{a,u,v})
    (d k m f D H : ℕ) (Δ : ℝ) (b : ℕ → ℕ)
    (hD : 1 ≤ D) (hΔ : 0 < Δ) (hΔ' : Δ ≤ WidthSpec.delta)
    (hb : Monotone b) (hb₀ : 1 ≤ b 0) :
    ∃ (b' : ℕ → ℕ) (m' H' : ℕ), Monotone b' ∧ 1 ≤ b' 0 ∧
    ∀ K : ℝ, 1 ≤ K → ∃ ρ : ℝ, 0 < ρ ∧
      ∀ {ι : Type a} (l : Filter ι) (R : RootData.{a,u,v} ι) (A : DescentData R) (U : ι → ℝ),
        R.dimension = d → R.filtrationDegree = k → A.factorCount = f →
        IsDescentState l R A → StateBounds l R A b m H →
        SpScaleSpec.GramRequirement l D Δ (logScale R) R.primeScale →
        (∀ᶠ i in l,
          SpGapsSpec.IsCharacterTestList D K (R.scale i) (R.primeScale i) (R.radius i) (R.positions i)
            (A.center i) (A.sign i) (U i) (A.retained i) ∧
          ∃ e, HasLieDimension R i (A.subgroup i) (e + 1)) →
        ∃ I : Set ι,
          RootFlow (l ⊓ 𝓟 I) R (b' 0) H' b' ∧
          ∃ B : DescentData R, B.factorCount = f + 1 ∧
            IsDescentState (l ⊓ 𝓟 Iᶜ) R B ∧ StateBounds (l ⊓ 𝓟 Iᶜ) R B b' m' H' ∧
            ∀ᶠ i in l ⊓ 𝓟 Iᶜ, B.retained i ⊆ A.retained i ∧
              ρ * (A.retained i).card ≤
                (B.retained i).card * (1 + Real.sqrt (Real.log (logScale R i))) ∧
              (∃ e, HasLieDimension R i (A.subgroup i) (e + 1) ∧
                HasLieDimension R i (B.subgroup i) e) ∧
              ∃ e ∈ B.retained i, B.center i = SpGapsSpec.gap (R.scale i) (R.positions i) e := by
  obtain ⟨C, hC, hs⟩ := kernel d k m f
  let b₁ := fun j => C j * (1 + b j + SpScaleSpec.a0 D + SpScaleSpec.A1 D + SpScaleSpec.K0 D)
  let b' := fun j => (Finset.range (j + 1)).sup b₁
  have hle (j : ℕ) : b₁ j ≤ b' j :=
    Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_self j))
  have hbb₁ (j : ℕ) : b j ≤ b₁ j := by
    calc
      _ ≤ 1 * (1 + b j + SpScaleSpec.a0 D + SpScaleSpec.A1 D + SpScaleSpec.K0 D) := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ (hC j)
  refine ⟨b', C 0 * (m + 1), C 0 * (1 + H), ?_, (hb₀.trans (hbb₁ 0)).trans (hle 0), ?_⟩
  · intro i j hij
    exact Finset.sup_mono (Finset.range_mono (by omega))
  · intro K hK
    obtain ⟨ρ, K₁, K₂, hρ, _, _, hstep⟩ := hs D Δ b H K hD hΔ hΔ' hb hb₀ hK
    refine ⟨ρ, hρ, ?_⟩
    intro ι l R A U hd hk hf hA hBounds hGram hInput
    obtain ⟨I, hCentral, hKernel⟩ := hstep l R A U hd hk hf hA hBounds hGram hInput
    let l' := l ⊓ 𝓟 Iᶜ
    have hA' : IsDescentState l' R A := by
      rcases hA with ⟨⟨hScale, ⟨Cg, hRoot⟩, bh, hHeight⟩, ⟨⟨bK, hK⟩, bI, hI⟩,
        ⟨m, h, hPoly⟩, ⟨bV, hVal⟩, hFac, hErr, ⟨c, hc, hCenter⟩, hPoint⟩
      refine ⟨⟨hScale.mono_left inf_le_left, ⟨Cg, hRoot.filter_mono inf_le_left⟩, bh,
          hHeight.filter_mono inf_le_left⟩,
        ⟨⟨bK, hK.filter_mono inf_le_left⟩, bI, hI.filter_mono inf_le_left⟩,
        ⟨m, h, hPoly.filter_mono inf_le_left⟩, ⟨bV, hVal.filter_mono inf_le_left⟩, ?_, ?_,
        ⟨c, hc, hCenter.filter_mono inf_le_left⟩, hPoint.filter_mono inf_le_left⟩
      · intro C hC j
        obtain ⟨q, hq⟩ := hFac C hC j
        exact ⟨q, hq.filter_mono inf_le_left⟩
      · intro C hC j
        obtain ⟨q, hq⟩ := hErr C hC j
        exact ⟨q, hq.filter_mono inf_le_left⟩
    obtain ⟨B, hBF, hB, hBB, hPoint⟩ :=
      advance_kernel hA' (controlledWith_mono hBounds.2.1 inf_le_left) hbb₁ hKernel
    refine ⟨I, rootFlow_weaken (hA.1.1.mono_left inf_le_left) (hle 0) le_rfl hle
      (central_rootFlow hCentral), B, hBF.trans (congrArg (· + 1) hf), hB, ?_, hPoint⟩
    have hN : ∀ᶠ i in l', 1 ≤ logScale R i :=
      (Real.tendsto_log_atTop.comp hA'.1.1).eventually_ge_atTop 1
    refine ⟨hBB.1, ?_, ?_, ?_⟩
    · intro C hC j
      filter_upwards [hN, hBB.2.1 C hC j] with i hi h
      exact fun a t ht m => ⟨(h a t ht m).1, (h a t ht m).2.trans (pow_le_pow_right₀ hi (hle j))⟩
    · intro C hC j
      filter_upwards [hN, hBB.2.2.1 C hC j] with i hi h
      exact fun a t ht m => ⟨(h a t ht m).1, (h a t ht m).2.trans (pow_le_pow_right₀ hi (hle j))⟩
    · filter_upwards [hN, hBB.2.2.2] with i hi h
      have hp := pow_le_pow_right₀ hi (hle 0)
      obtain ⟨hstr, ⟨hrat, W, e, Y, he, hheight⟩, hval⟩ := h
      refine ⟨?_, ⟨hrat, W, e, Y, he, ?_⟩, hval.trans hp⟩
      · intro a b c
        obtain ⟨q, heq, hq⟩ := hstr a b c
        exact ⟨q, heq, hq.trans hp⟩
      · intro j m
        obtain ⟨q, heq, hq⟩ := hheight j m
        exact ⟨q, heq, hq.trans hp⟩

private theorem scaleLoss_le {b B S x y : ℝ}
    (hb : 0 < b) (hB : b⁻¹ ≤ B) (hS : 1 < S) (hy : 0 ≤ y)
    (h : b / Real.log S * x ≤ y) :
    x ≤ (B * Real.log S) * y := by
  have hlog : 0 < Real.log S := Real.log_pos hS
  have h' : b * x ≤ Real.log S * y := by
    have h'' : (b * x) / Real.log S ≤ y := by
      simpa only [div_mul_eq_mul_div] using h
    simpa only [mul_comm y] using (div_le_iff₀ hlog).mp h''
  calc
    x ≤ (Real.log S * y) / b :=
      (le_div_iff₀ hb).2 (by simpa only [mul_comm x] using h')
    _ = (b⁻¹ * Real.log S) * y := by rw [div_eq_mul_inv]; ring
    _ ≤ (B * Real.log S) * y :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB hlog.le) hy

private theorem kernelLoss_le {ρ B S x y : ℝ}
    (hρ : 0 < ρ) (hB : ρ⁻¹ ≤ B) (hy : 0 ≤ y)
    (h : ρ * x ≤ y * (1 + Real.sqrt (Real.log S))) :
    x ≤ (B * (1 + Real.sqrt (Real.log S))) * y := by
  calc
    x ≤ (y * (1 + Real.sqrt (Real.log S))) / ρ :=
      (le_div_iff₀ hρ).2 (by simpa only [mul_comm x] using h)
    _ = (ρ⁻¹ * (1 + Real.sqrt (Real.log S))) * y := by rw [div_eq_mul_inv]; ring
    _ ≤ (B * (1 + Real.sqrt (Real.log S))) * y :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (by positivity)) hy

open private dilation_bounds logCoords_inv iteratedDeriv_dilate ambientSubgroupHeight
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpInvariant
open private lowerCentral_eq_bot from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Basis

private theorem selected_bounds {ι : Type a} {l : Filter ι} {R : RootData.{a,u,v} ι}
    {A : DescentData R} {b : ℕ → ℕ} {m H D : ℕ} {K : ℝ} {ε U : ι → ℝ}
    {F : (i : ι) → Finset (SpGapsSpec.Record (R.vertices i))}
    (hR : IsRootScale l R) (hA : StateBounds l R A b m H)
    (hsel : ∀ᶠ i in l,
      SpGapsSpec.IsSelectionScale D K (R.scale i) (R.radius i) (A.center i) (ε i) (U i) ∧
      F i ⊆ A.retained i ∧
      ∀ e ∈ F i, SpGapsSpec.normalizedGap (R.scale i) (R.positions i)
        (A.center i) (ε i) (U i) e ∈ Set.Icc (1 : ℝ) 2) :
    StateBounds l R (selectedData A ε F) (fun j => j + b j) m H := by
  have hS : ∀ᶠ i in l, 3 ≤ logScale R i :=
    (Real.tendsto_log_atTop.comp hR.1).eventually_ge_atTop 3
  refine ⟨hA.1, ?_, ?_, by simpa only [zero_add, selectedData] using hA.2.2.2⟩
  · intro C hC j
    filter_upwards [hS, hA.2.1 C hC j] with i hSi hi a t ht m
    have hS₁ : 1 ≤ logScale R i := by linarith
    exact ⟨(hi a t ht m).1, (hi a t ht m).2.trans (pow_le_pow_right₀ hS₁ (by omega))⟩
  · intro C hC j
    obtain ⟨r, hr, hmove⟩ := dilation_bounds hR hsel hC
    filter_upwards [hS, hsel, hmove, hA.2.2.1 (C + r) (by positivity) j]
      with i hSi hsi hmi hi e t ht m
    let α := dilation R i (A.center i) (ε i) e
    let f := fun x => ChartSpec.logCoords (R.basis i).basis (A.error i e x) m
    obtain ⟨hα, hdist⟩ := hmi e e.property
    have ht' : |t - R.root i| ≤ C * R.radius i := ht
    have hr₀ := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans ht') hC
    have hS₁ : 1 ≤ logScale R i := by linarith
    have old := hi ⟨e, hsi.2.1 e.property⟩
    by_cases he : ε i = A.sign i
    · have hw : t ∈ window R i (C + r) := by
        change |t - R.root i| ≤ (C + r) * R.radius i
        calc
          _ ≤ C * R.radius i := ht'
          _ ≤ (C + r) * R.radius i :=
            mul_le_mul_of_nonneg_right (by linarith) hr₀
      simpa only [selectedData, ite_eq_left he] using
        And.intro (old t hw m).1 ((old t hw m).2.trans (pow_le_pow_right₀ hS₁ (by omega)))
    · have hw : α * t ∈ window R i (C + r) := by
        change |α * t - R.root i| ≤ (C + r) * R.radius i
        calc
          _ = |(α * t - t) + (t - R.root i)| := by ring_nf
          _ ≤ _ := abs_add_le ..
          _ ≤ r * R.radius i + C * R.radius i := add_le_add (hdist t ht) ht'
          _ = _ := by ring
      have hf : ContDiffAt ℝ j f (α * t) ∧ |iteratedDeriv j f (α * t)| ≤ logScale R i ^ b j :=
        old (α * t) hw m
      simp only [selectedData, ite_eq_right he, logCoords_inv]
      change ContDiffAt ℝ j (fun x => -f (α * x)) t ∧
        |iteratedDeriv j (fun x => -f (α * x)) t| ≤ logScale R i ^ (j + b j)
      refine ⟨(hf.1.comp t (contDiffAt_const.mul contDiffAt_id)).neg, ?_⟩
      rw [iteratedDeriv_fun_neg, abs_neg, iteratedDeriv_dilate, abs_mul, abs_pow, pow_add]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hα.trans hSi) _) hf.2
        (abs_nonneg _) (by positivity)

private theorem state_filter {ι : Type a} {l l' : Filter ι} {R : RootData.{a,u,v} ι}
    {A : DescentData R} (hle : l' ≤ l) (hA : IsDescentState l R A) : IsDescentState l' R A := by
  rcases hA with ⟨⟨hScale, ⟨Cg, hRoot⟩, bh, hHeight⟩, ⟨⟨bK, hK⟩, bI, hI⟩,
    ⟨m, h, hPoly⟩, ⟨bV, hVal⟩, hFac, hErr, ⟨c, hc, hCenter⟩, hPoint⟩
  refine ⟨⟨hScale.mono_left hle, ⟨Cg, hRoot.filter_mono hle⟩, bh, hHeight.filter_mono hle⟩,
    ⟨⟨bK, hK.filter_mono hle⟩, bI, hI.filter_mono hle⟩, ⟨m, h, hPoly.filter_mono hle⟩,
    ⟨bV, hVal.filter_mono hle⟩, ?_, ?_, ⟨c, hc, hCenter.filter_mono hle⟩, hPoint.filter_mono hle⟩
  · intro C hC j
    obtain ⟨q, hq⟩ := hFac C hC j
    exact ⟨q, hq.filter_mono hle⟩
  · intro C hC j
    obtain ⟨q, hq⟩ := hErr C hC j
    exact ⟨q, hq.filter_mono hle⟩

private theorem bounds_filter {ι : Type a} {l l' : Filter ι} {R : RootData.{a,u,v} ι}
    {A : DescentData R} {b : ℕ → ℕ} {m H : ℕ} (hle : l' ≤ l)
    (h : StateBounds l R A b m H) : StateBounds l' R A b m H :=
  ⟨h.1.filter_mono hle, controlledWith_mono h.2.1 hle,
    controlledWith_mono h.2.2.1 hle, h.2.2.2.filter_mono hle⟩

private theorem ambient_laws {ι : Type a} (R : RootData.{a,u,v} ι) (i : ι) :
    (R.group i).exp 0 = 1 ∧ Function.Injective (R.group i).exp ∧
      (R.group i).lowerCentral (R.filtrationDegree + 1) = ⊥ ∧
      (∀ x, (R.group i).exp ((R.group i).log x) = x) ∧ (R.group i).log 1 = 0 := by
  let N := R.group i
  have hd := Bch.diffeomorphism N
  have h0 : N.exp 0 = 1 := (ExpDerivative.exponential N).1.1
  obtain ⟨L, _⟩ := Bch.logarithmFiltration N R.filtrationDegree (R.model i).toFilteredLieGroup
  exact ⟨h0, hd.1.injective, lowerCentral_eq_bot L, hd.2.1, by exact h0 ▸ hd.1 0⟩

private def recordMass {ι : Type a} (R : RootData.{a,u,v} ι) (i : ι) : ℝ :=
  (R.vertices i : ℝ) * (SpGapsSpec.primeCount (R.primeScale i) : ℝ)^2

private theorem bounded_descent
    (kernel : kernelDescentStatement.{a,u,v})
    (budget : SpSelectSpec.descentBudgetStatement)
    (scale : SpSelectSpec.selectScaleStatement.{a})
    (D d k : ℕ) (Δ : ℝ) (hD : 1 ≤ D) (hΔ : 0 < Δ)
    (hΔ' : Δ ≤ WidthSpec.delta) (q : ℕ) :
    ∀ (s f m H : ℕ) (b : ℕ → ℕ), s + q ≤ D → Monotone b → 1 ≤ b 0 →
    ∃ (G V : ℕ) (L : ℕ → ℕ), ∀ Cg : ℝ, 1 ≤ Cg → ∃ B₀ : ℝ, 1 ≤ B₀ ∧
      ∀ (B : ℝ), B₀ ≤ B →
      ∀ {ι : Type a} (l : Filter ι) (R : RootData.{a,u,v} ι) (A : DescentData R),
        R.dimension = d → R.filtrationDegree = k → A.factorCount = f →
        IsDescentState l R A → StateBounds l R A b m H →
        SpScaleSpec.GramRequirement l D Δ (logScale R) R.primeScale →
        (∀ᶠ i in l, SpGapsSpec.IsRetainedList Cg (R.scale i) (R.primeScale i)
          (R.radius i) (R.positions i) (R.records i)) →
        (∀ᶠ i in l, (∃ e ≤ q, HasLieDimension R i (A.subgroup i) e) ∧
          |A.center i| ≤ Cg * R.radius i ∧
          remainingMass B (logScale R i) (recordMass R i) s s ≤ ((A.retained i).card : ℝ)) →
        RootFlow l R G V L := by
  classical
  induction q with
  | zero =>
    intro s f m H b hs hb hb₀
    obtain ⟨bL, hprod⟩ := controlled_factor_product Chart.multiplication k d f b hb hb₀
    refine ⟨0, 0, bL, fun _ _ => ⟨1, le_rfl, ?_⟩⟩
    intro B _ ι l R A hd hk hf hA hBounds _ _ hcurrent
    have hGeom i : (R.group i).lowerCentral (k + 1) = ⊥ ∧
        (∀ x, (R.group i).exp ((R.group i).log x) = x) ∧ (R.group i).log 1 = 0 := by
      simpa only [hk] using (ambient_laws R i).2.2
    apply zero_rootFlow hA (fun i => ⟨(ambient_laws R i).1, (ambient_laws R i).2.1⟩)
    · filter_upwards [hcurrent] with i hi
      obtain ⟨e, he, hdim⟩ := hi.1
      rwa [Nat.eq_zero_of_le_zero he] at hdim
    · exact hprod A hd hf hA.1.1 hGeom (hBounds.2.2.2.mono fun _ h => h.1) hBounds.2.1
  | succ q ih =>
    intro s f m H b hs hb hb₀
    obtain ⟨bL, hprod⟩ := controlled_factor_product Chart.multiplication k d f b hb hb₀
    let bs := fun j => j + b j
    have hbs : Monotone bs := fun x y hxy => Nat.add_le_add hxy (hb hxy)
    obtain ⟨b', m', H', hb', hb'₀, hstep⟩ :=
      descent_step kernel d k m f D H Δ bs hD hΔ hΔ' hbs (by simpa [bs] using hb₀)
    obtain ⟨G₁, V₁, L₁, hnext⟩ :=
      ih (s + 1) (f + 1) m' H' b' (by omega) hb' hb'₀
    let G := max (b' 0) G₁
    let V := max H' V₁
    let L := fun j => max (bL j) (max (b' j) (L₁ j))
    refine ⟨G, V, L, ?_⟩
    intro Cg hCg
    obtain ⟨K, c, hK, hc, hselect⟩ := select_records.{a,u,v} scale hD hΔ hΔ' hCg
      (zero_le_one.trans hCg)
    obtain ⟨ρ, hρ, hstep⟩ := hstep K hK
    obtain ⟨B₁, hB₁, hnext⟩ := hnext Cg hCg
    let B₀ := max B₁ (max c⁻¹ ρ⁻¹)
    have hB₀ : 1 ≤ B₀ := hB₁.trans (le_max_left ..)
    refine ⟨B₀, hB₀, ?_⟩
    intro B hB ι l R A hd hk hf hA hBounds hGram hList hcurrent
    have hB' : 1 ≤ B := hB₀.trans hB
    have hcB : c⁻¹ ≤ B := (le_max_left c⁻¹ ρ⁻¹).trans ((le_max_right B₁ _).trans hB)
    have hρB : ρ⁻¹ ≤ B := (le_max_right c⁻¹ ρ⁻¹).trans ((le_max_right B₁ _).trans hB)
    let Z : Set ι := {i | HasLieDimension R i (A.subgroup i) 0}
    let lZ := l ⊓ 𝓟 Z
    let lp := l ⊓ 𝓟 Zᶜ
    have hZle : lZ ≤ l := inf_le_left
    have hple : lp ≤ l := inf_le_left
    have hDimZ : ∀ᶠ i in lZ, HasLieDimension R i (A.subgroup i) 0 :=
      (Filter.eventually_inf_principal).2 (Eventually.of_forall fun _ h => h)
    have hGeom i : (R.group i).lowerCentral (k + 1) = ⊥ ∧
        (∀ x, (R.group i).exp ((R.group i).log x) = x) ∧ (R.group i).log 1 = 0 := by
      simpa only [hk] using (ambient_laws R i).2.2
    have hAZ := state_filter hZle hA
    have hBZ := bounds_filter hZle hBounds
    have hz := zero_rootFlow hAZ (fun i => ⟨(ambient_laws R i).1, (ambient_laws R i).2.1⟩)
      hDimZ (hprod A hd hf hAZ.1.1 hGeom (hBZ.2.2.2.mono fun _ h => h.1) hBZ.2.1)
    apply rootFlow_split (I := Z)
    · exact rootFlow_weaken hAZ.1.1 (by dsimp [G]; omega) (by dsimp [V]; omega)
        (fun j => le_max_left ..) hz
    have hAp := state_filter hple hA
    have hBp := bounds_filter hple hBounds
    have hCp := hcurrent.filter_mono hple
    have hLp := hList.filter_mono hple
    have hGp := Asymptotics.IsLittleO.mono hGram hple
    have hpos : ∀ᶠ i in lp, ∃ e, HasLieDimension R i (A.subgroup i) (e + 1) := by
      have hNot : ∀ᶠ i in lp, i ∈ Zᶜ :=
        (Filter.eventually_inf_principal).2 (Eventually.of_forall fun _ h => h)
      filter_upwards [hCp, hNot] with i hi hn
      obtain ⟨e, _, he⟩ := hi.1
      cases e with
      | zero => exact (hn he).elim
      | succ e => exact ⟨e, he⟩
    have hThreshold := remainingMass_threshold budget R hAp.1.1 hD hB'
    have hInputs : ∀ᶠ x in lp, A.retained x ⊆ R.records x ∧
        SpGapsSpec.densityThreshold D (R.scale x) (R.primeScale x) (R.vertices x) ≤
          ((A.retained x).card : ℝ) ∧ |A.center x| ≤ Cg * R.radius x := by
      filter_upwards [hAp.2.2.2.2.2.2.2, hThreshold, hCp] with i hstate hthr hi
      exact ⟨hstate.2.1, (hthr s s (by omega) (by omega)).trans hi.2.2, hi.2.1⟩
    obtain ⟨ε, U, F, hSel⟩ := hselect A hAp.1.1 hGp hLp hInputs
    have hSel' := hSel.mono fun i h => And.intro h.2.1
      (And.intro h.2.2.1 (fun e he => (h.2.2.2.1 e he).2))
    let A₁ := selectedData A ε F
    have hA₁ : IsDescentState lp R A₁ := (SpInvariant.select lp R A D ε U F hAp ⟨K, hSel'⟩).1
    have hBsel : StateBounds lp R A₁ bs m H := selected_bounds hAp.1 hBp hSel'
    have hS : ∀ᶠ i in lp, 1 < logScale R i :=
      (Real.tendsto_log_atTop.comp hAp.1.1).eventually_gt_atTop 1
    have hMass₁ : ∀ᶠ i in lp, remainingMass B (logScale R i) (recordMass R i) (s + 1) s ≤
        ((F i).card : ℝ) := by
      filter_upwards [hS, hSel, hCp] with i hsi hsel hi
      exact remainingMass_scale hB' hsi hi.2.2 (scaleLoss_le hc hcB hsi (by positivity) hsel.2.2.2.2)
    have hTest : ∀ᶠ i in lp,
        SpGapsSpec.IsCharacterTestList D K (R.scale i) (R.primeScale i) (R.radius i) (R.positions i)
          (A₁.center i) (A₁.sign i) (U i) (A₁.retained i) ∧
        ∃ e, HasLieDimension R i (A₁.subgroup i) (e + 1) := by
      filter_upwards [hSel, hMass₁, hThreshold, hpos] with i hi hm hthr hp
      exact ⟨⟨hi.1, hi.2.1, (hthr (s + 1) s (by omega) (by omega)).trans hm,
        fun e he => (hi.2.2.2.1 e he).2⟩, hp⟩
    obtain ⟨I, hcentral, A₂, hf₂, hA₂, hB₂, hPoint⟩ :=
      hstep lp R A₁ U hd hk hf hA₁ hBsel hGp hTest
    apply rootFlow_split (I := I)
    · exact rootFlow_weaken (hAp.1.1.mono_left inf_le_left) (le_max_left ..)
        (le_max_left ..) (fun j => (le_max_left ..).trans (le_max_right ..)) hcentral
    let l₂ := lp ⊓ 𝓟 Iᶜ
    have hle₂ : l₂ ≤ lp := inf_le_left
    have hcur₂ : ∀ᶠ i in l₂, (∃ e ≤ q, HasLieDimension R i (A₂.subgroup i) e) ∧
        |A₂.center i| ≤ Cg * R.radius i ∧
        remainingMass B (logScale R i) (recordMass R i) (s + 1) (s + 1) ≤
          ((A₂.retained i).card : ℝ) := by
      filter_upwards [hPoint, hCp.filter_mono hle₂, hMass₁.filter_mono hle₂, hLp.filter_mono hle₂,
        hA₂.2.2.2.2.2.2.2] with i hp hc hm hl hst
      obtain ⟨_, hloss, ⟨e, he, he₂⟩, ref, href, hcenter⟩ := hp
      obtain ⟨e₀, he₀, hd₀⟩ := hc.1
      have heq := lieDimension_unique he hd₀ (ambient_laws R i).2.1
      refine ⟨⟨e, by omega, he₂⟩, ?_, remainingMass_kernel hB' hm
        (kernelLoss_le hρ hρB (by positivity) hloss)⟩
      rw [hcenter]
      exact hl.2.2.2.2.2.2.2.2.2.2 ref (hst.2.1 href)
    have hend := hnext B ((le_max_left ..).trans hB) l₂ R A₂ hd hk hf₂ hA₂ hB₂
      (Asymptotics.IsLittleO.mono hGp hle₂) (hLp.filter_mono hle₂) hcur₂
    exact rootFlow_weaken hA₂.1.1 (le_max_right ..) (le_max_right ..)
      (fun j => (le_max_right ..).trans (le_max_right ..)) hend

theorem rootFlow_conditional.{i,u',v'}
    (kernel : kernelDescentStatement.{i,u',v'})
    (budget : SpSelectSpec.descentBudgetStatement)
    (scale : SpSelectSpec.selectScaleStatement.{i}) :
    rootFlowStatement.{i,u',v'} := by
  intro D d k m H Δ b hD hdD hΔ hΔ' hb hb₀
  obtain ⟨G, V, L, hrun⟩ :=
    bounded_descent kernel budget scale D d k Δ hD hΔ hΔ' d 0 0 m H b
      (by omega) hb hb₀
  refine ⟨G, V, L, ?_⟩
  intro Cg hCg
  obtain ⟨B, hB, hrun⟩ := hrun Cg hCg
  intro ι l R E η hd hk hN hGram hRoot hPoly hError hHeight hId
  let A := initialData R E η
  have hR : IsRootScale l R :=
    ⟨hN, ⟨Cg, hRoot.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩⟩,
      b 0, hHeight.mono fun _ h => h.1⟩
  have hA : IsDescentState l R A :=
    SpInvariant.initialize l R E η hR ⟨m, H, hPoly⟩ ⟨b 0, hHeight.mono fun _ h => h.2⟩
      (fun C hC j => ⟨b j, hError C hC j⟩) hId
  have hLog : ∀ᶠ i in l, 1 ≤ logScale R i :=
    (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop 1
  have hBounds : StateBounds l R A b m H := by
    refine ⟨hPoly, ?_, hError, ?_⟩
    · intro C hC j
      exact Eventually.of_forall fun i e => Fin.elim0 e
    · filter_upwards [hLog, hHeight] with i hi h
      have hTop := ambientSubgroupHeight (R.basis i)
      obtain ⟨h1, W, e, Y, he, hY⟩ := hTop
      refine ⟨h.1, ⟨h1, W, e, Y, he, ?_⟩, h.2⟩
      intro j z
      obtain ⟨r, hr, hbnd⟩ := hY j z
      exact ⟨r, hr, hbnd.trans (one_le_pow₀ hi)⟩
  apply hrun B le_rfl l R A hd hk rfl hA hBounds hGram (hRoot.mono fun _ h => h.1)
  filter_upwards [hRoot] with i hi
  refine ⟨⟨d, le_rfl, ?_⟩, ?_, ?_⟩
  · refine ⟨⊤, ?_, ?_⟩
    · ext x
      constructor
      · intro _
        exact ⟨(R.group i).log x, by simp, (Bch.diffeomorphism (R.group i)).2.1 x⟩
      · intro _
        exact Subgroup.mem_top _
    · change Module.finrank ℝ (⊤ : Submodule ℝ (R.group i).Algebra) = d
      rw [finrank_top]
      simpa [hd] using Module.finrank_eq_card_basis (R.basis i).basis
  · have hr := hi.1.2.2.2.2.1
    simpa [A, initialData] using mul_nonneg (zero_le_one.trans hCg) (zero_le_one.trans hr)
  · simpa [A, initialData, remainingMass, recordMass, mul_assoc] using hi.2.2.2

private theorem bandPrimes_eq (T : ℝ) : SpRecordsSpec.bandPrimes T = SpGapsSpec.primeBand T := by
  classical
  ext p
  simp only [SpRecordsSpec.bandPrimes, GridDSpec.PrimeInBand, SpGapsSpec.primeBand,
    LocalUniformity.primesUpTo, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨_, hp, hT, hpT⟩
    exact ⟨⟨⟨hp.pos, Nat.le_floor hpT.le⟩, hp⟩, hT, hpT⟩
  · rintro ⟨⟨_, hp⟩, hT, hpT⟩
    exact ⟨(Nat.lt_ceil).2 hpT, hp, hT, hpT⟩

private theorem primeCount_eq (T : ℝ) : SpRecordsSpec.primeCount T = SpGapsSpec.primeCount T :=
  congrArg Finset.card (bandPrimes_eq T)

open private fixed_le_pow ball_root_mem separated_occupancy adapted_const
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Transport
open private logPolynomial_spec coeffHeight_le polynomialOf_eq from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Coef

private theorem height_mono {x Q Q' : ℝ} (h : RationalEntryHeightAtMost x Q) (hQ : Q ≤ Q') :
    RationalEntryHeightAtMost x Q' :=
  let ⟨a, ha, hb⟩ := h
  ⟨a, ha, hb.trans hQ⟩

private theorem height_le_abs_bound {x Q : ℝ} (h : RationalEntryHeightAtMost x Q) : |x| ≤ Q := by
  obtain ⟨r, rfl, hr⟩ := h
  exact (rat_abs_le_height r).trans hr

private theorem basis_coeffs {d : ℕ} {A : Type u} [AddCommGroup A] [Module ℝ A]
    (B b : Module.Basis (Fin d) ℝ A) (x : A) (i : Fin d) :
    B.repr x i = ∑ j, b.repr x j * B.repr (b j) i := by
  conv_lhs => rw [← b.sum_repr x]
  simp only [map_sum, Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply, smul_eq_mul]

private theorem basis_change_bound {d : ℕ} {A : Type u} [AddCommGroup A] [Module ℝ A]
    (B b : Module.Basis (Fin d) ℝ A) {Q P : ℝ}
    (hP : 0 ≤ P) (h : ∀ j i, |B.repr (b j) i| ≤ Q)
    {x : A} (hx : ∀ j, |b.repr x j| ≤ P) (i : Fin d) :
    |B.repr x i| ≤ (d : ℝ) * (P * Q) := by
  rw [basis_coeffs B b x i]
  calc
    _ ≤ ∑ j, |b.repr x j * B.repr (b j) i| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _ : Fin d, P * Q := Finset.sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul (hx j) (h j i) (abs_nonneg _) hP
    _ = _ := by simp

private theorem basis_change_height {d : ℕ} {A : Type u} [AddCommGroup A] [Module ℝ A]
    (B b : Module.Basis (Fin d) ℝ A) {M : ℕ} (hM : 1 ≤ M)
    (h : ∀ j i, RationalEntryHeightAtMost (B.repr (b j) i) M)
    {x : A} (hx : ∀ j, RationalEntryHeightAtMost (b.repr x j) M) (i : Fin d) :
    RationalEntryHeightAtMost (B.repr x i) (RationalOpsSpec.sumBound d (M * M)) := by
  choose a ha hab using hx
  choose c hc hcb using fun j => h j i
  refine ⟨∑ j, a j * c j, ?_, ?_⟩
  · simp [basis_coeffs B b x i, ha, hc]
  · have hb : RationalOpsSpec.Bounded (M * M) (fun j => a j * c j) := fun j =>
      ((RationalOps.arithmetic (a j) (c j)).1).trans (Nat.mul_le_mul
        (by exact_mod_cast hab j) (by exact_mod_cast hcb j))
    have hsum := (RationalOps.sumProduct _ _ (Nat.mul_le_mul hM hM) hb).1
    change (RationalOpsSpec.height _ : ℝ) ≤ _
    exact_mod_cast (by simpa using hsum : _ ≤ RationalOpsSpec.sumBound d (M * M))

private theorem changed_grids {N : NilpotentLieGroup.{u,v}} {d M outer inner : ℕ}
    (a b : Module.Basis (Fin d) ℝ N.Algebra) (Γ : Subgroup N.G)
    (hM : 1 ≤ M) (hc : GridsSpec.BoundedChange a b M)
    (hi : inner ≤ M) (ho : outer ≤ M) (hg : GridsSpec.HasLogarithmicGrids a Γ outer inner) :
    ∃ inner' outer' : ℕ, inner' ≤ GridsSpec.budget d M 1 ∧ outer' ≤ GridsSpec.budget d M 1 ∧
      GridsSpec.HasLogarithmicGrids b Γ outer' inner' := by
  let L := b.equivFun.symm.trans a.equivFun
  have he (B : Module.Basis (Fin d) ℝ N.Algebra) (j : Fin d) :
      B.equivFun.symm (Pi.single j 1) = B j := by
    apply B.equivFun.injective
    rw [B.equivFun.apply_symm_apply]
    ext k
    simp [Pi.single_apply, eq_comm]
  have hL i j : RationalEntryHeightAtMost (L (Pi.single j 1) i) M := by
    simpa [L, he, Module.Basis.equivFun_apply] using hc.1 j i
  have hJ i j : RationalEntryHeightAtMost (L.symm (Pi.single j 1) i) M := by
    simpa [L, he, Module.Basis.equivFun_apply] using hc.2 j i
  obtain ⟨q, r, hq, hr, hgr⟩ := GridsInducedCoordinates.logarithmicGrids_comap
    a b Γ (MonoidHom.id _) L.toLinearMap L.symm.toLinearMap L.left_inv hM le_rfl hi ho hL hJ
    (fun x => by simp [GridsInducedCoordinatesSpec.expCoords, L]) hg
  exact ⟨q, r, hq, hr, by simpa using hgr⟩

private theorem power_ceil_budget (d c p : ℕ) :
    ∃ A : ℕ, ∀ S : ℝ, 2 ≤ S → 1 ≤ p →
      let M := ⌈S ^ p⌉₊
      (M : ℝ) ≤ S ^ A ∧ (GridsSpec.budget d M c : ℝ) ≤ S ^ A := by
  obtain ⟨a, ha⟩ := Grids.budget.2.1 d c
  refine ⟨(p + 2) * (a + 1), ?_⟩
  intro S hS hp M
  have h1 : 1 ≤ S := by linarith
  have hp1 := one_le_pow₀ h1 (n := p)
  have hM : 1 ≤ M := Nat.one_le_ceil_iff.mpr (by positivity)
  have hceil : (M : ℝ) ≤ S ^ p + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hMQ : 2 * (M : ℝ) ≤ S ^ (p + 2) := by
    rw [pow_add]
    have hs2 : 4 ≤ S ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hs2 (show 0 ≤ S ^ p by positivity)]
  have hsmall : (M : ℝ) ≤ S ^ (p + 2) := by linarith
  have hbig : (GridsSpec.budget d M c : ℝ) ≤ S ^ ((p + 2) * a) := by
    rw [pow_mul]
    exact (by exact_mod_cast ha M hM : _ ≤ (2 * (M : ℝ)) ^ a).trans
      (pow_le_pow_left₀ (by positivity) hMQ a)
  exact ⟨hsmall.trans (pow_le_pow_right₀ h1 (Nat.le_mul_of_pos_right _ (by omega))),
    hbig.trans (pow_le_pow_right₀ h1 (Nat.mul_le_mul_left _ (Nat.le_succ _)))⟩

private theorem comparison_lattice_model (k d Cm : ℕ) :
    ∃ Bpow : ℕ, 1 ≤ Bpow ∧ ∀ {N : NilpotentLieGroup.{u,v}} (X : FilteredNilmanifold N k)
      (Γ : Subgroup N.G) (b : Module.Basis (Fin d) ℝ N.Algebra) (S : ℝ),
      2 ≤ S → GridDSpec.ControlledModel X Γ b (S ^ Cm) →
      ∃ (Y : FilteredNilmanifold N k) (A : AdaptedIntegralBasis Y d) (O : AdaptedIntegralBasis X d),
        Y.lattice = Γ ∧
        A.structureConstantsHeightAtMost (S ^ Bpow) ∧
        O.structureConstantsHeightAtMost (S ^ Bpow) ∧
        (∀ i j, RationalEntryHeightAtMost (b.repr (A.basis i) j) (S ^ Bpow)) ∧
        (∀ i j, RationalEntryHeightAtMost (A.basis.repr (b i) j) (S ^ Bpow)) ∧
        (∀ i j, RationalEntryHeightAtMost (O.basis.repr (A.basis i) j) (S ^ Bpow)) := by
  obtain ⟨C, hC⟩ := Grids.adaptedBasisFromGrids.{u,v} k k
  obtain ⟨p₀, hp₀⟩ := power_ceil_budget d 1 (max 1 Cm)
  obtain ⟨p₁, hp₁⟩ := power_ceil_budget d C (max 1 (max p₀ Cm))
  let P := max 1 (max p₁ Cm)
  have hP : 1 ≤ P := le_max_left ..
  obtain ⟨a, ha⟩ := fixed_le_pow (max 1 d)
  refine ⟨P + a + (2 * P) * d, by omega, ?_⟩
  intro N X Γ b S hS hmodel
  have hS₁ : 1 ≤ S := by linarith
  obtain ⟨O, hOb, hbO, hO⟩ := hmodel.2.2.2.2.2.1
  obtain ⟨outer, inner, ho, hi, hgrid⟩ := hmodel.2.2.2.2.2.2.2.1
  obtain ⟨L, _⟩ := Bch.logarithmFiltration N k X.toFilteredLieGroup
  have hl := lowerCentral_eq_bot L
  let M := ⌈S ^ max 1 Cm⌉₊
  have hM : 1 ≤ M := Nat.one_le_ceil_iff.mpr (by positivity)
  have hmS : S ^ Cm ≤ (M : ℝ) :=
    (pow_le_pow_right₀ hS₁ (le_max_right ..)).trans (Nat.le_ceil _)
  obtain ⟨inner', outer', hi', ho', hg'⟩ := changed_grids b O.basis Γ hM
    ⟨fun i j => height_mono (hOb i j) hmS, fun i j => height_mono (hbO i j) hmS⟩
    (by exact_mod_cast hi.trans hmS) (by exact_mod_cast ho.trans hmS) hgrid
  have hp₀' := (hp₀ S hS (le_max_left ..)).2
  let M' := ⌈S ^ max 1 (max p₀ Cm)⌉₊
  have hM' : 1 ≤ M' := Nat.one_le_ceil_iff.mpr (by positivity)
  have hM₀ : S ^ p₀ ≤ (M' : ℝ) :=
    (pow_le_pow_right₀ hS₁ (by omega)).trans (Nat.le_ceil _)
  have hMC : S ^ Cm ≤ (M' : ℝ) :=
    (pow_le_pow_right₀ hS₁ (by omega)).trans (Nat.le_ceil _)
  have hiM : inner' ≤ M' := by
    have h : (inner' : ℝ) ≤ (GridsSpec.budget d M 1 : ℝ) := by exact_mod_cast hi'
    exact_mod_cast h.trans (hp₀'.trans hM₀)
  have hoM : outer' ≤ M' := by
    have h : (outer' : ℝ) ≤ (GridsSpec.budget d M 1 : ℝ) := by exact_mod_cast ho'
    exact_mod_cast h.trans (hp₀'.trans hM₀)
  obtain ⟨Y, A, hY, _, _, H, hA⟩ := hC N d M' X.toFilteredLieGroup Γ O.basis hl hM'
    (fun i j l => height_mono (hO i j l) hMC)
    (GridsInducedCoordinates.adaptedIntegralBasis_isAdaptedFlag O) inner' outer' hiM hoM hg'
  let Q := GridsSpec.budget d M' C
  have hQ : (Q : ℝ) ≤ S ^ P := (hp₁ S hS (le_max_left ..)).2.trans
    (pow_le_pow_right₀ hS₁ (by dsimp [P]; omega))
  have hCm : S ^ Cm ≤ S ^ P := pow_le_pow_right₀ hS₁ (by dsimp [P]; omega)
  have hbound : S ^ P ≤ S ^ (P + a + (2 * P) * d) :=
    pow_le_pow_right₀ hS₁ (by omega)
  -- Use a common integer height for the two rational basis changes.
  let M₀ := max Q (Nat.floor (S ^ Cm))
  have hM₀' : 1 ≤ M₀ := by
    apply (show 1 ≤ Nat.floor (S ^ Cm) from Nat.le_floor (by simpa using one_le_pow₀ hS₁ (n := Cm))).trans
    exact le_max_right ..
  have hM₀P : (M₀ : ℝ) ≤ S ^ P := by
    rw [Nat.cast_max]
    exact max_le hQ ((Nat.floor_le (by positivity)).trans hCm)
  have rat_old {x : ℝ} (hx : RationalEntryHeightAtMost x (S ^ Cm)) :
      RationalEntryHeightAtMost x M₀ := by
    obtain ⟨r, hr, hh⟩ := hx
    exact ⟨r, hr, by exact_mod_cast (Nat.le_floor hh).trans (le_max_right Q _)⟩
  have rat_new {x : ℝ} (hx : RationalEntryHeightAtMost x Q) :
      RationalEntryHeightAtMost x M₀ := height_mono hx (by exact_mod_cast le_max_left Q _)
  have hsum : (RationalOpsSpec.sumBound d (M₀ * M₀) : ℝ) ≤ S ^ (P + a + (2 * P) * d) := by
    unfold RationalOpsSpec.sumBound
    push_cast
    have hm2 : (M₀ : ℝ) * (M₀ : ℝ) ≤ S ^ (2 * P) := by
      rw [two_mul, pow_add]
      exact mul_le_mul hM₀P hM₀P (by positivity) (by positivity)
    rw [pow_add, pow_add, pow_mul S (2 * P)]
    have hda : (max 1 (d : ℝ)) ≤ S ^ P * S ^ a :=
      (ha S hS).trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hS₁))
    exact mul_le_mul hda (pow_le_pow_left₀ (by positivity) hm2 _) (by positivity) (by positivity)
  refine ⟨Y, A, O, hY, fun i j l => height_mono (hA i j l) (hQ.trans hbound),
    fun i j l => height_mono (hO i j l) (hCm.trans hbound), ?_, ?_,
    fun i j => height_mono (H.1 i j) (hQ.trans hbound)⟩
  · intro i j
    exact height_mono (basis_change_height b O.basis hM₀'
      (fun i j => rat_old (hOb i j)) (fun l => rat_new (H.1 i l)) j) hsum
  · intro i j
    exact height_mono (basis_change_height A.basis O.basis hM₀'
      (fun i j => rat_new (H.2 i j)) (fun l => rat_old (hbO i l)) j) hsum

private theorem internal_vertices {V : Type w} {E : Type z} [Fintype E]
    {I : Incidence V E} {retained : Finset E} {B : Finset V} {e : E}
    (he : e ∈ SpBallSpec.internalRecords I retained B) :
    I.src e ∈ B ∧ I.dst e ∈ B := by
  classical
  exact (Finset.mem_filter.mp (Finset.mem_inter.mp he).2).2

private theorem relabel_records {V : Type w} {E : Type z} [Fintype E]
    (I : Incidence V E) (retained : Finset E) (B : Finset V) :
    ∃ (Q : Finset (SpGapsSpec.Record B.card))
      (rep : Q → ↥(SpBallSpec.internalRecords I retained B)),
      Q.card = SpBallSpec.distinctInternalCount I retained B ∧
      ∀ e : Q, SpBallSpec.recordKey I (rep e) =
        ((B.equivFin.symm e.val.1 : V), (B.equivFin.symm e.val.2.1 : V), e.val.2.2) := by
  classical
  let J := SpBallSpec.internalRecords I retained B
  let encode (e : J) : SpGapsSpec.Record B.card :=
    (B.equivFin ⟨I.src e, (internal_vertices e.property).1⟩,
     B.equivFin ⟨I.dst e, (internal_vertices e.property).2⟩, I.p e, I.q e)
  let decode (e : SpGapsSpec.Record B.card) : V × V × ℕ × ℕ :=
    ((B.equivFin.symm e.1 : V), (B.equivFin.symm e.2.1 : V), e.2.2)
  let Q := J.attach.image encode
  have hdecode : ∀ e : J, decode (encode e) = SpBallSpec.recordKey I e := by
    intro e
    simp [decode, encode, SpBallSpec.recordKey]
  have hDecInj : Function.Injective decode := by
    rintro ⟨a, b, p, q⟩ ⟨x, y, s, t⟩ h
    simp only [decode, Prod.mk.injEq] at h ⊢
    exact ⟨B.equivFin.symm.injective (Subtype.ext h.1),
      B.equivFin.symm.injective (Subtype.ext h.2.1), h.2.2⟩
  have hImage : Q.image decode = J.image (SpBallSpec.recordKey I) := by
    ext e
    constructor
    · intro he
      obtain ⟨f, hf, he'⟩ := Finset.mem_image.mp he
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hf
      exact Finset.mem_image.mpr ⟨x, x.property, (hdecode x).symm.trans he'⟩
    · intro he
      obtain ⟨x, hx, he'⟩ := Finset.mem_image.mp he
      let e : J := ⟨x, hx⟩
      exact Finset.mem_image.mpr ⟨encode e, Finset.mem_image.mpr ⟨e, Finset.mem_attach _ _, rfl⟩,
        (hdecode e).trans he'⟩
  have hrep (e : Q) : ∃ x : J, encode x = e := by
    obtain ⟨x, _, h⟩ := Finset.mem_image.mp e.property
    exact ⟨x, h⟩
  choose rep hrep using hrep
  refine ⟨Q, rep, ?_, ?_⟩
  · unfold SpBallSpec.distinctInternalCount
    rw [← hImage, Finset.card_image_of_injective _ hDecInj]
  · intro e
    rw [← hdecode, hrep]

private theorem relabel_occupancy {V : Type w} (B : Finset V) (z : V → ℝ) (x : ℝ) :
    SpGapsSpec.unitOccupancy (fun j => z (B.equivFin.symm j)) x =
      (B.filter fun v => x ≤ z v ∧ z v ≤ x + 1).card := by
  classical
  unfold SpGapsSpec.unitOccupancy
  refine Finset.card_bij' (fun j _ => (B.equivFin.symm j : V))
    (fun v hv => B.equivFin ⟨v, (Finset.mem_filter.mp hv).1⟩) ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_filter.mpr ⟨(B.equivFin.symm j).property, (Finset.mem_filter.mp hj).2⟩
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
    exact (Finset.mem_filter.mp hv).2
  · simp
  · simp

private theorem retained_transport {L : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {X : FilteredNilmanifold L k} {V : Type w} {E : Type z} [Fintype V] [Fintype E]
    {C : PositionBounds} (G : ComparisonGraph X d V E C) (retained : Finset E) (root : V)
    (r : ℕ) {K Cball : ℝ} (hK : 1 ≤ K) (hCball : 0 < Cball) (hr : 1 ≤ r)
    (hrS : (r : ℝ) ≤ Cball * Real.log (TransportSpec.scale G))
    (hN : 1 < TransportSpec.scale G) (R : V → ℝ)
    (hR : ∀ x ∈ SpBallSpec.ball G.incidence retained root r, K⁻¹ ≤ R x ∧ R x ≤ K)
    (hOcc : ∀ x : ℝ, let B := SpBallSpec.ball G.incidence retained root r
      let z := fun a => TransportSpec.position G root / R a
      ((B.filter (fun a => x ≤ z a ∧ z a ≤ x + 1)).card : ℝ) ≤ K * r)
    (hgap : ∀ e ∈ SpBallSpec.internalRecords G.incidence retained
      (SpBallSpec.ball G.incidence retained root r),
      |TransportSpec.scale G * Real.log
        (((G.incidence.q e : ℝ) * (TransportSpec.position G root / R (G.incidence.dst e))) /
          ((G.incidence.p e : ℝ) * (TransportSpec.position G root / R (G.incidence.src e))))| ≤ K * r) :
    let B := SpBallSpec.ball G.incidence retained root r
    let z := fun (j : Fin B.card) => TransportSpec.position G root / R (B.equivFin.symm j)
    let Cg := 1 + K + Cball + (2 + 2 * C.upper) + C.upper * K + K / C.lower
    ∃ (Q : Finset (SpGapsSpec.Record B.card))
      (rep : Q → ↥(SpBallSpec.internalRecords G.incidence retained B)),
      Q.card = SpBallSpec.distinctInternalCount G.incidence retained B ∧
      (∀ e : Q, SpBallSpec.recordKey G.incidence (rep e) =
        ((B.equivFin.symm e.val.1 : V), (B.equivFin.symm e.val.2.1 : V), e.val.2.2)) ∧
      SpGapsSpec.IsRetainedList Cg (TransportSpec.scale G) G.T r z Q ∧
      TransportSpec.scale G / Cg ≤ TransportSpec.position G root ∧
      TransportSpec.position G root ≤ Cg * TransportSpec.scale G := by
  classical
  intro B z Cg
  let N := TransportSpec.scale G
  let y := TransportSpec.position G
  have hp : 0 < C.upper := C.lower_pos.trans_le C.lower_le_upper
  have hKp : 0 < K := by linarith
  have hCg : 1 ≤ Cg := by
    dsimp [Cg]
    have hh : 0 ≤ K / C.lower := div_nonneg hKp.le C.lower_pos.le
    nlinarith [mul_nonneg hp.le hKp.le]
  have hCg₀ : 0 < Cg := by linarith
  have hNK : 0 < N := by dsimp [N]; linarith
  have hU : C.upper ≤ Cg := by
    dsimp [Cg]
    have hh : 0 ≤ K / C.lower := div_nonneg hKp.le C.lower_pos.le
    nlinarith [mul_nonneg hp.le hKp.le]
  have hC₂ : C.upper * K ≤ Cg := by
    dsimp [Cg]
    linarith [div_nonneg hKp.le C.lower_pos.le]
  have hC₃ : K / C.lower ≤ Cg := by
    dsimp [Cg]
    nlinarith [mul_nonneg hp.le hKp.le]
  have hN₁ : 1 ≤ N := hN.le
  have hy₀ : 0 < y root := (mul_pos C.lower_pos hNK).trans_le (G.positions root).1
  have hlower : N / Cg ≤ y root / K := by
    have hden : K ≤ Cg * C.lower := by
      simpa [mul_comm] using (div_le_iff₀ C.lower_pos).mp hC₃
    apply (le_div_iff₀ hKp).2
    calc
      N / Cg * K ≤ (N / Cg) * (Cg * C.lower) :=
        mul_le_mul_of_nonneg_left hden (by positivity)
      _ = C.lower * N := by field_simp
      _ ≤ _ := (G.positions root).1
  have hKN : K ≤ Cg := by
    dsimp [Cg]
    linarith [div_nonneg hKp.le C.lower_pos.le, mul_nonneg hp.le hKp.le]
  obtain ⟨Q, rep, hcard, hrep⟩ := relabel_records G.incidence retained B
  have hB : root ∈ B := ball_root_mem G.incidence retained root r
  have hbCard : (B.card : ℝ) ≤ (2 + 2 * C.upper) * N := by
    have h := separated_occupancy B y (fun _ => 0) C.upper N hp.le hN₁ G.windows.separated
      (fun a _ => by
        rw [zero_sub, abs_neg, abs_of_pos ((mul_pos C.lower_pos hNK).trans_le (G.positions a).1)]
        exact (G.positions a).2) 0
    simpa using h
  refine ⟨Q, rep, hcard, hrep, ⟨hCg, hN, G.T_pos, Finset.card_pos.mpr ⟨root, hB⟩,
    by exact_mod_cast hr, hrS.trans (mul_le_mul_of_nonneg_right (by
      dsimp [Cg]; linarith [div_nonneg hKp.le C.lower_pos.le, mul_nonneg hp.le hKp.le])
      (Real.log_nonneg hN.le)), ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact hbCard.trans (mul_le_mul_of_nonneg_right (by
      dsimp [Cg]; linarith [div_nonneg hKp.le C.lower_pos.le, mul_nonneg hp.le hKp.le]) hNK.le)
  · intro j
    obtain ⟨hRl, hRu⟩ := hR (B.equivFin.symm j) (B.equivFin.symm j).property
    have hRp := (inv_pos.mpr hKp).trans_le hRl
    refine ⟨hlower.trans (div_le_div_of_nonneg_left hy₀.le hRp hRu), ?_⟩
    calc
      z j ≤ y root / K⁻¹ := div_le_div_of_nonneg_left hy₀.le (inv_pos.mpr hKp) hRl
      _ = y root * K := by rw [div_inv_eq_mul]
      _ ≤ (C.upper * N) * K := mul_le_mul_of_nonneg_right (G.positions root).2 hKp.le
      _ = (C.upper * K) * N := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC₂ hNK.le
  · intro t
    have he := relabel_occupancy B (fun x => y root / R x) t
    exact (congrArg (fun n : ℕ => (n : ℝ)) he).le.trans
      ((hOcc t).trans (mul_le_mul_of_nonneg_right hKN (by positivity)))
  · intro e he
    have hEq := hrep ⟨e, he⟩
    have hLabels := G.comparison (rep ⟨e, he⟩)
    rcases e with ⟨a, b, p, q⟩
    simp only [SpBallSpec.recordKey, Prod.mk.injEq] at hEq
    have hpq : p ∈ SpGapsSpec.primeBand G.T ∧ q ∈ SpGapsSpec.primeBand G.T := by
      rw [← bandPrimes_eq]
      constructor
      · rw [← hEq.2.2.1]
        have hp := hLabels.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Nat.lt_ceil).2 hp.2.2), hp⟩
      · rw [← hEq.2.2.2]
        have hq := hLabels.2.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Nat.lt_ceil).2 hq.2.2), hq⟩
    simp [SpGapsSpec.recordUniverse, hpq]
  · intro e he
    have heq := hrep ⟨e, he⟩
    have he' := hgap (rep ⟨e, he⟩) (rep ⟨e, he⟩).property
    rcases e with ⟨a, b, p, q⟩
    simp only [SpBallSpec.recordKey, Prod.mk.injEq] at heq
    exact (by simpa only [SpGapsSpec.gap, z, heq.1, heq.2.1, heq.2.2.1, heq.2.2.2] using he' :
      |SpGapsSpec.gap N z (a, b, p, q)| ≤ K * r).trans
      (mul_le_mul_of_nonneg_right hKN (by positivity))
  · exact hlower.trans (by simpa only [div_one] using
      div_le_div_of_nonneg_left hy₀.le (by norm_num : (0 : ℝ) < 1) hK)
  · exact (G.positions root).2.trans (mul_le_mul_of_nonneg_right hU hNK.le)
private theorem adapted_coefficients {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {X : FilteredNilmanifold N k} {g : ℝ → N.G} (hg : X.IsAdapted g)
    (b : Module.Basis (Fin d) ℝ N.Algebra) {Q : ℝ} (h : CoefSpec.height k b 1 g ≤ Q) :
    ∃ c : Fin (k + 1) → N.Algebra,
      (∀ i j, |b.repr (c i) j| ≤ Q) ∧
      ∀ t, N.log (g t) = ∑ i : Fin (k + 1), t ^ (i : ℕ) • c i := by
  obtain ⟨p, rfl⟩ := hg
  refine ⟨p.coefficient, ?_, fun t => (Bch.diffeomorphism N).1 _⟩
  intro i j
  let poly : Polynomial ℝ := ∑ a : Fin (k + 1), Polynomial.monomial (a : ℕ) (b.repr (p.coefficient a) j)
  have he : CoefSpec.logPolynomial b LinearMap.id p.eval j = poly := by
    apply polynomialOf_eq
    intro t
    rw [FilteredLieGroup.AdaptedPolynomial.eval, (Bch.diffeomorphism N).1]
    simp [poly, Polynomial.eval_finsetSum, Polynomial.eval_monomial, mul_comm]
  have hc := (coeffHeight_le.mp h).2 i (Nat.le_of_lt_succ i.isLt) j
  rw [he, one_pow, mul_one] at hc
  suffices poly.coeff i = b.repr (p.coefficient i) j by rwa [this] at hc
  simp only [poly, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · simp
  · intro a _ hai
    rw [Polynomial.coeff_monomial, ite_eq_right (fun e => hai (Fin.ext e))]
  · simp

private theorem adapted_log_smooth {N : NilpotentLieGroup.{u,v}} {k d n : ℕ}
    {X : FilteredNilmanifold N k} {g : ℝ → N.G} (hg : X.IsAdapted g)
    (b : Module.Basis (Fin d) ℝ N.Algebra) (j : Fin d) :
    ContDiff ℝ n (fun t => ChartSpec.logCoords b (g t) j) := by
  obtain ⟨c, rfl⟩ := hg
  have he : (fun t => ChartSpec.logCoords b (c.eval t) j) =
      fun t => ∑ i : Fin (k + 1), t ^ (i : ℕ) * b.repr (c.coefficient i) j := by
    funext t
    simp only [ChartSpec.logCoords, FilteredLieGroup.AdaptedPolynomial.eval]
    rw [(Bch.diffeomorphism N).1]
    simp only [map_sum, Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply, smul_eq_mul]
  rw [he]
  exact ContDiff.sum (fun i _ => (contDiff_id.pow i).mul contDiff_const)

private theorem log_jet_change {N : NilpotentLieGroup.{u,v}} {d n : ℕ} {g : ℝ → N.G}
    {t Q P : ℝ} (B b : Module.Basis (Fin d) ℝ N.Algebra)
    (hP : 0 ≤ P) (_hQ : 0 ≤ Q)
    (hc : ∀ i j, |B.repr (b i) j| ≤ Q)
    (h : ∀ j, ScalarJet t n P (fun t => ChartSpec.logCoords b (g t) j))
    (j : Fin d) : ScalarJet t n ((d : ℝ) * (Q * P))
      (fun t => ChartSpec.logCoords B (g t) j) := by
  have hrepr : (fun t => ChartSpec.logCoords B (g t) j) =
      fun t => ∑ i, B.repr (b i) j * ChartSpec.logCoords b (g t) i := by
    funext t
    change B.repr (N.log (g t)) j = _
    rw [basis_coeffs B b]
    simp only [ChartSpec.logCoords, mul_comm]
  rw [hrepr]
  simpa only [Finset.card_univ, Fintype.card_fin] using
    scalarJet_sum Finset.univ (fun i t => B.repr (b i) j * ChartSpec.logCoords b (g t) i)
      (fun i _ => (scalarJet_const_mul (h i)).mono (mul_le_mul_of_nonneg_right (hc i j) hP))

private theorem centered_log_jet {k d : ℕ}
    (j : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {N : NilpotentLieGroup.{u,v}} {X : FilteredNilmanifold N k} (b : Module.Basis (Fin d) ℝ N.Algebra)
        (f : ℝ → N.G) (y r M t : ℝ),
        X.IsAdapted f → 1 ≤ r → TransportSpec.centeredHeight (k := k) b y r f ≤ M →
        |t - y| ≤ C * r → 0 ≤ M →
        ∀ i, ScalarJet t j (K * M) (fun s => ChartSpec.logCoords b (f s) i) := by
  classical
  have h (i : Fin (j + 1)) := Transport.derivative.{u,v} k i C hC
  choose K hK hD using h
  let K' := ∑ i, K i
  have hle (i : Fin (j + 1)) : K i ≤ K' :=
    Finset.single_le_sum (fun i _ => (hK i).le) (Finset.mem_univ i)
  refine ⟨K', (hK ⟨0, by omega⟩).trans_le (hle _), ?_⟩
  intro N X b f y r M t hf hr hheight ht hM i n hn
  let a : Fin (j + 1) := ⟨n, by omega⟩
  refine ⟨(adapted_log_smooth hf b i).contDiffAt, ?_⟩
  exact (hD a X b f y r M hf hr hheight t ht i).trans (mul_le_mul_of_nonneg_right (hle a) hM)

private theorem center_root_polynomial {N : NilpotentLieGroup.{u,v}} {k d D P : ℕ}
    {X : FilteredNilmanifold N k} {f : ℝ → N.G} (b B : Module.Basis (Fin d) ℝ N.Algebra)
    {s S : ℝ} (hS : 1 ≤ S) (hSN : S ≤ s) (hd : (d : ℝ) ≤ S)
    (hb : ∀ i j, RationalEntryHeightAtMost (B.repr (b i) j) (S ^ P))
    (hf : X.IsAdapted f) (h : CoefSpec.height k b 1 f ≤ s ^ D) :
    ∃ c : Fin (k + 1) → N.Algebra,
      (∀ i, ‖B.equivFun (c i)‖ ≤ s ^ (D + P + 1)) ∧
      ∀ t, N.log (f t) = ∑ i : Fin (k + 1), t ^ (i : ℕ) • c i := by
  obtain ⟨c, hc, heq⟩ := adapted_coefficients hf b h
  have hs₁ : 1 ≤ s := hS.trans hSN
  refine ⟨c, fun i => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_, heq⟩
  change |B.repr (c i) j| ≤ _
  calc
    _ ≤ (d : ℝ) * (s ^ D * S ^ P) :=
      basis_change_bound B b (by positivity) (fun i j => height_le_abs_bound (hb i j)) (hc i) j
    _ ≤ s * (s ^ D * s ^ P) := mul_le_mul (hd.trans hSN)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hSN _) (by positivity))
      (by positivity) (by positivity)
    _ = _ := by rw [pow_add, pow_add, pow_one]; ring

private theorem subgroup_rational_original {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {X Y : FilteredNilmanifold N k} (O : AdaptedIntegralBasis X d) (A : AdaptedIntegralBasis Y d)
    (K : Subgroup N.G) (b : Module.Basis (Fin d) ℝ N.Algebra)
    {M : ℕ} (hM : 1 ≤ M) {S : ℝ} {p : ℕ}
    (hRat : O.structureConstantsHeightAtMost M)
    (hOA : ∀ i j, RationalEntryHeightAtMost (O.basis.repr (A.basis i) j) M)
    (hbA : ∀ i j, RationalEntryHeightAtMost (b.repr (A.basis i) j) M)
    (hK : A.subgroupHeightAtMost K M)
    (hcomm : ∀ x y : K, x * y = y * x)
    (hbound : (RationalOpsSpec.sumBound d (M * M) : ℝ) ≤ S ^ p) :
    IsRationalAbelianAtHeight X.lattice K b (S ^ p) := by
  obtain ⟨hRatY, V, e, B, hV, hB⟩ := hK
  have hKexp : (K : Set N.G) = N.exp '' (V : Set N.Algebra) := by
    rw [hV, Set.image_preimage_eq _ (Bch.diffeomorphism N).2.1.surjective]
  have hKclosed : IsClosed (K : Set N.G) := by
    have he : (K : Set N.G) = N.log ⁻¹' (V : Set N.Algebra) := by
      ext x
      rw [Set.mem_preimage, hV, Set.mem_preimage, (Bch.diffeomorphism N).2.1 x]
    rw [he]
    exact V.closed_of_finiteDimensional.preimage (Bch.diffeomorphism N).2.2.2.continuous
  obtain ⟨W, hWV, hW⟩ := Bch.subgroup N K hKclosed hRatY.1
  have hWV' : V = W.toSubmodule := SetLike.coe_injective (hV.trans hWV.symm)
  subst V
  have hO' : ∀ i j, RationalEntryHeightAtMost (O.basis.repr (B i : N.Algebra) j)
      ((max M (RationalOpsSpec.sumBound d (M * M)) : ℕ) : ℝ) := fun i j =>
    height_mono (basis_change_height O.basis A.basis hM hOA (hB i) j)
      (by exact_mod_cast le_max_right M _)
  obtain ⟨C, hC⟩ := Grids.subgroupGrids.{u,v} k k
  obtain ⟨F, _⟩ := Bch.logarithmFiltration N k X.toFilteredLieGroup
  obtain ⟨K₁, hK₁, hRat₁, _⟩ := hC N d (max M (RationalOpsSpec.sumBound d (M * M))) X O W e B (lowerCentral_eq_bot F)
    (hM.trans (le_max_left ..))
    (fun i j l => height_mono (hRat i j l) (by exact_mod_cast le_max_left M _)) hO'
  have hKK : K₁ = K := SetLike.coe_injective (hK₁.trans hW)
  subst K₁
  refine ⟨hRat₁, ?_, W.toSubmodule, e, B, hV, ?_⟩
  · intro x hx y hy
    exact congrArg Subtype.val (hcomm ⟨x, hx⟩ ⟨y, hy⟩)
  · intro i j
    exact height_mono (basis_change_height b A.basis hM hbA (hB i) j) hbound

private theorem lift_mem_root_window {H R y y₀ K r t : ℝ}
    (hH : 0 < H) (hR : 0 ≤ R) (hRK : R ≤ K) (hr : 1 ≤ r)
    (hcenter : |R * y - y₀| ≤ K * r)
    (ht : t ∈ (ShortInterval.mk (H * y) H).points) :
    |R * (t / H) - y₀| ≤ (2 * K) * r := by
  have hK : 0 ≤ K := hR.trans hRK
  have ht₁ : y ≤ t / H := (le_div_iff₀ hH).2 (by simpa [mul_comm] using ht.1.le)
  have ht₂ : t / H ≤ y + 1 := (div_le_iff₀ hH).2 (by
    convert ht.2 using 1
    ring)
  calc
    |R * (t / H) - y₀| = |R * (t / H - y) + (R * y - y₀)| := by ring_nf
    _ ≤ |R * (t / H - y)| + |R * y - y₀| := abs_add_le ..
    _ ≤ K + K * r := by
      rw [abs_mul, abs_of_nonneg hR, abs_of_nonneg (sub_nonneg.mpr ht₁)]
      have hdiff : t / H - y ≤ 1 := by linarith
      have hsmall : R * (t / H - y) ≤ R := by
        simpa using mul_le_mul_of_nonneg_left hdiff hR
      exact add_le_add (hsmall.trans hRK) hcenter
    _ ≤ (2 * K) * r := by nlinarith [mul_le_mul_of_nonneg_left hr hK]

private theorem lifted_identity {G : Type v} [Group G]
    {T ρ trajectory P L₀ h₀ : ℝ → G} {κ : G} {H R t : ℝ} {flow : G}
    (hH : H ≠ 0) (hsplit : trajectory t = T t * ρ t)
    (htransport : ∀ x, T (H * x) = P x * h₀ (R * x) * κ)
    (hroot : h₀ (R * (t / H)) = L₀ (R * (t / H)) * flow) :
    trajectory t = (P (t / H) * L₀ (R * (t / H))) * flow * (κ * ρ t) := by
  have ht := htransport (t / H)
  rw [show H * (t / H) = t by field_simp, hroot] at ht
  simp only [hsplit, ht, mul_assoc]

private theorem lifted_control {L : NilpotentLieGroup.{u,v}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ L.Algebra) {H y Q : ℝ} {f : ℝ → L.G}
    (hH : 0 < H)
    (h : ∀ t ∈ (ShortInterval.mk (H * y) H).points, ∀ j,
      |ChartSpec.logCoords b (f (t / H)) j| ≤ Q ∧
      ∃ q : ℝ, HasDerivAt (fun s => ChartSpec.logCoords b (f s) j) q (t / H) ∧ |q| ≤ Q) :
    HasControlledLeftFactor b ⟨H * y, H⟩ Q (fun t => f (t / H)) := by
  classical
  intro t ht
  choose q hq hbound using fun j => (h t ht j).2
  let Y : ℝ → Fin d → ℝ := fun s => ChartSpec.logCoords b (f (s / H))
  have hY : HasDerivAt Y (fun j => q j / H) t := by
    apply hasDerivAt_pi.mpr
    intro j
    have e := (hq j).comp t ((hasDerivAt_id t).div_const H)
    simpa only [Y, Function.comp_def, id_eq, one_div, one_mul, div_eq_mul_inv] using e
  let E : (Fin d → ℝ) ≃L[ℝ] L.Algebra := b.equivFunL.symm
  have hlog : (fun s => E (Y s)) = fun s => L.log (f (s / H)) := by
    funext s
    exact b.equivFun.symm_apply_apply _
  have hd : HasDerivAt (fun s => E (Y s)) (E (fun j => q j / H)) t := by
    apply hasDerivAt_iff_hasFDerivAt.mpr
    apply HasFDerivAt.of_isLittleOTVS
    have hsmall := hY.hasFDerivAt.isLittleOTVS
    simp only [ContinuousLinearMap.toSpanSingleton_apply] at hsmall ⊢
    have hmap := (E.toContinuousLinearMap.isBigOTVS_fun_comp
      (f := fun s : ℝ => Y s - Y t - (s - t) • (fun j => q j / H))).trans_isLittleOTVS hsmall
    simpa only [ContinuousLinearEquiv.coe_coe, map_sub, map_smul] using hmap
  rw [hlog] at hd
  refine ⟨_, hd, fun j => ⟨(h t ht j).1, ?_⟩⟩
  change H * |b.repr (E (fun j => q j / H)) j| ≤ Q
  have hcoord : b.repr (E (fun j => q j / H)) j = q j / H :=
    congrFun (b.equivFun.apply_symm_apply (fun j => q j / H)) j
  rw [hcoord, abs_div, abs_of_pos hH, mul_div_cancel₀ _ hH.ne']
  exact hbound j

private theorem substitute_ball {L : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {X : FilteredNilmanifold L k} {V : Type w} {E : Type z}
    [Fintype V] [Fintype E] {F : PositionBounds}
    (G : ComparisonGraph X d V E F) (J : Lift G) (B : Finset V) (root : V)
    (T₁ ρ : V → ℝ → L.G) (mstar Cgrid Cgroup Cvector Cleft : ℕ)
    (K : Subgroup L.G) (Vstar : L.Algebra)
    (h₀ L₀ : ℝ → L.G) (R : V → ℝ) (P : V → ℝ → L.G) (κ : V → G.lattice)
    (radius A : ℝ)
    (hK : IsRationalAbelianAtHeight X.lattice K G.basis (Real.log (TransportSpec.scale G) ^ Cgroup))
    (hV : ∀ s : ℝ, L.exp (s • Vstar) ∈ K)
    (hvec : ∀ j, |G.basis.repr Vstar j| ≤ TransportSpec.scale G ^ Cvector)
    (hm : 0 < mstar) (hmSize : (mstar : ℝ) ≤ Real.log (TransportSpec.scale G) ^ Cgrid)
    (hRroot : R root = 1) (hy : 0 < TransportSpec.position G root) (hr : 1 ≤ radius)
    (hRoot : ∀ t, |t - TransportSpec.position G root| ≤ (2 * A) * radius →
      h₀ t = L₀ t * L.exp (Real.log (t / TransportSpec.position G root) • Vstar))
    (hData : ∀ x ∈ B,
      0 < R x ∧ R x ≤ A ∧
      |R x * TransportSpec.position G x - TransportSpec.position G root| ≤ A * radius ∧
      (∀ t, T₁ x (liftLength J * t) = P x t * h₀ (R x * t) * (κ x : L.G)) ∧
      X.OnGrid (mstar : ℝ) G.lattice (fun t => (κ x : L.G) * ρ x t) ∧
      (∀ t, J.trajectory x t = T₁ x t * ρ x t) ∧
      ∀ t ∈ (liftWindow J x).points, ∀ j,
        |ChartSpec.logCoords G.basis (P x (t / liftLength J) * L₀ (R x * (t / liftLength J))) j|
          ≤ Real.log (TransportSpec.scale G) ^ Cleft ∧
        ∃ q : ℝ, HasDerivAt (fun s => ChartSpec.logCoords G.basis (P x s * L₀ (R x * s)) j)
          q (t / liftLength J) ∧ |q| ≤ Real.log (TransportSpec.scale G) ^ Cleft) :
    OnTransportedBall G J B root T₁ ρ mstar Cgrid Cgroup Cvector Cleft := by
  have hH : 0 < liftLength J := mul_pos (by exact_mod_cast J.factor_pos) G.windows.length_pos
  refine ⟨K, Vstar, h₀, L₀, R, P, κ, hK, hV, hvec, hRroot, hm, hmSize, ?_⟩
  intro x hx
  obtain ⟨hR, hRA, hdist, htransport, hgrid, hsplit, hleft⟩ := hData x hx
  refine ⟨htransport, div_pos hR (mul_pos hH hy), ?_, hgrid, ?_⟩
  · exact lifted_control G.basis (y := TransportSpec.position G x)
      (f := fun s => P x s * L₀ (R x * s)) hH hleft
  · intro t ht
    have hwin := lift_mem_root_window hH hR.le hRA hr hdist ht
    have hf := hRoot _ hwin
    have hand : R x * (t / liftLength J) / TransportSpec.position G root =
        (R x / (liftLength J * TransportSpec.position G root)) * t := by
      field_simp
    rw [hand] at hf
    exact ⟨hf, lifted_identity hH.ne' (hsplit t) htransport hf⟩
private theorem scalarJet_dilate {t a Q : ℝ} {n : ℕ} {f : ℝ → ℝ}
    (hf : ScalarJet (a * t) n Q f) {K : ℝ} (hK : 1 ≤ K) (ha : |a| ≤ K) :
    ScalarJet t n (K ^ n * Q) (fun s => f (a * s)) := by
  intro j hj
  refine ⟨(hf j hj).1.comp t (contDiffAt_const.mul contDiffAt_id), ?_⟩
  rw [iteratedDeriv_dilate, abs_mul, abs_pow]
  have hQ : 0 ≤ Q := (abs_nonneg _).trans (hf j hj).2
  exact mul_le_mul ((pow_le_pow_left₀ (abs_nonneg _) ha j).trans (pow_le_pow_right₀ hK hj))
    (hf j hj).2 (abs_nonneg _) (by positivity)

private theorem lift_pos {L : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {X : FilteredNilmanifold L k} {V : Type w} {E : Type z}
    [Fintype V] [Fintype E] {F : PositionBounds} {G : ComparisonGraph X d V E F} (J : Lift G) :
    0 < liftLength J := mul_pos (by exact_mod_cast J.factor_pos) G.windows.length_pos

private theorem normalized_lift_window {H y t : ℝ} (hH : 0 < H)
    (ht : t ∈ (ShortInterval.mk (H * y) H).points) : |t / H - y| ≤ 1 := by
  have ht₁ : y ≤ t / H := (le_div_iff₀ hH).2 (by simpa [mul_comm] using ht.1.le)
  have ht₂ : t / H ≤ y + 1 := (div_le_iff₀ hH).2 (by convert ht.2 using 1; ring)
  rw [abs_of_nonneg (sub_nonneg.mpr ht₁)]
  linarith

private theorem ball_with_root_flow (k d DP BP Gp Vp Lp : ℕ) :
    ∃ Cgroup Cvector Cleft : ℕ, ∀ K : ℝ, 1 ≤ K → ∃ s₀ : ℝ,
    ∀ {L : NilpotentLieGroup.{u,v}} {X Y : FilteredNilmanifold L k} {V : Type w} {E : Type z}
      [Fintype V] [Fintype E] {F : PositionBounds}
      (G : ComparisonGraph X d V E F) (J : Lift G) (B : Finset V) (root : V)
      (T₁ ρ : V → ℝ → L.G) (mstar Cgrid : ℕ)
      (Kstar : Subgroup L.G) (Vstar : L.Algebra)
      (h₀ L₀ : ℝ → L.G) (R : V → ℝ) (P : V → ℝ → L.G) (κ : V → G.lattice)
      (r : ℝ) (AB : AdaptedIntegralBasis Y d) (OB : AdaptedIntegralBasis X d),
      let N := TransportSpec.scale G
      let S := Real.log N
      let y := TransportSpec.position G
      let H := liftLength J
      s₀ ≤ S → 1 ≤ r →
      OB.structureConstantsHeightAtMost (S ^ BP) →
      (∀ i j, RationalEntryHeightAtMost (G.basis.repr (AB.basis i) j) (S ^ BP)) →
      (∀ i j, RationalEntryHeightAtMost (OB.basis.repr (AB.basis i) j) (S ^ BP)) →
      (∀ i j l, RationalEntryHeightAtMost (G.basis.repr ⁅G.basis i, G.basis j⁆ l) (S ^ BP)) →
      AB.subgroupHeightAtMost Kstar (S ^ Gp) →
      (∀ x y : Kstar, x * y = y * x) →
      (∀ s : ℝ, L.exp (s • Vstar) ∈ Kstar) →
      ‖AB.basis.equivFun Vstar‖ ≤ N ^ Vp →
      (∀ t, |t - y root| ≤ 2 * K * r →
        h₀ t = L₀ t * L.exp (Real.log (t / y root) • Vstar)) →
      (∀ t, |t - y root| ≤ 2 * K * r → ∀ j,
        ScalarJet t 1 (S ^ Lp) (fun s => ChartSpec.logCoords AB.basis (L₀ s) j)) →
      0 < mstar → (mstar : ℝ) ≤ S ^ Cgrid →
      R root = 1 →
      (∀ x ∈ B, K⁻¹ ≤ R x ∧ R x ≤ K ∧ |R x * y x - y root| ≤ K * r ∧
        X.IsAdapted (P x) ∧ TransportSpec.centeredHeight (k := k) G.basis (y x) r (P x) ≤ S ^ DP ∧
        (∀ t, T₁ x (H * t) = P x t * h₀ (R x * t) * (κ x : L.G)) ∧
        X.OnGrid (mstar : ℝ) G.lattice (ρ x) ∧ (∀ t, J.trajectory x t = T₁ x t * ρ x t)) →
      OnTransportedBall G J B root T₁ ρ mstar Cgrid Cgroup Cvector Cleft := by
  obtain ⟨KC, _, hJC⟩ := centered_log_jet (k := k) (d := d) 1 1 zero_le_one
  obtain ⟨q₀, hq₀, C, _, hprod⟩ := product_log_jet Chart.multiplication k d
  let p := max BP Gp
  let v := max 1 (max (DP + 1) (Lp + BP + 2))
  refine ⟨1 + (2 * p) * d, Vp + BP + 1, v * C 1, ?_⟩
  intro K hK
  let s₀ := max q₀ (max d (max KC K))
  refine ⟨s₀, ?_⟩
  intro L X Y V E _ _ F G J B root T₁ ρ mstar Cgrid Kstar Vstar h₀ L₀ R P κ r AB OB
    N S y H hS hr hOB hbA hOA hStr hKstar hComm hLine hV hRoot hJets hm hmSize hRroot hData
  have hS₀ : 2 ≤ S := hq₀.trans ((le_max_left ..).trans hS)
  have hS₁ : 1 ≤ S := by linarith
  have hNpos : 0 < N := div_pos G.Y_pos G.windows.length_pos
  have hSN : S ≤ N := Real.log_le_self hNpos.le
  have hdS : (d : ℝ) ≤ S := (le_max_left ..).trans ((le_max_right ..).trans hS)
  have hNK : K ≤ S := (le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans hS))
  have hKC : KC ≤ S := (le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans hS))
  have hH : 0 < H := lift_pos J
  have hy : 0 < y root := (mul_pos F.lower_pos (div_pos G.Y_pos G.windows.length_pos)).trans_le
    (G.positions root).1
  let M := Nat.floor (S ^ p)
  have hM : 1 ≤ M := Nat.le_floor (by simpa using (one_le_pow₀ hS₁ (n := p)))
  have hM' : (M : ℝ) ≤ S ^ p := Nat.floor_le (by positivity)
  have hrM {x : ℝ} {j : ℕ} (hj : j ≤ p) (hh : RationalEntryHeightAtMost x (S ^ j)) :
      RationalEntryHeightAtMost x M := by
    obtain ⟨a, ha, h⟩ := height_mono hh (pow_le_pow_right₀ hS₁ hj)
    exact ⟨a, ha, by exact_mod_cast Nat.le_floor h⟩
  have subgroupBound : IsRationalAbelianAtHeight X.lattice Kstar G.basis (S ^ (1 + (2 * p) * d)) := by
    refine subgroup_rational_original OB AB Kstar G.basis hM
      (fun i j l => hrM (le_max_left ..) (hOB i j l))
      (fun i j => hrM (le_max_left ..) (hOA i j))
      (fun i j => hrM (le_max_left ..) (hbA i j)) ?_ hComm ?_
    · obtain ⟨hK₀, W, e, b, he, hB⟩ := hKstar
      exact ⟨hK₀,W,e,b,he,fun i j => hrM (le_max_right ..) (hB i j)⟩
    · unfold RationalOpsSpec.sumBound
      push_cast
      rw [pow_add, pow_one, pow_mul S (2 * p), two_mul, pow_add]
      exact mul_le_mul (max_le hS₁ hdS)
        (pow_le_pow_left₀ (by positivity) (mul_le_mul hM' hM' (by positivity) (by positivity)) _)
        (by positivity) (by positivity)
  have hExp := Bch.diffeomorphism L
  obtain ⟨LF, _⟩ := Bch.logarithmFiltration L k X.toFilteredLieGroup
  have hVcoord j : |G.basis.repr Vstar j| ≤ N ^ (Vp + BP + 1) := by
    have hh i : |AB.basis.repr Vstar i| ≤ N ^ Vp :=
      (norm_le_pi_norm (AB.basis.equivFun Vstar) i).trans hV
    calc
      _ ≤ (d : ℝ) * (N ^ Vp * S ^ BP) :=
        basis_change_bound G.basis AB.basis (by positivity) (fun i j => height_le_abs_bound (hbA i j)) hh j
      _ ≤ N * (N ^ Vp * N ^ BP) := mul_le_mul (hdS.trans hSN)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hSN _) (by positivity))
        (by positivity) (by positivity)
      _ = _ := by rw [pow_add, pow_add, pow_one]; ring
  refine substitute_ball G J B root T₁ ρ mstar Cgrid _ _ _ Kstar Vstar h₀ L₀ R P κ r K
    subgroupBound hLine hVcoord hm hmSize hRroot hy hr hRoot ?_
  intro x hx
  obtain ⟨hR₁, hR₂, hRdist, hAdapt, hHeight, hTrans, hρ, hSplit⟩ := hData x hx
  have hRpos : 0 < R x := (inv_pos.mpr (by linarith)).trans_le hR₁
  refine ⟨hRpos, hR₂, hRdist, hTrans, ?_, hSplit, ?_⟩
  · refine ⟨(Word.adaptedGroup L k X.toFilteredLieGroup).2.1 _ _ adapted_const hρ.1, ?_⟩
    exact fun n => G.lattice.mul_mem (κ x).property (hρ.2 n)
  · intro t ht j
    let t₀ := t / H
    have ht₀ : |t₀ - y x| ≤ 1 := normalized_lift_window hH ht
    have ht₁ : |R x * t₀ - y root| ≤ 2 * K * r :=
      lift_mem_root_window hH hRpos.le hR₂ hr hRdist ht
    let Q := S ^ v
    have hSQ : S ≤ Q := by simpa only [pow_one] using pow_le_pow_right₀ hS₁ (show 1 ≤ v from le_max_left ..)
    have hJetP i : ScalarJet t₀ 1 Q (fun s => ChartSpec.logCoords G.basis (P x s) i) :=
      (hJC G.basis (P x) (y x) r (S ^ DP) t₀ hAdapt hr hHeight (by simpa using ht₀.trans hr)
        (by positivity) i).mono (by
          calc
            _ ≤ S * S ^ DP := mul_le_mul_of_nonneg_right hKC (by positivity)
            _ = S ^ (DP + 1) := by rw [pow_succ']
            _ ≤ Q := pow_le_pow_right₀ hS₁ ((le_max_left ..).trans (le_max_right ..)))
    have hJetL i : ScalarJet t₀ 1 Q (fun s => ChartSpec.logCoords G.basis (L₀ (R x * s)) i) := by
      have hh := log_jet_change G.basis AB.basis (by positivity : 0 ≤ S ^ Lp)
        (by positivity : 0 ≤ S ^ BP) (fun i j => height_le_abs_bound (hbA i j)) (hJets _ ht₁) i
      refine (scalarJet_dilate hh hK (by rwa [abs_of_pos hRpos])).mono ?_
      rw [pow_one]
      calc
        _ ≤ S * (S * (S ^ BP * S ^ Lp)) := mul_le_mul hNK
          (mul_le_mul_of_nonneg_right hdS (by positivity)) (by positivity) (by positivity)
        _ = S ^ (Lp + BP + 2) := by rw [pow_add, pow_add, pow_two]; ring
        _ ≤ Q := pow_le_pow_right₀ hS₁ ((le_max_right ..).trans (le_max_right ..))
    have h := hprod L G.basis (P x) (fun s => L₀ (R x * s)) t₀ Q 1
      (lowerCentral_eq_bot LF) ((le_max_left ..).trans (hS.trans hSQ))
      (fun i j l => height_mono (hStr i j l)
        (pow_le_pow_right₀ hS₁ (by dsimp [v]; omega))) 
      hJetP hJetL hExp.2.1 j
    have h₀j := (h 0 (by omega)).2
    have h₁j := h 1 le_rfl
    exact ⟨by simpa only [Q, ← pow_mul, iteratedDeriv_zero] using h₀j,
      _, h₁j.1.differentiableAt (by norm_num) |>.hasDerivAt,
      by simpa only [Q, ← pow_mul, iteratedDeriv_one] using h₁j.2⟩
private def positionBudget (F : PositionBounds) (K Cball : ℝ) : ℝ :=
  1 + K + Cball + (2 + 2 * F.upper) + F.upper * K + K / F.lower

private structure BallFlowData {L : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {X : FilteredNilmanifold L k} {V : Type w} {E : Type z} [Fintype V] [Fintype E]
    {F : PositionBounds} (G : ComparisonGraph X d V E F) (J : Lift G) (B : Finset V)
    (root : V) (r mstar : ℕ) (T₁ ρ : V → ℝ → L.G)
    (DP BP Cm Cgrid : ℕ) (K Cg : ℝ) where
  model : FilteredNilmanifold L k
  basis : AdaptedIntegralBasis model d
  originalBasis : AdaptedIntegralBasis X d
  h₀ : ℝ → L.G
  R : V → ℝ
  P : V → ℝ → L.G
  κ : V → G.lattice
  records : Finset (SpGapsSpec.Record B.card)
  err : SpGapsSpec.Record B.card → ℝ → L.G
  constant : SpGapsSpec.Record B.card → L.G
  large : max 2 (d : ℝ) ≤ Real.log (TransportSpec.scale G)
  radius_ge : 1 ≤ r
  original_height : originalBasis.structureConstantsHeightAtMost (Real.log (TransportSpec.scale G) ^ BP)
  basis_height : basis.structureConstantsHeightAtMost (Real.log (TransportSpec.scale G) ^ BP)
  forward : ∀ i j, RationalEntryHeightAtMost (G.basis.repr (basis.basis i) j)
    (Real.log (TransportSpec.scale G) ^ BP)
  backward : ∀ i j, RationalEntryHeightAtMost (basis.basis.repr (G.basis i) j)
    (Real.log (TransportSpec.scale G) ^ BP)
  original : ∀ i j, RationalEntryHeightAtMost (originalBasis.basis.repr (basis.basis i) j)
    (Real.log (TransportSpec.scale G) ^ BP)
  structure_height : ∀ i j l, RationalEntryHeightAtMost (G.basis.repr ⁅G.basis i, G.basis j⁆ l)
    (Real.log (TransportSpec.scale G) ^ Cm)
  h₀_adapted : X.IsAdapted h₀
  h₀_height : CoefSpec.height k G.basis 1 h₀ ≤ TransportSpec.scale G ^ DP
  root_bound : ∀ j, |G.basis.repr (L.log (h₀ (TransportSpec.position G root))) j| ≤
    Real.log (TransportSpec.scale G) ^ DP
  root_ratio : R root = 1
  list_ok : SpGapsSpec.IsRetainedList Cg (TransportSpec.scale G) G.T r
    (fun j => TransportSpec.position G root / R (B.equivFin.symm j)) records
  root_left : TransportSpec.scale G / Cg ≤ TransportSpec.position G root
  root_right : TransportSpec.position G root ≤ Cg * TransportSpec.scale G
  density : (Real.log (TransportSpec.scale G))⁻¹ * (B.card : ℝ) *
    (SpGapsSpec.primeCount G.T : ℝ)^2 ≤ (records.card : ℝ)
  err_adapted : ∀ e ∈ records, X.IsAdapted (err e)
  err_height : ∀ e ∈ records,
    TransportSpec.centeredHeight (k := k) G.basis (TransportSpec.position G root) r (err e) ≤
      Real.log (TransportSpec.scale G) ^ DP
  edge_identity : ∀ e ∈ records, constant e ∈ model.lattice ∧
    ∀ t, h₀ (Real.exp (SpGapsSpec.gap (TransportSpec.scale G)
      (fun j => TransportSpec.position G root / R (B.equivFin.symm j)) e /
        TransportSpec.scale G) * t) = err e t * h₀ t * constant e
  grid_pos : 0 < mstar
  grid_bound : (mstar : ℝ) ≤ Real.log (TransportSpec.scale G) ^ Cgrid
  vertex_data : ∀ x ∈ B,
    K⁻¹ ≤ R x ∧ R x ≤ K ∧
      |R x * TransportSpec.position G x - TransportSpec.position G root| ≤ K * r ∧
      X.IsAdapted (P x) ∧
      TransportSpec.centeredHeight (k := k) G.basis (TransportSpec.position G x) r (P x) ≤
        Real.log (TransportSpec.scale G) ^ DP ∧
      (∀ t, T₁ x (liftLength J * t) = P x t * h₀ (R x * t) * (κ x : L.G)) ∧
      X.OnGrid (mstar : ℝ) G.lattice (ρ x) ∧ ∀ t, J.trajectory x t = T₁ x t * ρ x t

open private Walk Walk.nil Walk.ratio Walk.trace Walk.trace_length Walk.trace_prefix
  ball_walk pathError pathConstant path_identity walk_log_discrepancy walk_geometry
  product_values edge_error_eval path_error_adapted edge_error_data edge_identity_rescale
  reduce_trajectory affine_adapted log_coeff_height centered_adapted
  height_samples labelRatio edgeError label_bounds transported_gap_bound root_edge_identity
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Transport

private theorem affine_distance {a t y z Q B r : ℝ}
    (ha : 0 ≤ a) (hQ : a ≤ Q) (hB : |a * y - z| ≤ B * r) :
    |a * t - z| ≤ Q * |t - y| + B * r := by
  calc
    _ = |a * (t - y) + (a * y - z)| := by ring_nf
    _ ≤ _ := abs_add_le ..
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg ha]
      exact add_le_add (mul_le_mul_of_nonneg_right hQ (abs_nonneg _)) hB

private theorem walk_bounds_all {L : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {X : FilteredNilmanifold L k} {V : Type w} {E : Type z} [Fintype V] [Fintype E]
    {F : PositionBounds} (G : ComparisonGraph X d V E F) {Cball r : ℝ} (hCb : 0 ≤ Cball)
    (hr : 0 ≤ r) (hrN : r ≤ Cball * TransportSpec.scale G) {a b : V} {n : ℕ}
    (W : Walk G.incidence a b n) (hn : (n : ℝ) ≤ r) :
    let N := TransportSpec.scale G
    let y := TransportSpec.position G
    let c := F.discrepancy / F.lower
    let U := F.upper / F.lower * Real.exp (c * Cball)
    let Q := F.upper * Real.exp (c * Cball) * c
    0 < (Walk.ratio W) ∧ |Real.log (Walk.ratio W) + Real.log (y a) - Real.log (y b)| ≤ c / N * r ∧
    U⁻¹ ≤ (Walk.ratio W) ∧ (Walk.ratio W) ≤ U ∧ |(Walk.ratio W) * y a - y b| ≤ Q * r ∧ |y b / (Walk.ratio W) - y a| ≤ Q * r := by
  intro N y c U Q
  have hN : 0 < N := div_pos G.Y_pos G.windows.length_pos
  obtain ⟨hR, hlog⟩ := walk_log_discrepancy G hN W
  have h := hlog.trans (mul_le_mul_of_nonneg_left hn
    (div_nonneg (div_nonneg F.discrepancy_pos.le F.lower_pos.le) hN.le))
  exact ⟨hR, h, walk_geometry F Cball hCb hN hr hrN hR (G.positions a) (G.positions b) h⟩

set_option maxHeartbeats 600000 in
/-- The fixed geometric factors determine the scale cutoff for transport. -/
private theorem uniform_transport.{u',v',w',z'} (k d Cs Cm : ℕ) :
    ∃ D : ℕ, ∀ (F : PositionBounds) (Cball : ℝ), 0 < Cball →
    ∃ K s₀ : ℝ, 1 ≤ K ∧ 2 ≤ s₀ ∧
    ∀ {L : NilpotentLieGroup.{u',v'}} {V : Type w'} {E : Type z'} [Fintype V] [Fintype E]
      {X : FilteredNilmanifold L k} (G : ComparisonGraph X d V E F) (J : Lift G)
      (retained : Finset E) (root : V) (r : ℕ),
      let N := TransportSpec.scale G
      let S := Real.log N
      let B := SpBallSpec.ball G.incidence retained root r
      let y := TransportSpec.position G
      let H := liftLength J
      s₀ ≤ S → 1 ≤ r → (r : ℝ) ≤ Cball * S →
      (∀ e ∈ retained, G.incidence.reverse e ∈ retained) →
      GridDSpec.ControlledModel X G.lattice G.basis (S ^ Cm) →
      G.diameter ≤ S ^ Cm →
      ∀ (T₁ : V → ℝ → L.G) (edgeConstant : E → G.lattice),
        (∀ a, HasRescaledHeightAtMost X.toFilteredLieGroup G.basis H (N ^ Cs) (T₁ a)) →
        (∀ e t, T₁ (G.incidence.src e) ((G.incidence.q e : ℝ) * t) =
          liftError J e t * T₁ (G.incidence.dst e) ((G.incidence.p e : ℝ) * t) * (edgeConstant e : L.G)) →
        ∃ (h₀ : ℝ → L.G) (R : V → ℝ) (P : V → ℝ → L.G)
          (κ : V → G.lattice) (A : E → ℝ → L.G),
          X.IsAdapted h₀ ∧ CoefSpec.height k G.basis 1 h₀ ≤ N ^ D ∧
          (∀ j, |G.basis.repr (L.log (h₀ (y root))) j| ≤ S ^ D) ∧ R root = 1 ∧
          (∀ a ∈ B,
            K⁻¹ ≤ R a ∧ R a ≤ K ∧ |R a * y a - y root| ≤ K * r ∧
            X.IsAdapted (P a) ∧ TransportSpec.centeredHeight (k := k) G.basis (y a) r (P a) ≤ S ^ D ∧
            ∀ t, T₁ a (H * t) = P a t * h₀ (R a * t) * (κ a : L.G)) ∧
          (∀ x : ℝ, ((B.filter (fun a => x ≤ y root / R a ∧ y root / R a ≤ x + 1)).card : ℝ)
            ≤ K * r) ∧
          ∀ e ∈ SpBallSpec.internalRecords G.incidence retained B,
            let s := N * Real.log (((G.incidence.q e : ℝ) * (y root / R (G.incidence.dst e))) /
              ((G.incidence.p e : ℝ) * (y root / R (G.incidence.src e))))
            |s| ≤ K * r ∧ X.IsAdapted (A e) ∧
            TransportSpec.centeredHeight (k := k) G.basis (y root) r (A e) ≤ S ^ D ∧
            ∀ t, h₀ (Real.exp (s / N) * t) =
              A e t * h₀ t * ((κ (G.incidence.dst e) * edgeConstant e *
                (κ (G.incidence.src e))⁻¹ : G.lattice) : L.G) := by
  classical
  let De := 2 * k + Cm * ((k + 1) * k) + (k + 1)
  obtain ⟨Dp, hProd⟩ := product_values.{u',v'} k d Cm 2 De
  obtain ⟨Da, hTriple⟩ := product_values.{u',v'} k d Cm 2 (max Dp De)
  obtain ⟨Dr, hReduce⟩ := reduce_trajectory.{u',v'} k d Cm Cs 1 zero_le_one
  obtain ⟨Di, hSamples⟩ := height_samples.{u',v'} k
  let D := 2 * Dr + Dp + Da + Di
  refine ⟨D, ?_⟩
  intro F Cball hCb
  let c := F.discrepancy / F.lower
  let U := F.upper / F.lower * Real.exp (c * Cball)
  let Q := F.upper * Real.exp (c * Cball) * c
  have hu : 0 < F.upper := F.lower_pos.trans_le F.lower_le_upper
  have hc : 0 < c := div_pos F.discrepancy_pos F.lower_pos
  have hU : 0 < U := mul_pos (div_pos hu F.lower_pos) (Real.exp_pos _)
  have hQ : 0 < Q := mul_pos (mul_pos hu (Real.exp_pos _)) hc
  let K := 1 + U + (2 + 2 * Q) + 3 * c
  let Cwin := (k : ℝ) + 2 * (U * k + Q) + F.discrepancy
  have hCwin : 0 ≤ Cwin := by dsimp [Cwin]; have := F.discrepancy_pos; positivity
  have hwinn : (k : ℝ) ≤ Cwin := by
    dsimp [Cwin]
    have := F.discrepancy_pos
    nlinarith [mul_nonneg hU.le (Nat.cast_nonneg (α := ℝ) k)]
  let s₀ := max 2 (max F.upper (max Cball (max ((U * Cwin + Q) * Cball) (Cwin * Cball))))
  have hK : 1 ≤ K := by dsimp [K]; linarith
  refine ⟨K, s₀, hK, le_max_left .., ?_⟩
  intro L V E _ _ X G J retained root r N S B y H hs₀ hr hrad hsym hmodel hdiam T₁ η hsplit he
  have h2 : 2 ≤ S := (le_max_left ..).trans hs₀
  have hs1 : 1 ≤ S := by linarith
  have hN : 0 < N := div_pos G.Y_pos G.windows.length_pos
  have hSN : S ≤ N := Real.log_le_self hN.le
  have hN1 : 1 ≤ N := by linarith
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hrN : (r : ℝ) ≤ Cball * N := hrad.trans (mul_le_mul_of_nonneg_left hSN hCb.le)
  have hy (a : V) : 0 < y a := (mul_pos F.lower_pos hN).trans_le (G.positions a).1
  have hupper : F.upper ≤ N := (le_max_left ..).trans ((le_max_right ..).trans (hs₀.trans hSN))
  have hCbS : Cball ≤ S := (le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans hs₀))
  have hwinS : (U * Cwin + Q) * Cball ≤ S :=
    (le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans hs₀)))
  have hwinS' : Cwin * Cball ≤ S := by
    exact (le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans hs₀)))
  let h (a : V) (t : ℝ) := T₁ a (H * t)
  have hh : X.IsAdapted (h root) := by
    simpa only [add_zero] using affine_adapted (T₁ root) (hsplit root).2.1 H 0
  obtain ⟨hM, _, cr, hcr, hpr⟩ := hsplit root
  have hhr : CoefSpec.height k G.basis 1 (h root) ≤ N ^ Cs := log_coeff_height hM cr hcr hpr
  have hNN : N ≤ N ^ 2 := by nlinarith
  have hrootpos : |y root| ≤ 1 * N ^ 2 := by
    rw [abs_of_pos (hy root), one_mul, pow_two]
    exact (G.positions root).2.trans (mul_le_mul_of_nonneg_right hupper hN.le)
  obtain ⟨γ, hGr, hGrHeight, hGrRoot, _⟩ :=
    hReduce G.lattice G.basis S (N ^ 2) (y root) (h root) h2 (hSN.trans hNN) hrootpos
      hmodel hh (hhr.trans (pow_le_pow_left₀ hN.le hNN _))
  let g (t : ℝ) := h root t * (γ : L.G)⁻¹
  have hrootmem : root ∈ B := ball_root_mem G.incidence retained root r
  have hpaths (a : V) (ha : a ∈ B) : ∃ n, ∃ W : Walk G.incidence a root n,
      n ≤ r ∧ (a = root → (Walk.ratio W) = 1) := by
    by_cases h : a = root
    · subst a
      exact ⟨0, Walk.nil root, Nat.zero_le _, fun _ => rfl⟩
    · obtain ⟨n, hn, W, _⟩ := ball_walk G.incidence retained hsym root r a ha
      exact ⟨n, W, hn, fun eq => (h eq).elim⟩
  choose n W hn hroot using hpaths
  let R (a : V) := if ha : a ∈ B then Walk.ratio (W a ha) else 1
  let P (a : V) : ℝ → L.G := if ha : a ∈ B then pathError G J (W a ha) else fun _ => 1
  let κ (a : V) : G.lattice := if ha : a ∈ B then γ * pathConstant G η (W a ha) else 1
  have hR a (ha : a ∈ B) :
      0 < R a ∧ |Real.log (R a) + Real.log (y a) - Real.log (y root)| ≤ c / N * r ∧
      U⁻¹ ≤ R a ∧ R a ≤ U ∧ |R a * y a - y root| ≤ Q * r ∧ |y root / R a - y a| ≤ Q * r := by
    simpa only [R, dite_eq_left ha] using
      walk_bounds_all G hCb.le (Nat.cast_nonneg r) hrN (W a ha) (by exact_mod_cast hn a ha)
  have hP a (ha : a ∈ B) : X.IsAdapted (P a) := by
    simpa only [P, dite_eq_left ha] using path_error_adapted G J (W a ha)
  have hPV a (ha : a ∈ B) t (ht : |t - y a| ≤ Cwin * r) j :
      |G.basis.repr (L.log (P a t)) j| ≤ S ^ Dp := by
    simp only [P, dite_eq_left ha, pathError]
    apply hProd G.lattice G.basis (S ^ Cm) S h2 le_rfl hmodel _ _ _ j
    · rw [List.length_map, Walk.trace_length, pow_two]
      exact (show (n a ha : ℝ) ≤ r by exact_mod_cast hn a ha).trans
        (hrad.trans (mul_le_mul_of_nonneg_right hCbS (by positivity)))
    · intro x hx l
      obtain ⟨⟨e, b⟩, hb, rfl⟩ := List.mem_map.mp hx
      obtain ⟨m, hm, W', rfl⟩ := Walk.trace_prefix (W a ha) e b hb
      obtain ⟨hb, _, _, hUb, hQb, _⟩ :=
        walk_bounds_all G hCb.le (Nat.cast_nonneg r) hrN W' (by exact_mod_cast hm.trans (hn a ha))
      apply edge_error_eval G J h2 Cm 2 hdiam e _ l
      calc
        _ ≤ U * |t - y a| + Q * ↑r := affine_distance hb.le hUb hQb
        _ ≤ (U * Cwin + Q) * ↑r := by
          nlinarith [mul_le_mul_of_nonneg_left ht hU.le]
        _ ≤ S ^ 2 := by
          rw [pow_two]
          calc
            _ ≤ (U * Cwin + Q) * (Cball * S) :=
              mul_le_mul_of_nonneg_left hrad (by positivity)
            _ = ((U * Cwin + Q) * Cball) * S := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hwinS (by positivity)
  have hTrans a (ha : a ∈ B) t : h a t = P a t * g (R a * t) * (κ a : L.G) := by
    have hp := path_identity G J h η (edge_identity_rescale G J T₁ η he) (W a ha) t
    simpa [P, R, g, κ, ha, mul_assoc] using hp
  have hsamp a (i : Fin (k + 1)) : |y a + r * (i : ℕ) - y a| ≤ (k : ℝ) * r := by
    rw [add_sub_cancel_left, abs_of_nonneg (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ i.isLt) (by positivity)
  let warg (e : E) (t : ℝ) := t / R (G.incidence.dst e)
  let varg (e : E) (t : ℝ) := warg e t / labelRatio G.incidence e
  let A (e : E) (t : ℝ) := (P (G.incidence.src e) (varg e t))⁻¹ *
    edgeError G J e (varg e t) * P (G.incidence.dst e) (warg e t)
  refine ⟨g, R, P, κ, A, hGr, ?_, fun j => (hGrRoot j).trans
    (pow_le_pow_right₀ hs1 (by dsimp [D]; omega)), ?_, ?_, ?_, ?_⟩
  · rw [← pow_mul] at hGrHeight
    exact hGrHeight.trans (pow_le_pow_right₀ hN1 (by dsimp [D]; omega))
  · simpa only [R, dite_eq_left hrootmem] using hroot root hrootmem rfl
  · intro a ha
    have hUK : U ≤ K := by dsimp [K]; linarith
    have hQK : Q ≤ K := by dsimp [K]; linarith
    obtain ⟨_, _, hl, hu, hdiff, _⟩ := hR a ha
    refine ⟨((inv_le_inv₀ (by linarith) hU).2 hUK).trans hl, hu.trans hUK,
      hdiff.trans (mul_le_mul_of_nonneg_right hQK (by positivity)), hP a ha, ?_, hTrans a ha⟩
    refine (hSamples G.basis _ (centered_adapted _ (hP a ha) _ _) S h2 Dp ?_).trans
      (pow_le_pow_right₀ hs1 (by dsimp [D]; omega))
    exact fun i j => hPV a ha _ ((hsamp a i).trans
      (mul_le_mul_of_nonneg_right hwinn (by positivity))) j
  · intro x
    exact (separated_occupancy B y (fun a => y root / R a) Q r hQ.le hr1 G.windows.separated
      (fun a ha => (hR a ha).2.2.2.2.2) x).trans
      (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (by positivity))
  · intro e heB
    let v := G.incidence.src e
    let w := G.incidence.dst e
    have hb := internal_vertices heB
    have hv := (hR v hb.1).1
    have hw := (hR w hb.2).1
    obtain ⟨hp, hq, hpT, _⟩ := label_bounds G e
    have hpq : 0 < labelRatio G.incidence e := div_pos hp hq
    let s := N * Real.log (((G.incidence.q e : ℝ) * (y root / R w)) /
      ((G.incidence.p e : ℝ) * (y root / R v)))
    change |s| ≤ K * r ∧ X.IsAdapted (A e) ∧ _ ∧ _
    have hs : s = TransportSpec.transportedGap G R e := by
      change N * Real.log (((G.incidence.q e : ℝ) * (y root / R w)) /
        ((G.incidence.p e : ℝ) * (y root / R v))) =
        N * Real.log (((G.incidence.q e : ℝ) * R v) / ((G.incidence.p e : ℝ) * R w))
      congr 2
      field_simp [(hy root).ne', hp.ne', hv.ne', hw.ne']
    have hsBound := transported_gap_bound G hr1 hN root e hv hw (by
      intro a ha
      rcases ha with rfl | rfl
      · exact (hR v hb.1).2.1
      · exact (hR w hb.2).2.1)
    have hna : ∀ t, varg e t = ((R w)⁻¹ / labelRatio G.incidence e) * t := by
      intro t
      dsimp [varg, warg, w]
      ring
    have hA : X.IsAdapted (A e) := by
      have h₁ : X.IsAdapted (fun t => P v (varg e t)) := by
        simpa only [← hna, add_zero] using
          affine_adapted _ (hP v hb.1) ((R w)⁻¹ / labelRatio G.incidence e) 0
      have h₂ : X.IsAdapted (fun t => edgeError G J e (varg e t)) := by
        simpa only [← hna, add_zero] using
          affine_adapted _ (edge_error_data G J e).1 ((R w)⁻¹ / labelRatio G.incidence e) 0
      have h₃ : X.IsAdapted (fun t => P w (warg e t)) := by
        simpa only [warg, w, div_eq_mul_inv, mul_comm, add_zero] using
          affine_adapted _ (hP w hb.2) (R w)⁻¹ 0
      have hg := Word.adaptedGroup L k X.toFilteredLieGroup
      exact hg.2.1 _ _ (hg.2.1 _ _ (hg.2.2 _ h₁) h₂) h₃
    have hstep t := edge_identity_rescale G J T₁ η he e (varg e t)
    have hw₁ t : labelRatio G.incidence e * varg e t = warg e t := by
      dsimp [varg]
      field_simp
    have hw₂ t : R w * warg e t = t := by
      change R w * (t / R w) = t
      field_simp [hw.ne']
    have hv₁ t : R v * varg e t = Real.exp (s / N) * t := by
      rw [hs]
      change R v * ((t / R w) / ((G.incidence.p e : ℝ) / G.incidence.q e)) =
        Real.exp ((N * Real.log (((G.incidence.q e : ℝ) * R v) /
          ((G.incidence.p e : ℝ) * R w))) / N) * t
      rw [mul_div_cancel_left₀ _ hN.ne', Real.exp_log (div_pos (mul_pos hq hv) (mul_pos hp hw))]
      field_simp [hw.ne', hp.ne', hq.ne']
      <;> ring
    refine ⟨by rw [hs]; exact hsBound.trans (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith)
      (by positivity)), hA, ?_, ?_⟩
    · refine (hSamples G.basis _ (centered_adapted _ hA _ _) S h2 Da ?_).trans
        (pow_le_pow_right₀ hs1 (by dsimp [D]; omega))
      intro i j
      let t := y root + (r : ℝ) * (i : ℕ)
      have hwi : (R w)⁻¹ ≤ U := by
        simpa only [inv_inv] using (inv_le_inv₀ hw (inv_pos.mpr hU)).2 (hR w hb.2).2.2.1
      have hwDist : |warg e t - y w| ≤ (U * k + Q) * r := by
        have hl := affine_distance (t := t) (y := y root) (z := y w)
          (inv_pos.mpr hw).le hwi (by simpa only [div_eq_mul_inv, mul_comm] using (hR w hb.2).2.2.2.2.2)
        calc
          _ ≤ U * |t - y root| + Q * r := by simpa only [warg, w, div_eq_mul_inv, mul_comm] using hl
          _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (hsamp root i) hU.le]
      let a := (G.incidence.q e : ℝ) / G.incidence.p e
      have ha : 0 < a := div_pos hq hp
      have ha2 : a ≤ 2 := by
        dsimp [a]
        rw [div_le_iff₀ hp]
        linarith [(G.comparison e).2.1.2.2]
      have hδ : |a * y w - y v| ≤ F.discrepancy := by
        rw [show a * y w - y v =
            -((G.incidence.p e : ℝ) * y v - (G.incidence.q e : ℝ) * y w) / G.incidence.p e by
              dsimp [a]; field_simp; ring,
            abs_div, abs_neg, abs_of_pos hp, div_le_iff₀ hp]
        exact (G.position_comparison e).trans (mul_le_mul_of_nonneg_left hpT F.discrepancy_pos.le)
      have hvDist : |varg e t - y v| ≤ Cwin * r := by
        have hArg : varg e t = a * warg e t := by
          dsimp [varg, labelRatio, a]
          field_simp [hp.ne', hq.ne']
        rw [hArg]
        have h := affine_distance (r := (1 : ℝ)) (t := warg e t) ha.le ha2 (by simpa using hδ)
        simp only [mul_one] at h
        calc
          _ ≤ 2 * |warg e t - y w| + F.discrepancy := h
          _ ≤ 2 * ((U * (k : ℝ) + Q) * r) + F.discrepancy :=
            add_le_add (mul_le_mul_of_nonneg_left hwDist (show (0 : ℝ) ≤ 2 by norm_num)) le_rfl
          _ ≤ Cwin * r := by
            dsimp [Cwin]
            nlinarith only [mul_nonneg F.discrepancy_pos.le (sub_nonneg.mpr hr1),
              mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg (α := ℝ) r)]
      have hwDist' : |warg e t - y w| ≤ Cwin * r := by
        apply hwDist.trans (mul_le_mul_of_nonneg_right _ (by positivity))
        dsimp [Cwin]
        nlinarith [F.discrepancy_pos, mul_nonneg hU.le (Nat.cast_nonneg (α := ℝ) k)]
      have heDist : |varg e t - y v| ≤ S ^ 2 := by
        refine hvDist.trans ((mul_le_mul_of_nonneg_left hrad hCwin).trans ?_)
        rw [← mul_assoc, pow_two]
        exact mul_le_mul_of_nonneg_right hwinS' (by positivity)
      have hprod := hTriple G.lattice G.basis (S ^ Cm) S h2 le_rfl hmodel
        [(P v (varg e t))⁻¹, edgeError G J e (varg e t), P w (warg e t)]
        (by simpa using (show (3 : ℝ) ≤ S ^ 2 by nlinarith)) ?_ j
      · simpa [A, v, w, t, mul_assoc] using hprod
      · intro x hx l
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · change |ChartSpec.logCoords G.basis ((P v (varg e t))⁻¹) l| ≤ _
          rw [logCoords_inv, abs_neg]
          exact (hPV v hb.1 _ hvDist l).trans (pow_le_pow_right₀ hs1 (le_max_left ..))
        · exact (edge_error_eval G J h2 Cm 2 hdiam e heDist l).trans
            (pow_le_pow_right₀ hs1 (le_max_right ..))
        · exact (hPV w hb.2 _ hwDist' l).trans (pow_le_pow_right₀ hs1 (le_max_left ..))
    · intro t
      have hi := hstep t
      change h v (varg e t) = edgeError G J e (varg e t) *
        h w (labelRatio G.incidence e * varg e t) * (η e : L.G) at hi
      rw [hw₁, hTrans v hb.1, hTrans w hb.2, hv₁, hw₂] at hi
      exact root_edge_identity hi

private theorem pack_transport.{u',v',w',z'} (k d Csplit Cm : ℕ) :
    ∃ (DP BP : ℕ), 1 ≤ BP ∧ ∀ (F : PositionBounds) (Cball : ℝ), 0 < Cball →
    ∃ (K s₀ : ℝ), 1 ≤ K ∧
    ∀ {L : NilpotentLieGroup.{u',v'}} {X : FilteredNilmanifold L k} {V : Type w'} {E : Type z'}
      [Fintype V] [Fintype E] (G : ComparisonGraph X d V E F) (J : Lift G)
      (retained : Finset E) (root : V) (r mstar Cgrid : ℕ) (T₁ ρ : V → ℝ → L.G)
      (edgeConstant : E → G.lattice),
      let N := TransportSpec.scale G
      let S := Real.log N
      let B := SpBallSpec.ball G.incidence retained root r
      max s₀ (d : ℝ) ≤ S →
      (1 ≤ r ∧ (r : ℝ) ≤ Cball * S ∧
        (∀ e ∈ retained, G.incidence.reverse e ∈ retained) ∧
        S⁻¹ * (B.card : ℝ) * (SpRecordsSpec.primeCount G.T : ℝ)^2 ≤
          (SpBallSpec.distinctInternalCount G.incidence retained B : ℝ) ∧
        GridDSpec.ControlledModel X G.lattice G.basis (S ^ Cm) ∧ G.diameter ≤ S ^ Cm ∧
        (∀ x, HasRescaledHeightAtMost X.toFilteredLieGroup G.basis (liftLength J)
          (N ^ Csplit) (T₁ x)) ∧
        (∀ e t, T₁ (G.incidence.src e) ((G.incidence.q e : ℝ) * t) =
          liftError J e t * T₁ (G.incidence.dst e) ((G.incidence.p e : ℝ) * t) *
            (edgeConstant e : L.G)) ∧
        0 < mstar ∧ (mstar : ℝ) ≤ S ^ Cgrid ∧
        (∀ x ∈ B, X.OnGrid (mstar : ℝ) G.lattice (ρ x) ∧
          ∀ t, J.trajectory x t = T₁ x t * ρ x t)) →
      Nonempty (BallFlowData G J B root r mstar T₁ ρ DP BP Cm Cgrid K (positionBudget F K Cball)) := by
  classical
  obtain ⟨DP, htrans⟩ := uniform_transport.{u',v',w',z'} k d Csplit Cm
  obtain ⟨BP, hBP, hmodel⟩ := comparison_lattice_model.{u',v'} k d Cm
  refine ⟨DP, BP, hBP, ?_⟩
  intro F Cball hCball
  obtain ⟨K, s₀, hK, hs₀, htrans⟩ := htrans F Cball hCball
  refine ⟨K, s₀, hK, ?_⟩
  intro L X V E _ _ G J retained root r mstar Cgrid T₁ ρ edgeConstant N S B hS hInput
  obtain ⟨hr, hrS, hsym, hDensity, hModel, hD, hHeight, hIdentity, hm, hmSize, hSplit⟩ := hInput
  have hS₂ : 2 ≤ S := hs₀.trans ((le_max_left ..).trans hS)
  have hLarge : max 2 (d : ℝ) ≤ S := max_le hS₂ ((le_max_right ..).trans hS)
  have hN : 1 < N := by
    have h := Real.log_le_self (div_pos G.Y_pos G.windows.length_pos).le
    change S ≤ N at h
    linarith
  obtain ⟨Y, AB, OB, hY, hAB, hOB, hForward, hBack, hOrig⟩ :=
    hmodel X G.lattice G.basis S hS₂ hModel
  obtain ⟨h₀, R, P, κ, A, hAdapt, hCoef, hRoot, hRroot, hTransport, hOcc, hEdge⟩ :=
    htrans G J retained root r ((le_max_left ..).trans hS) hr hrS hsym hModel hD T₁ edgeConstant hHeight hIdentity
  have hGap e (he : e ∈ SpBallSpec.internalRecords G.incidence retained B) :=
    (hEdge e he).1
  obtain ⟨Q, rep, hc, hrep, hList, hy₁, hy₂⟩ := retained_transport G retained root r hK hCball hr hrS
    hN R (fun x hx => ⟨(hTransport x hx).1, (hTransport x hx).2.1⟩) hOcc hGap
  let err e := if h : e ∈ Q then A (rep ⟨e,h⟩) else fun _ => 1
  let η e : L.G := if h : e ∈ Q then
    let E := (rep ⟨e,h⟩).val
    ((κ (G.incidence.dst E) * edgeConstant E * (κ (G.incidence.src E))⁻¹ : G.lattice) : L.G)
    else 1
  have hqDensity : S⁻¹ * (B.card : ℝ) * (SpGapsSpec.primeCount G.T : ℝ)^2 ≤ (Q.card : ℝ) := by
    rwa [← primeCount_eq, hc]
  refine ⟨⟨Y, AB, OB, h₀, R, P, κ, Q, err, η, hLarge, hr, hOB, hAB, hForward, hBack, hOrig,
    hModel.2.2.2.2.1, hAdapt, hCoef, hRoot, hRroot, hList, hy₁, hy₂, hqDensity, ?_, ?_, ?_,
    hm, hmSize, ?_⟩⟩
  · intro e he
    simpa only [err, dite_eq_left he] using (hEdge (rep ⟨e, he⟩) (rep ⟨e, he⟩).property).2.1
  · intro e he
    simpa only [err, dite_eq_left he] using (hEdge (rep ⟨e, he⟩) (rep ⟨e, he⟩).property).2.2.1
  · intro e he
    let E := rep ⟨e, he⟩
    have heq := hrep ⟨e, he⟩
    have hGapEq : SpGapsSpec.gap N (fun j => TransportSpec.position G root / R (B.equivFin.symm j)) e =
        N * Real.log (((G.incidence.q E : ℝ) * (TransportSpec.position G root / R (G.incidence.dst E))) /
          ((G.incidence.p E : ℝ) * (TransportSpec.position G root / R (G.incidence.src E)))) := by
      rcases e with ⟨a, b, p, q⟩
      simp only [SpBallSpec.recordKey, Prod.mk.injEq] at heq
      change G.incidence.src E = _ ∧ G.incidence.dst E = _ ∧ G.incidence.p E = _ ∧
        G.incidence.q E = _ at heq
      simp only [SpGapsSpec.gap, heq.1, heq.2.1, heq.2.2.1, heq.2.2.2]
      rfl
    refine ⟨?_, ?_⟩
    · rw [hY]
      simp only [η, dite_eq_left he]
      exact Subtype.property _
    · intro t
      rw [hGapEq]
      simpa only [err, η, dite_eq_left he] using (hEdge E E.property).2.2.2 t
  · intro x hx
    obtain ⟨hR₁, hR₂, hd₁, hA, hB, hEq⟩ := hTransport x hx
    exact ⟨hR₁,hR₂,hd₁,hA,hB,hEq,(hSplit x hx).1,(hSplit x hx).2⟩
theorem flow_conditional.{i,u',v',w',z'}
    (kernel : kernelDescentStatement.{i,u',v'})
    (budget : SpSelectSpec.descentBudgetStatement)
    (scale : SpSelectSpec.selectScaleStatement.{i}) :
    flowStatement.{i,u',v',w',z'} := by
  classical
  intro D d k Csplit Cm Cgrid Δ hD hdD hΔ hΔ'
  obtain ⟨DP, BP, hBP, hpack⟩ := pack_transport.{u',v',w',z'} k d Csplit Cm
  let e₀ := DP + BP + 1
  let b : ℕ → ℕ := fun _ => e₀
  obtain ⟨Cgroupr, Cvecr, Cleftr, hRoot⟩ :=
    rootFlow_conditional kernel budget scale D d k k e₀ Δ b hD hdD hΔ hΔ'
      (fun _ _ _ => le_rfl) (by dsimp [b, e₀]; omega)
  obtain ⟨Cgroup, Cvector, Cleft, hend⟩ :=
    ball_with_root_flow.{u',v',w',z'} k d DP (max BP Cm) Cgroupr Cvecr (max (Cleftr 0) (Cleftr 1))
  refine ⟨Cgroup, Cvector, Cleft, ?_⟩
  intro Cball F hCball
  obtain ⟨K, st, hK, hpack⟩ := hpack F Cball hCball
  obtain ⟨s₀, hend⟩ := hend K hK
  let Cg := positionBudget F K Cball
  have hK₀ : 0 < K := by linarith
  have hUpper := F.lower_pos.trans_le F.lower_le_upper
  have hCg : 1 ≤ Cg := by
    dsimp [Cg, positionBudget]
    linarith [hCball.le, hUpper.le, mul_nonneg hUpper.le hK₀.le, div_nonneg hK₀.le F.lower_pos.le]
  intro ι l L X V E _ _ G J retained root r mstar T₁ ρ edgeConstant N S B hN hGram hInput
  let Pack (i : ι) := BallFlowData (G i) (J i) (B i) (root i) (r i) (mstar i) (T₁ i) (ρ i)
    DP BP Cm Cgrid K Cg
  let U : Set ι := {i | Nonempty (Pack i)}
  have hS : Tendsto S l atTop := Real.tendsto_log_atTop.comp hN
  have hU : U ∈ l := by
    filter_upwards [hS.eventually_ge_atTop (max st (d : ℝ)), hInput] with i hsi hi
    exact hpack (G i) (J i) (retained i) (root i) (r i) (mstar i) Cgrid
      (T₁ i) (ρ i) (edgeConstant i) hsi hi
  let l' : Filter U := comap Subtype.val l
  have hval : Tendsto (Subtype.val : U → ι) l' l := tendsto_comap
  let P (i : U) : Pack i := Classical.choice i.property
  let R : RootData.{i,u',v'} U :=
    { group := fun i => L i
      filtrationDegree := k
      dimension := d
      model := fun i => (P i).model
      basis := fun i => (P i).basis
      scale := fun i => N i
      radius := fun i => r i
      root := fun i => TransportSpec.position (G i) (root i)
      primeScale := fun i => (G i).T
      vertices := fun i => (B i).card
      positions := fun i j => TransportSpec.position (G i) (root i) /
        (P i).R ((B i).equivFin.symm j)
      records := fun i => (P i).records
      trajectory := fun i => (P i).h₀ }
  have hNR : Tendsto R.scale l' atTop := hN.comp hval
  have hSR (i : U) : 1 ≤ logScale R i := by
    have hh : 2 ≤ S i := (le_max_left ..).trans (P i).large
    change 1 ≤ S i
    linarith
  have hdR (i : U) : (d : ℝ) ≤ logScale R i := (le_max_right ..).trans (P i).large
  have hSNR (i : U) : logScale R i ≤ R.scale i :=
    Real.log_le_self (div_pos (G i).Y_pos (G i).windows.length_pos).le
  have hRootData : ∀ᶠ i in l',
      SpGapsSpec.IsRetainedList Cg (R.scale i) (R.primeScale i) (R.radius i)
        (R.positions i) (R.records i) ∧
      R.scale i / Cg ≤ R.root i ∧ R.root i ≤ Cg * R.scale i ∧
      (logScale R i)⁻¹ * (R.vertices i : ℝ) * (SpGapsSpec.primeCount (R.primeScale i) : ℝ)^2
        ≤ ((R.records i).card : ℝ) :=
    Eventually.of_forall fun i => ⟨(P i).list_ok, (P i).root_left, (P i).root_right, (P i).density⟩
  have hPoly : LogPolynomialWith l' R k e₀ R.trajectory :=
    Eventually.of_forall fun i => center_root_polynomial (G i).basis (P i).basis.basis
      (hSR i) (hSNR i) (hdR i) (P i).backward (P i).h₀_adapted (P i).h₀_height
  have hErr : ControlledWith l' R b (fun i (e : ↥(R.records i)) => (P i).err e) := by
    intro C hC j
    obtain ⟨M, hM, hJet⟩ := centered_log_jet (k := k) (d := d) j C hC.le
    have hT := (Real.tendsto_log_atTop.comp hNR).eventually_ge_atTop ((d : ℝ) * M)
    filter_upwards [hT] with i hi e t ht m
    let p := P i
    have hS : 0 ≤ S i := zero_le_one.trans (hSR i)
    have hr : (1 : ℝ) ≤ r i := by exact_mod_cast p.radius_ge
    have hjets := hJet (G i).basis (p.err e) (TransportSpec.position (G i) (root i)) (r i)
      (S i ^ DP) t (p.err_adapted e e.property) hr (p.err_height e e.property) ht (by positivity)
    have h := log_jet_change p.basis.basis (G i).basis
      (by positivity : 0 ≤ M * S i ^ DP) (by positivity : 0 ≤ S i ^ BP)
      (fun i₁ i₂ => height_le_abs_bound (p.backward i₁ i₂)) hjets m j le_rfl
    refine ⟨h.1, h.2.trans ?_⟩
    change (d : ℝ) * (S i ^ BP * (M * S i ^ DP)) ≤ S i ^ e₀
    calc
      _ = ((d : ℝ) * M) * (S i ^ DP * S i ^ BP) := by ring
      _ ≤ S i * (S i ^ DP * S i ^ BP) := mul_le_mul_of_nonneg_right hi (by positivity)
      _ = _ := by dsimp [e₀]; rw [pow_succ', pow_add]
  have hHeight : ∀ᶠ i in l',
      (R.basis i).structureConstantsHeightAtMost (logScale R i ^ b 0) ∧
      ‖ChartSpec.logCoords (R.basis i).basis (R.trajectory i (R.root i))‖ ≤ logScale R i ^ b 0 := by
    apply Eventually.of_forall
    intro i
    let p := P i
    have hS : 0 ≤ S i := zero_le_one.trans (hSR i)
    refine ⟨fun l j m => height_mono (p.basis_height l j m)
      (pow_le_pow_right₀ (hSR i) (by dsimp [b, e₀]; omega)), ?_⟩
    apply (pi_norm_le_iff_of_nonneg (pow_nonneg hS _)).2
    intro j
    change |p.basis.basis.repr ((L i).log (p.h₀ (R.root i))) j| ≤ S i ^ e₀
    calc
      _ ≤ (d : ℝ) * (S i ^ DP * S i ^ BP) := basis_change_bound p.basis.basis (G i).basis
        (by positivity) (fun i₁ i₂ => height_le_abs_bound (p.backward i₁ i₂)) p.root_bound j
      _ ≤ S i * (S i ^ DP * S i ^ BP) := mul_le_mul_of_nonneg_right (hdR i) (by positivity)
      _ = _ := by dsimp [e₀]; rw [pow_succ', pow_add]
  have hIdentity : ∀ᶠ i in l', ∀ e ∈ R.records i, (P i).constant e ∈ (R.model i).lattice ∧
      ∀ t, R.trajectory i (dilation R i 0 1 e * t) =
        (P i).err e t * R.trajectory i t * (P i).constant e := by
    apply Eventually.of_forall
    intro i e he
    simpa only [dilation, sub_zero, one_mul] using (P i).edge_identity e he
  obtain ⟨Kstar, Vstar, L₀, hControl, hKstar, hEquality⟩ :=
    hRoot Cg hCg l' R (fun i => (P i).err) (fun i => (P i).constant) rfl rfl hNR
      (Asymptotics.IsLittleO.comp_tendsto hGram hval) hRootData hPoly hErr hHeight hIdentity
  have hlarg := (hS.comp hval).eventually_ge_atTop s₀
  have hCwin : 0 < 2 * K := by positivity
  have hFinish : ∀ᶠ i : U in l', OnTransportedBall (G (i : ι)) (J i) (B i) (root i) (T₁ i) (ρ i)
      (mstar i) Cgrid Cgroup Cvector Cleft := by
    filter_upwards [hlarg, hKstar, hControl (2 * K) hCwin 0, hControl (2 * K) hCwin 1,
      hEquality (2 * K) hCwin] with i hi hk hj₀ hj₁ he
    let p := P i
    have hle {n : ℕ} (hn : n ≤ max BP Cm) :
        S i ^ n ≤ S i ^ max BP Cm := pow_le_pow_right₀ (hSR i) hn
    refine hend (G i) (J i) (B i) (root i) (T₁ i) (ρ i) (mstar i) Cgrid
      (Kstar i) (Vstar i) p.h₀ (L₀ i) p.R p.P p.κ (r i) p.basis p.originalBasis
      hi (by exact_mod_cast p.radius_ge)
      (fun x y z => height_mono (p.original_height x y z) (hle (le_max_left ..)))
      (fun x y => height_mono (p.forward x y) (hle (le_max_left ..)))
      (fun x y => height_mono (p.original x y) (hle (le_max_left ..)))
      (fun x y z => height_mono (p.structure_height x y z) (hle (le_max_right ..)))
      hk.1 hk.2.1 hk.2.2.1 hk.2.2.2 he ?_ p.grid_pos p.grid_bound p.root_ratio p.vertex_data
    intro t ht j n hn
    have hcast : ∀ {q q' : ℕ}, q ≤ q' → logScale R i ^ q ≤ logScale R i ^ q' :=
      fun h => pow_le_pow_right₀ (hSR i) h
    interval_cases n
    · exact ⟨(hj₀ () t ht j).1, (hj₀ () t ht j).2.trans (hcast (le_max_left ..))⟩
    · exact ⟨(hj₁ () t ht j).1, (hj₁ () t ht j).2.trans (hcast (le_max_right ..))⟩
  have hMap : l'.map (Subtype.val : U → ι) = l :=
    Filter.map_comap_of_mem (by rwa [Subtype.range_coe])
  rw [← hMap]
  exact hFinish

end

end LocalUniformity.Flow

universe v8_closure_2b3993e78ffb1299_u0 v8_closure_2b3993e78ffb1299_u1 v8_closure_2b3993e78ffb1299_u2 v8_closure_2b3993e78ffb1299_u3 v8_closure_2b3993e78ffb1299_u4
theorem _root_.«LocalUniformity».«Flow».«flow» : _root_.«LocalUniformity».«FlowSpec».«flowStatement».{v8_closure_2b3993e78ffb1299_u0, v8_closure_2b3993e78ffb1299_u1, v8_closure_2b3993e78ffb1299_u2, v8_closure_2b3993e78ffb1299_u3, v8_closure_2b3993e78ffb1299_u4} :=
  @_root_.«LocalUniformity».«Flow».«flow_conditional».{v8_closure_2b3993e78ffb1299_u0, v8_closure_2b3993e78ffb1299_u1, v8_closure_2b3993e78ffb1299_u2, v8_closure_2b3993e78ffb1299_u3, v8_closure_2b3993e78ffb1299_u4} (@_root_.«LocalUniformity».«SpKernel».«kernelDescent».{v8_closure_2b3993e78ffb1299_u0, v8_closure_2b3993e78ffb1299_u1, v8_closure_2b3993e78ffb1299_u2}) (@_root_.«LocalUniformity».«SpSelect».«descentBudget») (@_root_.«LocalUniformity».«SpSelect».«selectScale».{v8_closure_2b3993e78ffb1299_u0})
theorem _root_.«LocalUniformity».«Flow».«rootFlow» : _root_.«LocalUniformity».«FlowSpec».«rootFlowStatement».{v8_closure_2b3993e78ffb1299_u0, v8_closure_2b3993e78ffb1299_u1, v8_closure_2b3993e78ffb1299_u2} :=
  @_root_.«LocalUniformity».«Flow».«rootFlow_conditional».{v8_closure_2b3993e78ffb1299_u0, v8_closure_2b3993e78ffb1299_u1, v8_closure_2b3993e78ffb1299_u2} (@_root_.«LocalUniformity».«SpKernel».«kernelDescent».{v8_closure_2b3993e78ffb1299_u0, v8_closure_2b3993e78ffb1299_u1, v8_closure_2b3993e78ffb1299_u2}) (@_root_.«LocalUniformity».«SpSelect».«descentBudget») (@_root_.«LocalUniformity».«SpSelect».«selectScale».{v8_closure_2b3993e78ffb1299_u0})
