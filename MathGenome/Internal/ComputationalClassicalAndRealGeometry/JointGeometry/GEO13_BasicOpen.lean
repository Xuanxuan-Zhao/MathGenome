import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_BasicOpen
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C01_06
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C05_02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RealInstance
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.MetricSpace.Pseudo.Pi

namespace JointGeometry.GEO13_BasicOpen

noncomputable section

open OrderedRing GEO13_C01_06 Set MvPolynomial Filter
open scoped Topology BigOperators

private abbrev Coord (n : ℕ) := Fin n → ℝ
private abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℝ

private theorem semialgebraic_sign {n : ℕ} (s : Sign) (p : Poly n) :
    IsSemialgebraic {x | s.holds (eval x p)} := by
  obtain ⟨t, rfl⟩ := Term.toPolynomial_surjective p
  refine ⟨.atom s t, rfl, fun x => ?_⟩
  change s.holds (eval x t.toPolynomial) ↔ s.holds (t.eval (RingHom.id ℝ) x)
  rw [← eval₂_id, ← Term.eval_toPolynomial]

private theorem semialgebraic_inter {n : ℕ} {S T : Set (Coord n)}
    (hS : IsSemialgebraic S) (hT : IsSemialgebraic T) :
    IsSemialgebraic (S ∩ T) := by
  obtain ⟨φ, hφ, eφ⟩ := hS
  obtain ⟨ψ, hψ, eψ⟩ := hT
  exact ⟨.conj φ ψ, (Bool.and_eq_true _ _).mpr ⟨hφ, hψ⟩,
    fun x => (eφ x).and (eψ x)⟩

/-- A rational map is used only on the domain where all denominators are nonzero. -/
private theorem semialgebraic_rational_graph {n m : ℕ} {S : Set (Coord n)}
    (hS : IsSemialgebraic S) (a b : Fin m → Poly n)
    (hb : ∀ x ∈ S, ∀ i, eval x (b i) ≠ 0) :
    IsSemialgebraicMap (fun (x : S) i => eval x.val (a i) / eval x.val (b i)) := by
  let input : Fin n → Fin (n + m) := Fin.castAdd m
  let output : Fin m → Fin (n + m) := Fin.natAdd n
  let eqn (i : Fin m) : Poly (n + m) :=
    X (output i) * rename input (b i) - rename input (a i)
  have hpre : IsSemialgebraic {y : Coord (n + m) | y ∘ input ∈ S} := by
    simpa [IsSemialgebraic, Set.preimage, Function.comp_def, eval₂_X] using
      semialgebraic_polynomial_preimage (RingHom.id ℝ) hS (fun i => X (input i))
  have heq : IsSemialgebraic (⋂ i, {y : Coord (n + m) | eval y (eqn i) = 0}) :=
    (semialgebraic_finiteBoolean (RingHom.id ℝ) _ (fun i =>
      semialgebraic_sign .zero (eqn i))).1
  have hset :
      OrderedRing.graphOn (fun (x : S) i => eval x.val (a i) / eval x.val (b i)) =
        {y | y ∘ input ∈ S} ∩ ⋂ i, {y | eval y (eqn i) = 0} := by
    ext y
    simp only [OrderedRing.graphOn, mem_range, mem_inter_iff, mem_ofPred_eq, mem_iInter,
      eqn, map_sub, map_mul, eval_X, eval_rename, sub_eq_zero]
    constructor
    · rintro ⟨x, rfl⟩
      have hinput : Fin.append x.val (fun i => eval x.val (a i) / eval x.val (b i)) ∘
          input = x.val := by funext j; simp [input]
      rw [hinput]
      exact ⟨x.property, fun i => by
        simp [output, div_mul_cancel₀ _ (hb _ x.property i)]⟩
    · rintro ⟨hy, he⟩
      refine ⟨⟨y ∘ input, hy⟩, ?_⟩
      funext j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · exact Fin.append_left _ _ _
      · rw [Fin.append_right]
        exact ((eq_div_iff (hb _ hy i)).mpr (he i)).symm
  rw [IsSemialgebraicMap, hset]
  exact semialgebraic_inter hpre heq

private theorem semialgebraic_rational_image {n m : ℕ} {S : Set (Coord n)}
    (hS : IsSemialgebraic S) (a b : Fin m → Poly n)
    (hb : ∀ x ∈ S, ∀ i, eval x (b i) ≠ 0) :
    IsSemialgebraic ((fun (x : Coord n) i => eval x (a i) / eval x (b i)) '' S) := by
  let r : Fin m ↪ Fin (n + m) := ⟨Fin.natAdd n, Fin.natAdd_injective m n⟩
  have h := semialgebraic_projection (RingHom.id ℝ) (semialgebraic_rational_graph hS a b hb) r
  have he : ((fun x : Coord (n + m) => x ∘ r) ''
      OrderedRing.graphOn (fun (x : S) i => eval x.val (a i) / eval x.val (b i))) =
      ((fun (x : Coord n) i => eval x (a i) / eval x (b i)) '' S) := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x.val, x.property, by funext i; simp [r]⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, ⟨⟨x, hx⟩, rfl⟩, by funext i; simp [r]⟩
  exact he ▸ h

private theorem semialgebraic_coordinate {n : ℕ} {S : Set (Coord n)}
    (hS : IsSemialgebraic S) (j : Fin n) :
    IsSemialgebraicMap (fun (x : S) (_ : Fin 1) => x.val j) := by
  simpa only [eval_X, map_one, div_one] using
    semialgebraic_rational_graph hS (fun _ : Fin 1 => X j) (fun _ => 1)
      (fun _ _ _ => by simp)

private theorem semialgebraic_closure {n : ℕ} {S : Set (Coord n)}
    (hS : IsSemialgebraic S) : IsSemialgebraic (closure S) := by
  have h := (semialgebraic_topological_operations (RingHom.id ℝ) hS).1
  change IsSemialgebraic
    (@closure _ (@Pi.topologicalSpace _ _ (fun _ => Preorder.topology ℝ)) S) at h
  rw [← OrderTopology.topology_eq_generate_intervals (α := ℝ)] at h
  exact h

private theorem real_power_inequality {n : ℕ} {S : Set (Coord n)}
    (hS : IsSemialgebraic S) (hc : IsClosed S)
    (hb : ∃ B : ℝ, ∀ x ∈ S, ∀ i, |x i| ≤ B) (a b : Fin n)
    (hz : ∀ x ∈ S, x a = 0 → x b = 0) :
    ∃ (N : ℕ) (c : ℝ), 0 < N ∧ 0 < c ∧ ∀ x ∈ S, |x b| ^ N ≤ c * |x a| := by
  have power := @GEO13_C05_02.semialgebraic_power_inequality ℝ _ _ _ _ n S
    (fun x => x.val a) (fun x => x.val b)
  have htop : Preorder.topology ℝ = (inferInstance : TopologicalSpace ℝ) :=
    (OrderTopology.topology_eq_generate_intervals (α := ℝ)).symm
  rw [htop] at power
  obtain ⟨N, c, hN, hc', h⟩ := power hc hb hS (semialgebraic_coordinate hS a)
    (semialgebraic_coordinate hS b) ((continuous_apply a).comp continuous_subtype_val)
    ((continuous_apply b).comp continuous_subtype_val) (fun x => hz x.val x.property)
  exact ⟨N, c, hN, hc', fun x hx => h ⟨x, hx⟩⟩

private theorem extend_pattern {n k : ℕ} (U : Set (Coord n))
    (hU : IsOpen U) (hsemi : IsSemialgebraic U) (p q : Fin k → Poly n)
    (hpattern : ∀ x, (∀ i, 0 < eval x (p i)) → (∀ i, eval x (q i) = 0) → x ∈ U) :
    ∃ r : Poly n,
      (∀ x, (∀ i, 0 < eval x (p i)) → (∀ i, eval x (q i) = 0) → 0 < eval x r) ∧
      (∀ x, (∀ i, 0 < eval x (p i)) → 0 < eval x r → x ∈ U) := by
  classical
  let D : Poly n := 1 + ∑ i : Fin n, X i ^ 2
  let A : Poly n := ∑ i, q i ^ 2
  let B : Poly n := ∏ i, p i
  let S : Set (Coord n) := {x | x ∉ U ∧ ∀ i, 0 < eval x (p i)}
  have hpos := (semialgebraic_finiteBoolean (RingHom.id ℝ) _
      (fun i => semialgebraic_sign .positive (p i))).1
  rw [iInter_ofPred] at hpos
  have hS : IsSemialgebraic S := semialgebraic_inter
    (semialgebraic_compl (RingHom.id ℝ) hsemi) hpos
  have hD (x : Coord n) : 1 ≤ eval x D := by
    simp only [D, map_add, map_one, map_sum, map_pow, eval_X, le_add_iff_nonneg_right]
    exact Finset.sum_nonneg fun i _ => sq_nonneg (x i)
  have hA (x : Coord n) : 0 ≤ eval x A := by
    simp only [A, map_sum, map_pow]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have hB (x : Coord n) (hx : ∀ i, 0 < eval x (p i)) : 0 < eval x B := by
    simp only [B, map_prod]
    exact Finset.prod_pos fun i _ => hx i
  -- Append the radial coordinate and the two bounded quantities to compare.
  let s := Fin.natAdd n (0 : Fin 3)
  let f := Fin.natAdd n (1 : Fin 3)
  let g := Fin.natAdd n (2 : Fin 3)
  let a : Fin (n + 3) → Poly n := Fin.append X ![1, A, B]
  let b : Fin (n + 3) → Poly n := Fin.append (fun _ => D) ![D, 1 + A, D * (1 + B)]
  let e (x : Coord n) (i : Fin (n + 3)) : ℝ := eval x (a i) / eval x (b i)
  have ez (x : Coord n) (i : Fin n) : e x (Fin.castAdd 3 i) = x i / eval x D := by simp [e, a, b]
  have es (x : Coord n) : e x s = 1 / eval x D := by simp [e, a, b, s]
  have ef (x : Coord n) : e x f = eval x A / (1 + eval x A) := by simp [e, a, b, f]
  have eg (x : Coord n) : e x g = eval x B / (eval x D * (1 + eval x B)) := by simp [e, a, b, g]
  have hden (x : Coord n) (hx : x ∈ S) (i : Fin (n + 3)) : eval x (b i) ≠ 0 := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa [b] using (show eval x D ≠ 0 by linarith [hD x])
    · fin_cases j <;> simp [b]
      all_goals first | linarith [hD x] | linarith [hA x] |
        exact ⟨by linarith [hD x], by linarith [hB x hx.2]⟩
  let Y := closure (e '' S)
  have hY : IsSemialgebraic Y := semialgebraic_closure (semialgebraic_rational_image hS a b hden)
  have hclosed : IsClosed Y := isClosed_closure
  have hsn (x : Coord n) : 0 ≤ e x s := by
    rw [es]
    exact div_nonneg zero_le_one (by linarith [hD x])
  have hfn (x : Coord n) : 0 ≤ e x f := by
    rw [ef]
    exact div_nonneg (hA x) (by linarith [hA x])
  have hgn (x : Coord n) (hx : x ∈ S) : 0 ≤ e x g := by
    rw [eg]
    have : 0 < eval x D := by linarith [hD x]
    have := hB x hx.2
    positivity
  have hgs (x : Coord n) (hx : x ∈ S) : e x g ≤ e x s := by
    have hd : 0 < eval x D := by linarith [hD x]
    have hb' := hB x hx.2
    rw [eg, es, div_mul_eq_div_div_swap]
    exact div_le_div_of_nonneg_right ((div_le_one₀ (by positivity)).mpr (by linarith)) hd.le
  have hes (x : Coord n) : e x s ≤ 1 := by
    rw [es]
    exact (div_le_one₀ (by linarith [hD x])).mpr (hD x)
  have heb (x : Coord n) (hx : x ∈ S) (i : Fin (n + 3)) : |e x i| ≤ 1 := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have hsq : x j ^ 2 ≤ ∑ l : Fin n, x l ^ 2 :=
        Finset.single_le_sum (f := fun l : Fin n => x l ^ 2) (fun l _ => sq_nonneg _) (Finset.mem_univ j)
      have heval : eval x D = 1 + ∑ l : Fin n, x l ^ 2 := by simp [D]
      rw [ez, abs_div, abs_of_nonneg (show 0 ≤ eval x D by linarith [hD x]), div_le_one₀ (by linarith [hD x])]
      rw [heval]
      nlinarith [sq_nonneg (|x j| - 1), sq_abs (x j)]
    · fin_cases j
      · exact (abs_of_nonneg (hsn x)).trans_le (hes x)
      · rw [show Fin.natAdd n _ = f by rfl, abs_of_nonneg (hfn x), ef]
        exact (div_le_one₀ (by linarith [hA x])).mpr (by linarith)
      · exact (abs_of_nonneg (hgn x hx)).trans_le ((hgs x hx).trans (hes x))
  have hbY : ∃ t : ℝ, ∀ y ∈ Y, ∀ i, |y i| ≤ t := by
    refine ⟨1, fun y hy i => ?_⟩
    have hsub : e '' S ⊆ {z | |z i| ≤ (1 : ℝ)} :=
      fun z ⟨x, hx, hz⟩ => hz ▸ heb x hx i
    exact closure_minimal hsub (isClosed_le ((continuous_apply i).abs) continuous_const) hy
  have hzY (y : Coord (n + 3)) (hy : y ∈ Y) (hyf : y f = 0) : y g = 0 := by
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hy
    choose v hv huv using hu
    have hc (i : Fin (n + 3)) : Tendsto (fun j => u j i) atTop (𝓝 (y i)) :=
      ((continuous_apply i).tendsto y).comp hlim
    have hys : 0 ≤ y s := ge_of_tendsto' (hc s) (fun j => huv j ▸ hsn (v j))
    have hyg : 0 ≤ y g := ge_of_tendsto' (hc g) (fun j => huv j ▸ hgn (v j) (hv j))
    -- At infinity the bound by the radial coordinate forces the last coordinate to vanish.
    rcases hys.eq_or_lt with hs0 | hs
    · have hle := le_of_tendsto_of_tendsto' (hc g) (hc s)
        (fun j => huv j ▸ hgs (v j) (hv j))
      exact le_antisymm (hle.trans hs0.ge) hyg
    · -- A positive radial coordinate recovers a finite point in the closed complement.
      let z : Coord n := fun i => y (Fin.castAdd 3 i) / y s
      have hvlim : Tendsto v atTop (𝓝 z) := by
        apply tendsto_pi_nhds.mpr
        intro i
        have hdiv := (hc (Fin.castAdd 3 i)).div (hc s) hs.ne'
        convert hdiv using 1
        funext j
        change v j i = u j (Fin.castAdd 3 i) / u j s
        rw [← huv j, ez, es]
        have hd : eval (v j) D ≠ 0 := by linarith [hD (v j)]
        field_simp
      have hout : z ∈ Uᶜ :=
        hU.isClosed_compl.mem_of_tendsto hvlim (Eventually.of_forall fun j => (hv j).1)
      have hEval (P : Poly n) : Tendsto (fun j => eval (v j) P) atTop (𝓝 (eval z P)) :=
        ((MvPolynomial.continuous_eval P).tendsto z).comp hvlim
      have hAs : eval z A = 0 := by
        have ht := (hc f).mul ((tendsto_const_nhds (x := (1 : ℝ))).add (hEval A))
        have he : (fun j => u j f * (1 + eval (v j) A)) = fun j => eval (v j) A := by
          funext j
          rw [← huv j, ef, div_mul_cancel₀]
          linarith [hA (v j)]
        change Tendsto (fun j => u j f * (1 + eval (v j) A)) atTop
          (𝓝 (y f * (1 + eval z A))) at ht
        rw [he, hyf, zero_mul] at ht
        exact tendsto_nhds_unique (hEval A) ht
      have hq (i : Fin k) : eval z (q i) = 0 := by
        have hi : eval z (q i) ^ 2 ≤ eval z A := by
          simp only [A, map_sum, map_pow]
          exact Finset.single_le_sum (fun j _ => sq_nonneg (eval z (q j))) (Finset.mem_univ i)
        rw [hAs] at hi
        nlinarith
      have hp' (i : Fin k) : 0 ≤ eval z (p i) :=
        ge_of_tendsto' (hEval (p i)) (fun j => ((hv j).2 i).le)
      have hBz : eval z B = 0 := by
        by_contra hn
        apply hout
        refine hpattern z (fun i => (hp' i).lt_of_ne (fun h => hn ?_)) hq
        simp only [B, map_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) h.symm
      have ht := (hc g).mul ((hEval D).mul ((tendsto_const_nhds (x := (1 : ℝ))).add (hEval B)))
      have he : (fun j => u j g * (eval (v j) D * (1 + eval (v j) B))) = fun j => eval (v j) B := by
        funext j
        rw [← huv j, eg, div_mul_cancel₀]
        have : 0 < eval (v j) D := by linarith [hD (v j)]
        have := hB _ (hv j).2
        positivity
      change Tendsto (fun j => u j g * (eval (v j) D * (1 + eval (v j) B))) atTop
        (𝓝 (y g * (eval z D * (1 + eval z B)))) at ht
      rw [he, hBz, add_zero, mul_one] at ht
      have hprod : y g * eval z D = 0 := (tendsto_nhds_unique (hEval B) ht).symm.trans hBz
      exact (mul_eq_zero.mp hprod).resolve_right (by linarith [hD z])
  obtain ⟨N, c, hN, hc, hpow⟩ := real_power_inequality hY hclosed hbY f g hzY
  -- Reverse the power inequality after clearing the positive denominator.
  let r := B ^ N - C c * (D * (1 + B)) ^ N * A
  refine ⟨r, ?_, ?_⟩
  · intro x hp hq
    have ha : eval x A = 0 := by simp [A, hq]
    simpa [r, ha] using pow_pos (hB x hp) N
  · intro x hp hr
    by_contra hxu
    have hx : x ∈ S := ⟨hxu, hp⟩
    have hle := hpow (e x) (subset_closure (mem_image_of_mem e hx))
    rw [abs_of_nonneg (hgn x hx), abs_of_nonneg (hfn x), eg, ef, div_pow] at hle
    have hd : 0 < eval x D := by linarith [hD x]
    have hb := hB x hp
    have ha := hA x
    have ha' : eval x A / (1 + eval x A) ≤ eval x A := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [sq_nonneg (eval x A)]
    have hle' := hle.trans (mul_le_mul_of_nonneg_left ha' hc.le)
    have hfinal := (div_le_iff₀ (show 0 < (eval x D * (1 + eval x B)) ^ N by positivity)).mp hle'
    simp only [r, map_sub, map_mul, map_pow, eval_C, map_add, map_one, sub_pos] at hr
    exact (not_lt_of_ge (by simpa only [mul_right_comm] using hfinal)) hr

private theorem finite_tests {n : ℕ} (φ : Formula ℝ n) (hφ : φ.IsQF) :
    ∃ P : Finset (Poly n), ∀ (x y : Coord n),
      (∀ p ∈ P, ∀ s : Sign, s.holds (eval x p) ↔ s.holds (eval y p)) →
      (φ.realize (RingHom.id ℝ) x ↔ φ.realize (RingHom.id ℝ) y) := by
  classical
  induction φ with
  | atom s t =>
    refine ⟨{t.toPolynomial}, fun x y h => ?_⟩
    change s.holds (t.eval (RingHom.id ℝ) x) ↔ s.holds (t.eval (RingHom.id ℝ) y)
    rw [← Term.eval_toPolynomial, ← Term.eval_toPolynomial, eval₂_id, eval₂_id]
    exact h t.toPolynomial (Finset.mem_singleton_self _) s
  | verum => exact ⟨∅, fun _ _ _ => Iff.rfl⟩
  | falsum => exact ⟨∅, fun _ _ _ => Iff.rfl⟩
  | neg ψ ih =>
    obtain ⟨P, hP⟩ := ih hφ
    exact ⟨P, fun x y h => (hP x y h).not⟩
  | conj ψ χ ihψ ihχ =>
    simp only [Formula.IsQF, Formula.isQF, Bool.and_eq_true] at hφ
    obtain ⟨P, hP⟩ := ihψ hφ.1
    obtain ⟨Q, hQ⟩ := ihχ hφ.2
    exact ⟨P ∪ Q, fun x y h =>
      (hP x y fun p hp => h p (Finset.mem_union_left _ hp)).and
        (hQ x y fun q hq => h q (Finset.mem_union_right _ hq))⟩
  | disj ψ χ ihψ ihχ =>
    simp only [Formula.IsQF, Formula.isQF, Bool.and_eq_true] at hφ
    obtain ⟨P, hP⟩ := ihψ hφ.1
    obtain ⟨Q, hQ⟩ := ihχ hφ.2
    exact ⟨P ∪ Q, fun x y h =>
      (hP x y fun p hp => h p (Finset.mem_union_left _ hp)).or
        (hQ x y fun q hq => h q (Finset.mem_union_right _ hq))⟩
  | ex ψ ih => cases hφ
  | all ψ ih => cases hφ

local instance : Fintype Sign :=
  ⟨{.negative, .zero, .positive}, by intro s; cases s <;> simp⟩

private def signOf (a : ℝ) : Sign :=
  if a < 0 then .negative else if a = 0 then .zero else .positive

private theorem signOf_eq_iff (a : ℝ) (s : Sign) : signOf a = s ↔ s.holds a := by
  cases s <;> simp only [signOf, Sign.holds] <;> split_ifs <;> simp_all <;> (try linarith)
  exact lt_of_le_of_ne (by assumption) (Ne.symm (by assumption))

private def positiveTest {n : ℕ} (s : Sign) (p : Poly n) : Poly n :=
  match s with
  | .positive => p
  | .negative => -p
  | .zero => 1

private def zeroTest {n : ℕ} (s : Sign) (p : Poly n) : Poly n :=
  match s with
  | .zero => p
  | _ => 0

private theorem tests_iff {n : ℕ} (s : Sign) (p : Poly n) (x : Coord n) :
    (0 < eval x (positiveTest s p) ∧ eval x (zeroTest s p) = 0) ↔
      signOf (eval x p) = s := by
  rw [signOf_eq_iff]
  cases s <;> simp [positiveTest, zeroTest, Sign.holds]

/-- An open semialgebraic set in real coordinate space is a finite union of
sets defined by simultaneous strict polynomial inequalities. -/
theorem basicOpen : Specs.JointGeometry.GEO13_BasicOpen.BasicOpen := by
  classical
  intro n U hU hsemi
  obtain ⟨φ, hφ, hreal⟩ := hsemi
  obtain ⟨P, hP⟩ := finite_tests φ hφ
  let k := Fintype.card (↥P)
  let e : Fin k ≃ ↥P := (Fintype.equivFin (↥P)).symm
  let t (i : Fin k) : Poly n := (e i).val
  let code (x : Coord n) (i : Fin k) : Sign := signOf (eval x (t i))
  have hcode (x y : Coord n) (h : code x = code y) : x ∈ U ↔ y ∈ U := by
    rw [hreal, hreal]
    refine hP x y (fun p hp s => ?_)
    obtain ⟨i, hi⟩ := e.surjective ⟨p, hp⟩
    have hp' : t i = p := congrArg Subtype.val hi
    rw [← signOf_eq_iff, ← signOf_eq_iff, ← hp']
    exact iff_of_eq (congrArg (fun c => c i = s) h)
  let Good := {σ : Fin k → Sign // ∀ x : Coord n, code x = σ → x ∈ U}
  let : Fintype Good := Fintype.ofFinite Good
  let p (σ : Good) (i : Fin k) := positiveTest (σ.val i) (t i)
  let q (σ : Good) (i : Fin k) := zeroTest (σ.val i) (t i)
  have hpat (σ : Good) (x : Coord n) :
      ((∀ i, 0 < eval x (p σ i)) ∧ (∀ i, eval x (q σ i) = 0)) ↔ code x = σ.val := by
    rw [funext_iff]
    exact ⟨fun h i => (tests_iff _ _ _).mp ⟨h.1 i, h.2 i⟩,
      fun h => ⟨fun i => ((tests_iff _ _ _).mpr (h i)).1,
        fun i => ((tests_iff _ _ _).mpr (h i)).2⟩⟩
  choose r hr using fun σ : Good =>
    extend_pattern U hU ⟨φ, hφ, hreal⟩ (p σ) (q σ)
      (fun x hp hq => σ.property x ((hpat σ x).mp ⟨hp, hq⟩))
  let E := (Fintype.equivFin Good).symm
  refine ⟨Fintype.card Good, fun _ => k + 1, fun i => Fin.snoc (p (E i)) (r (E i)), ?_⟩
  intro x
  constructor
  · intro hx
    let σ : Good := ⟨code x, fun y hy => (hcode y x hy).mpr hx⟩
    let i := E.symm σ
    have hσ : E i = σ := E.apply_symm_apply σ
    have htests := (hpat σ x).mpr rfl
    refine ⟨i, fun j => ?_⟩
    change 0 < eval x (Fin.snoc (α := fun _ => Poly n) (p (E i)) (r (E i)) j)
    rw [hσ]
    refine Fin.lastCases ?_ (fun l => ?_) j
    · simpa only [Fin.snoc_last] using (hr σ).1 x htests.1 htests.2
    · simpa only [Fin.snoc_castSucc] using htests.1 l
  · rintro ⟨i, hi⟩
    exact (hr (E i)).2 x
      (fun j => by simpa only [Fin.snoc_castSucc] using hi j.castSucc)
      (by simpa only [Fin.snoc_last] using hi (Fin.last k))

end

end JointGeometry.GEO13_BasicOpen
