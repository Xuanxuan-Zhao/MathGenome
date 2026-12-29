import Mathlib.Analysis.Calculus.Deriv.Pi
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.PowerCalculus
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring

noncomputable section
open Filter Metric Finset
open scoped Topology
namespace FourVolumes.AN05
variable {n : ℕ} {f : Cn n → ℂ} {c d : MultiIndex n → ℂ} {a : Cn n} {r s : Polyradius n}

theorem powerOfSum
    (h : ∀ z ∈ polydisc a r, HasSum (fun α => c α * multiPow (z - a) α) (f z)) :
    HasPolydiscSeries f c a r := by
  refine ⟨?_, h⟩
  intro t ht
  let z : Cn n := fun j => (t.val j : ℂ) + a j
  have hz (j) : ‖z j - a j‖ = t.val j := by
    simp [z, Complex.norm_real, Real.norm_of_nonneg (t.property j).le]
  apply (h z (fun j => (hz j).trans_lt (ht j))).summable.norm.congr
  intro α
  simp [multiPow, radiusPow, norm_prod, hz]

namespace Power
variable {G : MultiIndex n → Cn n → ℂ}

def Normal (G : MultiIndex n → Cn n → ℂ) (a : Cn n) (r : Polyradius n) : Prop :=
  ∀ s : Polyradius n, (∀ j, s.val j < r.val j) →
    ∃ u : MultiIndex n → ℝ, Summable u ∧ ∀ α, ∀ z ∈ closedPolydisc a s, ‖G α z‖ ≤ u α

structure Series (G : MultiIndex n → Cn n → ℂ) (f : Cn n → ℂ) (a : Cn n)
    (r : Polyradius n) : Prop where
  mono : ∀ i, ∃ b : ℂ, ∃ α : MultiIndex n, G i = fun z => b * multiPow (z - a) α
  bound : Normal G a r
  sum : ∀ z ∈ polydisc a r, HasSum (fun i => G i z) (f z)

lemma inside {z : Cn n} (hz : z ∈ polydisc a r) :
    ∃ s : Polyradius n, (∀ j, s.val j < r.val j) ∧ z ∈ closedPolydisc a s := by
  choose t ht hu using fun j => exists_between (hz j)
  exact ⟨⟨t, fun j => (norm_nonneg _).trans_lt (ht j)⟩, hu, fun j => (ht j).le⟩

lemma margin (hs : ∀ j, s.val j < r.val j) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ j, s.val j + ε < r.val j := by
  have h : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), ∀ j, s.val j + ε < r.val j :=
    eventually_all.mpr fun j => (continuousAt_const.add continuousAt_id).eventually
      (gt_mem_nhds (by simpa using hs j))
  obtain ⟨ε, he, hh⟩ := ((eventually_mem_nhdsWithin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioi 0).and (h.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨ε, he, hh⟩

lemma enlarge {ε : ℝ} (he : ∀ j, s.val j + ε < r.val j)
    {x y : Cn n} (hx : x ∈ closedPolydisc a s) (hy : y ∈ ball x ε) :
    y ∈ polydisc a r := by
  intro j
  have h : ‖y j - x j‖ < ε :=
    (norm_le_pi_norm (y - x) j).trans_lt (by simpa [mem_ball, dist_eq_norm] using hy)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (x j) _).trans_lt
    ((add_lt_add_of_lt_of_le h (hx j)).trans (by rw [add_comm]; exact he j))

lemma Series.diffTerm (h : Series G f a r) (i) : Differentiable ℂ (G i) := by
  obtain ⟨b, α, hi⟩ := h.mono i
  rw [hi]
  unfold multiPow
  apply Differentiable.mul (differentiable_const _)
  change Differentiable ℂ (fun z : Cn n => ∏ j, (z j - a j) ^ α j)
  induction (univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | @insert j t hj ih =>
    simp only [prod_insert hj]
    exact (((differentiable_apply j).sub_const _).pow _).mul ih


lemma Series.dbound (h : Series G f a r) (hs : ∀ j, s.val j < r.val j) :
    ∃ u : MultiIndex n → ℝ, Summable u ∧ ∀ i, ∀ z ∈ closedPolydisc a s,
      ‖fderiv ℂ (G i) z‖ ≤ u i := by
  obtain ⟨ε, hp, he⟩ := margin hs
  let t : Polyradius n := ⟨fun j => s.val j + ε, fun j => add_pos (s.property j) hp⟩
  obtain ⟨u, hu, hb⟩ := h.bound t he
  refine ⟨_, (hu.add hu).div_const ε, fun i z hz =>
    Complex.norm_fderiv_le_div_of_mapsTo_ball (h.diffTerm i).differentiableOn ?_ hp⟩
  intro y hy
  have hy' : y ∈ closedPolydisc a t := fun j =>
    (norm_sub_le_norm_sub_add_norm_sub _ (z j) _).trans
      ((add_le_add (show ‖y j - z j‖ ≤ ε from
        (norm_le_pi_norm (y - z) j).trans (by simpa [dist_eq_norm] using (mem_ball.mp hy).le))
        (hz j)).trans_eq (add_comm _ _))
  rw [mem_closedBall, dist_eq_norm]
  exact (norm_sub_le _ _).trans (add_le_add (hb i y hy')
    (hb i z (fun j => (hz j).trans (le_add_of_nonneg_right hp.le))))

lemma Series.df (h : Series G f a r) {z : Cn n} (hz : z ∈ polydisc a r) :
    HasFDerivAt f (∑' i, fderiv ℂ (G i) z) z ∧
    Summable (fun i => fderiv ℂ (G i) z) := by
  obtain ⟨t, ht, hzt⟩ := inside hz
  obtain ⟨ε, hp, he⟩ := margin ht
  let v : Polyradius n := ⟨fun j => t.val j + ε, fun j => add_pos (t.property j) hp⟩
  obtain ⟨u, hu, hb⟩ := h.dbound (s := v) he
  have sub : ball z ε ⊆ closedPolydisc a v := by
    intro y hy j
    exact (norm_sub_le_norm_sub_add_norm_sub _ (z j) _).trans
      ((add_le_add (show ‖y j - z j‖ ≤ ε from
        (norm_le_pi_norm (y - z) j).trans (by simpa [dist_eq_norm] using (mem_ball.mp hy).le))
        (hzt j)).trans_eq (add_comm _ _))
  have hz' := mem_ball_self (x := z) hp
  refine ⟨?_, .of_norm_bounded hu (fun i => hb i z (sub hz'))⟩
  apply (hasFDerivAt_tsum_of_isPreconnected (f := G) (f' := fun i => fderiv ℂ (G i))
    hu isOpen_ball (convex_ball z ε).isPreconnected
    (fun i x _ => (h.diffTerm i x).hasFDerivAt) (fun i x hx => hb i x (sub hx))
    hz' (h.sum z hz).summable hz').congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds z hp] with y hy
  exact (h.sum y (enlarge he hzt hy)).tsum_eq.symm

lemma coord {z : Cn n} {L : Cn n →L[ℂ] ℂ} (h : HasFDerivAt f L z) (j : Fin n) :
    coordinateDeriv j f z = L (Pi.single j 1) := by
  have h' : HasFDerivAt f L (Function.update z j (z j)) := by simpa
  exact (h'.comp_hasDerivAt _ (hasDerivAt_update z j (z j))).deriv

def jet (a : Cn n) (b : ℂ) (α β : MultiIndex n) (z : Cn n) : ℂ :=
  b * ∏ j, ((α j).descFactorial (β j) : ℂ) * (z j - a j) ^ (α j - β j)

lemma jet_zero (a : Cn n) (b : ℂ) (α : MultiIndex n) :
    jet a b α 0 = fun z => b * multiPow (z - a) α := by
  funext z
  simp [jet, multiPow]

lemma jet_step (a : Cn n) (b : ℂ) (α β : MultiIndex n) (j : Fin n) :
    coordinateDeriv j (jet a b α β) = jet a b α (Function.update β j (β j + 1)) := by
  funext z
  let q := fun k => ((α k).descFactorial (β k) : ℂ) * (z k - a k) ^ (α k - β k)
  let Q := ∏ k ∈ univ.erase j, q k
  have he (γ : MultiIndex n) (hγ : ∀ k, k ≠ j → γ k = β k)
      (w : Cn n) (hw : ∀ k, k ≠ j → w k = z k) :
      jet a b α γ w = b * ((((α j).descFactorial (γ j) : ℂ) *
        (w j - a j) ^ (α j - γ j)) * Q) := by
    unfold jet
    rw [← mul_prod_erase _ _ (mem_univ j)]
    congr 2
    exact prod_congr rfl fun k hk => by
      rw [hγ k (mem_erase.mp hk).1, hw k (mem_erase.mp hk).1]
  have eq : (fun w => jet a b α β (Function.update z j w)) =
      fun w => b * ((((α j).descFactorial (β j) : ℂ) * (w - a j) ^ (α j - β j)) * Q) := by
    funext w
    rw [he β (by simp) _ (fun k hk => Function.update_of_ne hk _ _), Function.update_self]
  unfold coordinateDeriv
  rw [eq, he _ (fun k hk => Function.update_of_ne hk _ _) z (by simp), Function.update_self]
  erw [((((((hasDerivAt_id' (z j)).sub_const (a j)).pow (α j - β j)).const_mul
    ((α j).descFactorial (β j) : ℂ)).mul_const Q).const_mul b).deriv]
  rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.sub_add_eq]
  ring

lemma Series.step (h : Series G f a r) (j : Fin n) :
    Series (fun i => coordinateDeriv j (G i)) (coordinateDeriv j f) a r where
  mono i := by
    obtain ⟨b, α, hi⟩ := h.mono i
    let β : MultiIndex n := Function.update (0 : MultiIndex n) j (0 + 1)
    refine ⟨b * ∏ k, ((α k).descFactorial (β k) : ℂ), α - β, ?_⟩
    rw [hi, ← jet_zero, jet_step]
    funext z
    rw [jet, prod_mul_distrib, ← mul_assoc]
    rfl
  bound := by
    intro t ht
    obtain ⟨u, hu, hb⟩ := h.dbound ht
    refine ⟨u, hu, fun i z hz => ?_⟩
    dsimp only
    rw [coord (h.diffTerm i z).hasFDerivAt]
    exact ((fderiv ℂ (G i) z).le_opNorm _).trans (by simpa [Pi.norm_single] using hb i z hz)
  sum z hz := by
    obtain ⟨hd, hs⟩ := h.df hz
    rw [coord hd]
    simp_rw [show ∀ i, coordinateDeriv j (G i) z = _ from
      fun i => coord (h.diffTerm i z).hasFDerivAt j]
    exact (ContinuousLinearMap.apply ℂ ℂ (Pi.single j (1 : ℂ) : Cn n)).hasSum hs.hasSum

lemma Series.mixed (h : Series G f a r) (β : MultiIndex n) :
    Series (fun i => mixedDeriv β (G i)) (mixedDeriv β f) a r := by
  unfold mixedDeriv
  induction List.finRange n using List.reverseRecOn with
  | nil => exact h
  | append_singleton l j ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize β j = k
    induction k with
    | zero => exact ih
    | succ k hk =>
      simp only [Function.iterate_succ_apply']
      exact hk.step j

lemma mixed_mono (a : Cn n) (b : ℂ) (α β : MultiIndex n) :
    mixedDeriv β (fun z => b * multiPow (z - a) α) = jet a b α β := by
  have aux (l : List (Fin n)) (hl : l.Nodup) :
      l.foldl (fun g j => (coordinateDeriv j)^[β j] g) (jet a b α 0) =
        jet a b α (fun j => if j ∈ l then β j else 0) := by
    induction l using List.reverseRecOn with
    | nil => simp; rfl
    | append_singleton l j ih =>
      have hj : j ∉ l := fun h => (List.nodup_append.mp hl).2.2 j h j (by simp) rfl
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih (List.nodup_append.mp hl).1]
      let γ : MultiIndex n := fun i => if i ∈ l then β i else 0
      have iter (k : ℕ) : (coordinateDeriv j)^[k] (jet a b α γ) =
          jet a b α (Function.update γ j k) := by
        induction k with
        | zero =>
          have hz : Function.update γ j 0 = γ := by
            simp [γ, hj]
          rw [hz]; rfl
        | succ k hk =>
          rw [Function.iterate_succ_apply', hk, jet_step, Function.update_self,
            Function.update_idem]
      rw [iter]
      congr 1
      funext i
      by_cases hi : i = j
      · subst i; simp
      · simp [γ, hi]
  unfold mixedDeriv
  rw [← jet_zero]
  simpa using aux _ (List.nodup_finRange n)

lemma center (h : Series (fun α z => c α * multiPow (z - a) α) f a r)
    (β : MultiIndex n) : mixedDeriv β f a = (multiFactorial β : ℂ) * c β := by
  have ha : a ∈ polydisc a r := fun j => by simpa using r.property j
  apply ((h.mixed β).sum a ha).unique
  apply (hasSum_ite_eq β ((multiFactorial β : ℂ) * c β)).congr_fun
  intro α
  rw [mixed_mono, jet]
  split_ifs with he
  · subst α
    simp [Nat.descFactorial_self, multiFactorial, mul_comm]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp he
    rw [prod_eq_zero (mem_univ j), mul_zero]
    rcases lt_or_gt_of_ne hj with hlt|hgt
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
    · simp [zero_pow (Nat.sub_ne_zero_of_lt hgt)]

def shift {R : Type} [CommSemiring R] (b : R) (x : Fin n → R) (α β : MultiIndex n) :=
  b * ∏ j, x j ^ (α j - β j) * (α j).choose (β j)

lemma binomial {R : Type} [CommSemiring R] [TopologicalSpace R]
    (b : R) (x y : Fin n → R) (α : MultiIndex n) :
    HasSum (fun β => shift b x α β * ∏ j, y j ^ β j)
      (b * ∏ j, (y j + x j) ^ α j) := by
  let t := fun j => range (α j + 1)
  let p := fun (j : Fin n) (k : ℕ) => y j ^ k * x j ^ (α j - k) * (α j).choose k
  have he : (fun β => shift b x α β * ∏ j, y j ^ β j) =
      fun β => b * ∏ j, p j (β j) := by
    funext β
    rw [shift, mul_assoc, ← prod_mul_distrib]
    congr 1
    exact prod_congr rfl fun j _ => by unfold p; ring
  rw [he]
  simp_rw [add_pow]
  rw [prod_univ_sum (κ := fun _ => ℕ) t p, mul_sum]
  apply hasSum_sum_of_ne_finset_zero
  intro β hβ
  rw [Fintype.mem_piFinset] at hβ
  obtain ⟨j, hj⟩ := not_forall.mp hβ
  have hlt : α j < β j := Nat.lt_of_succ_le (not_lt.mp (mt mem_range.mpr hj))
  rw [prod_eq_zero (mem_univ j), mul_zero]
  simp [p, Nat.choose_eq_zero_of_lt hlt]


lemma Series.holo (h : Series G f a r) : HolomorphicOn f (polydisc a r) := by
  intro w hw
  let t : Polyradius n := ⟨fun j => r.val j - ‖w j - a j‖, fun j => sub_pos.mpr (hw j)⟩
  have le {z : Cn n} (hz : z ∈ polydisc w t) (j : Fin n) :
      ‖z j - w j‖ + ‖w j - a j‖ < r.val j := lt_sub_iff_add_lt.mp (hz j)
  have sub : polydisc w t ⊆ polydisc a r := fun z hz j =>
    (norm_sub_le_norm_sub_add_norm_sub _ (w j) _).trans_lt (le hz j)
  choose b e he using h.mono
  let B := fun i => shift (b i) (w - a) (e i)
  refine ⟨t, sub, fun β => ∑' i, B i β, powerOfSum ?_⟩
  intro z hz
  let D := fun i β => B i β * multiPow (z - w) β
  have row (i) : HasSum (D i) (G i z) := by
    rw [he i]
    simpa [Pi.sub_apply, multiPow, sub_add_sub_cancel, D, B] using
      binomial (b i) (w - a) (z - w) (e i)
  let y : Cn n := fun j => ((‖z j - w j‖ + ‖w j - a j‖ : ℝ) : ℂ) + a j
  have yn (j) : ‖y j - a j‖ = ‖z j - w j‖ + ‖w j - a j‖ := by
    simp only [y, add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hy : y ∈ polydisc a r := fun j => (yn j).trans_lt (le hz j)
  have absrow (i) : HasSum (fun β => ‖D i β‖) ‖G i y‖ := by
    rw [he i]
    simpa [D, B, multiPow, shift, norm_prod, yn] using
      binomial ‖b i‖ (fun j => ‖w j - a j‖) (fun j => ‖z j - w j‖) (e i)
  have hs : Summable (Function.uncurry D) := by
    apply Summable.of_norm
    apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
    exact ⟨fun i => (absrow i).summable,
      (h.sum y hy).summable.norm.congr fun i => (absrow i).tsum_eq.symm⟩
  have total : HasSum (fun β => ∑' i, D i β) (f z) := by
    have hh := hs.prod_symm.prod.hasSum
    change HasSum (fun β => ∑' i, D i β) (∑' β, ∑' i, D i β) at hh
    rw [hs.tsum_comm, show (fun i => ∑' β, D i β) = (fun i => G i z) from
      funext fun i => (row i).tsum_eq, (h.sum z (sub hz)).tsum_eq] at hh
    exact hh
  apply total.congr_fun
  intro β
  exact (tsum_mul_right (f := fun i => B i β) (a := multiPow (z - w) β)).symm

lemma base (h : HasPolydiscSeries f c a r) :
    Series (fun α z => c α * multiPow (z - a) α) f a r where
  mono i := ⟨_, _, rfl⟩
  sum := h.2
  bound := by
    intro t ht
    refine ⟨_, h.1 t ht, fun i z hz => ?_⟩
    simp only [multiPow, norm_mul, norm_prod, norm_pow, radiusPow]
    exact mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => by positivity)
      (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hz j) _)) (norm_nonneg _)

end Power

theorem powerMixed (h : HasPolydiscSeries f c a r) (β : MultiIndex n) :
    (∀ s : Polyradius n, (∀ j, s.val j < r.val j) →
      ∃ u : MultiIndex n → ℝ, Summable u ∧ ∀ α, ∀ z ∈ closedPolydisc a s,
        ‖mixedDeriv β (fun w => c α * multiPow (w - a) α) z‖ ≤ u α) ∧
    (∀ z ∈ polydisc a r, HasSum
      (fun α => mixedDeriv β (fun w => c α * multiPow (w - a) α) z) (mixedDeriv β f z)) ∧
    DifferentiableOn ℂ (mixedDeriv β f) (polydisc a r) ∧
    HolomorphicOn (mixedDeriv β f) (polydisc a r) ∧
    mixedDeriv β f a = (multiFactorial β : ℂ) * c β := by
  have H := (Power.base h).mixed β
  exact ⟨H.bound, H.sum, fun _ hz => (H.df hz).1.differentiableAt.differentiableWithinAt,
    H.holo, Power.center (Power.base h) β⟩

theorem powerUnique (h : HasPolydiscSeries f c a r) (k : HasPolydiscSeries f d a s) :
    c = d := by
  funext β
  have hn : multiFactorial β ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ _ => Nat.factorial_ne_zero _
  exact mul_left_cancel₀ (show (multiFactorial β : ℂ) ≠ 0 by exact_mod_cast hn)
    ((Power.center (Power.base h) β).symm.trans (Power.center (Power.base k) β))

theorem powerReexpand (h : HasPolydiscSeries f c a r) :
    HolomorphicOn f (polydisc a r) := (Power.base h).holo

theorem powerDifferentiable {U : Set (Cn n)} (h : HolomorphicOn f U) :
    DifferentiableOn ℂ f U := by
  intro x hx
  obtain ⟨t, _, b, hb⟩ := h x hx
  have hxt : x ∈ polydisc x t := fun j => by simpa using t.property j
  exact ((Power.base hb).df hxt).1.differentiableAt.differentiableWithinAt

end FourVolumes.AN05
