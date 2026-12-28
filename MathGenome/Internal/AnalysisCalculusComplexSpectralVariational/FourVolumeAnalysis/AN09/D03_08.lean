import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.EulerLimit
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D03_08

open Filter Topology
namespace FourVolumeAnalysis.AN09
universe u

namespace EqualSteps
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {B : Set (X × X)} {x a : X} {t : ℝ} {n m : ℕ}

private theorem zero_step (B : Set (X × X)) (x : X) (n : ℕ) :
    (resolvent B 0)^[n] x = x := by
  have h : resolvent B 0 x = x := by
    unfold resolvent Specs.FourVolumeAnalysis.AN09.resolvent
    split
    · rename_i hx
      obtain ⟨a,_,he⟩ := Classical.choose_spec
        (show ∃ y a, (y,a) ∈ B ∧ x = y + (0:ℝ) • a from hx)
      rw [zero_smul, add_zero] at he
      exact he.symm
    · rfl
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, h]

private theorem grid (B : Set (X × X)) (ht : 0 < t) (hn : 0 < n) :
    ∃ p, EulerPartition p n t ∧ eulerMesh p n ≤ t/n ∧
      ∀ x, eulerValue B x p n = (resolvent B (t/n))^[n] x := by
  let p := fun i : ℕ => (i:ℝ) * (t/n)
  have gap (i : ℕ) : p (i+1) - p i = t/n := by simp [p, add_mul]
  have pos : 0 < t/(n:ℝ) := by positivity
  refine ⟨p, ⟨⟨by simp [p], fun i _ => (gap i).symm ▸ pos⟩,
    mul_div_cancel₀ _ (by positivity)⟩, ?_, ?_⟩
  · suffices ∀ j, eulerMesh p j ≤ t/n from this n
    intro j
    induction j with
    | zero => exact pos.le
    | succ j ih =>
      rw [eulerMesh_succ, gap]
      exact max_le ih le_rfl
  · intro x
    suffices ∀ j : ℕ, eulerValue B x p j = (resolvent B (t/n))^[j] x from this n
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [eulerValue_succ, gap, ih, Function.iterate_succ_apply']

private theorem bound (hb : MAccretive B) (ha : (x,a) ∈ B) (ht : 0 < t)
    (hn : 0 < n) (hm : 0 < m) :
    ‖(resolvent B (t/n))^[n] x - (resolvent B (t/m))^[m] x‖ ≤
      ‖a‖ * Real.sqrt (t^2/n + t^2/m) := by
  obtain ⟨p,hp,dp,ep⟩ := grid B ht hn
  obtain ⟨q,hq,dq,eq⟩ := grid B ht hm
  rw [← ep x, ← eq x]
  refine (euler_comparison hb ha hp.1 hq.1 n le_rfl m le_rfl).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (norm_nonneg _))
  refine (add_le_add (add_le_add le_rfl (euler_sum_sq hp le_rfl))
    (euler_sum_sq hq le_rfl)).trans ?_
  rw [hp.2,hq.2,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add, sq,
    mul_div_assoc, mul_div_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left dp ht.le) (mul_le_mul_of_nonneg_left dq ht.le)

end EqualSteps
open EqualSteps

theorem crandall_liggett :
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {B : Set (X × X)}, MAccretive B →
  ∃ S : ℝ → X → X,
    (∀ x ∈ closure (graphDomain B), S 0 x = x) ∧
    (∀ t ≥ 0, ∀ x ∈ closure (graphDomain B), S t x ∈ closure (graphDomain B)) ∧
    (∀ t ≥ 0, ∀ x ∈ closure (graphDomain B), ∀ y ∈ closure (graphDomain B),
      ‖S t x - S t y‖ ≤ ‖x-y‖) ∧
    (∀ r ≥ 0, ∀ t ≥ 0, ∀ x ∈ closure (graphDomain B), S (r+t) x = S t (S r x)) ∧
    (∀ x ∈ closure (graphDomain B), ContinuousOn (fun t => S t x) (Set.Ici 0)) ∧
    (∀ x a, (x,a) ∈ B → ∀ r ≥ 0, ∀ t ≥ 0, ‖S r x - S t x‖ ≤ ‖a‖ * |r-t|) ∧
    (∀ x ∈ closure (graphDomain B), ∀ b ≥ 0, ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ (p : ℕ → ℝ) (n : ℕ), EulerPartition p n b →
        eulerMesh p n < δ → ∀ r ∈ Set.Icc (0:ℝ) b,
          ‖eulerStep B x p n r - S r x‖ < ε ∧ ‖eulerLinear B x p n r - S r x‖ < ε) ∧
    (∀ x ∈ closure (graphDomain B), ∀ n : ℕ, (resolvent B 0)^[n] x = x) ∧
    (∀ x ∈ closure (graphDomain B), ∀ t ≥ 0,
      Tendsto (fun n : ℕ => (resolvent B (t/n))^[n] x) atTop (𝓝 (S t x))) ∧
    (∀ x ∈ closure (graphDomain B), ∀ b ≥ 0, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Set.Icc (0:ℝ) b,
        ‖(resolvent B (t/n))^[n] x - S t x‖ < ε) ∧
    (∀ x a, (x,a) ∈ B → ∀ t ≥ 0, ∀ n : ℕ, 0 < n →
      ‖(resolvent B (t/n))^[n] x - S t x‖ ≤ t * ‖a‖ / Real.sqrt n)
    := by
  intro X _ _ _ B hb
  obtain ⟨S, init, maps, contract, law, cont, lip, paths⟩ := exists_euler_limit hb
  have point : ∀ x ∈ closure (graphDomain B), ∀ t ≥ 0,
      Tendsto (fun n : ℕ => (resolvent B (t/n))^[n] x) atTop (𝓝 (S t x)) := by
    intro x hx t ht
    refine Metric.tendsto_atTop.mpr fun ε he => ?_
    rcases ht.eq_or_lt with h|h
    · subst t
      exact ⟨0, fun n _ => by simpa [zero_step, init x hx] using he⟩
    obtain ⟨δ,hd,H⟩ := paths x hx t ht ε he
    obtain ⟨N,hN⟩ := eventually_atTop.1
      ((tendsto_const_div_atTop_nhds_zero_nat t).eventually (gt_mem_nhds hd))
    refine ⟨N+1, fun n hn => ?_⟩
    obtain ⟨p,hp,dp,ep⟩ := grid B h (show 0 < n by omega)
    have K := (H p n hp (dp.trans_lt (hN n (by omega))) t ⟨ht,le_rfl⟩).1
    rw [eulerStep_end hp, ep] at K
    rw [dist_eq_norm]
    exact K
  have rate : ∀ x a, (x,a) ∈ B → ∀ t ≥ 0, ∀ n : ℕ, 0 < n →
      ‖(resolvent B (t/n))^[n] x - S t x‖ ≤ t * ‖a‖ / Real.sqrt n := by
    intro x a ha t ht n hn
    have hx : x ∈ closure (graphDomain B) := subset_closure (show x ∈ graphDomain B from ⟨a,ha⟩)
    rcases ht.eq_or_lt with h|h
    · subst t
      simp [zero_step, init x hx]
    have hl := ((tendsto_const_nhds (x := (resolvent B (t/n))^[n] x)).sub
      (point x hx t ht)).norm
    have hr := ((tendsto_const_nhds (x := t^2/(n:ℝ))).add
      (tendsto_const_div_atTop_nhds_zero_nat (t^2))).sqrt.const_mul ‖a‖
    have H := le_of_tendsto_of_tendsto hl hr
      ((eventually_gt_atTop (0:ℕ)).mono fun m hm => bound hb ha h hn hm)
    rw [add_zero, Real.sqrt_div (sq_nonneg t), Real.sqrt_sq ht, ← mul_div_assoc, mul_comm ‖a‖] at H
    exact H
  refine ⟨S,init,maps,contract,law,cont,lip,paths,fun x _ => zero_step B x,
    point,?_,rate⟩
  intro x hx b hb₀ ε he
  have he' : 0 < ε/3 := by positivity
  obtain ⟨z,⟨a,ha⟩,hz⟩ := Metric.mem_closure_iff.mp hx (ε/3) he'
  have hz' : z ∈ closure (graphDomain B) := subset_closure (show z ∈ graphDomain B from ⟨a,ha⟩)
  rw [dist_eq_norm] at hz
  have lim := (tendsto_const_div_atTop_nhds_zero_nat (b^2)).sqrt.const_mul ‖a‖
  rw [Real.sqrt_zero,mul_zero] at lim
  obtain ⟨N,hN⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds he'))
  refine ⟨N+1, fun n hn t ht => ?_⟩
  rcases ht.1.eq_or_lt with h|h
  · subst t
    simpa [zero_step, init x hx] using he
  have hn' : 0 < n := by omega
  have small : ‖a‖ * Real.sqrt (b^2/n) < ε/3 := hN n (by omega)
  rw [Real.sqrt_div (sq_nonneg b), Real.sqrt_sq hb₀, ← mul_div_assoc, mul_comm ‖a‖] at small
  have mid := (rate z a ha t ht.1 n hn').trans_lt
    ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg a))
      (Real.sqrt_nonneg _)).trans_lt small)
  obtain ⟨p,hp,_,ep⟩ := grid B h hn'
  have left := (eulerValue_contraction hb hp.1 le_rfl x z).trans_lt hz
  rw [ep,ep] at left
  have right := (contract t ht.1 x hx z hz').trans_lt hz
  rw [norm_sub_rev] at right
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((resolvent B (t/n))^[n] z) _).trans_lt ?_
  refine (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ (S t z) _)).trans_lt ?_
  linarith only [left,mid,right]

end FourVolumeAnalysis.AN09
