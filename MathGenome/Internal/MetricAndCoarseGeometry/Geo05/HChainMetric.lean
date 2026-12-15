import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HChainMetric
import Mathlib.Tactic.Linarith

namespace Geo05

universe u

namespace Chain

variable {X : Type u} {x y z : X}

private def links {x y : X} : Chain X x y → ℕ
  | .nil _ => 0
  | .cons _ tail => tail.links + 1

private def append {x y : X} : Chain X x y → Chain X y z → Chain X x z
  | .nil _, d => d
  | .cons x tail, d => .cons x (tail.append d)

private theorem cost_append (ρ : X → X → ℝ) (c : Chain X x y) (d : Chain X y z) :
    (c.append d).cost ρ = c.cost ρ + d.cost ρ := by
  induction c with
  | nil => simp [append, cost]
  | cons x tail ih => simp [append, cost, ih, add_assoc]

private def reverse {x y : X} : Chain X x y → Chain X y x
  | .nil x => .nil x
  | .cons x (y := y) tail => tail.reverse.append (.cons y (.nil x))

private theorem cost_reverse (ρ : X → X → ℝ) (hsym : ∀ x y, ρ x y = ρ y x)
    (c : Chain X x y) : c.reverse.cost ρ = c.cost ρ := by
  induction c with
  | nil => rfl
  | @cons x y z tail ih =>
    simp only [reverse, cost_append, ih, cost, add_zero]
    rw [hsym y x, add_comm]

private theorem cost_nonneg (ρ : X → X → ℝ) (hnonneg : ∀ x y, 0 ≤ ρ x y)
    (c : Chain X x y) : 0 ≤ c.cost ρ := by
  induction c with
  | nil => exact le_rfl
  | cons x tail ih => exact add_nonneg (hnonneg _ _) ih

/-- Find a link crossing the given threshold, keeping both shorter subchains. -/
private theorem split_at_cost (ρ : X → X → ℝ) (c : Chain X x y) {t : ℝ}
    (hl : 0 < c.links) (ht : 0 ≤ t) (hc : t ≤ c.cost ρ) :
    ∃ (a b : X) (left : Chain X x a) (right : Chain X b y),
      left.links < c.links ∧ right.links < c.links ∧
      left.cost ρ ≤ t ∧ t ≤ left.cost ρ + ρ a b ∧
      c.cost ρ = left.cost ρ + ρ a b + right.cost ρ := by
  induction c generalizing t with
  | nil x => simp [links] at hl
  | @cons x p y tail ih =>
    by_cases h : t ≤ ρ x p
    · refine ⟨x, p, .nil x, tail, ?_, ?_, ?_, ?_, ?_⟩
      · simp [links]
      · simp [links]
      · exact ht
      · simpa [cost] using h
      · simp [cost]
    · by_cases htail : 0 < tail.links
      · have ht' : 0 ≤ t - ρ x p := by linarith
        have hc' : t - ρ x p ≤ tail.cost ρ := by
          change t ≤ ρ x p + tail.cost ρ at hc
          linarith
        obtain ⟨a, b, left, right, hleft, hright, hlo, hhi, hsum⟩ :=
          ih htail ht' hc'
        refine ⟨a, b, .cons x left, right, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [links] using hleft
        · exact hright.trans (Nat.lt_succ_self _)
        · change ρ x p + left.cost ρ ≤ t
          linarith
        · change t ≤ ρ x p + left.cost ρ + ρ a b
          linarith
        · change ρ x p + tail.cost ρ = ρ x p + left.cost ρ + ρ a b + right.cost ρ
          linarith
      · cases tail with
        | nil =>
          simp only [cost, add_zero] at hc
          exact (h hc).elim
        | cons _ _ => simp [links] at htail

private theorem endpoint_cost_le (ρ : X → X → ℝ) (K : ℝ)
    (hnonneg : ∀ x y, 0 ≤ ρ x y) (hself : ∀ x, ρ x x = 0)
    (hK : 1 ≤ K) (hKsq : K ^ 2 ≤ 2)
    (hmax : ∀ x y z, ρ x z ≤ K * max (ρ x y) (ρ y z))
    (c : Chain X x y) : ρ x y ≤ 2 * c.cost ρ := by
  have hK0 : 0 ≤ K := by linarith
  suffices bound : ∀ n : ℕ, ∀ {x y : X} (c : Chain X x y),
      c.links = n → ρ x y ≤ 2 * c.cost ρ by
    exact bound _ c rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y c hn
    cases c with
    | nil x => simp [hself, cost]
    | @cons x p y tail =>
      let c : Chain X x y := .cons x tail
      let s := c.cost ρ
      have hs : 0 ≤ s := cost_nonneg ρ hnonneg c
      -- Even at zero cost, the threshold is crossed by a link.
      have hhalf : s / 2 ≤ s := by linarith
      obtain ⟨a, b, left, right, hleft, hright, hlo, hhi, hsum⟩ :=
        split_at_cost ρ c (by simp [c, links]) (div_nonneg hs (by norm_num)) hhalf
      have ha := ih _ (hleft.trans_eq hn) left rfl
      have hb := ih _ (hright.trans_eq hn) right rfl
      change left.cost ρ ≤ s / 2 at hlo
      change s / 2 ≤ left.cost ρ + ρ a b at hhi
      change s = left.cost ρ + ρ a b + right.cost ρ at hsum
      have hxa : ρ x a ≤ s := by linarith
      have hby : ρ b y ≤ s := by linarith
      have hab : ρ a b ≤ s := by
        linarith [cost_nonneg ρ hnonneg left, cost_nonneg ρ hnonneg right]
      have hxb : ρ x b ≤ K * s :=
        (hmax x a b).trans (mul_le_mul_of_nonneg_left (max_le hxa hab) hK0)
      have hsy : s ≤ K * s := by simpa using mul_le_mul_of_nonneg_right hK hs
      calc
        ρ x y ≤ K * max (ρ x b) (ρ b y) := hmax x b y
        _ ≤ K * (K * s) := mul_le_mul_of_nonneg_left (max_le hxb (hby.trans hsy)) hK0
        _ = K ^ 2 * s := by rw [pow_two, mul_assoc]
        _ ≤ 2 * s := mul_le_mul_of_nonneg_right hKsq hs

end Chain

/-- The distance obtained by taking the infimum of finite chain costs. -/
noncomputable def chainDistance {X : Type u} (ρ : X → X → ℝ) (x y : X) : ℝ :=
  HChainMetricSpec.chainDistance ρ x y

private theorem chainCosts_bddBelow {X : Type u} (ρ : X → X → ℝ)
    (hnonneg : ∀ x y, 0 ≤ ρ x y) (x y : X) :
    BddBelow (Set.range (Chain.cost ρ (x := x) (y := y))) :=
  ⟨0, by
    rintro _ ⟨c, rfl⟩
    exact Chain.cost_nonneg ρ hnonneg c⟩

private theorem chainDistance_le_cost {X : Type u} (ρ : X → X → ℝ)
    (hnonneg : ∀ x y, 0 ≤ ρ x y) {x y : X} (c : Chain X x y) :
    chainDistance ρ x y ≤ c.cost ρ :=
  csInf_le (chainCosts_bddBelow ρ hnonneg x y) ⟨c, rfl⟩

/-- The chain infimum is a metric with the two-sided comparison of D01.05. -/
theorem chainDistance_isMetric {X : Type u} (ρ : X → X → ℝ) (K : ℝ)
    (hnonneg : ∀ x y, 0 ≤ ρ x y) (hsym : ∀ x y, ρ x y = ρ y x)
    (hzero : ∀ x y, ρ x y = 0 ↔ x = y)
    (hK : 1 ≤ K) (hKsq : K ^ 2 ≤ 2)
    (hmax : ∀ x y z, ρ x z ≤ K * max (ρ x y) (ρ y z)) :
    ∃ m : MetricSpace X, ∀ x y,
      m.toDist.dist x y = chainDistance ρ x y ∧
      ρ x y / 2 ≤ m.toDist.dist x y ∧ m.toDist.dist x y ≤ ρ x y := by
  let chain_nonempty (x y : X) : Nonempty (Chain X x y) := ⟨.cons x (.nil y)⟩
  let d := chainDistance ρ
  have hself (x : X) : ρ x x = 0 := (hzero x x).2 rfl
  have hlower (x y : X) : ρ x y / 2 ≤ d x y := by
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨c, rfl⟩
    linarith [Chain.endpoint_cost_le ρ K hnonneg hself hK hKsq hmax c]
  have hupper (x y : X) : d x y ≤ ρ x y := by
    simpa [Chain.cost, d] using
      chainDistance_le_cost ρ hnonneg (Chain.cons x (Chain.nil y))
  have hsymm (x y : X) : d x y = d y x := by
    have hle (a b : X) : d a b ≤ d b a := by
      apply le_csInf (Set.range_nonempty _)
      rintro _ ⟨c, rfl⟩
      simpa only [Chain.cost_reverse ρ hsym] using
        chainDistance_le_cost ρ hnonneg c.reverse
    exact le_antisymm (hle x y) (hle y x)
  have htriangle (x y z : X) : d x z ≤ d x y + d y z := by
    suffices h : d x z - d y z ≤ d x y by linarith
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨c, rfl⟩
    suffices h : d x z - c.cost ρ ≤ d y z by linarith
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨e, rfl⟩
    have h := chainDistance_le_cost ρ hnonneg (c.append e)
    rw [Chain.cost_append] at h
    change d x z ≤ c.cost ρ + e.cost ρ at h
    linarith
  let m : MetricSpace X :=
    { dist := d
      dist_self := fun x => by linarith [hlower x x, hupper x x, hself x]
      dist_comm := hsymm
      dist_triangle := htriangle
      eq_of_dist_eq_zero := fun {x y} h => by
        apply (hzero x y).1
        linarith [hlower x y, hnonneg x y] }
  exact ⟨m, fun x y => ⟨rfl, hlower x y, hupper x y⟩⟩

end Geo05
