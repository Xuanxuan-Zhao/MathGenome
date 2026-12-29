import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C02_04
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open Set
namespace A056.FiniteTransport
variable {I J : Type} [Fintype I] [Fintype J] {r : I → ℝ} {s : J → ℝ}
  {C q : I → J → ℝ}

private lemma closedFeasible {X : Type} [TopologicalSpace X]
    {R : X → I → ℝ} {S : X → J → ℝ} {Q : X → I → J → ℝ}
    (hR : Continuous R) (hS : Continuous S) (hQ : Continuous Q) :
    IsClosed {x | Feasible (R x) (S x) (Q x)} := by
  simp only [Feasible, ofPred_and, ofPred_forall]
  exact (isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_le continuous_const (by fun_prop)).inter
    ((isClosed_iInter fun i => isClosed_eq (by fun_prop) (by fun_prop)).inter
      (isClosed_iInter fun j => isClosed_eq (by fun_prop) (by fun_prop)))

private lemma entry_le (h : Feasible r s q) (i : I) (j : J) : q i j ≤ r i := by
  rw [← h.2.1 i]
  exact Finset.single_le_sum (fun k _ => h.1 i k) (Finset.mem_univ j)

theorem minimum (hr : Probability r) (hs : Probability s) (C : I → J → ℝ) :
    ∃ q, Feasible r s q ∧ ∀ p, Feasible r s p → cost C q ≤ cost C p := by
  have hc : IsCompact {q | Feasible r s q} := by
    apply (isCompact_Icc (a := (0 : I → J → ℝ)) (b := fun _ _ => (1 : ℝ))).of_isClosed_subset
    · exact closedFeasible continuous_const continuous_const continuous_id
    intro q h
    change Feasible r s q at h
    refine ⟨h.1, fun i j => (entry_le h i j).trans ?_⟩
    change r i ≤ 1
    rw [← hr.2]
    exact Finset.single_le_sum (fun k _ => hr.1 k) (Finset.mem_univ i)
  have hn : {q | Feasible r s q}.Nonempty := by
    refine ⟨fun i j => r i * s j, fun i j => mul_nonneg (hr.1 i) (hs.1 j), ?_, ?_⟩
    · intro i
      rw [← Finset.mul_sum, hs.2, mul_one]
    · intro j
      rw [← Finset.sum_mul, hr.2, one_mul]
  exact hc.exists_isMinOn hn (f := cost C) (by unfold cost; fun_prop)

theorem weakDuality {a : I → ℝ} {b : J → ℝ} (h : Feasible r s q)
    (hd : ∀ i j, a i + b j ≤ C i j) : value r a s b ≤ cost C q := by
  calc
    _ = ∑ i, ∑ j, (a i + b j) * q i j := by
      simp only [value, add_mul, Finset.sum_add_distrib]
      congr 1
      · apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.mul_sum, h.2.1, mul_comm]
      · rw [Finset.sum_comm (f := fun i j => b j * q i j)]
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.mul_sum, h.2.2, mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (hd i j) (h.1 i j)

private abbrev Space (I J : Type) := (I → ℝ) × (J → ℝ) × ℝ

private def cone (C : I → J → ℝ) : Set (Space I J) :=
  {x | ∃ q, Feasible x.1 x.2.1 q ∧ cost C q ≤ x.2.2}

-- A unit cube parametrizes the arrays at varying marginals by row fractions.
private lemma closedCone (C : I → J → ℝ) : IsClosed (cone C) := by
  let Z := I → J → Icc (0 : ℝ) 1
  let Q : Space I J × Z → I → J → ℝ := fun p i j => (p.2 i j).val * p.1.1 i
  have hQ : Continuous Q := by unfold Q; fun_prop
  let D : Set (Space I J × Z) :=
    {p | Feasible p.1.1 p.1.2.1 (Q p) ∧ cost C (Q p) ≤ p.1.2.2}
  have hD : IsClosed D := by
    unfold D
    rw [ofPred_and]
    exact (closedFeasible (by fun_prop) (by fun_prop) hQ).inter
      (isClosed_le (by unfold cost; fun_prop) (by fun_prop))
  suffices cone C = Prod.fst '' D by rw [this]; exact isClosedMap_fst_of_compactSpace D hD
  ext x
  constructor
  · rintro ⟨q,h,hc⟩
    have hz (i : I) (j : J) : q i j / x.1 i ∈ Icc (0 : ℝ) 1 := by
      have he := entry_le h i j
      rcases (h.1 i j).trans he |>.eq_or_lt with e|e
      · simp [← e]
      exact ⟨div_nonneg (h.1 i j) e.le, (div_le_one e).mpr he⟩
    let z : Z := fun i j => ⟨_, hz i j⟩
    refine ⟨(x,z), ?_, rfl⟩
    have heq : Q (x,z) = q := by
      funext i j
      change q i j / x.1 i * x.1 i = q i j
      by_cases e : x.1 i = 0
      · have h0 := le_antisymm ((entry_le h i j).trans e.le) (h.1 i j)
        simp [h0]
      exact div_mul_cancel₀ _ e
    change Feasible x.1 x.2.1 (Q (x,z)) ∧ cost C (Q (x,z)) ≤ x.2.2
    rw [heq]
    exact ⟨h,hc⟩
  · rintro ⟨p,h,rfl⟩
    exact ⟨Q p,h⟩

private lemma combine {x y : Space I J} (hx : x ∈ cone C) (hy : y ∈ cone C)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : a • x + b • y ∈ cone C := by
  obtain ⟨q,hq,hc⟩ := hx
  obtain ⟨p,hp,hd⟩ := hy
  refine ⟨fun i j => a * q i j + b * p i j, ⟨fun i j =>
    add_nonneg (mul_nonneg ha (hq.1 i j)) (mul_nonneg hb (hp.1 i j)), ?_, ?_⟩, ?_⟩
  · intro i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hq.2.1, hp.2.1]
    rfl
  · intro j
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hq.2.2, hp.2.2]
    rfl
  · refine le_trans (le_of_eq ?_) (add_le_add (mul_le_mul_of_nonneg_left hc ha)
      (mul_le_mul_of_nonneg_left hd hb))
    simp only [cost, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

private lemma separate {x : Space I J} (hx : x ∉ cone C) :
    ∃ f : StrongDual ℝ (Space I J), 0 < f x ∧ ∀ y ∈ cone C, f y ≤ 0 := by
  have hv : Convex ℝ (cone C) := fun _ hy _ hz _ _ ha hb _ => combine hy hz ha hb
  obtain ⟨f,u,hu,hp⟩ := geometric_hahn_banach_closed_point hv (closedCone C) hx
  have h0 : (0 : Space I J) ∈ cone C := by
    refine ⟨0, ?_⟩
    simp [Feasible, cost]
  have hpos : 0 < u := by simpa using hu 0 h0
  refine ⟨f,hpos.trans hp,fun y hy => ?_⟩
  by_contra! h
  have hm : (u / f y) • y ∈ cone C := by
    simpa using combine hy h0 (div_pos hpos h).le (le_refl (0 : ℝ))
  have := hu _ hm
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h.ne'] at this
  exact lt_irrefl _ this

section Coordinates
variable [DecidableEq I] [DecidableEq J]

private lemma atom (C : I → J → ℝ) (i : I) (j : J) :
    (Pi.single i 1, Pi.single j 1, C i j) ∈ cone C := by
  refine ⟨fun k l => ((Pi.single i 1 : I → ℝ) k) * ((Pi.single j 1 : J → ℝ) l),
    ⟨?_, ?_, ?_⟩, ?_⟩
  · intro k l
    simp only [Pi.single_apply]
    split <;> split <;> simp
  · intro k
    simp [Pi.single_apply, ← Finset.mul_sum]
  · intro l
    simp [Pi.single_apply, ← Finset.sum_mul]
  · simp [cost, Pi.single_apply]

private lemma expansion (f : StrongDual ℝ (Space I J)) (r : I → ℝ) (s : J → ℝ) (t : ℝ) :
    f (r,s,t) = value r (fun i => f (Pi.single i 1,0,0))
      s (fun j => f (0,Pi.single j 1,0)) + t * f (0,0,1) := by
  have e : (r,s,t) =
      (∑ i, r i • ((Pi.single i 1,0,0) : Space I J)) +
      (∑ j, s j • ((0,Pi.single j 1,0) : Space I J)) +
      t • ((0,0,1) : Space I J) := by
    ext <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [e, map_add, map_add, map_sum, map_sum]
  simp only [value, map_smul, smul_eq_mul]

end Coordinates

theorem exists_dual_gt (h : Feasible r s q)
    (hm : ∀ p, Feasible r s p → cost C q ≤ cost C p)
    {t : ℝ} (ht : t < cost C q) : ∃ v ∈ dualValues r s C, t < v := by
  classical
  have hx : (r,s,t) ∉ cone C := by
    rintro ⟨p,hp,hc⟩
    exact ht.not_ge ((hm p hp).trans hc)
  obtain ⟨f,hf,hn⟩ := separate hx
  have hv := hn (r,s,cost C q) ⟨q,h,le_rfl⟩
  rw [expansion] at hf hv
  let γ := -f (0,0,1)
  have hg : 0 < γ := by
    unfold γ
    by_contra! he
    have hle := mul_le_mul_of_nonneg_right ht.le (show 0 ≤ f (0,0,1) by linarith)
    linarith
  let A : I → ℝ := fun i => f (Pi.single i 1,0,0)
  let B : J → ℝ := fun j => f (0,Pi.single j 1,0)
  let a := fun i => A i / γ
  let b := fun j => B j / γ
  refine ⟨value r a s b, ⟨a,b,?_,rfl⟩, ?_⟩
  · intro i j
    have hi := hn _ (atom C i j)
    rw [expansion] at hi
    simp only [value, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hi
    change A i / γ + B j / γ ≤ C i j
    rw [← add_div, div_le_iff₀ hg]
    unfold A B γ
    linarith
  · have he : value r a s b = value r A s B / γ := by
      simp only [value, a, b, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, add_mul]
    rw [he, lt_div_iff₀ hg]
    unfold A B γ
    linarith

theorem duality (hr : Probability r) (hs : Probability s) (C : I → J → ℝ) :
    ∃ q, Feasible r s q ∧ (∀ p, Feasible r s p → cost C q ≤ cost C p) ∧
      IsLUB (dualValues r s C) (cost C q) := by
  obtain ⟨q,hq,hm⟩ := minimum hr hs C
  refine ⟨q,hq,hm,?_,?_⟩
  · rintro _ ⟨a,b,hd,rfl⟩
    exact weakDuality hq hd
  · intro t ht
    by_contra! he
    obtain ⟨v,hv,hl⟩ := exists_dual_gt hq hm he
    exact hl.not_ge (ht hv)

end A056.FiniteTransport
