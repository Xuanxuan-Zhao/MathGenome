import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.GraphDichotomy
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Configurations
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.GZero
import Mathlib.Analysis.SpecificLimits.Basic

namespace PC2D1.FND06.GraphDichotomy
open PC2D1.FND05.SequenceTrees Analytic GZero Configurations Set Filter TopologicalSpace
open scoped Topology
universe u
attribute [local instance] PiNat.metricSpaceNatNat

variable {X : Type u} {G : Set (X × X)} {s : ℕ → Word Bool}
  {F : Set ((X × X) × Baire)}

private theorem start [TopologicalSpace X]
    (h : ¬ ∃ c : X → ℕ, (∀ i, @MeasurableSet X (borel X) {x | c x = i}) ∧
      ∀ x y, (x,y) ∈ G → c x ≠ c y) : Large G (univ : Set (Config X 0)) := by
  classical
  let := borel X
  intro B hb
  by_cases hB : ∀ x, x ∈ B
  · obtain ⟨U,hu,hs⟩ := hb
    have cov : ∀ x, ∃ i, x ∈ U i := fun x => mem_iUnion.mp (hs (hB x))
    refine (h ⟨fun x => Nat.find (cov x), fun i =>
      (measurable_find cov (fun k => (hu k).1)) (measurableSet_singleton i), ?_⟩).elim
    intro x y he eq
    change Nat.find (cov x) = Nat.find (cov y) at eq
    exact (hu _).2 x (Nat.find_spec (cov x)) y (by rw [eq]; exact Nat.find_spec (cov y)) he
  obtain ⟨x,hx⟩ := not_forall.mp hB
  exact ⟨(fun _ => x, fun _ _ => 0), mem_univ _, fun _ => hx⟩

section
variable [MetricSpace X] [PolishSpace X]

private structure Stage (G : Set (X × X)) (s : ℕ → Word Bool)
    (F : Set ((X × X) × Baire)) (n : ℕ) where
  A : Set (Config X n)
  valid : A ⊆ {c | Valid s F n c}
  an : analytic A
  large : Large G A
  bound : ∀ c ∈ A, ∀ d ∈ A,
    (∀ i, dist (c.1 i) (d.1 i) ≤ 1 / 2 / 2 ^ n) ∧
    (∀ e, dist (c.2 e) (d.2 e) ≤ 1 / 2 / 2 ^ n)

private theorem shrink {n : ℕ} {A : Set (Config X n)}
    (hv : A ⊆ {c | Valid s F n c}) (ha : analytic A) (hl : Large G A) :
    ∃ t : Stage G s F n, t.A ⊆ A := by
  obtain ⟨D,hd,ad,ld,r,hr,bd⟩ := thin ha hl (1 / 2 / 2 ^ n) (by positivity)
  exact ⟨⟨D,hd.trans hv,ad,ld,fun c hc d hd' =>
    ⟨fun i => ((bd c hc d hd').1 i).trans hr.le,
     fun e => ((bd c hc d hd').2 e).trans hr.le⟩⟩,hd⟩

private theorem stages (hf : IsClosed F) (he : G = Prod.fst '' F)
    (sym : ∀ x y, (x,y) ∈ G → (y,x) ∈ G)
    (hl : Large G (univ : Set (Config X 0))) (s : ℕ → Word Bool) :
    ∃ t : ∀ n, Stage G s F n, ∀ n, (t (n+1)).A ⊆ extend s F (t n).A := by
  have ha : analytic (univ : Set (Config X 0)) := by
    let := borel (Config X 0)
    have : BorelSpace (Config X 0) := ⟨rfl⟩
    exact C02_01.analytic_of_borel MeasurableSet.univ
  obtain ⟨z,_⟩ := shrink (s := s) (F := F) (fun _ _ => by simp [Valid]) ha hl
  have step (n) (t : Stage G s F n) : ∃ u : Stage G s F (n+1), u.A ⊆ extend s F t.A := by
    obtain ⟨v,a,l⟩ := extension hf he sym t.valid t.an t.large
    exact shrink v a l
  choose next hn using step
  exact ⟨Nat.rec (motive := Stage G s F) z next, fun n => hn n _⟩
end

private theorem bits_eq {x y : Cantor} {n : ℕ} (h : ∀ i < n, x i = y i) :
    readBits x n = readBits y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readBits, readBits, h n (by omega), ih (fun i hi => h i (by omega))]

private theorem at_node {x : Cantor} {n : ℕ} (h : initial x n = s n) :
    readBits x n = node s n := by
  apply bits_eq
  intro i hi
  rw [← h]
  simp [initial, List.getElem?_eq_getElem, hi]

private def track (x : Cantor) (n : ℕ) : (k : ℕ) → Split (n+1+k)
  | 0 => none
  | k+1 => some (x (n+1+k), track x n k)

private theorem along {x y : Cantor} {n : ℕ}
    (hx : initial x n = s n) (hy : initial y n = s n)
    (h0 : x n = false) (h1 : y n = true) (ht : ∀ i, n < i → x i = y i)
    (k : ℕ) (d : Config X (n+1+k)) (hd : Valid s F (n+1+k) d) :
    ((d.1 (readBits x (n+1+k)), d.1 (readBits y (n+1+k))), d.2 (track x n k)) ∈ F := by
  induction k with
  | zero =>
    change Valid s F (n+1) d at hd
    rw [Valid] at hd
    change ((d.1 (x n, readBits x n), d.1 (y n, readBits y n)), d.2 none) ∈ F
    rw [h0, h1, at_node hx, at_node hy]
    exact hd.2
  | succ k ih =>
    change Valid s F (n+1+k+1) d at hd
    rw [Valid] at hd
    let j := n+1+k
    change ((d.1 (x j, readBits x j), d.1 (y j, readBits y j)), d.2 (some (x j, track x n k))) ∈ F
    rw [← ht j (by unfold j; omega)]
    exact ih _ (hd.1 (x j))

section
variable [MetricSpace X] [CompleteSpace X] [PolishSpace X]
    (t : ∀ n, Stage G s F n) (step : ∀ n, (t (n+1)).A ⊆ extend s F (t n).A)
    (c : ∀ n, Config X n) (hc : ∀ n, c n ∈ (t n).A)
include step hc

private theorem vertices :
    ∃ f : Cantor → X, Continuous f ∧
      ∀ x, Tendsto (fun n => (c n).1 (readBits x n)) atTop (𝓝 (f x)) := by
  let v (n : ℕ) (x : Cantor) := (c n).1 (readBits x n)
  have bd (x : Cantor) (n : ℕ) : dist (v n x) (v (n+1) x) ≤ 1 / 2 / 2 ^ n :=
    ((t n).bound _ (hc n) _ ((step n (hc (n+1))).1 (x n))).1 (readBits x n)
  choose f hf using fun x => cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two
    (f := fun n => v n x) (bd x))
  have hu : TendstoUniformly v f atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    have h := (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).const_div_atTop 1
    filter_upwards [h.eventually (gt_mem_nhds hε)] with n hn
    intro x
    rw [dist_comm]
    exact lt_of_le_of_lt (dist_le_of_le_geometric_two_of_tendsto (f := fun n => v n x)
      (bd x) (hf x) n) hn
  refine ⟨f, hu.continuous (Eventually.frequently (Eventually.of_forall fun n => ?_)), hf⟩
  refine continuous_iff_continuousAt.mpr fun x => tendsto_const_nhds.congr' ?_
  filter_upwards [(PiNat.isOpen_cylinder (fun _ => Bool) x n).mem_nhds
    (PiNat.mem_cylinder_iff.mpr fun _ _ => rfl)] with y hy
  exact congrArg (c n).1 (bits_eq (PiNat.mem_cylinder_iff.mp hy)).symm

private theorem oriented (hF : IsClosed F) (he : G = Prod.fst '' F)
    {f : Cantor → X} (lim : ∀ x, Tendsto (fun n => (c n).1 (readBits x n)) atTop (𝓝 (f x)))
    {x y : Cantor} {n : ℕ} (hx : initial x n = s n) (hy : initial y n = s n)
    (h0 : x n = false) (h1 : y n = true) (ht : ∀ i, n < i → x i = y i) :
    (f x, f y) ∈ G := by
  let j (k : ℕ) := n+1+k
  let w (k : ℕ) : Baire := (c (j k)).2 (track x n k)
  have bd (k : ℕ) : dist (w k) (w (k+1)) ≤ 1 / 2 / 2 ^ k := by
    have h := ((t (j k)).bound _ (hc _) _ ((step _ (hc (j k + 1))).1 (x (j k)))).2 (track x n k)
    exact h.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left k (n+1))))
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two (f := w) bd)
  have hj : Tendsto j atTop atTop := tendsto_atTop_mono (fun k => Nat.le_add_left k (n+1)) tendsto_id
  rw [he]
  refine ⟨((f x,f y),z), ?_, rfl⟩
  apply hF.mem_of_tendsto ((((lim x).comp hj).prodMk_nhds ((lim y).comp hj)).prodMk_nhds hz)
  exact Eventually.of_forall fun k => along hx hy h0 h1 ht k _ ((t (j k)).valid (hc _))
end

theorem dichotomy {X : Type u} [TopologicalSpace X] [PolishSpace X]
    {s : ℕ → Word Bool} (hs : Admissible s) {G : Set (X × X)} (hg : analytic G)
    (_loopless : ∀ x, (x,x) ∉ G) (sym : ∀ x y, (x,y) ∈ G → (y,x) ∈ G) :
    ((¬ ∃ c : X → ℕ, (∀ i, @MeasurableSet X (borel X) {x | c x = i}) ∧
      ∀ x y, (x,y) ∈ G → c x ≠ c y) ↔
    ∃ f : Cantor → X, Continuous f ∧ ∀ x y, Edge s x y → (f x, f y) ∈ G) := by
  constructor
  · intro h
    let := upgradeIsCompletelyMetrizable X
    obtain ⟨F,hF,he⟩ := closedWitness hg
    obtain ⟨t,step⟩ := stages hF he sym (start h) s
    have hem : Small G ∅ := by
      let := borel X
      exact ⟨fun _ => ∅, fun _ => ⟨MeasurableSet.empty, fun _ hx => False.elim hx⟩, empty_subset _⟩
    choose c hc _ using fun n => (t n).large _ hem
    obtain ⟨f,cf,lim⟩ := vertices t step c hc
    refine ⟨f,cf,?_⟩
    rintro x y ⟨n,hx,hy,ne,ht⟩
    cases ex : x n <;> cases ey : y n
    · exact (ne (ex.trans ey.symm)).elim
    · exact oriented t step c hc hF he lim hx hy ex ey ht
    · exact sym _ _ (oriented t step c hc hF he lim hy hx ey ex fun i hi => (ht i hi).symm)
    · exact (ne (ex.trans ey.symm)).elim
  · rintro ⟨f,cf,hom⟩ ⟨c,hc,proper⟩
    exact no_countable_borel_coloring hs (ι := ℕ)
      ⟨c ∘ f, fun i => cf.borel_measurable (hc i), fun x y e => proper _ _ (hom x y e)⟩

end PC2D1.FND06.GraphDichotomy
