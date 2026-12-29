import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C05_01
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTSelectorTree
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Analysis.SpecificLimits.Basic

open MeasureTheory TopologicalSpace Set Filter
open scoped Topology
namespace A056.Transport
open SelectorTree

private theorem branch_limit {A B : Type*} [MetricSpace A] [MeasurableSpace A]
    [MetricSpace B] [CompleteSpace B] {ξ : Measure A} {F : Set (A × B)}
    {c : ℕ → B} {H : List ℕ → Set A} (t : IsTree ξ F c H) (hF : IsClosed F)
    (a : A) (s : ℕ → List ℕ) (i : ℕ → ℕ) (root : s 0 = [])
    (step : ∀ n, s (n+1) = i n :: s n) (inside : ∀ n, a ∈ H (s n)) :
    ∃ b, Tendsto (fun n => c (i n)) atTop (𝓝 b) ∧ (a,b) ∈ F := by
  let r := fun n : ℕ => (1 / 2 : ℝ) ^ (n+1)
  have hr : Tendsto r atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).comp (tendsto_add_atTop_nat 1)
  have len (n) : (s n).length = n := by
    induction n with
    | zero => simp [root]
    | succ n ih => simp [step, ih]
  have sub : Antitone (fun n => cell c (s n)) := by
    apply antitone_nat_of_succ_le
    intro n
    rw [step]
    exact t.nested _ _
  have approx (n : ℕ) : ∃ x y, (x,y) ∈ F ∧ y ∈ cell c (s (n+1)) ∧ dist a x < r n := by
    obtain ⟨x, ⟨y, hy, hxy⟩, hx⟩ :=
      Metric.mem_closure_iff.mp (t.adherent _ (inside (n+1))) (r n)
        (pow_pos (by norm_num : (0:ℝ) < 1/2) _)
    exact ⟨x,y,hxy,hy,hx⟩
  choose x y hxy hy hx using approx
  have bound (n m : ℕ) (h : n ≤ m) : dist (y m) (c (i n)) ≤ r n := by
    have hmem : y m ∈ cell c (s (n+1)) := sub (Nat.succ_le_succ h) (hy m)
    rw [step, cell, len] at hmem
    exact Metric.mem_closedBall.mp hmem.2
  have cy : CauchySeq y := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε he
    obtain ⟨N,hN⟩ := ((hr.add hr).eventually (gt_mem_nhds
      (show (0:ℝ) + 0 < ε by simpa using he))).exists
    refine ⟨N, fun m hm => lt_of_le_of_lt ?_ hN⟩
    exact (dist_triangle_right _ _ (c (i N))).trans
      (add_le_add (bound N m hm) (bound N N le_rfl))
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete cy
  have ha : Tendsto x atTop (𝓝 a) :=
    tendsto_const_nhds.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => (hx n).le) hr)
  exact ⟨b, hb.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => bound n n le_rfl) hr),
    hF.mem_of_tendsto (ha.prodMk_nhds hb) (Eventually.of_forall hxy)⟩

local instance : MeasurableSpace (List ℕ) := ⊤
local instance : MeasurableSingletonClass (List ℕ) := ⟨fun _ => trivial⟩

theorem exists_selector {A B : Type*} [TopologicalSpace A] [PolishSpace A]
    [MeasurableSpace A] [BorelSpace A] [TopologicalSpace B] [PolishSpace B]
    [MeasurableSpace B] [BorelSpace B] [Nonempty B]
    (F : Set (A × B)) (hF : IsClosed F) (hf : ∀ a, ∃ b, (a,b) ∈ F)
    (ξ : Measure A) [IsProbabilityMeasure ξ] :
    ∃ b : A → B, NullMeasurable b ξ ∧ ∀ᵐ a ∂ξ, (a,b a) ∈ F := by
  classical
  letI := upgradeIsCompletelyMetrizable A
  letI := upgradeIsCompletelyMetrizable B
  obtain ⟨c,H,t⟩ := exists_tree ξ F hf
  -- Where no child is available, allow every index so that the least is zero.
  let P := fun (s : List ℕ) (a : A) (i : ℕ) =>
    a ∈ H (i :: s) ∨ a ∉ ⋃ j, H (j :: s)
  have avail (s a) : ∃ i, P s a i := by
    by_cases ha : a ∈ ⋃ j, H (j :: s)
    · obtain ⟨i,hi⟩ := mem_iUnion.mp ha
      exact ⟨i, Or.inl hi⟩
    · exact ⟨0, Or.inr ha⟩
  let pick := fun (p : A × List ℕ) => Nat.find (avail p.2 p.1)
  have mp : Measurable pick := by
    apply measurable_from_prod_countable_left
    intro s
    exact measurable_find (avail s) fun i =>
      (t.measurable (i :: s)).union (MeasurableSet.iUnion fun j => t.measurable (j :: s)).compl
  let s : ℕ → A → List ℕ := Nat.rec (motive := fun _ => A → List ℕ)
    (fun _ => []) (fun _ prev a => pick (a, prev a) :: prev a)
  let i := fun n a => pick (a,s n a)
  have step (n a) : s (n+1) a = i n a :: s n a := rfl
  have ms (n) : Measurable (s n) := by
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      have mi : Measurable (i n) := mp.comp (measurable_id.prodMk ih)
      exact (measurable_of_countable (fun p : ℕ × List ℕ => p.1 :: p.2)).comp (mi.prodMk ih)
  let u := fun n a => c (i n a)
  have mu (n) : AEMeasurable (u n) ξ :=
    ((measurable_of_countable c).comp (mp.comp (measurable_id.prodMk (ms n)))).aemeasurable
  have good : ∀ᵐ a ∂ξ, a ∉ failures H := by
    rw [ae_iff]
    simpa using t.exceptional
  have lim : ∀ᵐ a ∂ξ, ∃ b, Tendsto (fun n => u n a) atTop (𝓝 b) ∧ (a,b) ∈ F := by
    filter_upwards [good] with a ha
    apply branch_limit t hF a (fun n => s n a) (fun n => i n a) rfl (fun n => step n a)
    intro n
    induction n with
    | zero => change a ∈ H []; rw [t.root]; exact mem_univ _
    | succ n ih =>
      rw [step]
      exact (Nat.find_spec (avail (s n a) a)).resolve_right fun hn =>
        ha (mem_iUnion.mpr ⟨s n a, ih, hn⟩)
  obtain ⟨b, mb, hb⟩ := measurable_limit_of_tendsto_metrizable_ae (L := atTop) mu
    (lim.mono fun _ ⟨y,hy,_⟩ => ⟨y,hy⟩)
  refine ⟨b, mb.nullMeasurable, ?_⟩
  filter_upwards [lim, hb] with a h ha
  obtain ⟨y,hy,hay⟩ := h
  rwa [tendsto_nhds_unique ha hy]

end A056.Transport
