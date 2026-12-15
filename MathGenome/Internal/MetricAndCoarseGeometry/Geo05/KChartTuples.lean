import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KGridUpdate
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KChartTuples
import Batteries.Tactic.OpenPrivate

/-! Complete weighted tuple spaces and their midpoint fixed points. -/

set_option autoImplicit false

open Filter
open scoped NNReal Topology

namespace Geo05.KChartTuples

universe u
variable {X : Type u} [MetricSpace X] {o : X} {δ : ℝ} {n : ℕ}

open KGridUpdate (Fixed IsUpdate)
open ChartGridSpec (right)
open private interiorIndex from MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KGridUpdate

abbrev weight := @ChartTupleSpec.weight
noncomputable abbrev weightedDistance := @ChartTupleSpec.weightedDistance
noncomputable abbrev factor := ChartTupleSpec.factor
abbrev Tuple := @ChartTupleSpec.Tuple

private theorem weight_real (j : Fin (n + 1)) :
    (weight j : ℝ) = (j.val : ℝ) * (n - (j.val : ℝ)) := by
  unfold weight ChartTupleSpec.weight
  rw [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_natCast, Nat.cast_sub (Nat.le_of_lt_succ j.isLt)]

private theorem weight_pos {j : Fin (n + 1)} (h₀ : 0 < j.val) (h₁ : j.val < n) :
    0 < weight j := by
  apply NNReal.coe_pos.mp
  rw [weight_real]
  have h₀' : (0 : ℝ) < j.val := by exact_mod_cast h₀
  have h₁' : (j.val : ℝ) < n := by exact_mod_cast h₁
  positivity

private theorem weight_ge_one {j : Fin (n + 1)} (h₀ : 0 < j.val) (h₁ : j.val < n) :
    1 ≤ weight j := by
  unfold weight ChartTupleSpec.weight
  have ha : (1 : ℝ≥0) ≤ j.val := by exact_mod_cast h₀
  have hb : (1 : ℝ≥0) ≤ ((n - j.val : ℕ) : ℝ≥0) := by exact_mod_cast (show 1 ≤ n - j.val by omega)
  simpa using mul_le_mul' ha hb

private theorem weight_le (j : Fin (n + 1)) : (weight j : ℝ) ≤ (n : ℝ)^2 := by
  rw [weight_real, pow_two]
  have ha : (j.val : ℝ) ≤ n := by exact_mod_cast (Nat.le_of_lt_succ j.isLt)
  exact mul_le_mul ha (sub_le_self _ (by positivity)) (sub_nonneg.mpr ha) (by positivity)

private theorem weightedDistance_le_iff {p q : Fin (n + 1) → X} {r : ℝ≥0} :
    weightedDistance p q ≤ r ↔ ∀ j, nndist (p j) (q j) / weight j ≤ r := by
  simp [weightedDistance, ChartTupleSpec.weightedDistance, Finset.sup_le_iff]

private theorem coordinate_le {G : KChartGrid o δ n} {y : X} (p q : Tuple G y)
    (j : Fin (n + 1)) :
    dist (p.val j) (q.val j) ≤ (weight j : ℝ) * (weightedDistance p.val q.val : ℝ) := by
  by_cases h₀ : j = 0
  · subst j
    rw [p.property.1.1, q.property.1.1, dist_self]
    positivity
  by_cases h₁ : j = Fin.last n
  · subst j
    rw [p.property.2, q.property.2, dist_self]
    positivity
  have hj₀ : 0 < j.val := Nat.pos_of_ne_zero (fun h => h₀ (Fin.ext h))
  have hj₁ : j.val < n := lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) (fun h => h₁ (Fin.ext h))
  have h := (weightedDistance_le_iff (p := p.val) (q := q.val)).mp le_rfl j
  have hw := (div_le_iff₀ (weight_pos hj₀ hj₁)).mp h
  exact_mod_cast (by simpa only [mul_comm] using hw :
    nndist (p.val j) (q.val j) ≤ weight j * weightedDistance p.val q.val)

private theorem weighted_le_dist (p q : Fin (n + 1) → X) :
    (weightedDistance p q : ℝ) ≤ dist p q := by
  change (weightedDistance p q : ℝ) ≤ (nndist p q : ℝ)
  apply NNReal.coe_le_coe.mpr
  refine weightedDistance_le_iff.mpr fun j => ?_
  by_cases h₀ : 0 < j.val
  · by_cases h₁ : j.val < n
    · exact (div_le_self zero_le (weight_ge_one h₀ h₁)).trans (nndist_le_pi_nndist p q j)
    · have he : j.val = n := by have := j.isLt; omega
      simp [weight, ChartTupleSpec.weight, he]
  · have he : j.val = 0 := by omega
    simp [weight, ChartTupleSpec.weight, he]

private theorem dist_le_weighted {G : KChartGrid o δ n} {y : X} (p q : Tuple G y) :
    dist p.val q.val ≤ (n : ℝ)^2 * (weightedDistance p.val q.val : ℝ) := by
  apply (dist_pi_le_iff (by positivity)).2
  intro j
  exact (coordinate_le p q j).trans (mul_le_mul_of_nonneg_right (weight_le j) (by positivity))

/-- The weighted metric has the topology of the ordinary finite product. -/
@[instance_reducible]
noncomputable def weightedMetric (G : KChartGrid o δ n) (y : X) : MetricSpace (Tuple G y) :=
  MetricSpace.ofDistTopology (fun p q => (weightedDistance p.val q.val : ℝ))
    (fun p => by simp [weightedDistance, ChartTupleSpec.weightedDistance])
    (fun p q => by simp only [weightedDistance, ChartTupleSpec.weightedDistance, nndist_comm])
    (fun p q r => by
      rw [← NNReal.coe_add, NNReal.coe_le_coe]
      apply weightedDistance_le_iff.mpr
      intro j
      calc
        nndist (p.val j) (r.val j) / weight j ≤
            (nndist (p.val j) (q.val j) + nndist (q.val j) (r.val j)) / weight j :=
          div_le_div_of_nonneg_right (nndist_triangle _ _ _) zero_le
        _ ≤ weightedDistance p.val q.val + weightedDistance q.val r.val := by
          rw [add_div]
          exact add_le_add (weightedDistance_le_iff.mp le_rfl j)
            (weightedDistance_le_iff.mp le_rfl j))
    (fun s => by
      rw [Metric.isOpen_iff]
      constructor
      · intro h p hp
        obtain ⟨ε, hε, hball⟩ := h p hp
        have hn : 0 < (n : ℝ)^2 := by
          have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from by have := G.order_ge_two; omega)
          positivity
        refine ⟨ε / (n : ℝ)^2, div_pos hε hn, fun q hq => hball ?_⟩
        rw [Metric.mem_ball, dist_comm]
        exact (dist_le_weighted p q).trans_lt (by
          have := (lt_div_iff₀ hn).mp hq
          simpa only [mul_comm] using this)
      · intro h p hp
        obtain ⟨ε, hε, hball⟩ := h p hp
        refine ⟨ε, hε, fun q hq => hball q ((weighted_le_dist p.val q.val).trans_lt ?_)⟩
        rwa [Metric.mem_ball, dist_comm] at hq)
    (fun p q h => Subtype.ext (dist_le_zero.mp (by simpa [h] using dist_le_weighted p q)))

private theorem fixed_isClosed (G : KChartGrid o δ n) (y : X) :
    IsClosed {p : Fin (n + 1) → X | Fixed G y p} := by
  have h₀ : IsClosed {p : Fin (n + 1) → X | p 0 = o} :=
    isClosed_eq (continuous_apply 0) continuous_const
  have h₁ : IsClosed {p : Fin (n + 1) → X | p (Fin.last n) = y} :=
    isClosed_eq (continuous_apply (Fin.last n)) continuous_const
  have hb (j : Fin (n + 1)) : IsClosed
      {p : Fin (n + 1) → X | dist (p j) (G.vertices j) ≤ δ} :=
    isClosed_le ((continuous_apply j).dist continuous_const) continuous_const
  have hset : {p : Fin (n + 1) → X | Fixed G y p} =
      ({p | p 0 = o} ∩ ⋂ j, {p | dist (p j) (G.vertices j) ≤ δ}) ∩
        {p | p (Fin.last n) = y} := by
    ext p
    simp [Fixed, GridUpdateSpec.Fixed, ChartGridSpec.Grid.Perturbation]
  rw [hset]
  exact (h₀.inter (isClosed_iInter hb)).inter h₁

-- A separate type alias keeps instance search from using the ordinary subtype metric
-- in applications of the fixed point and convergence lemmas.
private def WeightedTuple (G : KChartGrid o δ n) (y : X) := Tuple G y

private theorem weighted_complete [CompleteSpace X] (G : KChartGrid o δ n) (y : X) :
    @CompleteSpace (Tuple G y) (weightedMetric G y).toUniformSpace := by
  have hold : CompleteSpace (Tuple G y) := (fixed_isClosed G y).isComplete.completeSpace_coe
  have hlimit (a : ℕ → Tuple G y)
      (ha : ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ l ≥ N, dist (a k) (a l) < ε) :
      ∃ p, Tendsto a atTop (𝓝 p) :=
    cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr ha)
  let : MetricSpace (WeightedTuple G y) := weightedMetric G y
  refine @Metric.complete_of_cauchySeq_tendsto (WeightedTuple G y) inferInstance ?_
  intro a ha
  apply hlimit a
  intro ε hε
  have hn : 0 < (n : ℝ)^2 := by
    have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from by have := G.order_ge_two; omega)
    positivity
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ha _ (div_pos hε hn)
  refine ⟨N, fun k hk l hl => (dist_le_weighted (a k) (a l)).trans_lt ?_⟩
  have h := hN k hk l hl
  change (weightedDistance (a k).val (a l).val : ℝ) < ε / (n : ℝ)^2 at h
  simpa only [mul_comm] using (lt_div_iff₀ hn).mp h

theorem completeWeightedMetric {X : Type u} [MetricSpace X] [CompleteSpace X]
    {o : X} {δ : ℝ} {n : ℕ} (G : KChartGrid o δ n) (y : X) :
    ∃ m : MetricSpace (Tuple G y),
      (∀ p q : Tuple G y, m.toDist.dist p q = (weightedDistance p.val q.val : ℝ)) ∧
      @CompleteSpace (Tuple G y) m.toUniformSpace :=
  ⟨weightedMetric G y, fun _ _ => rfl, weighted_complete G y⟩

private theorem factor_lt_one (n : ℕ) : factor n < 1 := by
  apply (Finset.sup_lt_iff (show (⊥ : ℝ≥0) < 1 by exact zero_lt_one)).2
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  have h : 0 < 1 / weight j := div_pos zero_lt_one (weight_pos hj.1 hj.2)
  exact tsub_lt_self zero_lt_one h

private theorem neighboring_weights (i : Fin n) (hi : i.val + 1 < n) :
    ((weight i.castSucc : ℝ) + (weight (right i hi) : ℝ)) / 2 =
      (weight i.succ : ℝ) - 1 := by
  simp only [weight_real, Fin.val_castSucc, Fin.val_succ, right, Nat.cast_add, Nat.cast_one]
  ring

theorem contraction (G : KChartGrid o δ n) {y : X} :
    factor n < 1 ∧
      ∀ {p p' q q' : Fin (n + 1) → X}, Fixed G y p → Fixed G y p' →
        IsUpdate p q → IsUpdate p' q' →
        weightedDistance q q' ≤ factor n * weightedDistance p p' := by
  refine ⟨factor_lt_one n, fun {p p' q q'} hp hp' hq hq' => ?_⟩
  apply weightedDistance_le_iff.mpr
  intro j
  by_cases h₀ : j = 0
  · subst j
    simp [weight, ChartTupleSpec.weight]
  by_cases h₁ : j = Fin.last n
  · subst j
    simp [weight, ChartTupleSpec.weight]
  obtain ⟨i, hi, rfl⟩ := interiorIndex j h₀ h₁
  have hpos : 0 < i.succ.val := by simp
  have hw := weight_pos hpos hi
  have hmem : i.succ ∈ Finset.univ.filter (fun j : Fin (n + 1) => 0 < j.val ∧ j.val < n) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hpos, hi⟩⟩
  have hfactor : 1 - 1 / weight i.succ ≤ factor n :=
    Finset.le_sup (f := fun j => 1 - 1 / weight j) hmem
  have hfactor_real : 1 - 1 / (weight i.succ : ℝ) ≤ (factor n : ℝ) := by
    have hd : 1 / weight i.succ ≤ 1 := by
      simpa using (div_le_self zero_le (weight_ge_one hpos hi) :
        1 / weight i.succ ≤ 1)
    have hh := NNReal.coe_le_coe.mpr hfactor
    rwa [NNReal.coe_sub hd, NNReal.coe_one, NNReal.coe_div, NNReal.coe_one] at hh
  apply (div_le_iff₀ hw).2
  have hw' : (0 : ℝ) < weight i.succ := NNReal.coe_pos.mpr hw
  have hfactor_mul : (weight i.succ : ℝ) - 1 ≤ (factor n : ℝ) * weight i.succ := by
    calc
      _ = (1 - 1 / (weight i.succ : ℝ)) * weight i.succ := by
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hfactor_real hw'.le
  have hbound := mul_le_mul_of_nonneg_right hfactor_mul
    (show 0 ≤ (weightedDistance p p' : ℝ) from NNReal.zero_le_coe)
  have hcoord (j : Fin (n + 1)) := coordinate_le (⟨p, hp⟩ : Tuple G y) ⟨p', hp'⟩ j
  have hm := KGridUpdate.coordinateDist G hp.1 hp'.1 hq hq' i hi
  have havg :
      dist (q i.succ) (q' i.succ) ≤
        (((weight i.castSucc : ℝ) + (weight (right i hi) : ℝ)) / 2) *
          (weightedDistance p p' : ℝ) := by
    calc
      _ ≤ _ := hm
      _ ≤ _ := by
        have hl := hcoord i.castSucc
        have hr := hcoord (right i hi)
        dsimp only at hl hr
        linarith only [hl, hr]
  rw [neighboring_weights i hi] at havg
  have hf := havg.trans hbound
  rw [mul_right_comm] at hf
  exact_mod_cast hf

/-- Perform the simultaneous update within the allowed tuple space. -/
noncomputable def update (G : KChartGrid o δ n) (y : X) (p : Tuple G y) : Tuple G y :=
  let h := KGridUpdate.existsUniqueUpdate G p.property.1
  ⟨h.exists.choose, KGridUpdate.updateFixed G p.property h.exists.choose_spec⟩

theorem isUpdate_update (G : KChartGrid o δ n) (y : X) (p : Tuple G y) :
    IsUpdate p.val (update G y p).val :=
  (KGridUpdate.existsUniqueUpdate G p.property.1).exists.choose_spec

private theorem update_eq_of_isUpdate {G : KChartGrid o δ n} {y : X} {p q : Tuple G y}
    (h : IsUpdate p.val q.val) : update G y p = q := by
  apply Subtype.ext
  exact (KGridUpdate.existsUniqueUpdate G p.property.1).unique (isUpdate_update G y p) h

private theorem update_contracting (G : KChartGrid o δ n) (y : X) :
    @ContractingWith (Tuple G y) (weightedMetric G y).toEMetricSpace (factor n) (update G y) := by
  let : MetricSpace (WeightedTuple G y) := weightedMetric G y
  let f : WeightedTuple G y → WeightedTuple G y := update G y
  have h : LipschitzWith (factor n) f := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    let p' : Tuple G y := p
    let q' : Tuple G y := q
    exact_mod_cast (contraction G).2 p'.property q'.property
      (isUpdate_update G y p') (isUpdate_update G y q')
  exact ⟨factor_lt_one n, h⟩

private theorem equations_iff_fixedPt {G : KChartGrid o δ n} {y : X} (p : Tuple G y) :
    G.MidpointEquations y p.val ↔ Function.IsFixedPt (update G y) p := by
  constructor
  · intro hp
    exact update_eq_of_isUpdate ⟨rfl, rfl, hp.2.2⟩
  · intro hp
    have h := isUpdate_update G y p
    rw [hp.eq] at h
    exact ⟨p.property.1, p.property.2, h.2.2⟩

theorem existsUniqueSolution {X : Type u} [MetricSpace X] [CompleteSpace X]
    {o : X} {δ : ℝ} {n : ℕ} (G : KChartGrid o δ n) (y : X)
    (hy : dist y (G.vertices (Fin.last n)) ≤ δ) :
    ∃! p : Fin (n + 1) → X, G.MidpointEquations y p := by
  obtain ⟨p, hp⟩ := KGridUpdate.fixedNonempty G y hy
  let : MetricSpace (WeightedTuple G y) := weightedMetric G y
  let : CompleteSpace (WeightedTuple G y) := weighted_complete G y
  let : Nonempty (WeightedTuple G y) := ⟨(⟨p, hp⟩ : Tuple G y)⟩
  let f : WeightedTuple G y → WeightedTuple G y := update G y
  have hc : ContractingWith (factor n) f := update_contracting G y
  let z : WeightedTuple G y := hc.fixedPoint f
  let z' : Tuple G y := z
  have hz : Function.IsFixedPt f z := hc.fixedPoint_isFixedPt
  refine ⟨z'.val, (equations_iff_fixedPt z').2 hz, fun q hq => ?_⟩
  let q' : Tuple G y := ⟨q, hq.1, hq.2.1⟩
  have he : (q' : WeightedTuple G y) = z :=
    hc.fixedPoint_unique ((equations_iff_fixedPt q').1 hq)
  exact congrArg Subtype.val he

theorem iterationConverges {X : Type u} [MetricSpace X] [CompleteSpace X]
    {o : X} {δ : ℝ} {n : ℕ} (G : KChartGrid o δ n)
    {y : X} {p : Fin (n + 1) → X} {a : ℕ → Fin (n + 1) → X}
    (hp : G.MidpointEquations y p) (ha : Fixed G y (a 0))
    (hs : ∀ k, IsUpdate (a k) (a (k + 1))) :
    Tendsto (fun k => (weightedDistance (a k) p : ℝ)) atTop (𝓝 0) ∧
      Tendsto a atTop (𝓝 p) := by
  have hall : ∀ k, Fixed G y (a k) := by
    intro k
    induction k with
    | zero => exact ha
    | succ k ih => exact KGridUpdate.updateFixed G ih (hs k)
  let b (k : ℕ) : WeightedTuple G y := (⟨a k, hall k⟩ : Tuple G y)
  let z : WeightedTuple G y := (⟨p, hp.1, hp.2.1⟩ : Tuple G y)
  let : MetricSpace (WeightedTuple G y) := weightedMetric G y
  let : CompleteSpace (WeightedTuple G y) := weighted_complete G y
  let : Nonempty (WeightedTuple G y) := ⟨z⟩
  let f : WeightedTuple G y → WeightedTuple G y := update G y
  have hc : ContractingWith (factor n) f := update_contracting G y
  have hz : z = hc.fixedPoint f := hc.fixedPoint_unique ((equations_iff_fixedPt z).1 hp)
  have hiter (k : ℕ) : f^[k] (b 0) = b k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      exact update_eq_of_isUpdate (hs k)
  have ht : Tendsto b atTop (𝓝 z) := by
    rw [hz]
    exact (hc.tendsto_iterate_fixedPoint (b 0)).congr hiter
  exact ⟨tendsto_iff_dist_tendsto_zero.mp ht, continuous_subtype_val.continuousAt.tendsto.comp ht⟩

/-- A discretely convex sequence with zero boundary values is nonpositive. -/
private theorem discrete_maximum {b : Fin (n + 1) → ℝ}
    (h₀ : b 0 = 0) (h₁ : b (Fin.last n) = 0)
    (hconv : ∀ (i : Fin n) (hi : i.val + 1 < n),
      b i.succ ≤ (b i.castSucc + b (right i hi)) / 2)
    (j : Fin (n + 1)) : b j ≤ 0 := by
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ b ⟨0, Finset.mem_univ _⟩
  have hmax (k : Fin (n + 1)) : b k ≤ b m := hm k (Finset.mem_univ _)
  by_contra! h
  have hpos := h.trans_le (hmax j)
  have below : ∀ l : ℕ, ∀ k : Fin (n + 1), k.val = l → b k < b m := by
    intro l
    induction l using Nat.strong_induction_on with
    | _ l ih =>
      intro k hk
      by_cases hk₀ : k = 0
      · simpa [hk₀, h₀] using hpos
      by_cases hk₁ : k = Fin.last n
      · simpa [hk₁, h₁] using hpos
      obtain ⟨i, hi, rfl⟩ := interiorIndex k hk₀ hk₁
      have hleft : b i.castSucc < b m :=
        ih i.val (by change i.val + 1 = l at hk; omega) i.castSucc rfl
      linarith only [hconv i hi, hleft, hmax (right i hi)]
  exact (lt_irrefl _) (below m.val m rfl)

theorem solutionDist (G : KChartGrid o δ n) {y y' : X} {p p' : Fin (n + 1) → X}
    (hp : G.MidpointEquations y p) (hp' : G.MidpointEquations y' p')
    (j : Fin (n + 1)) : dist (p j) (p' j) ≤ (j.val : ℝ) / n * dist y y' := by
  let d (j : Fin (n + 1)) := dist (p j) (p' j)
  let line (j : Fin (n + 1)) := (j.val : ℝ) / n * dist y y'
  let b (j : Fin (n + 1)) := d j - line j
  have h₀ : b 0 = 0 := by simp [b, d, line, hp.1.1, hp'.1.1]
  have h₁ : b (Fin.last n) = 0 := by
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by have := G.order_ge_two; omega)
    simp [b, d, line, hp.2.1, hp'.2.1, hn]
  have hconv (i : Fin n) (hi : i.val + 1 < n) :
      b i.succ ≤ (b i.castSucc + b (right i hi)) / 2 := by
    have hd : d i.succ ≤ (d i.castSucc + d (right i hi)) / 2 :=
      KGridUpdate.coordinateDist G hp.1 hp'.1 ⟨rfl, rfl, hp.2.2⟩ ⟨rfl, rfl, hp'.2.2⟩ i hi
    have hline : line i.succ = (line i.castSucc + line (right i hi)) / 2 := by
      simp only [line, Fin.val_castSucc, Fin.val_succ, right, Nat.cast_add, Nat.cast_one]
      ring
    dsimp only [b]
    linarith only [hd, hline]
  exact sub_nonpos.mp (discrete_maximum h₀ h₁ hconv j)

end Geo05.KChartTuples
