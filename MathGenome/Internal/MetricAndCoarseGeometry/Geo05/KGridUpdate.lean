import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KChartGrid
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KConvexity
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.SegmentLaws
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KGridUpdate
import Batteries.Tactic.OpenPrivate

/-! Midpoint replacement in the endpoint chart grid. -/

set_option autoImplicit false

open Set unitInterval
open scoped BigOperators

namespace Geo05.KGridUpdate

universe u
variable {X : Type u} [MetricSpace X] {o : X} {δ : ℝ} {n : ℕ}

open KChartGrid (halfway right)

abbrev Fixed (G : KChartGrid o δ n) (y : X) (p : Fin (n + 1) → X) : Prop :=
  GridUpdateSpec.Fixed G y p

abbrev IsUpdate (p q : Fin (n + 1) → X) : Prop := GridUpdateSpec.IsUpdate p q

abbrev edgeLength (p : Fin (n + 1) → X) (i : Fin n) : ℝ := GridUpdateSpec.edgeLength p i

abbrev polygonalLength (p : Fin (n + 1) → X) : ℝ := GridUpdateSpec.polygonalLength p

private theorem centerDist (G : KChartGrid o δ n) (i : Fin (n + 1)) (k : ℕ)
    (j : Fin (n + 1)) (hj : j.val = i.val + k) :
    dist (G.vertices j) (G.vertices i) ≤ (k : ℝ) * δ := by
  induction k generalizing j with
  | zero =>
    have hji : j = i := Fin.ext (by simpa using hj)
    simp [hji]
  | succ k ih =>
    let e : Fin n := ⟨i.val + k, by omega⟩
    have he : e.succ = j := Fin.ext (by simp [e]; omega)
    have hstep := G.edge_lt e
    rw [he] at hstep
    have hprev := ih e.castSucc rfl
    have htri := dist_triangle (G.vertices j) (G.vertices e.castSucc) (G.vertices i)
    rw [dist_comm (G.vertices j) (G.vertices e.castSucc)] at htri
    rw [Nat.cast_succ, add_mul, one_mul]
    linarith

theorem blockRegion (G : KChartGrid o δ n) (i : Fin (n + 1)) :
    ∃ C : Set X, GeodesicConvex C ∧ CAT 0 C ∧
      ∀ j : Fin (n + 1), i.val ≤ j.val → j.val ≤ i.val + 3 →
        ∀ z : X, dist z (G.vertices j) ≤ δ → z ∈ C := by
  obtain ⟨C, hball, hconv, hcat⟩ := G.region i
  refine ⟨C, hconv, hcat, fun j hij hj z hz => hball ?_⟩
  apply Metric.mem_ball.mpr
  have hd := centerDist G i (j.val - i.val) j (by omega)
  have hk : ((j.val - i.val : ℕ) : ℝ) ≤ 3 := by
    exact_mod_cast (show j.val - i.val ≤ 3 by omega)
  have hbound := mul_le_mul_of_nonneg_right hk G.radius_pos.le
  linarith only [dist_triangle z (G.vertices j) (G.vertices i), hd, hz, hbound, G.radius_pos]

theorem blockJoin (G : KChartGrid o δ n) (i j k : Fin (n + 1))
    (hij : i.val ≤ j.val) (hj : j.val ≤ i.val + 3)
    (hik : i.val ≤ k.val) (hk : k.val ≤ i.val + 3)
    {a b : X} (ha : dist a (G.vertices j) ≤ δ) (hb : dist b (G.vertices k) ≤ δ) :
    Nonempty (Unique (GeodesicSegment a b)) := by
  obtain ⟨C, hconv, hcat, hmem⟩ := blockRegion G i
  exact uniqueSegmentInRegion hconv hcat (hmem j hij hj a ha) (hmem k hik hk b hb)

theorem fixedNonempty (G : KChartGrid o δ n) (y : X)
    (hy : dist y (G.vertices (Fin.last n)) ≤ δ) :
    ∃ p : Fin (n + 1) → X, Fixed G y p := by
  let p : Fin (n + 1) → X := fun j => if j = Fin.last n then y else G.vertices j
  have hn := G.order_ge_two
  have h0 : (0 : Fin (n + 1)) ≠ Fin.last n := by
    intro h
    have hv := congrArg Fin.val h
    change 0 = n at hv
    omega
  refine ⟨p, ⟨by simpa [p, h0] using G.start, fun j => ?_⟩, by simp [p]⟩
  by_cases hj : j = Fin.last n
  · simpa [p, hj] using hy
  · simp [p, hj, G.radius_pos.le]

private theorem interiorIndex (j : Fin (n + 1)) (h₀ : j ≠ 0) (h₁ : j ≠ Fin.last n) :
    ∃ (i : Fin n), i.val + 1 < n ∧ i.succ = j := by
  have hj₀ : j.val ≠ 0 := fun h => h₀ (Fin.ext h)
  have hj₁ : j.val ≠ n := fun h => h₁ (Fin.ext h)
  let i : Fin n := ⟨j.val - 1, by omega⟩
  have hi : i.val + 1 < n := by change j.val - 1 + 1 < n; omega
  exact ⟨i, hi, Fin.ext (by change j.val - 1 + 1 = j.val; omega)⟩

theorem existsUniqueUpdate (G : KChartGrid o δ n) {p : Fin (n + 1) → X}
    (hp : G.Perturbation p) :
    ∃! q : Fin (n + 1) → X, IsUpdate p q := by
  classical
  have ex (i : Fin n) (hi : i.val + 1 < n) :=
    G.perturbedNeighborsMidpoint hp i hi
  let q : Fin (n + 1) → X := fun j =>
    if h₀ : j = 0 then p 0 else if h₁ : j = Fin.last n then p (Fin.last n)
      else Exists.choose (ex (interiorIndex j h₀ h₁).choose (interiorIndex j h₀ h₁).choose_spec.1)
  have hn := G.order_ge_two
  have hlast : Fin.last n ≠ (0 : Fin (n + 1)) := by
    intro h
    have hv := congrArg Fin.val h
    change n = 0 at hv
    omega
  have hq : IsUpdate p q := by
    refine ⟨by simp [q], by simp [q, hlast], fun i hi => ?_⟩
    have h₀ : i.succ ≠ 0 := by
      intro h
      have hv := congrArg Fin.val h
      change i.val + 1 = 0 at hv
      omega
    have h₁ : i.succ ≠ Fin.last n := by
      intro h
      have hv := congrArg Fin.val h
      change i.val + 1 = n at hv
      omega
    let e := interiorIndex i.succ h₀ h₁
    have he : e.choose = i := Fin.succ_injective _ e.choose_spec.2
    have transport (k : Fin n) (hk : k.val + 1 < n) (hki : k = i) :
        IsSegmentMidpoint (p i.castSucc) (p (right i hi)) ((ex k hk).choose) := by
      subst k
      exact (ex i hi).choose_spec.1
    unfold q
    rw [dite_eq_right h₀, dite_eq_right h₁]
    exact transport e.choose e.choose_spec.1 he
  refine ⟨q, hq, fun r hr => ?_⟩
  funext j
  by_cases h₀ : j = 0
  · rw [h₀, hr.1, hq.1]
  by_cases h₁ : j = Fin.last n
  · rw [h₁, hr.2.1, hq.2.1]
  obtain ⟨i, hi, rfl⟩ := interiorIndex j h₀ h₁
  exact ((ex i hi).choose_spec.2 _ (hr.2.2 i hi)).trans
    (((ex i hi).choose_spec.2 _ (hq.2.2 i hi)).symm)

open private restrictSegment from MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KChartGrid

private theorem midpointDist {C : Set X} (hc : GeodesicConvex C) (hcat : CAT 0 C)
    {a b c d m m' : X} (ha : a ∈ C) (hb : b ∈ C) (hc' : c ∈ C) (hd : d ∈ C)
    (hm : IsSegmentMidpoint a b m) (hm' : IsSegmentMidpoint c d m') :
    dist m m' ≤ (dist a c + dist b d) / 2 := by
  obtain ⟨s, rfl⟩ := hm
  obtain ⟨t, rfl⟩ := hm'
  have h := KConvexity.distAlongSegments hcat
    (restrictSegment hc (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) s)
    (restrictSegment hc (a := ⟨c, hc'⟩) (b := ⟨d, hd⟩) t) halfway
  change dist (s.val halfway) (t.val halfway) ≤
    (1 - 1 / 2) * dist a c + (1 / 2) * dist b d at h
  linarith only [h]

theorem coordinateDist (G : KChartGrid o δ n) {p p' q q' : Fin (n + 1) → X}
    (hp : G.Perturbation p) (hp' : G.Perturbation p')
    (hq : IsUpdate p q) (hq' : IsUpdate p' q') (i : Fin n) (hi : i.val + 1 < n) :
    dist (q i.succ) (q' i.succ) ≤
      (dist (p i.castSucc) (p' i.castSucc) + dist (p (right i hi)) (p' (right i hi))) / 2 := by
  obtain ⟨C, hc, hcat, hmem⟩ := blockRegion G i.castSucc
  have left {z : X} (hz : dist z (G.vertices i.castSucc) ≤ δ) : z ∈ C :=
    hmem _ le_rfl (by omega) z hz
  have rightMem {z : X} (hz : dist z (G.vertices (right i hi)) ≤ δ) : z ∈ C :=
    hmem _ (by change i.val ≤ i.val + 2; omega)
      (by change i.val + 2 ≤ i.val + 3; omega) z hz
  exact midpointDist hc hcat (left (hp.2 _)) (rightMem (hp.2 _))
    (left (hp'.2 _)) (rightMem (hp'.2 _)) (hq.2.2 i hi) (hq'.2.2 i hi)

theorem updateFixed (G : KChartGrid o δ n) {y : X} {p q : Fin (n + 1) → X}
    (hp : Fixed G y p) (hq : IsUpdate p q) : Fixed G y q := by
  have hbase : G.Perturbation G.vertices := ⟨G.start, fun j => by simp [G.radius_pos.le]⟩
  have hself : IsUpdate G.vertices G.vertices := ⟨rfl, rfl, G.midpoint⟩
  refine ⟨⟨hq.1.trans hp.1.1, fun j => ?_⟩, hq.2.1.trans hp.2⟩
  by_cases h₀ : j = 0
  · rw [h₀, hq.1]
    exact hp.1.2 0
  by_cases h₁ : j = Fin.last n
  · rw [h₁, hq.2.1]
    exact hp.1.2 _
  obtain ⟨i, hi, rfl⟩ := interiorIndex j h₀ h₁
  linarith only [coordinateDist G hp.1 hbase hq hself i hi,
    hp.1.2 i.castSucc, hp.1.2 (right i hi)]

private theorem dist_left_of_midpoint {a b m : X} (h : IsSegmentMidpoint a b m) :
    dist a m = dist a b / 2 := by
  obtain ⟨s, rfl⟩ := h
  have hs := SegmentLaws.dist_source s halfway
  change dist a (s.val halfway) = (1 / 2) * dist a b at hs
  linarith only [hs]

private theorem dist_right_of_midpoint {a b m : X} (h : IsSegmentMidpoint a b m) :
    dist m b = dist a b / 2 := by
  obtain ⟨s, rfl⟩ := h
  have hs := SegmentLaws.dist_target s halfway
  change dist (s.val halfway) b = (1 - 1 / 2) * dist a b at hs
  linarith only [hs]

theorem firstEdge (hn : 2 ≤ n) {p q : Fin (n + 1) → X} (hq : IsUpdate p q) :
    edgeLength q ⟨0, by omega⟩ ≤
      (edgeLength p ⟨0, by omega⟩ + edgeLength p ⟨1, by omega⟩) / 2 := by
  let i : Fin n := ⟨0, by omega⟩
  have hi : i.val + 1 < n := hn
  change dist (q 0) (q i.succ) ≤
    (dist (p 0) (p i.succ) + dist (p i.succ) (p (right i hi))) / 2
  have hm := dist_left_of_midpoint (hq.2.2 i hi)
  change dist (p 0) (q i.succ) = dist (p 0) (p (right i hi)) / 2 at hm
  rw [hq.1, hm]
  exact div_le_div_of_nonneg_right (dist_triangle _ _ _) (by norm_num)

theorem lastEdge (hn : 2 ≤ n) {p q : Fin (n + 1) → X} (hq : IsUpdate p q) :
    edgeLength q ⟨n - 1, by omega⟩ ≤
      (edgeLength p ⟨n - 2, by omega⟩ + edgeLength p ⟨n - 1, by omega⟩) / 2 := by
  let i : Fin n := ⟨n - 2, by omega⟩
  let j : Fin n := ⟨n - 1, by omega⟩
  have hi : i.val + 1 < n := by change n - 2 + 1 < n; omega
  have hij : i.succ = j.castSucc := Fin.ext (by change n - 2 + 1 = n - 1; omega)
  have hj : j.succ = Fin.last n := Fin.ext (by change n - 1 + 1 = n; omega)
  have hr : right i hi = Fin.last n := Fin.ext (by change n - 2 + 2 = n; omega)
  have hm := dist_right_of_midpoint (hq.2.2 i hi)
  change dist (q i.succ) (p (right i hi)) = dist (p i.castSucc) (p (right i hi)) / 2 at hm
  rw [hij, hr] at hm
  change dist (q j.castSucc) (q j.succ) ≤
    (dist (p i.castSucc) (p i.succ) + dist (p j.castSucc) (p j.succ)) / 2
  rw [hj, hq.2.1, hm, hij]
  exact div_le_div_of_nonneg_right (dist_triangle _ _ _) (by norm_num)

theorem interiorEdge (G : KChartGrid o δ n) {p q : Fin (n + 1) → X}
    (hp : G.Perturbation p) (hq : IsUpdate p q)
    (i : Fin n) (h₀ : 0 < i.val) (h₁ : i.val + 1 < n) :
    edgeLength q i ≤
      (edgeLength p ⟨i.val - 1, by omega⟩ + edgeLength p ⟨i.val + 1, h₁⟩) / 2 := by
  let j : Fin n := ⟨i.val - 1, by omega⟩
  let k : Fin n := ⟨i.val + 1, h₁⟩
  have hj : j.val + 1 < n := by change i.val - 1 + 1 < n; omega
  have hji : j.succ = i.castSucc := Fin.ext (by change i.val - 1 + 1 = i.val; omega)
  have hjr : right j hj = k.castSucc := Fin.ext (by change i.val - 1 + 2 = i.val + 1; omega)
  have hkr : right i h₁ = k.succ := rfl
  obtain ⟨C, hc, hcat, hmem⟩ := blockRegion G j.castSucc
  have mem (l : Fin (n + 1)) (hl : j.val ≤ l.val) (hl' : l.val ≤ j.val + 3) :
      p l ∈ C := hmem l hl hl' _ (hp.2 l)
  have hm := hq.2.2 j hj
  have hm' := hq.2.2 i h₁
  change IsSegmentMidpoint (p j.castSucc) (p (right j hj)) (q j.succ) at hm
  change IsSegmentMidpoint (p i.castSucc) (p (right i h₁)) (q i.succ) at hm'
  rw [hji, hjr] at hm
  rw [hkr] at hm'
  change dist (q i.castSucc) (q i.succ) ≤
    (dist (p j.castSucc) (p j.succ) + dist (p k.castSucc) (p k.succ)) / 2
  rw [hji]
  apply midpointDist hc hcat _ _ _ _ hm hm'
  · exact mem j.castSucc le_rfl (by change j.val ≤ j.val + 3; omega)
  · exact mem k.castSucc (by change i.val - 1 ≤ i.val + 1; omega)
      (by change i.val + 1 ≤ i.val - 1 + 3; omega)
  · exact mem i.castSucc (by change i.val - 1 ≤ i.val; omega)
      (by change i.val ≤ i.val - 1 + 3; omega)
  · exact mem k.succ (by change i.val - 1 ≤ i.val + 1 + 1; omega)
      (by change i.val + 1 + 1 ≤ i.val - 1 + 3; omega)

/-- The two exterior edges and the interior edges together charge each old edge
twice, with weight one half each time. -/
theorem lengthNonincrease (G : KChartGrid o δ n) {p q : Fin (n + 1) → X}
    (hp : G.Perturbation p) (hq : IsUpdate p q) :
    polygonalLength q ≤ polygonalLength p := by
  have hn := G.order_ge_two
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  let a := edgeLength p
  let b := edgeLength q
  have front : b 0 ≤ (a 0 + a (0 : Fin (k + 1)).succ) / 2 := firstEdge hn hq
  have back : b (Fin.last (k + 1)) ≤
      (a (Fin.last k).castSucc + a (Fin.last (k + 1))) / 2 := by
    have hf : (⟨k + 2 - 1, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) :=
      Fin.ext (by change k + 2 - 1 = k + 1; omega)
    have hs : (⟨k + 2 - 2, by omega⟩ : Fin (k + 2)) = (Fin.last k).castSucc :=
      Fin.ext (by change k + 2 - 2 = k; omega)
    have hb := lastEdge hn hq
    rw [hf, hs] at hb
    exact hb
  have middle (i : Fin k) :
      b i.succ.castSucc ≤ (a i.castSucc.castSucc + a i.succ.succ) / 2 := by
    have hi₀ : 0 < i.succ.castSucc.val := by change 0 < i.val + 1; omega
    have hi₁ : i.succ.castSucc.val + 1 < k + 2 := by change i.val + 1 + 1 < k + 2; omega
    have h := interiorEdge G hp hq i.succ.castSucc hi₀ hi₁
    have he : (⟨i.succ.castSucc.val - 1, by omega⟩ : Fin (k + 2)) =
        i.castSucc.castSucc := Fin.ext (by change i.val + 1 - 1 = i.val; omega)
    rw [he] at h
    exact h
  have middleSum : (∑ i : Fin k, b i.succ.castSucc) ≤
      ((∑ i : Fin k, a i.castSucc.castSucc) + (∑ i : Fin k, a i.succ.succ)) / 2 := by
    calc
      _ ≤ ∑ i : Fin k, (a i.castSucc.castSucc + a i.succ.succ) / 2 :=
        Finset.sum_le_sum (fun i _ => middle i)
      _ = _ := by rw [← Finset.sum_div, Finset.sum_add_distrib]
  have oldFront : (∑ i : Fin (k + 2), a i) =
      a 0 + (a (0 : Fin (k + 1)).succ + ∑ i : Fin k, a i.succ.succ) := by
    rw [Fin.sum_univ_succ a, Fin.sum_univ_succ (fun i => a i.succ)]
  have oldBack : (∑ i : Fin (k + 2), a i) =
      ((∑ i : Fin k, a i.castSucc.castSucc) + a (Fin.last k).castSucc) +
        a (Fin.last (k + 1)) := by
    rw [Fin.sum_univ_castSucc a, Fin.sum_univ_castSucc (fun i => a i.castSucc)]
  have newSum : (∑ i : Fin (k + 2), b i) =
      (b 0 + ∑ i : Fin k, b i.succ.castSucc) + b (Fin.last (k + 1)) := by
    rw [Fin.sum_univ_castSucc b, Fin.sum_univ_succ (fun i => b i.castSucc)]
    rfl
  change (∑ i : Fin (k + 2), b i) ≤ ∑ i : Fin (k + 2), a i
  linarith only [front, back, middleSum, oldFront, oldBack, newSum]

end Geo05.KGridUpdate
