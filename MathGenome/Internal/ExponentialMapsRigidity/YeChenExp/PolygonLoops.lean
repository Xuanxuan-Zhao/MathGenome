import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.PolygonLoops
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch10.Mobius
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.LocallyFinite
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

open D12Complex Set
open scoped unitInterval

namespace YeChenExp

open Specs.YeChenExp.PolygonLoops

private def OnEdge {n : ℕ} (i : Fin n) (t : I) : Prop :=
  (i.val : ℝ) ≤ n * t.val ∧ n * t.val ≤ i.val + 1

private theorem edge_exists {n : ℕ} (hn : 0 < n) (t : I) :
    ∃ i : Fin n, OnEdge i t := by
  have ht0 := t.property.1
  have ht1 := t.property.2
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnt0 : 0 ≤ (n : ℝ) * t.val := mul_nonneg hnR.le ht0
  have hnt1 : (n : ℝ) * t.val ≤ n := mul_le_of_le_one_right hnR.le ht1
  by_cases ht : (n : ℝ) * t.val < n
  · have hfloor : ⌊(n : ℝ) * t.val⌋₊ < n := (Nat.floor_lt hnt0).mpr ht
    exact ⟨⟨_, hfloor⟩, Nat.floor_le hnt0, (Nat.lt_floor_add_one _).le⟩
  · have heq := hnt1.antisymm (le_of_not_gt ht)
    have hsucc : n - 1 + 1 = n := by omega
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast hsucc
    refine ⟨⟨n - 1, by omega⟩, ?_, ?_⟩
    · change ((n - 1 : ℕ) : ℝ) ≤ n * t.val
      linarith
    · change (n : ℝ) * t.val ≤ ((n - 1 : ℕ) : ℝ) + 1
      exact heq.le.trans (le_of_eq hcast.symm)

private theorem edge_values_agree {n : ℕ} (v : Fin (n + 1) → ℂ)
    {i j : Fin n} {t : I} (hi : OnEdge i t) (hj : OnEdge j t) :
    AffineMap.lineMap (v i.castSucc) (v i.succ) (n * t.val - i.val) =
    AffineMap.lineMap (v j.castSucc) (v j.succ) (n * t.val - j.val) := by
  -- It suffices to compare the earlier edge with the later one.
  unfold OnEdge at hi hj
  generalize hr : (n : ℝ) * t.val = r at hi hj ⊢
  have adjacent {i j : Fin n}
      (hi : (i.val : ℝ) ≤ r ∧ r ≤ i.val + 1)
      (hj : (j.val : ℝ) ≤ r ∧ r ≤ j.val + 1) (hij : i < j) :
      AffineMap.lineMap (v i.castSucc) (v i.succ) (r - i.val) =
      AffineMap.lineMap (v j.castSucc) (v j.succ) (r - j.val) := by
    have hab : i.val + 1 ≤ j.val := hij
    have hcast : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hab
    have h₁ : r - i.val = 1 := by linarith [hi.2, hj.1]
    have h₂ : r - j.val = 0 := by linarith [hi.2, hj.1]
    have hv : i.succ = j.castSucc := Fin.ext (by
      have heq : (i.val : ℝ) + 1 = j.val := by linarith [hi.2, hj.1]
      exact_mod_cast heq)
    simp [h₁, h₂, hv]
  rcases lt_trichotomy i j with h | rfl | h
  · exact adjacent hi hj h
  · rfl
  · exact (adjacent hj hi h).symm

private def polygon {n : ℕ} (hn : 0 < n) (v : Fin (n + 1) → ℂ) (t : I) : ℂ :=
  let i := (edge_exists hn t).choose
  AffineMap.lineMap (v i.castSucc) (v i.succ) (n * t.val - i.val)

private theorem polygon_apply {n : ℕ} (hn : 0 < n) (v : Fin (n + 1) → ℂ)
    {t : I} {i : Fin n} (hi : OnEdge i t) :
    polygon hn v t = AffineMap.lineMap (v i.castSucc) (v i.succ) (n * t.val - i.val) :=
  edge_values_agree v (edge_exists hn t).choose_spec hi

private theorem polygon_continuous {n : ℕ} (hn : 0 < n) (v : Fin (n + 1) → ℂ) :
    Continuous (polygon hn v) := by
  let cover (i : Fin n) := {t : I | OnEdge i t}
  have hcover : (⋃ i, cover i) = univ := by
    ext t
    simp only [mem_iUnion, mem_univ, iff_true]
    exact edge_exists hn t
  apply (locallyFinite_of_finite cover).continuous hcover
  · intro i
    have hc : Continuous (fun t : I => (n : ℝ) * t.val) := by fun_prop
    exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
  · intro i
    apply ContinuousOn.congr (f := fun t : I =>
      AffineMap.lineMap (v i.castSucc) (v i.succ) (n * t.val - i.val))
    · apply Continuous.continuousOn
      simp only [AffineMap.lineMap_apply_module]
      fun_prop
    · intro t ht
      exact polygon_apply hn v ht


private def meshTime {n : ℕ} (i : Fin (n + 1)) : I :=
  ⟨i.val / (n : ℝ), div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ i.isLt) (Nat.cast_nonneg _)⟩

private theorem meshTime_zero (n : ℕ) : meshTime (0 : Fin (n + 1)) = 0 :=
  Subtype.ext (by simp [meshTime])

private theorem meshTime_last {n : ℕ} (hn : 0 < n) : meshTime (Fin.last n) = 1 :=
  Subtype.ext (show (n : ℝ) / n = 1 from div_self (by exact_mod_cast hn.ne'))

private theorem polygon_zero {n : ℕ} (hn : 0 < n) (v : Fin (n + 1) → ℂ) :
    polygon hn v 0 = v 0 := by
  let i : Fin n := ⟨0, hn⟩
  have hi : OnEdge i 0 := by simp [OnEdge, i]
  rw [polygon_apply hn v hi]
  simp [i, show i.castSucc = 0 from rfl]

private theorem polygon_one {n : ℕ} (hn : 0 < n) (v : Fin (n + 1) → ℂ) :
    polygon hn v 1 = v (Fin.last n) := by
  let i : Fin n := ⟨n - 1, by omega⟩
  have hi' : (i.val : ℝ) + 1 = n := by exact_mod_cast (show i.val + 1 = n by dsimp [i]; omega)
  have hi : OnEdge i 1 := by
    have hbound : (i.val : ℝ) ≤ n := by linarith
    simpa [OnEdge] using And.intro hbound hi'.ge
  rw [polygon_apply hn v hi]
  have he : (n : ℝ) * (↑(1 : I) : ℝ) - i.val = 1 := by simp; linarith
  rw [he, AffineMap.lineMap_apply_one]
  congr 1
  exact Fin.ext (by dsimp [i]; omega)

private theorem polygon_homotopy {U : Set ℂ} {x : U} (p : Path x x)
    {n : ℕ} (hn : 0 < n) (v : Fin (n + 1) → ℂ)
    (h₀ : v 0 = x.val) (h₁ : v (Fin.last n) = x.val)
    {δ : ℝ} (hδ : 0 < δ) (hU : Metric.thickening δ (range fun t => (p t).val) ⊆ U)
    (hclose : ∀ t, dist (polygon hn v t) (p t).val < δ) :
    ∃ q : Path x x, IsPolygon q v ∧ p.Homotopic q := by
  let q : Path x x :=
    { toFun := fun t => ⟨polygon hn v t,
        hU (Metric.mem_thickening_iff.mpr ⟨_, mem_range_self t, hclose t⟩)⟩
      continuous_toFun := (polygon_continuous hn v).subtype_mk _
      source' := Subtype.ext ((polygon_zero hn v).trans h₀)
      target' := Subtype.ext ((polygon_one hn v).trans h₁) }
  refine ⟨q, ⟨h₀, h₁, fun i t hi hj => polygon_apply hn v ⟨hi, hj⟩⟩, ?_⟩
  let F (st : I × I) := AffineMap.lineMap (p st.2).val (polygon hn v st.2) st.1.val
  have hF : ∀ st, F st ∈ U := by
    intro ⟨s, t⟩
    apply hU
    apply Metric.mem_thickening_iff.mpr
    exact ⟨_, mem_range_self t, (convex_ball (p t).val δ).lineMap_mem
      (Metric.mem_ball_self hδ) (hclose t) s.property⟩
  have hc : Continuous F := by
    have hp : Continuous (fun t : I => (p t).val) := continuous_subtype_val.comp p.continuous
    have hq := polygon_continuous hn v
    simp only [F, AffineMap.lineMap_apply_module]
    fun_prop
  refine ⟨{ toFun := fun st => ⟨F st, hF st⟩
            continuous_toFun := hc.subtype_mk _
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro t
    apply Subtype.ext
    simp [F]
  · intro t
    apply Subtype.ext
    simp [F, q]
  · intro s t ht
    apply Subtype.ext
    rcases ht with ht | ht
    · have ht : t = 0 := ht
      subst t
      simp [F, polygon_zero hn v, h₀]
    · have ht : t = 1 := ht
      subst t
      simp [F, polygon_one hn v, h₁]

private theorem approximate_polygon {U : Set ℂ} (hU : IsOpen U) {x : U} (p : Path x x) :
    ∃ (ε : ℝ) (n : ℕ), 0 < ε ∧ 3 ≤ n ∧
      ∀ (v : Fin (n + 1) → ℂ), v 0 = x.val → v (Fin.last n) = x.val →
        (∀ i, dist (v i) (p (meshTime i)).val < ε) →
        ∃ q : Path x x, IsPolygon q v ∧ p.Homotopic q := by
  have hp : Continuous (fun t : I => (p t).val) := continuous_subtype_val.comp p.continuous
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_range hp).exists_thickening_subset_open hU
    (by rintro _ ⟨t, rfl⟩; exact (p t).property)
  obtain ⟨η, hη, hosc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hp) (δ / 2)
      (by linarith)
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / η : ℝ)
  let n := k + 3
  have hn : 0 < n := by dsimp [n]; omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsmall : 1 / (n : ℝ) < η := by
    have hkn : (k : ℝ) ≤ n := by exact_mod_cast (show k ≤ n by dsimp [n]; omega)
    exact (div_lt_iff₀ hnR).2 (by
      have := (div_lt_iff₀ hη).1 (hk.trans_le hkn)
      linarith only [this, mul_comm (k : ℝ) η, mul_comm (n : ℝ) η])
  refine ⟨δ / 2, n, by linarith, by dsimp [n]; omega, ?_⟩
  intro v h₀ h₁ hv
  apply polygon_homotopy p hn v h₀ h₁ hδ hsub
  intro t
  obtain ⟨i, hi⟩ := edge_exists hn t
  have hdist (j : Fin (n + 1)) (hleft : (j.val : ℝ) - 1 ≤ n * t.val)
      (hright : n * t.val ≤ j.val + 1) : dist (meshTime j) t < η := by
    change |(j.val : ℝ) / (n : ℝ) - t.val| < η
    apply lt_of_le_of_lt _ hsmall
    rw [show (j.val : ℝ) / n - t.val = ((j.val : ℝ) - n * t.val) / n by
      field_simp]
    rw [abs_div, abs_of_pos hnR, div_le_div_iff_of_pos_right hnR, abs_le]
    constructor <;> linarith
  have hc (j : Fin (n + 1)) (hj : dist (meshTime j) t < η) :
      v j ∈ Metric.ball (p t).val δ :=
    (dist_triangle _ (p (meshTime j)).val _).trans_lt (by linarith [hv j, hosc hj])
  rw [polygon_apply hn v hi]
  exact (convex_ball (p t).val δ).lineMap_mem
    (hc i.castSucc (hdist _ (by dsimp; linarith [hi.1]) hi.2))
    (hc i.succ (hdist _ (by simp; linarith [hi.1]) (by simp; linarith [hi.2])))
    ⟨by linarith [hi.1], by linarith [hi.2]⟩


private theorem countable_planar_loops {U : Set ℂ} (hU : IsOpen U) (x : U) :
    Countable (Path.Homotopic.Quotient x x) := by
  classical
  obtain ⟨D, hD, hDense⟩ := TopologicalSpace.exists_countable_dense ℂ
  let _ : Countable D := hD.to_subtype
  let Code := Σ n : ℕ, Fin (n + 1) → D
  let vertices (c : Code) (i : Fin (c.1 + 1)) :=
    if i = 0 ∨ i = Fin.last c.1 then x.val else (c.2 i).val
  let Valid := {c : Code // 0 < c.1 ∧ ∃ q : Path x x, IsPolygon q (vertices c)}
  let quotient (c : Valid) : Path.Homotopic.Quotient x x :=
    Path.Homotopic.Quotient.mk c.property.2.choose
  apply Function.Surjective.countable (f := quotient)
  intro a
  induction a using Path.Homotopic.Quotient.ind with
  | mk p =>
    obtain ⟨ε, n, hε, hn, happ⟩ := approximate_polygon hU p
    have hd (i : Fin (n + 1)) : ∃ d : D, dist d.val (p (meshTime i)).val < ε := by
      obtain ⟨d, hd, hdist⟩ := hDense.exists_dist_lt (p (meshTime i)).val hε
      exact ⟨⟨d, hd⟩, by rwa [dist_comm]⟩
    choose d hd using hd
    let c : Code := ⟨n, d⟩
    have hv : ∀ i, dist (vertices c i) (p (meshTime i)).val < ε := by
      intro i
      change dist (if i = 0 ∨ i = Fin.last n then x.val else (d i).val) _ < ε
      split
      · rename_i h
        rcases h with rfl | rfl
        · simpa [meshTime_zero]
        · simpa [meshTime_last (show 0 < n by omega)]
      · exact hd i
    obtain ⟨q, hq, hpq⟩ := happ (vertices c) (ite_eq_left (Or.inl rfl)) (ite_eq_left (Or.inr rfl)) hv
    let cv : Valid := ⟨c, by exact ⟨by change 0 < n; omega, q, hq⟩⟩
    have he : cv.property.2.choose = q := by
      ext t
      obtain ⟨i, hi⟩ := edge_exists cv.property.1 t
      exact (cv.property.2.choose_spec.2.2 i t hi.1 hi.2).trans (hq.2.2 i t hi.1 hi.2).symm
    refine ⟨cv, ?_⟩
    change Path.Homotopic.Quotient.mk cv.property.2.choose = _
    rw [he]
    exact Quotient.sound hpq.symm

private def mobiusHomeomorph (M : Mobius.Coefficients) (hM : Mobius.Regular M) :
    RiemannSphere ≃ₜ RiemannSphere where
  toFun := Mobius.mobiusMap M
  invFun := Mobius.mobiusMap (Mobius.inverseCoefficients M)
  left_inv := (Mobius.mobiusMap_inverse M hM).1
  right_inv := (Mobius.mobiusMap_inverse M hM).2
  continuous_toFun := continuousOn_univ.mp
    (sphereHolomorphicOn_continuousOn _ _ (Mobius.mobiusMap_holomorphic M hM))
  continuous_invFun := continuousOn_univ.mp
    (sphereHolomorphicOn_continuousOn _ _
      (Mobius.mobiusMap_holomorphic _ (Mobius.regular_inverseCoefficients M hM)))

private theorem coordinate_inverse {z : RiemannSphere} (hz : z ≠ sphereInfty) :
    sphereFinite (finiteCoordinate z) = z :=
  finiteChart.left_inv hz

private theorem open_chartImage (M : Mobius.Coefficients) (hM : Mobius.Regular M)
    {U : Set RiemannSphere} (hU : IsOpen U) : IsOpen (chartImage M U) :=
  ((mobiusHomeomorph M hM).isOpenMap _ hU).preimage OnePoint.continuous_coe

private theorem exists_chartHomeomorph (U : Set RiemannSphere) {a : RiemannSphere}
    (ha : a ∉ U) (M : Mobius.Coefficients) (hM : Mobius.Regular M)
    (hMa : Mobius.mobiusMap M a = sphereInfty) :
    ∃ e : U ≃ₜ chartImage M U,
      ∀ u : U, sphereFinite (e u).val = Mobius.mobiusMap M u.val := by
  let m := mobiusHomeomorph M hM
  have hfinite (u : U) : m u.val ≠ sphereInfty := by
    intro he
    exact ha (m.injective (he.trans hMa.symm) ▸ u.property)
  let f (u : U) : chartImage M U :=
    ⟨finiteCoordinate (m u.val),
      show sphereFinite (finiteCoordinate (m u.val)) ∈ m '' U by
        rw [coordinate_inverse (hfinite u)]
        exact mem_image_of_mem _ u.property⟩
  let g (z : chartImage M U) : U :=
    ⟨m.symm (sphereFinite z.val), by
      obtain ⟨u, hu, hz⟩ := z.property
      exact (m.symm_apply_apply u ▸ (congrArg m.symm hz)) ▸ hu⟩
  have hf (u : U) : sphereFinite (f u).val = m u.val :=
    coordinate_inverse (hfinite u)
  refine ⟨{
    toFun := f
    invFun := g
    left_inv := fun u => Subtype.ext (by
      change m.symm (sphereFinite (f u).val) = u.val
      rw [hf, m.symm_apply_apply])
    right_inv := fun z => Subtype.ext (OnePoint.coe_injective (by
      change sphereFinite (f (g z)).val = sphereFinite z.val
      rw [hf]
      exact m.apply_symm_apply _))
    continuous_toFun := ?_
    continuous_invFun := (m.symm.continuous.comp (OnePoint.continuous_coe.comp
      continuous_subtype_val)).subtype_mk _ }, hf⟩
  apply Continuous.subtype_mk
  apply OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff.mpr
  exact (m.continuous.comp continuous_subtype_val).congr (fun u => (hf u).symm)

private theorem mobius_sends_to_infty (a : RiemannSphere) :
    ∃ M : Mobius.Coefficients, Mobius.Regular M ∧ Mobius.mobiusMap M a = sphereInfty := by
  induction a using OnePoint.rec with
  | infty =>
    exact ⟨1, by simp [Mobius.Regular], congrFun Mobius.mobiusMap_one _⟩
  | coe z =>
    let M : Mobius.Coefficients := !![0, 1; 1, -z]
    have hM : Mobius.Regular M := by simp [M, Mobius.Regular, Matrix.det_fin_two]
    refine ⟨M, hM, ?_⟩
    change Mobius.mobiusMap M (sphereFinite z) = sphereInfty
    simpa [M] using Mobius.mobiusMap_pole M hM (by simp [M])

theorem countableBasedLoops_conditional : countableBasedLoops_type := by
  intro U hU _ a ha x
  obtain ⟨M, hM, hMa⟩ := mobius_sends_to_infty a
  obtain ⟨e, he⟩ := exists_chartHomeomorph U ha M hM hMa
  let _ := countable_planar_loops (open_chartImage M hM hU) (e x)
  let f : C(chartImage M U, U) := ⟨e.symm, e.symm.continuous⟩
  let hx : x = f (e x) := (e.symm_apply_apply x).symm
  let F (p : Path.Homotopic.Quotient (e x) (e x)) :=
    (p.map f).cast hx hx
  apply Function.Surjective.countable (f := F)
  intro p
  induction p using Path.Homotopic.Quotient.ind with
  | mk p =>
    refine ⟨Path.Homotopic.Quotient.mk (p.map e.continuous), ?_⟩
    change (Path.Homotopic.Quotient.mk _ |>.map f).cast hx hx = _
    change Path.Homotopic.Quotient.mk (((p.map e.continuous).map f.continuous).cast hx hx) = _
    congr 1
    ext t
    exact congrArg Subtype.val (e.symm_apply_apply (p t))


private def direction {n : ℕ} (v : Fin (n + 1) → ℂ) (i : Fin n) :=
  v i.succ - v i.castSucc

private def cross (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

/-- Use odd abscissas at the interior vertices of a parabola. The two closing
slopes are distinct odd numbers, and the consecutive interior slopes are even. -/
private theorem transverse_template {n : ℕ} (hn : 3 ≤ n) (x : ℂ) :
    ∃ v : Fin (n + 1) → ℂ, v 0 = x ∧ v (Fin.last n) = x ∧
      ∀ i j : Fin n, i ≠ j → cross (direction v i) (direction v j) ≠ 0 := by
  let a (i : Fin (n + 1)) : ℤ := if i.val = 0 ∨ i.val = n then 0 else 2 * i.val - 1
  let v (i : Fin (n + 1)) : ℂ := x + ⟨a i, (a i : ℝ)^2⟩
  have h₀ : a 0 = 0 := by simp [a]
  have h₁ : a (Fin.last n) = 0 := by simp [a]
  have ha₀ (i : Fin n) : a i.castSucc = if i.val = 0 then 0 else 2 * (i.val : ℤ) - 1 := by
    change (if i.val = 0 ∨ i.val = n then 0 else 2 * (i.val : ℤ) - 1) = _
    simp only [Nat.ne_of_lt i.isLt, or_false]
  have ha₁ (i : Fin n) : a i.succ = if i.val + 1 = n then 0 else 2 * ((i.val : ℤ) + 1) - 1 := by
    simp [a]
  have ha_ne (i : Fin n) : a i.succ ≠ a i.castSucc := by
    rw [ha₀, ha₁]
    have hi := i.isLt
    split <;> split <;> omega
  have distinct (i j : Fin n) (hij : i ≠ j) :
      a i.succ + a i.castSucc ≠ a j.succ + a j.castSucc := by
    rw [ha₀, ha₁, ha₀, ha₁]
    have hi := i.isLt
    have hj := j.isLt
    have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
    split <;> split <;> split <;> split <;> omega
  refine ⟨v, by apply Complex.ext <;> simp [v, h₀],
    by apply Complex.ext <;> simp [v, h₁], ?_⟩
  intro i j hij
  have hre (k : Fin n) : (direction v k).re = (a k.succ : ℝ) - a k.castSucc := by
    simp [direction, v]
  have him (k : Fin n) : (direction v k).im =
      ((a k.succ : ℝ) - a k.castSucc) * ((a k.succ : ℝ) + a k.castSucc) := by
    simp [direction, v]
    ring
  have hne (k : Fin n) : (a k.succ : ℝ) - a k.castSucc ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast ha_ne k)
  have hsum : ((a j.succ : ℝ) + a j.castSucc) - ((a i.succ : ℝ) + a i.castSucc) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast distinct j i hij.symm)
  unfold cross
  rw [hre, him, him, hre]
  convert mul_ne_zero (mul_ne_zero (hne i) (hne j)) hsum using 1
  ring

private theorem perturb_vertices {n : ℕ} (hn : 3 ≤ n) {x : ℂ}
    (u : Fin (n + 1) → ℂ) (hu₀ : u 0 = x) (hu₁ : u (Fin.last n) = x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : Fin (n + 1) → ℂ, v 0 = x ∧ v (Fin.last n) = x ∧
      (∀ i, dist (v i) (u i) < ε) ∧ InGeneralPosition v := by
  obtain ⟨w, hw₀, hw₁, hw⟩ := transverse_template hn x
  let v (t : ℝ) (i : Fin (n + 1)) := AffineMap.lineMap (u i) (w i) t
  have hv₀ (t : ℝ) : v t 0 = x := by simp [v, hu₀, hw₀]
  have hv₁ (t : ℝ) : v t (Fin.last n) = x := by simp [v, hu₁, hw₁]
  have hv (t : ℝ) (i : Fin n) :
      direction (v t) i = (1 - t) • direction u i + t • direction w i := by
    simp only [direction, v, AffineMap.lineMap_apply_module, smul_sub]
    abel
  let realDir (i : Fin n) : Polynomial ℝ :=
    (1 - Polynomial.X) * Polynomial.C (direction u i).re +
      Polynomial.X * Polynomial.C (direction w i).re
  let imagDir (i : Fin n) : Polynomial ℝ :=
    (1 - Polynomial.X) * Polynomial.C (direction u i).im +
      Polynomial.X * Polynomial.C (direction w i).im
  let P (i j : Fin n) := realDir i * imagDir j - imagDir i * realDir j
  have hP (i j : Fin n) (t : ℝ) :
      (P i j).eval t = cross (direction (v t) i) (direction (v t) j) := by
    simp [P, realDir, imagDir, cross, hv]
    ring
  have hP_ne (i j : Fin n) (hij : i ≠ j) : P i j ≠ 0 := by
    intro h
    have ht := hP i j 1
    simp [h, v] at ht
    exact hw i j hij ht.symm
  let bad := ⋃ (ij : {ij : Fin n × Fin n // ij.1 ≠ ij.2}),
    {t : ℝ | (P ij.val.1 ij.val.2).IsRoot t}
  have hbad : bad.Finite := Set.finite_iUnion fun ij =>
    Polynomial.finite_setOfPred_isRoot (hP_ne _ _ ij.property)
  have hc : Continuous (fun t : ℝ => fun i => v t i) := by
    simp only [v, AffineMap.lineMap_apply_module]
    fun_prop
  have hnH : ∀ᶠ t in nhds (0 : ℝ), ∀ i, dist (v t i) (u i) < ε := by
    have he : (fun i => u i) = v 0 := by funext i; simp [v]
    have hm : Metric.ball (v 0) ε ∈ nhds (v 0) := Metric.ball_mem_nhds _ hε
    filter_upwards [hc.continuousAt hm] with t ht i
    have ht' : dist (v t) (v 0) < ε := ht
    rw [← he] at ht'
    exact lt_of_le_of_lt (dist_le_pi_dist (v t) u i) ht'
  obtain ⟨η, hη, hnear⟩ := Metric.eventually_nhds_iff.mp hnH
  obtain ⟨t, ht, hgood⟩ := (Set.Ioo_infinite hη).exists_notMem_finset hbad.toFinset
  have htGood : t ∉ bad := by simpa using hgood
  have hcross (i j : Fin n) (hij : i ≠ j) : cross (direction (v t) i) (direction (v t) j) ≠ 0 := by
    rw [← hP]
    intro h
    exact htGood (Set.mem_iUnion.mpr ⟨⟨(i, j), hij⟩, h⟩)
  refine ⟨v t, hv₀ t, hv₁ t, hnear (by simpa [Real.dist_eq, abs_of_pos ht.1] using ht.2), ?_⟩
  refine ⟨?_, hcross⟩
  intro i h
  let j : Fin n := ⟨if i.val = 0 then 1 else 0, by split <;> omega⟩
  have hij : i ≠ j := by
    intro he
    have hh := congrArg Fin.val he
    dsimp [j] at hh
    split at hh <;> omega
  have h' : direction (v t) i = 0 := h
  exact hcross i j hij (by simp [cross, h'])


private theorem edge_sub {U : Set ℂ} {x : U} {r : Path x x}
    {n : ℕ} {v : Fin (n + 1) → ℂ} (hr : IsPolygon r v)
    {i : Fin n} {s t : I} (hs : OnEdge i s) (ht : OnEdge i t) :
    (r s).val - (r t).val = (n * (s.val - t.val) : ℝ) • direction v i := by
  rw [hr.2.2 _ _ hs.1 hs.2, hr.2.2 _ _ ht.1 ht.2]
  simp only [AffineMap.lineMap_apply_module', add_sub_add_right_eq_sub, ← sub_smul]
  congr 1
  ring

private theorem cross_smul (a : ℝ) (z w : ℂ) : cross (a • z) w = a * cross z w := by
  simp [cross]
  ring

private theorem cross_smul_self (a : ℝ) (z : ℂ) : cross (a • z) z = 0 := by
  rw [cross_smul]
  simp [cross, mul_comm]

private theorem time_eq_of_smul_eq_zero {n : ℕ} (hn : 0 < n)
    {s t : I} {z : ℂ} (hz : z ≠ 0) (h : (n * (s.val - t.val) : ℝ) • z = 0) :
    s = t := by
  apply Subtype.ext
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((smul_eq_zero.mp h).resolve_right hz)).resolve_left hnR)

private theorem finite_coincidences {U : Set ℂ} {x : U} {r : Path x x}
    {n : ℕ} (hn : 0 < n) {v : Fin (n + 1) → ℂ}
    (hr : IsPolygon r v) (hv : InGeneralPosition v) :
    {st : I × I | st.1 < st.2 ∧ r st.1 = r st.2}.Finite := by
  let A (i j : Fin n) := {st : I × I |
    OnEdge i st.1 ∧ OnEdge j st.2 ∧ st.1 < st.2 ∧ r st.1 = r st.2}
  have hFinite (i j : Fin n) : (A i j).Finite := by
    apply Set.Subsingleton.finite
    intro s hs t ht
    change OnEdge i s.1 ∧ OnEdge j s.2 ∧ _ at hs
    change OnEdge i t.1 ∧ OnEdge j t.2 ∧ _ at ht
    by_cases he : i = j
    · subst j
      have hzero : (n * (s.1.val - s.2.val) : ℝ) • direction v i = 0 := by
        rw [← edge_sub hr hs.1 hs.2.1, hs.2.2.2, sub_self]
      exact (hs.2.2.1.ne (time_eq_of_smul_eq_zero hn (hv.1 i) hzero)).elim
    · let a : ℝ := n * (s.1.val - t.1.val)
      let b : ℝ := n * (s.2.val - t.2.val)
      have hab : a • direction v i = b • direction v j := by
        rw [← edge_sub hr hs.1 ht.1, ← edge_sub hr hs.2.1 ht.2.1, hs.2.2.2, ht.2.2.2]
      have ha : a = 0 := by
        have h := congrArg (fun z => cross z (direction v j)) hab
        rw [cross_smul, cross_smul_self] at h
        exact (mul_eq_zero.mp h).resolve_right (hv.2 i j he)
      have hb0 : b • direction v j = 0 := by rw [← hab, ha, zero_smul]
      have ha0 : a • direction v i = 0 := by rw [ha, zero_smul]
      exact Prod.ext (time_eq_of_smul_eq_zero hn (hv.1 i) ha0)
        (time_eq_of_smul_eq_zero hn (hv.1 j) hb0)
  apply (Set.finite_iUnion (fun i => Set.finite_iUnion (hFinite i))).subset
  intro st hst
  obtain ⟨i, hi⟩ := edge_exists hn st.1
  obtain ⟨j, hj⟩ := edge_exists hn st.2
  exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, hi, hj, hst⟩⟩

private theorem general_position_approximation {U : Set ℂ} (hU : IsOpen U)
    {x : U} (p : Path x x) :
    ∃ (r : Path x x) (n : ℕ) (v : Fin (n + 1) → ℂ),
      p.Homotopic r ∧ 3 ≤ n ∧ IsPolygon r v ∧ InGeneralPosition v ∧
      {st : I × I | st.1 < st.2 ∧ r st.1 = r st.2}.Finite := by
  obtain ⟨ε, n, hε, hn, happ⟩ := approximate_polygon hU p
  let u (i : Fin (n + 1)) := (p (meshTime i)).val
  have hu₀ : u 0 = x.val := by simp [u, meshTime_zero]
  have hu₁ : u (Fin.last n) = x.val := by
    simp [u, meshTime_last (show 0 < n by omega)]
  obtain ⟨v, hv₀, hv₁, hclose, hv⟩ := perturb_vertices hn u hu₀ hu₁ hε
  obtain ⟨r, hr, hpr⟩ := happ v hv₀ hv₁ hclose
  exact ⟨r, n, v, hpr, hn, hr, hv, finite_coincidences (by omega) hr hv⟩

theorem polygonLoop_conditional : polygonLoop_type := by
  intro U hU _ a ha M hM hMa x p _
  obtain ⟨e, he⟩ := exists_chartHomeomorph U ha M hM hMa
  obtain ⟨r, n, v, hpr, hn, hr, hv, hfinite⟩ :=
    general_position_approximation (open_chartImage M hM hU) (p.map e.continuous)
  let f : C(chartImage M U, U) := ⟨e.symm, e.symm.continuous⟩
  let hx : x = f (e x) := (e.symm_apply_apply x).symm
  let q := (r.map f.continuous).cast hx hx
  have hp : ((p.map e.continuous).map f.continuous).cast hx hx = p := by
    ext t
    exact congrArg Subtype.val (e.symm_apply_apply (p t))
  refine ⟨q, hp ▸ (hpr.map f).pathCast hx hx, e x, he x, r, n, v, ?_, hn, hr, hv, hfinite⟩
  intro t
  change sphereFinite (r t).val = Mobius.mobiusMap M (e.symm (r t)).val
  rw [← he, e.apply_symm_apply]

end YeChenExp

theorem _root_.«YeChenExp».«countableBasedLoops» : _root_.«Specs».«YeChenExp».«PolygonLoops».«countableBasedLoops_type» :=
  @_root_.«YeChenExp».«countableBasedLoops_conditional»
theorem _root_.«YeChenExp».«polygonLoop» : _root_.«Specs».«YeChenExp».«PolygonLoops».«polygonLoop_type» :=
  @_root_.«YeChenExp».«polygonLoop_conditional»
