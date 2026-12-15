import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MNormDual
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MTorusMetric
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Fintype.Pi

noncomputable section

open Function Set Topology

namespace Geo05

open private projHom proj_intCast exists_intCast_of_proj_zero from MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MTorus

theorem proj_isOpenQuotientMap : IsOpenQuotientMap proj := by
  exact IsOpenQuotientMap.piMap fun _ : Fin 2 =>
    QuotientAddGroup.isOpenQuotientMap_mk

theorem proj_surjective : Surjective proj := proj_isOpenQuotientMap.surjective

theorem proj_eq_iff (x y : E) : proj x = proj y ↔
    ∃ k : Fin 2 → ℤ, x = y + fun i => (k i : ℝ) := by
  change projHom x = projHom y ↔ _
  constructor
  · intro h
    obtain ⟨k, hk⟩ := exists_intCast_of_proj_zero
      (show projHom (x - y) = 0 by rw [map_sub, h, sub_self])
    exact ⟨k, by rw [hk, add_sub_cancel]⟩
  · rintro ⟨k, rfl⟩
    rw [map_add, proj_intCast, add_zero]

theorem finite_lattice_sublevel (F : PlaneNorm) (v : E) (R : ℝ) :
    Set.Finite {k : Fin 2 → ℤ | F.1 (v + fun i => (k i : ℝ)) ≤ R} := by
  obtain ⟨c, _, hc, _, hF⟩ := planeNorm_comparison_max F
  let N : ℤ := ⌈R / c + ‖v‖⌉
  apply (Set.Finite.pi' fun _ : Fin 2 => Set.finite_Icc (a := -N) (b := N)).subset
  intro k hk i
  let z : E := fun j => (k j : ℝ)
  have hvz : ‖v + z‖ ≤ R / c :=
    (le_div_iff₀ hc).2 (by simpa [mul_comm] using (hF (v + z)).1.trans hk)
  have hz : ‖z‖ ≤ R / c + ‖v‖ := by
    calc
      ‖z‖ = ‖(v + z) - v‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖v + z‖ + ‖v‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add_left hvz _
  have hi : |(k i : ℝ)| ≤ (N : ℝ) :=
    (norm_le_pi_norm z i).trans (hz.trans (Int.le_ceil _))
  obtain ⟨hl, hu⟩ := abs_le.mp hi
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

theorem flatDist_lattice_minimum (F : PlaneNorm) (x y : E) : ∃ k : Fin 2 → ℤ,
    flatDist F (torusEquiv F (proj x)) (torusEquiv F (proj y)) =
      F.1 (x - y + fun i => (k i : ℝ)) := by
  let f : (Fin 2 → ℤ) → ℝ := fun k => F.1 (x - y + fun i => (k i : ℝ))
  obtain ⟨k, hk, hmin⟩ := Set.exists_min_image {k | f k ≤ f 0} f
    (finite_lattice_sublevel F (x - y) (f 0)) ⟨0, show f 0 ≤ f 0 from le_rfl⟩
  have hall (j : Fin 2 → ℤ) : f k ≤ f j := by
    by_cases hj : f j ≤ f 0
    · exact hmin j hj
    · exact (show f k ≤ f 0 from hk).trans (le_of_not_ge hj)
  refine ⟨k, ?_⟩
  change dist (torusEquiv F (proj x)) (torusEquiv F (proj y)) = f k
  rw [flatDist_lifts]
  exact le_antisymm (ciInf_le ⟨f k, fun _ ⟨j, hj⟩ => hj ▸ hall j⟩ k) (le_ciInf hall)

theorem flatDist_minimizing_displacement (F : PlaneNorm) (p q : Flat F) :
    ∃ v : E, proj v = p.toTorus - q.toTorus ∧ F.1 v = flatDist F p q := by
  obtain ⟨x, hx⟩ := proj_surjective p.toTorus
  obtain ⟨y, hy⟩ := proj_surjective q.toTorus
  have hp : torusEquiv F (proj x) = p := MTorusSpec.Flat.ext hx
  have hq : torusEquiv F (proj y) = q := MTorusSpec.Flat.ext hy
  obtain ⟨k, hk⟩ := flatDist_lattice_minimum F x y
  refine ⟨x - y + fun i => (k i : ℝ), ?_, ?_⟩
  · change projHom (x - y + fun i => (k i : ℝ)) = _
    rw [map_add, proj_intCast, add_zero, map_sub]
    exact congrArg₂ (· - ·) hx hy
  · simpa only [hp, hq] using hk.symm

theorem flatDist_le_of_lift (F : PlaneNorm) (p q : Flat F) {v : E}
    (hv : proj v = p.toTorus - q.toTorus) : flatDist F p q ≤ F.1 v := by
  change (⨅ u : {u : E // proj u = p.toTorus - q.toTorus}, F.1 u.1) ≤ F.1 v
  have hb : BddBelow (range fun u : {u : E // proj u = p.toTorus - q.toTorus} => F.1 u.1) := by
    refine ⟨0, ?_⟩
    rintro r ⟨u, rfl⟩
    exact apply_nonneg F.1 u.1
  exact ciInf_le hb ⟨v, hv⟩

theorem flatDist_proj_le (F : PlaneNorm) (x y : E) :
    flatDist F (torusEquiv F (proj x)) (torusEquiv F (proj y)) ≤ F.1 (x - y) :=
  flatDist_le_of_lift F _ _ (map_sub projHom x y)

private theorem proj_norm_le (v : E) : ‖proj v‖ ≤ ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2
  intro i
  have hi : ‖(v i : UnitAddCircle)‖ ≤ ‖v i‖ := by
    rw [UnitAddCircle.norm_eq, Real.norm_eq_abs]
    simpa using round_le (v i) 0
  exact hi.trans (norm_le_pi_norm v i)

private theorem exists_proj_norm_eq (t : T) : ∃ v : E, proj v = t ∧ ‖v‖ = ‖t‖ := by
  obtain ⟨x, rfl⟩ := proj_surjective t
  let v : E := x - fun i => (round (x i) : ℝ)
  have hv : proj v = proj x := by
    change projHom v = projHom x
    rw [show v = x - _ from rfl, map_sub, proj_intCast, sub_zero]
  refine ⟨v, hv, le_antisymm ?_ (hv ▸ proj_norm_le v)⟩
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg (proj x))).2
  intro i
  have hi : ‖v i‖ = ‖proj x i‖ := by
    change ‖x i - (round (x i) : ℝ)‖ = ‖(x i : UnitAddCircle)‖
    rw [UnitAddCircle.norm_eq, Real.norm_eq_abs]
  exact hi.le.trans (norm_le_pi_norm (proj x) i)

theorem flatDist_comparison (F : PlaneNorm) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ p q : Flat F, c * dist p.toTorus q.toTorus ≤ flatDist F p q ∧
      flatDist F p q ≤ C * dist p.toTorus q.toTorus := by
  obtain ⟨c, C, hc, hC, hF⟩ := planeNorm_comparison_max F
  refine ⟨c, C, hc, hC, fun p q => ?_⟩
  rw [dist_eq_norm]
  obtain ⟨v, hv, heq⟩ := flatDist_minimizing_displacement F p q
  obtain ⟨w, hw, hnorm⟩ := exists_proj_norm_eq (p.toTorus - q.toTorus)
  exact ⟨calc
    c * ‖p.toTorus - q.toTorus‖ = c * ‖proj v‖ := by rw [hv]
    _ ≤ c * ‖v‖ := mul_le_mul_of_nonneg_left (proj_norm_le v) hc.le
    _ ≤ flatDist F p q := heq ▸ (hF v).1,
    calc
      flatDist F p q ≤ F.1 w := flatDist_le_of_lift F p q hw
      _ ≤ C * ‖w‖ := (hF w).2
      _ = C * ‖p.toTorus - q.toTorus‖ := by rw [hnorm]⟩

private theorem flatDist_comm (F : PlaneNorm) (p q : Flat F) :
    flatDist F p q = flatDist F q p := by
  suffices h : ∀ a b : Flat F, flatDist F a b ≤ flatDist F b a from
    le_antisymm (h p q) (h q p)
  intro a b
  obtain ⟨v, hv, heq⟩ := flatDist_minimizing_displacement F b a
  have hneg : projHom (-v) = a.toTorus - b.toTorus := by
    rw [map_neg, show projHom v = _ from hv, neg_sub]
  simpa only [map_neg_eq_map, heq] using flatDist_le_of_lift F a b hneg

private theorem flatDist_triangle (F : PlaneNorm) (p q r : Flat F) :
    flatDist F p r ≤ flatDist F p q + flatDist F q r := by
  obtain ⟨v, hv, heq⟩ := flatDist_minimizing_displacement F p q
  obtain ⟨w, hw, heq'⟩ := flatDist_minimizing_displacement F q r
  have hadd : projHom (v + w) = p.toTorus - r.toTorus := by
    rw [map_add, show projHom v = _ from hv, show projHom w = _ from hw, sub_add_sub_cancel]
  exact (flatDist_le_of_lift F p r hadd).trans (by simpa only [heq, heq'] using map_add_le_add F.1 v w)

private theorem flatIsOpen_iff (F : PlaneNorm) (s : Set (Flat F)) :
    IsOpen[TopologicalSpace.induced MTorusSpec.Flat.toTorus inferInstance] s ↔
      ∀ x ∈ s, ∃ ε > 0, ∀ y, flatDist F x y < ε → y ∈ s := by
  obtain ⟨c, C, hc, hC, h⟩ := flatDist_comparison F
  rw [isOpen_induced_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩ x hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hu x.toTorus hx
    refine ⟨c * r, mul_pos hc hr, fun y hy => hball ?_⟩
    rw [Metric.mem_ball, dist_comm]
    exact (mul_lt_mul_iff_right₀ hc).1 ((h x y).1.trans_lt hy)
  · intro hs
    let u : Set T := MTorusSpec.Flat.mk ⁻¹' s
    refine ⟨u, Metric.isOpen_iff.2 ?_, rfl⟩
    intro t ht
    obtain ⟨r, hr, hball⟩ := hs (MTorusSpec.Flat.mk t) ht
    refine ⟨r / C, div_pos hr hC, fun t' ht' => hball _ ?_⟩
    rw [Metric.mem_ball, dist_comm, lt_div_iff₀ hC] at ht'
    exact (h (MTorusSpec.Flat.mk t) (MTorusSpec.Flat.mk t')).2.trans_lt (by simpa [mul_comm] using ht')

private theorem flatDist_self (F : PlaneNorm) (p : Flat F) : flatDist F p p = 0 := by
  obtain ⟨_, _, _, _, h⟩ := flatDist_comparison F
  have hp := h p p
  rw [dist_self, mul_zero, mul_zero] at hp
  exact le_antisymm hp.2 hp.1

private theorem eq_of_flatDist_eq_zero (F : PlaneNorm) (p q : Flat F)
    (hpq : flatDist F p q = 0) : p = q := by
  obtain ⟨c, _, hc, _, h⟩ := flatDist_comparison F
  apply MTorusSpec.Flat.ext
  have hle := (h p q).1
  rw [hpq, ← mul_zero c, mul_le_mul_iff_right₀ hc] at hle
  exact dist_le_zero.mp hle

/-- The norm quotient metric on the copy assigned to the norm. -/
instance flatMetric (F : PlaneNorm) : MetricSpace (Flat F) :=
  letI : TopologicalSpace (Flat F) := TopologicalSpace.induced MTorusSpec.Flat.toTorus inferInstance
  MetricSpace.ofDistTopology (flatDist F) (flatDist_self F) (flatDist_comm F)
    (flatDist_triangle F) (flatIsOpen_iff F) (eq_of_flatDist_eq_zero F)

theorem flatMetric_topology (F : PlaneNorm) :
    (flatMetric F).toUniformSpace.toTopologicalSpace =
      TopologicalSpace.induced MTorusSpec.Flat.toTorus inferInstance := rfl

instance flatBorelSpace (F : PlaneNorm) : BorelSpace (Flat F) := by
  constructor
  change MeasurableSpace.comap MTorusSpec.Flat.toTorus inferInstance =
    @borel (Flat F) (flatMetric F).toUniformSpace.toTopologicalSpace
  rw [flatMetric_topology, borel_comap, BorelSpace.measurable_eq (α := T)]

theorem flatMetric_compatibility (F : PlaneNorm) : ∃ m : MetricSpace (Flat F),
    m.toDist.dist = flatDist F ∧
    m.toUniformSpace.toTopologicalSpace =
      TopologicalSpace.induced MTorusSpec.Flat.toTorus inferInstance ∧
    @borel (Flat F) m.toUniformSpace.toTopologicalSpace = (inferInstance : MeasurableSpace (Flat F)) :=
  ⟨flatMetric F, rfl, flatMetric_topology F, (BorelSpace.measurable_eq (α := Flat F)).symm⟩

theorem exists_flatLift (F : PlaneNorm) (x : E) (p : Flat F) : ∃ y : E,
    torusEquiv F (proj y) = p ∧ F.1 (y - x) = flatDist F p (torusEquiv F (proj x)) := by
  obtain ⟨v, hv, heq⟩ := flatDist_minimizing_displacement F p (torusEquiv F (proj x))
  refine ⟨v + x, MTorusSpec.Flat.ext ?_, ?_⟩
  · change projHom (v + x) = _
    rw [map_add, show projHom v = p.toTorus - projHom x from hv, sub_add_cancel]
  · rwa [add_sub_cancel_right]

theorem flatDist_eq_of_small (F : PlaneNorm) : ∃ r > 0, ∀ x y : E, F.1 (x - y) < r →
    flatDist F (torusEquiv F (proj x)) (torusEquiv F (proj y)) = F.1 (x - y) := by
  obtain ⟨c, _, hc, _, hF⟩ := planeNorm_comparison_max F
  refine ⟨c / 2, by positivity, fun x y hxy => ?_⟩
  obtain ⟨v, hv, heq⟩ := flatDist_minimizing_displacement F
    (torusEquiv F (proj x)) (torusEquiv F (proj y))
  have hproj : proj v = proj (x - y) := hv.trans (map_sub projHom x y).symm
  obtain ⟨k, hk⟩ := (proj_eq_iff v (x - y)).1 hproj
  have hv_le := heq.trans_le (flatDist_proj_le F x y)
  have hsmall : ‖v - (x - y)‖ < 1 := by
    have h := (hF (v - (x - y))).1
    have h' : F.1 (v - (x - y)) ≤ F.1 v + F.1 (x - y) := by
      simpa only [sub_eq_add_neg, map_neg_eq_map] using map_add_le_add F.1 v (-(x - y))
    apply (mul_lt_mul_iff_right₀ hc).1
    linarith
  have hkzero : ∀ i, k i = 0 := by
    intro i
    have hi := (norm_le_pi_norm (v - (x - y)) i).trans_lt hsmall
    rw [hk, add_sub_cancel_left] at hi
    change ‖(k i : ℝ)‖ < 1 at hi
    rw [Real.norm_eq_abs, abs_lt] at hi
    have h₁ : (-1 : ℤ) < k i := by exact_mod_cast hi.1
    have h₂ : k i < 1 := by exact_mod_cast hi.2
    omega
  have hzero : (fun i => (k i : ℝ)) = (0 : E) := by ext i; simp [hkzero i]
  rw [hzero, add_zero] at hk
  rw [← heq, hk]

/-- On a uniform ball around each lift, projection is a distance-preserving
bijection onto the corresponding ball in the quotient metric. -/
theorem flatProj_ball_chart (F : PlaneNorm) : ∃ r > 0, ∀ x : E,
    Set.BijOn (fun y => torusEquiv F (proj y)) {y | F.1 (y - x) < r}
      (Metric.ball (torusEquiv F (proj x)) r) ∧
    ∀ y z : E, F.1 (y - x) < r → F.1 (z - x) < r →
      flatDist F (torusEquiv F (proj y)) (torusEquiv F (proj z)) = F.1 (y - z) := by
  obtain ⟨R, hR, hsmall⟩ := flatDist_eq_of_small F
  refine ⟨R / 2, by positivity, fun x => ?_⟩
  have hd (y z : E) (hy : F.1 (y - x) < R / 2) (hz : F.1 (z - x) < R / 2) :
      flatDist F (torusEquiv F (proj y)) (torusEquiv F (proj z)) = F.1 (y - z) := by
    apply hsmall
    calc
      F.1 (y - z) = F.1 ((y - x) - (z - x)) := by rw [sub_sub_sub_cancel_right]
      _ ≤ F.1 (y - x) + F.1 (z - x) := map_sub_le_add F.1 _ _
      _ < R := by linarith
  refine ⟨Set.BijOn.mk ?_ ?_ ?_, hd⟩
  · intro y hy
    exact (flatDist_proj_le F y x).trans_lt hy
  · intro y hy z hz heq
    have hz' := hd y z hy hz
    change torusEquiv F (proj y) = torusEquiv F (proj z) at heq
    rw [heq, flatDist_self] at hz'
    exact sub_eq_zero.mp (F.2 _ hz'.symm)
  · intro p hp
    obtain ⟨y, hproj, hy⟩ := exists_flatLift F x p
    exact ⟨y, hy.trans_lt hp, hproj⟩

end Geo05
