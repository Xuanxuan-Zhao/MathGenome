import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.PointedDiagonal
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Ultralimit
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

open Filter
open scoped NNReal Topology

namespace Geo05

universe u v

/-- A sequence converging in pointed approximations to a proper metric space
has a basepoint-preserving isometric identification with that space for every
free ultrafilter. -/
theorem exists_pointed_ultralimit_isometry
    {X : ℕ → Type u} {Y : Type v} [∀ i, MetricSpace (X i)] [MetricSpace Y]
    [∀ i, ProperSpace (X i)] [ProperSpace Y] {o : ∀ i, X i} {p : Y}
    (ω : Ultrafilter ℕ) (hω : FreeUltrafilter ω)
    (h : PointedApproxConverges X Y o p) :
    ∃ e : Ultralimit ω X o ≃ᵢ Y, e (ultralimitOrigin ω o) = p := by
  classical
  obtain ⟨R, ε, hR, _, hε, hmaps⟩ :=
    pointedApproxConverges_iff_exists_expanding_approximations.mp h
  have hωtop : ω.toFilter ≤ atTop := hω.trans_eq Nat.cofinite_eq_atTop
  have hεω := hε.mono_left hωtop
  have hεone : ∀ᶠ i in ω.toFilter, (ε i : ℝ) < 1 :=
    hεω.eventually (gt_mem_nhds zero_lt_one)
  let f (i : ℕ) : Metric.closedBall (o i) (R i) → Y :=
    if hi : ∃ f, IsPointedApproximation (o i) p (R i) (ε i) f then
      hi.choose
    else fun _ => p
  have hf : ∀ᶠ i in ω.toFilter, IsPointedApproximation (o i) p (R i) (ε i) (f i) := by
    filter_upwards [hωtop hmaps] with i hi
    simpa only [f, dite_eq_left hi] using hi.choose_spec
  let g (i : ℕ) (a : X i) : Y :=
    if ha : a ∈ Metric.closedBall (o i) (R i) then f i ⟨a, ha⟩ else p
  have hgbase (i : ℕ) (hi : IsPointedApproximation (o i) p (R i) (ε i) (f i)) :
      g i (o i) = p := by
    simpa only [g, dite_eq_left (Metric.mem_closedBall_self hi.radius_pos.le)]
      using hi.map_basepoint
  have hpair (i : ℕ) (hi : IsPointedApproximation (o i) p (R i) (ε i) (f i))
      {a b : X i} (ha : a ∈ Metric.closedBall (o i) (R i))
      (hb : b ∈ Metric.closedBall (o i) (R i)) :
      |dist (g i a) (g i b) - dist a b| ≤ (ε i : ℝ) := by
    simpa only [g, dite_eq_left ha, dite_eq_left hb, Subtype.dist_eq] using
      (distortion_le_iff.mp hi.distortion_le ⟨a, ha⟩ ⟨b, hb⟩)
  have hradius (i : ℕ) (hi : IsPointedApproximation (o i) p (R i) (ε i) (f i))
      {a : X i} (ha : a ∈ Metric.closedBall (o i) (R i)) :
      |dist (g i a) p - dist a (o i)| ≤ (ε i : ℝ) := by
    rw [← hgbase i hi]
    exact hpair i hi ha (Metric.mem_closedBall_self hi.radius_pos.le)
  have hins (x : AdmissibleSequence X o) :
      ∀ᶠ i in ω.toFilter, x.val i ∈ Metric.closedBall (o i) (R i) := by
    obtain ⟨B, hB⟩ := x.property
    filter_upwards [hωtop (hR.eventually_ge_atTop B)] with i hi
    exact Metric.mem_closedBall.mpr ((hB i).trans hi)
  have : Nonempty Y := ⟨p⟩
  let L (x : AdmissibleSequence X o) : Y :=
    limUnder ω.toFilter (fun i => g i (x.val i))
  have hlim (x : AdmissibleSequence X o) :
      Tendsto (fun i => g i (x.val i)) ω.toFilter (𝓝 (L x)) := by
    obtain ⟨B, hB⟩ := x.property
    have hball : ∀ᶠ i in ω.toFilter, g i (x.val i) ∈ Metric.closedBall p (B + 1) := by
      filter_upwards [hf, hins x, hεone] with i hi hx hiε
      apply Metric.mem_closedBall.mpr
      have hupper := (abs_le.mp (hradius i hi hx)).2
      linarith [hB i]
    obtain ⟨z, hz, _⟩ :=
      existsUniqueUltraLimitOfIsCompact ω _ (isCompact_closedBall p (B + 1)) hball
    exact tendsto_nhds_limUnder ⟨z, hz.2⟩
  have horigin : L (admissibleOrigin o) = p := by
    apply tendsto_nhds_unique (hlim (admissibleOrigin o))
    apply tendsto_const_nhds.congr'
    filter_upwards [hf] with i hi
    exact (hgbase i hi).symm
  have hdist (x y : AdmissibleSequence X o) :
      dist (L x) (L y) = ultraDist ω x y := by
    have hdiff := (((hlim x).dist (hlim y)).sub (tendstoUltraDist ω x y)).abs
    have hsmall : ∀ᶠ i in ω.toFilter,
        |dist (g i (x.val i)) (g i (y.val i)) - dist (x.val i) (y.val i)| ≤ (ε i : ℝ) := by
      filter_upwards [hf, hins x, hins y] with i hi hx hy
      exact hpair i hi hx hy
    have habs := le_of_tendsto_of_tendsto hdiff hεω hsmall
    exact sub_eq_zero.mp (abs_nonpos_iff.mp habs)
  have hsurj : Function.Surjective L := by
    intro y
    let B := dist y p + 2
    have hpre : ∀ᶠ i in ω.toFilter, ∃ a : X i,
        dist a (o i) ≤ B ∧ dist (g i a) y ≤ (ε i : ℝ) := by
      filter_upwards [hf, hεone, hωtop (hR.eventually_ge_atTop B)] with i hi hiε hiR
      have hy : y ∈ Metric.closedBall p (R i - (ε i : ℝ)) := by
        apply Metric.mem_closedBall.mpr
        dsimp only [B] at hiR
        linarith
      obtain ⟨a, ha⟩ := isDenseWithin_range_iff.mp hi.denseWithin y hy
      have hgy : dist (g i a.val) y ≤ (ε i : ℝ) := by
        simpa only [g, dite_eq_left a.property] using ha
      have hlow := (abs_le.mp (hradius i hi a.property)).1
      refine ⟨a.val, ?_, hgy⟩
      dsimp only [B]
      linarith [dist_triangle (g i a.val) y p]
    let a (i : ℕ) : X i :=
      if hi : ∃ a : X i, dist a (o i) ≤ B ∧ dist (g i a) y ≤ (ε i : ℝ) then
        hi.choose
      else o i
    have ha (i : ℕ) : dist (a i) (o i) ≤ B := by
      unfold a
      split_ifs with hi
      · exact hi.choose_spec.1
      · rw [dist_self]
        dsimp only [B]
        linarith [dist_nonneg (x := y) (y := p)]
    let x : AdmissibleSequence X o := ⟨a, B, ha⟩
    refine ⟨x, tendsto_nhds_unique (hlim x) (tendsto_iff_dist_tendsto_zero.mpr ?_)⟩
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hεω
    filter_upwards [hpre] with i hi
    change dist (g i (a i)) y ≤ (ε i : ℝ)
    simpa only [a, dite_eq_left hi] using hi.choose_spec.2
  -- Choose representatives to define the map on classes. The distance identity
  -- makes its value independent of that choice.
  let rep (z : Ultralimit ω X o) : AdmissibleSequence X o :=
    (ultralimitMkSurjective o ω z).choose
  have hrep (z : Ultralimit ω X o) : ultralimitMk ω (rep z) = z :=
    (ultralimitMkSurjective o ω z).choose_spec
  let F (z : Ultralimit ω X o) := L (rep z)
  have hFmk (x : AdmissibleSequence X o) : F (ultralimitMk ω x) = L x := by
    apply dist_eq_zero.mp
    change dist (L (rep (ultralimitMk ω x))) (L x) = 0
    rw [hdist]
    exact (ultralimitMkEqIff ω _ _).mp (hrep (ultralimitMk ω x))
  have hF : Isometry F := by
    apply Isometry.of_dist_eq
    intro z w
    change dist (L (rep z)) (L (rep w)) = dist z w
    calc
      dist (L (rep z)) (L (rep w)) = ultraDist ω (rep z) (rep w) := hdist _ _
      _ = dist (ultralimitMk ω (rep z)) (ultralimitMk ω (rep w)) :=
        (ultralimitDistMk ω (rep z) (rep w)).symm
      _ = dist z w := by rw [hrep z, hrep w]
  have hFsurj : Function.Surjective F := by
    intro y
    obtain ⟨x, hx⟩ := hsurj y
    exact ⟨ultralimitMk ω x, (hFmk x).trans hx⟩
  let e : Ultralimit ω X o ≃ᵢ Y := ⟨Equiv.ofBijective F ⟨hF.injective, hFsurj⟩, hF⟩
  exact ⟨e, (hFmk (admissibleOrigin o)).trans horigin⟩

end Geo05
