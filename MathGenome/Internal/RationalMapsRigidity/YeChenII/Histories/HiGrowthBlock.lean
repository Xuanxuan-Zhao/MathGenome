import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiGrowthBlock
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiLevelSequence
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnThick
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.GeomDistortion
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Maps
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Function Filter
open scoped ENNReal Topology

namespace YeChenII

open DiskSpec CoverdefsSpec DegreeDefsSpec RatdefsSpec GermSpec RadiusSpec MetricSpec
open HiGrowthBlockSpec

open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private sphericalDisk_open exists_rotation_center physicalChart_injective
  sphericalDist_le_half_pi from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
open private physical_holomorphic physical_center physical_derivative half_le_arctan
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Thickness
open private diskMetric diskDistance_zero from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Schwarz
open private lift_distance_witness from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Metric
open private cover_mapsTo from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Radius
open private thicknessData distance_bound_from_center from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnThick
open private boundary_pos boundary_le_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Thickness
open private holomorphic_restrict chart_open_preimage chordal_in_coordinates from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

namespace GrowthBlock

attribute [local instance] sphericalSpace

local notation "B" => DiskSpec.sphericalDisk
local notation "distS" => DiskSpec.sphericalDist
local notation "δU" => CoverdefsSpec.boundaryDistance

private theorem dist_eq_sphere (x y : S) : dist x y = distS x y := sphericalSpace_dist x y
local notation "distH" => CoverdefsSpec.hyperbolicDistance
local notation "R" => CoverdefsSpec.coveringRadius

private theorem component_of_bounded {U : Set S} {x y : S} {L : ℝ}
    (h : distH U x y ≤ ENNReal.ofReal L) : y ∈ connectedComponentIn U x := by
  by_contra hn
  simp [CoverdefsSpec.hyperbolicDistance, chartLengthDistance, hn] at h

private theorem distance_triangle {U : Set S} (hU : IsHyperbolic U)
    {x y z : S} (hx : x ∈ U) (hy : y ∈ connectedComponentIn U x)
    (hz : z ∈ connectedComponentIn U x) :
    distH U x z ≤ distH U x y + distH U y z := by
  obtain ⟨m, hm, _⟩ := distance_complete (M := .sphere) hU x hx
  let a : connectedComponentIn U x := ⟨x, mem_connectedComponentIn hx⟩
  let b : connectedComponentIn U x := ⟨y, hy⟩
  let c : connectedComponentIn U x := ⟨z, hz⟩
  change domainDistance (M := .sphere) U a.val c.val ≤
    domainDistance (M := .sphere) U a.val b.val + domainDistance (M := .sphere) U b.val c.val
  rw [← hm a c, ← hm a b, ← hm b c, ← ENNReal.ofReal_add
    (@dist_nonneg _ m.toPseudoMetricSpace a b) (@dist_nonneg _ m.toPseudoMetricSpace b c)]
  exact ENNReal.ofReal_le_ofReal (@dist_triangle _ m.toPseudoMetricSpace a b c)

private theorem displacement {U : Set S} {l b : ℝ} (hl : 0 < l)
    (hU : IsHyperbolic U) (hc : Uᶜ.Nonempty)
    (hcmp : ∀ x ∈ U, l * R U x ≤ δU U x ∧ δU U x ≤ b * R U x)
    {x y : S} (hx : x ∈ U) {L : ℝ} (hL : 0 ≤ L)
    (h : distH U x y ≤ ENNReal.ofReal L) :
    distS x y ≤ (b * (Real.exp (L / l) - 1)) * R U x := by
  have hd := (distance_bound_from_center hl hU hc (fun x hx => (hcmp x hx).1)
    hx (component_of_bounded h)).trans h
  have log_bound := (ENNReal.ofReal_le_ofReal_iff hL).mp hd
  have hδ := boundary_pos hU.1 hc hx
  have hn : 0 ≤ distS x y := by rw [← dist_eq_sphere]; exact dist_nonneg
  have hpos : 0 < 1 + distS x y / δU U x :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hn hδ.le)
  have he := (Real.log_le_iff_le_exp hpos).mp ((le_div_iff₀ hl).mpr
    (by simpa only [mul_comm] using log_bound))
  have hratio : distS x y / δU U x ≤ Real.exp (L / l) - 1 := by linarith
  have hcoef : 0 ≤ Real.exp (L / l) - 1 := by
    rw [sub_nonneg, ← Real.exp_zero]
    exact Real.exp_monotone (div_nonneg hL hl.le)
  calc
    _ ≤ (Real.exp (L / l) - 1) * δU U x := (div_le_iff₀ hδ).mp hratio
    _ ≤ _ := by
      calc
        _ ≤ (Real.exp (L / l) - 1) * (b * R U x) :=
          mul_le_mul_of_nonneg_left (hcmp x hx).2 hcoef
        _ = _ := by ring

private theorem iterate_holomorphic {d : ℕ} (f : Rat d) (m : ℕ) :
    SphereHolomorphicOn univ (ratIterate f m) := by
  obtain ⟨g, hg⟩ := rat_iterate f m
  change SphereHolomorphicOn univ (RatdefsSpec.ratIterate f m)
  rw [← hg]
  exact rat_holomorphic g

private theorem iterate_maps {d : ℕ} {f : Rat d} (h : LevelHistory f)
    {i j : ℕ} (hij : i ≤ j) :
    MapsTo (ratIterate f (j - i)) (h.level j) (h.level i) := by
  intro z hz
  change z ∈ HiLevelSequenceSpec.LevelHistory.level h j at hz
  change RatdefsSpec.ratIterate f (j-i) z ∈ HiLevelSequenceSpec.LevelHistory.level h i
  rw [LevelHistory.level_eq_preimage h j] at hz
  rw [LevelHistory.level_eq_preimage h i]
  change ((f.val^[i]) ((f.val^[j-i]) z)) ∈ h.level 0
  rw [← Function.iterate_add_apply, Nat.add_sub_of_le hij]
  exact hz

private theorem iterate_mark {d : ℕ} {f : Rat d} (h : LevelHistory f)
    {i j : Fin (h.length + 1)} (hij : i ≤ j) :
    ratIterate f (j.val - i.val) (h.mark j) = h.mark i := by
  change ((f.val^[j.val - i.val]) ((f.val^[h.length - j.val]) h.source)) = _
  rw [← Function.iterate_add_apply]
  change i.val ≤ j.val at hij
  have hj := j.isLt
  have he : j.val - i.val + (h.length - j.val) = h.length - i.val := by omega
  rw [he]
  rfl

private theorem iterate_contract {d : ℕ} {f : Rat d} (h : LevelHistory f)
    {i j : ℕ} (hij : i ≤ j)
    (hi : IsHyperbolic (h.level i)) (hj : IsHyperbolic (h.level j)) :
    ∀ a ∈ h.level j, ∀ b ∈ h.level j,
      distH (h.level i) (ratIterate f (j-i) a) (ratIterate f (j-i) b) ≤
        distH (h.level j) a b :=
  distance_contract (M := .sphere) (N := .sphere) hj hi
    (holomorphic_restrict (M := .sphere) (N := .sphere) (iterate_holomorphic f (j-i)) hj.1 (subset_univ _))
    (iterate_maps h hij)

/-- Two different points with the same power are separated at the scale of their modulus. -/
private theorem power_collision {m : ℕ} (hm : 0 < m) :
    ∃ a : ℝ, 0 < a ∧ ∀ z w : ℂ, z ≠ w → z ^ m = w ^ m → a * ‖z‖ ≤ ‖z - w‖ := by
  classical
  let E := ((Polynomial.nthRootsFinset m (1 : ℂ) : Set ℂ) \ {1})
  have hE : IsClosed E :=
    ((Polynomial.nthRootsFinset m (1 : ℂ)).finite_toSet.sdiff).isClosed
  obtain ⟨a, ha, hab⟩ := Metric.isOpen_iff.mp hE.isOpen_compl (1 : ℂ) (by simp [E])
  refine ⟨a, ha, fun z w hzw hp => ?_⟩
  have hz : z ≠ 0 := by
    intro hz
    have hw : w = 0 := (pow_eq_zero_iff hm.ne').mp (hp.symm.trans (by simp [hz, hm.ne']))
    exact hzw (hz.trans hw.symm)
  have hh : w / z ∈ E := by
    refine ⟨?_, ?_⟩
    · apply (Polynomial.mem_nthRootsFinset hm 1).mpr
      rw [div_pow, ← hp, div_self (pow_ne_zero _ hz)]
    · simpa only [mem_singleton_iff, div_eq_iff hz, one_mul] using Ne.symm hzw
  have hd : a ≤ dist (w / z) 1 := le_of_not_gt fun hd => hab hd hh
  rw [dist_eq_norm, div_sub_one hz, norm_div, le_div_iff₀ (norm_pos_iff.mpr hz),
    norm_sub_rev] at hd
  exact hd

private theorem local_collision {d : ℕ} (f : Rat d) (c : S) :
    ∃ (U : Set S) (L : ℝ), IsOpen U ∧ c ∈ U ∧ 0 < L ∧
      ∀ x ∈ U, ∀ y ∈ U, x ≠ y → f.val x = f.val y →
        c ∈ criticalSet univ f.val ∧ dist x c ≤ L * dist x y := by
  let i := chosenChart .sphere c
  let j := chosenChart .sphere (f.val c)
  let P := chart (M := .sphere) i
  let Q := chart (M := .sphere) j
  have hi : c ∈ P.source := Germs.chart_valid .sphere c
  have hj : f.val c ∈ Q.source := Germs.chart_valid .sphere (f.val c)
  have hhol : Holomorphic (M := .sphere) (N := .sphere) univ f.val := rat_holomorphic f
  have hnc : ComponentwiseNonconstant univ f.val := by
    intro x hx hconst
    apply rat_nonconstant f
    refine ⟨f.val x, funext fun y => hconst ?_⟩
    rw [isPreconnected_univ.connectedComponentIn hx]
    trivial
  obtain ⟨r, W, φ, ψ, hr, hm, haW, hWS, hpair, hzero, hpow, _⟩ :=
    Germs.power_normal_form i j hhol hnc (mem_univ c) hi hj
  obtain ⟨a, ha, hroot⟩ := power_collision hm
  have hφ : ContDiffAt ℂ 1 φ (P c) :=
    ((show DifferentiableOn ℂ φ W from fun z hz => (hpair.1.2 z hz).choose_spec.differentiableAt.differentiableWithinAt).analyticAt (hpair.1.1.mem_nhds haW)).contDiffAt
  have hψ : ContDiffAt ℂ 1 ψ 0 :=
    ((show DifferentiableOn ℂ ψ (Metric.ball 0 r) from fun z hz => (hpair.2.1.2 z hz).choose_spec.differentiableAt.differentiableWithinAt).analyticAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).contDiffAt
  obtain ⟨K, U₁, hU₁, hK⟩ := hφ.exists_lipschitzOnWith
  obtain ⟨J, U₂, hU₂, hJ⟩ := hψ.exists_lipschitzOnWith
  have hcφ : ContinuousAt φ (P c) := hφ.continuousAt
  obtain ⟨ε, hε, hsmall⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hpair.1.1.mem_nhds haW)
      (inter_mem hU₁ (inter_mem (hcφ (hzero ▸ hU₂)) (Metric.ball_mem_nhds (P c) zero_lt_one))))
  let U := P.source ∩ P ⁻¹' Metric.ball (P c) ε
  have hU : IsOpen U := chart_open_preimage (M := .sphere) i Metric.isOpen_ball
  have hcU : c ∈ U := ⟨hi, Metric.mem_ball_self hε⟩
  let M : ℝ := ‖P c‖ + 2
  have hM : 0 < M := by dsimp [M]; positivity
  have weight_bound {x : S} (hx : x ∈ U) : D12Complex.Chordal.weight (P x) ≤ M := by
    have h := (hsmall hx.2).2.2.2
    rw [Metric.mem_ball, dist_eq_norm] at h
    have hn : ‖P x‖ ≤ ‖P c‖ + 1 := by
      have := norm_add_le (P x - P c) (P c)
      rw [sub_add_cancel] at this
      linarith
    change Real.sqrt (1 + ‖P x‖ ^ 2) ≤ M
    apply Real.sqrt_le_iff.mpr
    refine ⟨hM.le, ?_⟩
    dsimp [M]
    nlinarith [sq_nonneg (‖P x‖), norm_nonneg (P c),
      mul_nonneg (norm_nonneg (P x)) (show 0 ≤ ‖P c‖ + 1 - ‖P x‖ by linarith),
      mul_nonneg (norm_nonneg (P c)) (show 0 ≤ ‖P c‖ + 1 - ‖P x‖ by linarith)]
  have chord {x y : S} (hx : x ∈ U) (hy : y ∈ U) :
      D12Complex.Chordal.chordal x y =
        ‖P x - P y‖ / (D12Complex.Chordal.weight (P x) * D12Complex.Chordal.weight (P y)) := by
    have h := chordal_in_coordinates i (P x) (P y)
    rwa [P.left_inv hx.1, P.left_inv hy.1] at h
  have weight_one (z : ℂ) : 1 ≤ D12Complex.Chordal.weight z :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have lower {x y : S} (hx : x ∈ U) (hy : y ∈ U) :
      ‖P x - P y‖ ≤ M ^ 2 * dist x y := by
    have h := (sphericalChordalBounds x y).2.2
    rw [chord hx hy, ← dist_eq_sphere, div_le_iff₀ (by
      exact mul_pos (lt_of_lt_of_le zero_lt_one (weight_one _)) (lt_of_lt_of_le zero_lt_one (weight_one _)))] at h
    apply h.trans
    rw [mul_comm, pow_two]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (weight_bound hx) (weight_bound hy) ((zero_le_one : 0 ≤ (1 : ℝ)).trans (weight_one _)) hM.le) dist_nonneg
  have upper {x y : S} (hx : x ∈ U) (hy : y ∈ U) :
      dist x y ≤ (Real.pi / 2) * ‖P x - P y‖ := by
    have h := (sphericalChordalBounds x y).2.1
    rw [chord hx hy, ← dist_eq_sphere] at h
    rw [show Real.pi / 2 * ‖P x - P y‖ = ‖P x - P y‖ / (2 / Real.pi) by field_simp]
    apply (le_div_iff₀ (by positivity : 0 < 2 / Real.pi)).mpr
    calc
      _ = (2 / Real.pi) * dist x y := mul_comm _ _
      _ ≤ ‖P x - P y‖ / (D12Complex.Chordal.weight (P x) * D12Complex.Chordal.weight (P y)) := h
      _ ≤ ‖P x - P y‖ := div_le_self (norm_nonneg _) (one_le_mul_of_one_le_of_one_le (weight_one _) (weight_one _))
  let L := 1 + (Real.pi / 2) * J * (K * M ^ 2) / a
  refine ⟨U, L, hU, hcU, by dsimp [L]; positivity, ?_⟩
  intro x hx y hy hxy hfx
  have hxW := (hsmall hx.2).1
  have hyW := (hsmall hy.2).1
  have hp : (φ (P x)) ^ degree (M := .sphere) (N := .sphere) f.val c =
      (φ (P y)) ^ degree (M := .sphere) (N := .sphere) f.val c := by
    rw [← hpow _ hxW, ← hpow _ hyW]
    change Q (f.val (P.symm (P x))) - Q (f.val c) =
      Q (f.val (P.symm (P y))) - Q (f.val c)
    rw [P.left_inv hx.1, P.left_inv hy.1, hfx]
  have hne : φ (P x) ≠ φ (P y) :=
    fun h => hxy (P.injOn hx.1 hy.1 (hpair.2.2.2.2.1.injOn hxW hyW h))
  have hcrit : c ∈ criticalSet univ f.val := by
    refine ⟨mem_univ _, ?_⟩
    change 1 < degree (M := .sphere) (N := .sphere) f.val c
    by_contra! hh
    have heq : degree (M := .sphere) (N := .sphere) f.val c = 1 := by omega
    rw [heq, pow_one, pow_one] at hp
    exact hne hp
  refine ⟨hcrit, ?_⟩
  have hk := hK.dist_le_mul _ (hsmall hx.2).2.1 _ (hsmall hy.2).2.1
  have hj' := hJ.dist_le_mul _ (hsmall hx.2).2.2.1 _ (hsmall hcU.2).2.2.1
  rw [hpair.2.2.2.2.1 hxW, hpair.2.2.2.2.1 haW, hzero, dist_zero_right, dist_eq_norm] at hj'
  rw [dist_eq_norm, dist_eq_norm] at hk
  have hsep : ‖φ (P x)‖ ≤ ‖φ (P x) - φ (P y)‖ / a :=
    (le_div_iff₀ ha).mpr ((mul_comm _ _).trans_le (hroot _ _ hne hp))
  calc
    _ ≤ (Real.pi / 2) * ‖P x - P c‖ := upper hx hcU
    _ ≤ (Real.pi / 2) * (J * ‖φ (P x)‖) := mul_le_mul_of_nonneg_left hj' (by positivity)
    _ ≤ (Real.pi / 2) * (J * (‖φ (P x) - φ (P y)‖ / a)) := by gcongr
    _ ≤ (Real.pi / 2) * (J * (K * ‖P x - P y‖ / a)) := by gcongr
    _ ≤ (Real.pi / 2) * (J * (K * (M ^ 2 * dist x y) / a)) := by gcongr; exact lower hx hy
    _ ≤ L * dist x y := by dsimp [L]; ring_nf; linarith [dist_nonneg (x := x) (y := y)]

/-- For a fixed rational map, the local power charts give a common fraction
of the distance to the critical set on which the map is injective. -/
private theorem uniform_local_injectivity {d : ℕ} (f : Rat d) :
    ∃ t e : ℝ, 0 < t ∧ 0 < e ∧ ∀ x : S, ∀ r : ℝ, 0 < r → r ≤ t →
      (∀ c ∈ criticalSet univ f.val, r ≤ e * distS x c) →
      InjOn f.val (B x r) := by
  classical
  choose U L hU hc hL hl using local_collision f
  have hcov : (univ : Set S) ⊆ ⋃ c, U c := fun x _ => mem_iUnion.mpr ⟨x, hc x⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU hcov
  let index := {x // x ∈ s}
  have hs' : (univ : Set S) ⊆ ⋃ i : index, U i.val := by
    intro x hx
    obtain ⟨i, h⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨hi, hxi⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩
  obtain ⟨t, ht, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun i : index => hU i.val) hs'
  let M := 1 + s.sum L
  have hM : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => (hL _).le)
  have hLM {c : S} (hc : c ∈ s) : L c ≤ M :=
    (Finset.single_le_sum (f := L) (fun _ _ => (hL _).le) hc).trans (by dsimp [M]; linarith)
  refine ⟨t, 1 / (2 * (1 + 2 * M)), ht, by positivity, ?_⟩
  intro x r hr hrt hcrit a ha b hb heq
  by_contra hne
  obtain ⟨c, hsub⟩ := hball x trivial
  have ha' : dist a x < r := by rw [dist_comm, dist_eq_sphere]; exact ha
  have hb' : dist b x < r := by rw [dist_comm, dist_eq_sphere]; exact hb
  have hab : dist a b < 2 * r := by linarith [dist_triangle_right a b x]
  obtain ⟨hc', hcoll⟩ := hl c.val a (hsub (ha'.trans_le hrt)) b (hsub (hb'.trans_le hrt)) hne heq
  change dist a c.val ≤ _ at hcoll
  have hd : dist x c.val ≤ (1 + 2 * M) * r := by
    have h1 := (dist_triangle x a c.val).trans
      (add_le_add (show dist x a ≤ r by rw [dist_comm]; exact ha'.le)
        (hcoll.trans (mul_le_mul_of_nonneg_right (hLM c.property) dist_nonneg)))
    nlinarith [mul_le_mul_of_nonneg_left hab.le hM.le]
  have hh := hcrit c.val hc'
  rw [← dist_eq_sphere, one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at hh
  nlinarith

/-- Transport a small initial disk through the block. Hyperbolic contraction
keeps its images within the disks on which each step is injective. -/
private theorem disks {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (data : LevelHistorySequence f u) (D D₁ : ℝ) (hD : 0 ≤ D) (hgap : D + 3 < D₁) :
    ∃ κ A : ℝ, 0 < κ ∧ 0 < A ∧
      ∀ (n : ℕ) (k j : Fin ((data.history n).length + 1)), k ≤ j →
        let h := data.history n
        let F := ratIterate f (j.val - k.val)
        IsNonexceptionalBlock h k j D₁ →
        ∀ p : S, distH (h.level j.val) (h.mark j) p ≤ ENNReal.ofReal (D + 1) →
          let W := B p (κ * h.radius j)
          W ⊆ h.level j.val ∧ SphereUnivalentOn W F ∧ MapsTo F W (h.level k.val) ∧
            ∀ z ∈ W, distS (F z) (h.mark k) ≤ A * h.radius k := by
  let ℱ := range fun p : ℕ × ℕ => LeveldefsSpec.levelDomain f (data.history p.1).seed p.2
  have hth : IsUniformlyThick ℱ := data.uniform_thickness
  obtain ⟨l, hl, hgeom⟩ := thicknessData hth
  obtain ⟨_, b, _, hb, hbounds⟩ := hth.2
  obtain ⟨a, T, ha, hT, hsmall⟩ := thick_smallBall hth
  obtain ⟨H, hH, hcomp⟩ := thick_radiusComparable hth (D + 1) (by linarith)
  obtain ⟨t, e, ht, he, hinj⟩ := uniform_local_injectivity f
  let a₀ := min a (1 / T)
  have ha₀ : 0 < a₀ := lt_min ha (by positivity)
  have ha₀T : T * a₀ ≤ 1 := by
    calc
      _ ≤ T * (1 / T) := mul_le_mul_of_nonneg_left (min_le_right _ _) hT.le
      _ = _ := by field_simp
  let q := min (min a₀ (e * a₀)) (t / (Real.pi / 2 / l))
  have hq : 0 < q := lt_min (lt_min ha₀ (mul_pos he ha₀)) (by positivity)
  have hq₂ : q ≤ e * a₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hq₃ : q * (Real.pi / 2 / l) ≤ t := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hlim : Tendsto (fun v : ℝ => b * (Real.exp ((T * v) / l) - 1))
      (𝓝 0) (𝓝 0) := by
    have hcont : Continuous (fun v : ℝ => b * (Real.exp ((T * v) / l) - 1)) :=
      continuous_const.mul ((Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const l)).sub continuous_const)
    simpa using hcont.continuousAt (x := 0).tendsto
  have hev : ∀ᶠ v : ℝ in 𝓝 0, b * (Real.exp (T * v / l) - 1) < q ∧ v < a₀ :=
    (hlim.eventually_lt_const hq).and (continuousAt_id.tendsto.eventually_lt_const ha₀)
  obtain ⟨ε, hε, hεball⟩ := Metric.eventually_nhds_iff.mp hev
  let v := ε / 2
  have hv : 0 < v := by positivity
  have hve : b * (Real.exp (T * v / l) - 1) < q ∧ v < a₀ :=
    hεball (y := v) (by rw [Real.dist_eq, sub_zero, abs_of_pos hv]; dsimp [v]; linarith)
  let κ := v / H
  have hκ : 0 < κ := div_pos hv hH
  let A := b * (Real.exp ((D + 2) / l) - 1)
  have hA : 0 < A := by
    apply mul_pos hb
    rw [sub_pos, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (div_pos (by linarith) hl)
  refine ⟨κ, A, hκ, hA, ?_⟩
  intro n k j hkj h F hblock p hp
  have hℱ (i : ℕ) : h.level i ∈ ℱ := ⟨(n, h.base + i), rfl⟩
  have hyp (i : ℕ) : IsHyperbolic (h.level i) := (hgeom _ (hℱ i)).1
  have comp (i : ℕ) : (h.level i)ᶜ.Nonempty := (hgeom _ (hℱ i)).2.1
  have bounds (i : ℕ) (x : S) (hx : x ∈ h.level i) :
      l * R (h.level i) x ≤ δU (h.level i) x ∧ δU (h.level i) x ≤ b * R (h.level i) x :=
    ⟨(hgeom _ (hℱ i)).2.2 x hx, ((hbounds _ (hℱ i)).2 x hx).2⟩
  have hx (i : Fin (h.length + 1)) : h.mark i ∈ h.level i.val := LevelHistory.mark_mem_level h i
  have hpU : p ∈ h.level j.val := connectedComponentIn_subset _ _ (component_of_bounded hp)
  have hcompP := (hcomp _ (hℱ j.val) _ (hx j) _ hpU hp).1
  let W := B p (κ * h.radius j)
  have hvW : W ⊆ B p (v * R (h.level j.val) p) := by
    intro z hz
    exact lt_of_lt_of_le hz (by
      change v / H * R (h.level j.val) (h.mark j) ≤ _
      calc
        _ = v * (R (h.level j.val) (h.mark j) / H) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hH).mpr (by linarith)) hv.le)
  have hB := hsmall _ (hℱ j.val) _ hpU v hv (hve.2.le.trans (min_le_left _ _))
  have hWU : W ⊆ h.level j.val := hvW.trans (hB.1.trans (connectedComponentIn_subset _ _))
  have hrad (i : ℕ) {x : S} (hx : x ∈ h.level i) : 0 < R (h.level i) x := by
    obtain ⟨g, hg⟩ := (hyp i).2 x hx
    exact (pointedDiskCover_radius (M := .sphere) hg).2
  have hpv : p ∈ B p (v * R (h.level j.val) p) := by
    change distS p p < _
    rw [← dist_eq_sphere, dist_self]
    exact mul_pos hv (hrad _ hpU)
  have hvT : T * v ≤ 1 :=
    (mul_le_mul_of_nonneg_left hve.2.le hT.le).trans ha₀T
  have contract {i : Fin (h.length + 1)} (hij : i ≤ j) :=
    iterate_contract h (show i.val ≤ j.val from hij) (hyp i.val) (hyp j.val)
  let pAt (i : Fin (h.length + 1)) := ratIterate f (j.val - i.val) p
  have pMem {i : Fin (h.length + 1)} (hij : i ≤ j) : pAt i ∈ h.level i.val :=
    iterate_maps h (show i.val ≤ j.val from hij) hpU
  have mark_p {i : Fin (h.length + 1)} (hij : i ≤ j) :
      distH (h.level i.val) (h.mark i) (pAt i) ≤ ENNReal.ofReal (D + 1) := by
    have hc := (contract hij _ (hx j) _ hpU).trans hp
    rwa [iterate_mark h hij] at hc
  have p_z {i : Fin (h.length + 1)} (hij : i ≤ j) {z : S} (hz : z ∈ W) :
      distH (h.level i.val) (pAt i) (ratIterate f (j.val-i.val) z) ≤ ENNReal.ofReal (T*v) :=
    (contract hij p hpU z (hWU hz)).trans (hB.2 p hpv z (hvW hz))
  have z_sphere {i : Fin (h.length + 1)} (hij : i ≤ j) {z : S} (hz : z ∈ W) :
      ratIterate f (j.val-i.val) z ∈ B (pAt i) (q * R (h.level i.val) (pAt i)) := by
    exact (displacement hl (hyp _) (comp _) (bounds _) (pMem hij)
      (mul_nonneg hT.le hv.le) (p_z hij hz)).trans_lt
      (mul_lt_mul_of_pos_right hve.1 (hrad _ (pMem hij)))
  have one_inj {i : Fin (h.length + 1)} (hki : k < i) (hij : i ≤ j) :
      InjOn f.val (B (pAt i) (q * R (h.level i.val) (pAt i))) := by
    have hr := hrad _ (pMem hij)
    apply hinj _ _ (mul_pos hq hr)
    · have hle := (hgeom _ (hℱ i.val)).2.2 _ (pMem hij)
      obtain ⟨a, ha⟩ := comp i.val
      have hδ := (boundary_le_dist (x := pAt i) ha).trans
        (sphericalDist_le_half_pi _ _)
      have hR : R (h.level i.val) (pAt i) ≤ Real.pi / 2 / l := by
        apply (le_div_iff₀ hl).mpr
        rw [mul_comm]
        exact hle.trans hδ
      exact (mul_le_mul_of_nonneg_left hR hq.le).trans hq₃
    · intro c hc
      have hcsep : a₀ * R (h.level i.val) (pAt i) ≤ distS (pAt i) c := by
        by_contra! ht
        have hs := hsmall _ (hℱ i.val) _ (pMem hij) a₀ ha₀ (min_le_left _ _)
        have hm : c ∈ connectedComponentIn (h.level i.val) (pAt i) := hs.1 ht
        have hm' : c ∈ connectedComponentIn (h.level i.val) (h.mark i) := by
          rwa [connectedComponentIn_eq (component_of_bounded (mark_p hij))]
        have h0 : pAt i ∈ B (pAt i) (a₀ * R (h.level i.val) (pAt i)) := by
          change distS (pAt i) (pAt i) < _
          rw [← dist_eq_sphere, dist_self]
          exact mul_pos ha₀ hr
        have hcH := (hs.2 _ h0 _ ht).trans (ENNReal.ofReal_le_ofReal ha₀T)
        have htri := (distance_triangle (hyp _) (hx i) (component_of_bounded (mark_p hij)) hm').trans
          (add_le_add (mark_p hij) hcH)
        rw [← ENNReal.ofReal_add (by linarith : 0 ≤ D + 1) zero_le_one] at htri
        have hcrit := hblock i hki hij c ⟨connectedComponentIn_subset _ _ hm, hc.2⟩
        exact (not_lt_of_ge (htri.trans (ENNReal.ofReal_le_ofReal (by linarith)))) hcrit
      calc
        _ ≤ (e * a₀) * R (h.level i.val) (pAt i) := mul_le_mul_of_nonneg_right hq₂ hr.le
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcsep he.le
  have all_inj (m : ℕ) (hm : m ≤ j.val - k.val) : InjOn (ratIterate f m) W := by
    induction m with
    | zero => exact fun _ _ _ _ he => he
    | succ m ih =>
      intro x hxW y hyW heq
      let i : Fin (h.length + 1) := ⟨j.val - m, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
      have hki : k < i := by change k.val < j.val - m; omega
      have hij : i ≤ j := Nat.sub_le _ _
      have he : j.val - i.val = m := by dsimp [i]; omega
      apply ih (by omega) hxW hyW
      have hx' := z_sphere hij hxW
      have hy' := z_sphere hij hyW
      rw [he] at hx' hy'
      apply one_inj hki hij hx' hy'
      change (f.val^[m + 1]) x = (f.val^[m + 1]) y at heq
      change f.val ((f.val^[m]) x) = f.val ((f.val^[m]) y)
      simpa only [Function.iterate_succ_apply'] using heq
  refine ⟨hWU, ⟨holomorphic_restrict (M := .sphere) (N := .sphere) (iterate_holomorphic f _) (sphericalDisk_open _ _) (subset_univ _),
    all_inj _ le_rfl⟩, (iterate_maps h (show k.val ≤ j.val from hkj)).mono_left hWU, ?_⟩
  intro z hz
  have hzk : F z ∈ connectedComponentIn (h.level k.val) (h.mark k) := by
    have hc := component_of_bounded (p_z hkj hz)
    rwa [connectedComponentIn_eq (component_of_bounded (mark_p hkj))]
  have hdist := (distance_triangle (hyp _) (hx k) (component_of_bounded (mark_p hkj)) hzk).trans
    (add_le_add (mark_p hkj) ((p_z hkj hz).trans (ENNReal.ofReal_le_ofReal hvT)))
  rw [← ENNReal.ofReal_add (by linarith : 0 ≤ D + 1) zero_le_one] at hdist
  have hfinal := displacement hl (hyp _) (comp _) (bounds _) (hx k)
    (by linarith : 0 ≤ D + 2) (hdist.trans (ENNReal.ofReal_le_ofReal (by linarith)))
  rw [← dist_eq_sphere, dist_comm, dist_eq_sphere]
  exact hfinal

private theorem distortion_on_spherical_disks (σ : ℝ) (hσ : 0 < σ) :
    ∃ Q : ℝ, 1 ≤ Q ∧ ∀ (F : S → S) (p : S) (r : ℝ), 0 < r → r ≤ 1 →
      SphereUnivalentOn (B p r) F →
      (∃ a b : S, a ∉ F '' B p r ∧ b ∉ F '' B p r ∧ σ ≤ distS a b) →
      ∀ z : S, distS p z < r / 4 →
        0 < sphereSphericalDeriv F p ∧ 0 < sphereSphericalDeriv F z ∧
        sphereSphericalDeriv F p ≤ Q * sphereSphericalDeriv F z ∧
        sphereSphericalDeriv F z ≤ Q * sphereSphericalDeriv F p := by
  have hsub : Metric.closedBall (0 : ℂ) (1/2) ⊆ disk 0 1 :=
    Metric.closedBall_subset_ball (by norm_num)
  obtain ⟨M, C, hM, hC, hd⟩ := (sphericalDistortionDerivatives 0 0 1 (1/2) σ
    zero_lt_one (by norm_num) hσ hsub).1
  refine ⟨2*C, by linarith, ?_⟩
  intro F p r hr hr₁ hF hom z hz
  obtain ⟨c, u, hc, _⟩ := exists_rotation_center p
  let P := A c u p r
  have hP := physical_holomorphic c u p r hr unitDisk Metric.isOpen_ball
  have hPmap : MapsTo P unitDisk (B p r) := by
    intro w hw
    change distS p (P w) < r
    rw [physicalChart_dist c u p hc r hr]
    have hnorm : ‖w‖ < 1 := by simpa [DiskSpec.unitDisk, DiskSpec.disk, Metric.mem_ball, dist_zero_right] using hw
    exact (Real.arctan_le_self (by positivity)).trans_lt (by nlinarith)
  have hp0 : P 0 = p := physical_center c u p hc r
  have hG : F ∘ P ∈ GeomDistortionSpec.family (disk 0 1) σ := by
    refine ⟨⟨Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere) hP hF.1 hPmap,
      hF.2.comp (physicalChart_injective c u p r hr).injOn hPmap⟩, ?_⟩
    obtain ⟨a, b, ha, hb, hab⟩ := hom
    exact ⟨a, b, fun ⟨w, hw, he⟩ => ha ⟨P w, hPmap hw, he⟩,
      fun ⟨w, hw, he⟩ => hb ⟨P w, hPmap hw, he⟩, hab⟩
  have ht : Real.arctan (r / 2) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have htpos : 0 < Real.arctan (r / 2) := Real.arctan_pos.mpr (by positivity)
  have himage := physicalChart_disk c u p hc r hr _ htpos.le ht
  rw [Real.tan_arctan, show r / 2 / r = 1/2 by field_simp] at himage
  have hz' : z ∈ B p (Real.arctan (r / 2)) :=
    hz.trans_le (by
      rw [show r / 4 = r / 2 / 2 by ring]
      exact half_le_arctan (by positivity) (by linarith))
  obtain ⟨w, hw, rfl⟩ := himage.symm ▸ hz'
  have hwc := Metric.ball_subset_closedBall hw
  have h0c : (0 : ℂ) ∈ Metric.closedBall 0 (1/2) := Metric.mem_closedBall_self (by norm_num)
  have chain {w : ℂ} (hw : w ∈ Metric.closedBall (0 : ℂ) (1/2)) :
      DiskSpec.planeSphericalDeriv (F ∘ P) w = sphereSphericalDeriv F (P w) *
        (r / (1 + r ^ 2 * ‖w‖ ^ 2)) := by
    have he := Germs.derivative_norm_comp (M := .plane) (N := .sphere) (P := .sphere)
      hP hF.1 hPmap (hsub hw)
    rw [physical_derivative c u p hc r hr] at he
    exact he
  have h0 := hd _ hG 0 h0c
  have h1 := hd _ hG w hwc
  have c0 : DiskSpec.planeSphericalDeriv (F ∘ P) 0 = sphereSphericalDeriv F p * r := by
    simpa [hp0] using chain h0c
  let m := sphereSphericalDeriv F p
  let v := sphereSphericalDeriv F (P w)
  let b := 1 + r ^ 2 * ‖w‖ ^ 2
  have hb : 0 < b := by dsimp [b]; positivity
  have hb₁ : 1 ≤ b := le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hw₁ : ‖w‖ ≤ 1 := by
    have h := Metric.mem_closedBall.mp hwc
    rw [dist_zero_right] at h
    linarith
  have hb₂ : b ≤ 2 := by
    dsimp [b]
    have h := mul_le_mul (show r ^ 2 ≤ 1 ^ 2 by gcongr) (show ‖w‖ ^ 2 ≤ 1 ^ 2 by gcongr)
      (sq_nonneg _) (sq_nonneg (1 : ℝ))
    norm_num at h
    linarith
  have c1 : DiskSpec.planeSphericalDeriv (F ∘ P) w = v * (r / b) := chain hwc
  have hm : 0 < m := pos_of_mul_pos_left (c0 ▸ h0.1) hr.le
  have hv : 0 < v := pos_of_mul_pos_left (c1 ▸ h1.1) (div_nonneg hr.le hb.le)
  have hab := (div_le_iff₀ h1.1).mp (h0.2.2 _ hwc)
  have hba := (div_le_iff₀ h0.1).mp (h1.2.2 _ h0c)
  rw [c0, c1] at hab hba
  change m * r ≤ _ at hab
  change _ ≤ C * (m * r) at hba
  have hab' : m ≤ C * v := by
    apply le_of_mul_le_mul_right _ hr
    calc
      _ ≤ C * (v * (r / b)) := hab
      _ ≤ _ := by
        have hd : r / b ≤ r := div_le_self hr.le hb₁
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hv.le) (zero_le_one.trans hC)
        simpa only [mul_assoc] using this
  have hba' : v ≤ 2 * C * m := by
    rw [← mul_div_assoc, div_le_iff₀ hb] at hba
    apply le_of_mul_le_mul_right _ hr
    calc
      _ ≤ (C * (m * r)) * b := hba
      _ ≤ (C * (m * r)) * 2 := mul_le_mul_of_nonneg_left hb₂ (by positivity)
      _ = _ := by ring
  exact ⟨hm, hv, hab'.trans (by nlinarith [mul_nonneg (zero_le_one.trans hC) hv.le]), hba'⟩

/-- Subdivide radial segments in a compact Poincaré ball using a single
number of subdivisions for all endpoints. -/
private theorem chain_in_disk (D : ℝ) (hD : 0 ≤ D) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ z ∈ unitDisk, SchwarzSpec.diskDistance 0 z ≤ D →
      ∃ a : ℕ → ℂ, a 0 = 0 ∧ a N = z ∧
        (∀ i ≤ N, a i ∈ unitDisk ∧ SchwarzSpec.diskDistance 0 (a i) ≤ D) ∧
        ∀ i < N, SchwarzSpec.diskDistance (a i) (a (i + 1)) < ε := by
  let rad := Real.tanh (D / 2)
  have hrad : 0 ≤ rad := by
    dsimp [rad]
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr (by positivity)) (Real.cosh_pos _).le
  have hrad₁ : rad < 1 := Real.tanh_lt_one _
  let K := Metric.closedBall (0 : ℂ) rad
  have Ksub : K ⊆ unitDisk := Metric.closedBall_subset_ball hrad₁
  let g : K → DiskSpec.unitDisk := fun x => ⟨x.val, Ksub x.property⟩
  have hKcompact : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hg : Continuous g := continuous_subtype_val.subtype_mk (fun x => Ksub x.property)
  have hUniform : @UniformContinuous K DiskSpec.unitDisk inferInstance diskMetric.toUniformSpace g :=
    @CompactSpace.uniformContinuous_of_continuous K DiskSpec.unitDisk inferInstance
      diskMetric.toUniformSpace hKcompact g hg
  obtain ⟨δ, hδ, hclose⟩ :=
    (@Metric.uniformContinuous_iff K DiskSpec.unitDisk inferInstance
      diskMetric.toPseudoMetricSpace g).mp hUniform ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN₀ : (0 : ℝ) < N := (by positivity : (0 : ℝ) < 1 / δ).trans hN
  have hNpos : 0 < N := by exact_mod_cast hN₀
  refine ⟨N, hNpos, ?_⟩
  intro z hz hDz
  have norm_bound {w : ℂ} (hw : w ∈ unitDisk) :
      SchwarzSpec.diskDistance 0 w ≤ D ↔ ‖w‖ ≤ rad := by
    rw [diskDistance_zero, show D = 2 * Real.artanh rad by rw [Real.artanh_tanh]; ring,
      mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)]
    apply Real.artanh_le_artanh_iff
    · exact ⟨by linarith [norm_nonneg w], by simpa [DiskSpec.unitDisk, DiskSpec.disk, Metric.mem_ball, dist_zero_right] using hw⟩
    · exact ⟨by linarith, hrad₁⟩
  have hnz := (norm_bound hz).mp hDz
  let a (i : ℕ) : ℂ := ((i : ℂ) / (N : ℂ)) * z
  have ha (i : ℕ) (hi : i ≤ N) : a i ∈ K := by
    change dist (a i) 0 ≤ rad
    rw [dist_zero_right]
    calc
      _ = ((i : ℝ) / N) * ‖z‖ := by simp [a]
      _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right
        ((div_le_iff₀ hN₀).mpr (by simpa using (show (i : ℝ) ≤ N by exact_mod_cast hi))) (norm_nonneg _)
      _ ≤ rad := by simpa using hnz
  refine ⟨a, by simp [a], by simp [a, hNpos.ne'], fun i hi => ?_, ?_⟩
  · exact ⟨Ksub (ha i hi), (norm_bound (Ksub (ha i hi))).mpr
      (by simpa [K, Metric.mem_closedBall, dist_zero_right] using ha i hi)⟩
  · intro i hi
    let x : K := ⟨a i, ha i hi.le⟩
    let y : K := ⟨a (i+1), ha (i+1) hi⟩
    change @dist unitDisk diskMetric.toDist (g x) (g y) < ε
    apply hclose (a := x) (b := y)
    change dist (a i) (a (i+1)) < δ
    have hdiff : a i - a (i+1) = -(1 / (N : ℂ)) * z := by
      simp only [a, Nat.cast_add, Nat.cast_one]
      ring
    rw [dist_eq_norm, hdiff, norm_mul, norm_neg, norm_div, norm_one, Complex.norm_natCast]
    have hstep : 1 / (N : ℝ) < δ := (div_lt_iff₀ hN₀).mpr
      (by simpa [mul_comm] using (div_lt_iff₀ hδ).mp hN)
    exact (mul_le_of_le_one_right (by positivity) (hnz.trans hrad₁.le)).trans_lt hstep

private theorem derivative_chain {X : Type*} (a : ℕ → X) (J : X → ℝ)
    {Q : ℝ} (hQ : 1 ≤ Q) {N : ℕ}
    (hs : ∀ i < N, J (a i) ≤ Q * J (a (i+1)) ∧ J (a (i+1)) ≤ Q * J (a i)) :
    J (a 0) ≤ Q ^ N * J (a N) ∧ J (a N) ≤ Q ^ N * J (a 0) := by
  induction N with
  | zero => simp
  | succ N ih =>
    obtain ⟨h0, h1⟩ := ih (fun i hi => hs i (by omega))
    obtain ⟨h2, h3⟩ := hs N (by omega)
    refine ⟨h0.trans ?_, h3.trans ?_⟩
    · simpa only [pow_succ, mul_assoc] using mul_le_mul_of_nonneg_left h2 (pow_nonneg (zero_le_one.trans hQ) _)
    · simpa only [pow_succ', mul_assoc] using mul_le_mul_of_nonneg_left h1 (zero_le_one.trans hQ)

/-- Uniform univalence and derivative comparison on nonexceptional blocks. -/
theorem _root_.YeChenII.hiGrowthBlock : hiGrowthBlock_type := by
  intro d f u data D D₁ hD hgap
  let ℱ := range fun p : ℕ × ℕ => LeveldefsSpec.levelDomain f (data.history p.1).seed p.2
  have hth : IsUniformlyThick ℱ := data.uniform_thickness
  obtain ⟨l, hl, hgeom⟩ := thicknessData hth
  obtain ⟨_, b, _, hb, hbds⟩ := hth.2
  obtain ⟨σ, hσ, hsep⟩ := hth.1
  obtain ⟨κ₀, A₀, hκ₀, hA₀, hdisk⟩ := disks data D D₁ hD hgap
  obtain ⟨H, hH, hcomp⟩ := thick_radiusComparable hth D hD
  obtain ⟨Q, hQ, hdistort⟩ := distortion_on_spherical_disks σ hσ
  let κ := min κ₀ (1 / (Real.pi / 2 / l))
  have hκ : 0 < κ := lt_min hκ₀ (by positivity)
  have ht : Tendsto (fun s : ℝ => b * (Real.exp (s / l) - 1) * H) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun s : ℝ => b * (Real.exp (s / l) - 1) * H) :=
      (continuous_const.mul ((Real.continuous_exp.comp (continuous_id.div_const l)).sub continuous_const)).mul continuous_const
    simpa using hc.continuousAt (x := 0).tendsto
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp
    (ht.eventually_lt_const (show 0 < κ / 4 by positivity))
  let ε := δ / 2
  have hε : 0 < ε := by positivity
  have hε' : b * (Real.exp (ε / l) - 1) * H < κ / 4 :=
    hδ' (by rw [Real.dist_eq, sub_zero, abs_of_pos hε]; dsimp [ε]; linarith)
  obtain ⟨N, hN, hchain⟩ := chain_in_disk D hD ε hε
  refine ⟨κ, A₀, Q ^ N, hκ, hA₀, one_le_pow₀ hQ, ?_⟩
  intro n k j hkj h F hblock
  have hℱ (i : ℕ) : h.level i ∈ ℱ := ⟨(n, h.base + i), rfl⟩
  have hyp (i : ℕ) := (hgeom _ (hℱ i)).1
  have comp (i : ℕ) := (hgeom _ (hℱ i)).2.1
  have hx : h.mark j ∈ h.level j.val := LevelHistory.mark_mem_level h j
  obtain ⟨P, hP⟩ := (hyp j.val).2 (h.mark j) hx
  have hr : 0 < h.radius j := (pointedDiskCover_radius (M := .sphere) hP).2
  let r := κ * h.radius j
  have hrr : 0 < r := mul_pos hκ hr
  have r_cap : r ≤ 1 := by
    have hle := (hgeom _ (hℱ j.val)).2.2 _ hx
    obtain ⟨a, ha⟩ := comp j.val
    have hδ := (boundary_le_dist (x := h.mark j) ha).trans (sphericalDist_le_half_pi _ _)
    have hR : h.radius j ≤ Real.pi / 2 / l := by
      apply (le_div_iff₀ hl).mpr
      rw [mul_comm]
      exact hle.trans hδ
    calc
      _ ≤ (1 / (Real.pi / 2 / l)) * (Real.pi / 2 / l) :=
        mul_le_mul (min_le_right _ _) hR hr.le (by positivity)
      _ = _ := by field_simp
  have small {p : S} (hp : distH (h.level j.val) (h.mark j) p ≤ ENNReal.ofReal (D+1)) :
      B p r ⊆ h.level j.val ∧ SphereUnivalentOn (B p r) F ∧ MapsTo F (B p r) (h.level k.val) ∧
        ∀ z ∈ B p r, distS (F z) (h.mark k) ≤ A₀ * h.radius k := by
    obtain ⟨hsub, huniv, hmap, him⟩ := hdisk n k j hkj hblock p hp
    have hs : B p r ⊆ B p (κ₀ * h.radius j) :=
      fun z hz => lt_of_lt_of_le hz (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le)
    exact ⟨hs.trans hsub,
      ⟨holomorphic_restrict (M := .sphere) (N := .sphere) huniv.1 (sphericalDisk_open _ _) hs,
        huniv.2.mono hs⟩, hmap.mono_left hs, fun z hz => him z (hs hz)⟩
  refine ⟨fun p hp => small hp, ?_⟩
  have compare {a z : S} (ha : distH (h.level j.val) (h.mark j) a ≤ ENNReal.ofReal D)
      (hz : distS a z < r / 4) :
      0 < sphereSphericalDeriv F a ∧ 0 < sphereSphericalDeriv F z ∧
        sphereSphericalDeriv F a ≤ Q * sphereSphericalDeriv F z ∧
        sphereSphericalDeriv F z ≤ Q * sphereSphericalDeriv F a := by
    obtain ⟨_, huniv, hmap, _⟩ := small (ha.trans (ENNReal.ofReal_le_ofReal (by linarith)))
    obtain ⟨v, hv, w, hw, _, _, hvw, _⟩ := hsep _ (hℱ k.val)
    exact hdistort F a r hrr r_cap huniv
      ⟨v, w, fun ⟨x, hx, he⟩ => hv (he ▸ hmap hx), fun ⟨x, hx, he⟩ => hw (he ▸ hmap hx), hvw⟩ z hz
  intro p hp
  have h0 : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  obtain ⟨z, hz, hzd⟩ := (lift_distance_witness distance_lift (M := .sphere)
    hP ⟨0,h0⟩ (component_of_bounded hp)).1
  have hzd' : SchwarzSpec.diskDistance 0 z ≤ D := by
    change distH (h.level j.val) (P 0) p = _ at hzd
    rw [hP.2.2] at hzd
    exact (ENNReal.ofReal_le_ofReal_iff hD).mp (hzd ▸ hp)
  obtain ⟨a, ha0, haN, ha, hn⟩ := hchain z z.property hzd'
  have hpmap : MapsTo P unitDisk (connectedComponentIn (h.level j.val) (h.mark j)) := cover_mapsTo (M := .plane) (N := .sphere) hP.2.1
  have proj_bound {x y : ℂ} (hx : x ∈ unitDisk) (hy : y ∈ unitDisk) :
      distH (h.level j.val) (P x) (P y) ≤ ENNReal.ofReal (SchwarzSpec.diskDistance x y) :=
    (lift_distance_witness distance_lift (M := .sphere) hP ⟨x,hx⟩ (hpmap hy)).2 ⟨y,hy⟩ rfl
  have mark_bound {i : ℕ} (hi : i ≤ N) :
      distH (h.level j.val) (h.mark j) (P (a i)) ≤ ENNReal.ofReal D := by
    rw [← hP.2.2]
    exact (proj_bound h0 (ha i hi).1).trans (ENNReal.ofReal_le_ofReal (ha i hi).2)
  have step {i : ℕ} (hi : i < N) : distS (P (a i)) (P (a (i+1))) < r / 4 := by
    have hproj := (proj_bound (ha i hi.le).1 (ha (i+1) hi).1).trans
      (ENNReal.ofReal_le_ofReal (hn i hi).le)
    have hiU := connectedComponentIn_subset _ _ (hpmap (ha i hi.le).1)
    have hB := displacement hl (hyp _) (comp _)
      (fun z hz => ⟨(hgeom _ (hℱ _)).2.2 z hz, ((hbds _ (hℱ _)).2 z hz).2⟩) hiU hε.le hproj
    have hR := (hcomp _ (hℱ j.val) _ hx _ hiU (mark_bound hi.le)).2
    have hcoef : 0 ≤ b * (Real.exp (ε / l) - 1) := by
      apply mul_nonneg hb.le
      rw [sub_nonneg, ← Real.exp_zero]
      exact Real.exp_monotone (by positivity)
    calc
      _ ≤ b * (Real.exp (ε / l) - 1) * R (h.level j.val) (P (a i)) := hB
      _ ≤ b * (Real.exp (ε / l) - 1) * (H * h.radius j) :=
        mul_le_mul_of_nonneg_left hR hcoef
      _ = (b * (Real.exp (ε / l) - 1) * H) * h.radius j := by ring
      _ < r / 4 := by
        rw [show r / 4 = (κ / 4) * h.radius j by dsimp [r]; ring]
        exact mul_lt_mul_of_pos_right hε' hr
  have hcompare (i : ℕ) (hi : i < N) := compare (mark_bound hi.le) (step hi)
  have hstart : P (a 0) = h.mark j := by rw [ha0, hP.2.2]
  have hend : P (a N) = p := by rw [haN]; exact hz
  have hder0 := (hcompare 0 hN).1
  have hderN := (hcompare (N-1) (by omega)).2.1
  have hn' : N - 1 + 1 = N := by omega
  rw [hstart] at hder0
  rw [hn', hend] at hderN
  obtain ⟨h01, h10⟩ := derivative_chain (P ∘ a) (sphereSphericalDeriv F) hQ
    (fun i hi => (hcompare i hi).2.2)
  simpa only [Function.comp_apply, hstart, hend] using And.intro hder0 (And.intro hderN (And.intro h10 h01))

end GrowthBlock

end YeChenII
