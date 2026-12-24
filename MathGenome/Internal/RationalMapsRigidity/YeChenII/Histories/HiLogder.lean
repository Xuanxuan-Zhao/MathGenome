import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiLogder
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Ram
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Koebe
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Mobius
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Metric
open scoped Topology
open D12Complex (finiteCoordinate sphereCoordinate)
open D12Complex.Mobius

namespace YeChenII

open DiskSpec (sphereFinite sphereInfty)
open GermSpec Germs
open HiLogderSpec

def scaledCriticalPrefix : scaledCriticalPrefix_type := HiLogderSpec.scaledCriticalPrefix

private def standardTriple : MobiusTriple :=
  ⟨(sphereFinite 0, sphereInfty, sphereFinite 1), by
    exact ⟨OnePoint.coe_ne_infty _, fun e => zero_ne_one (D12Complex.sphereFinite_injective e),
      (OnePoint.coe_ne_infty _).symm⟩⟩

private theorem exists_third_sphere_point (c p : DiskSpec.S) :
    ∃ v : DiskSpec.S, c ≠ v ∧ p ≠ v := by
  classical
  by_contra! h
  let t := standardTriple
  have h01 := t.property.1
  have h02 := t.property.2.1
  have h12 := t.property.2.2
  have h0 := or_iff_not_imp_left.mpr (h t.val.1)
  have h1 := or_iff_not_imp_left.mpr (h t.val.2.1)
  have h2 := or_iff_not_imp_left.mpr (h t.val.2.2)
  grind

theorem exists_critical_mobius : exists_critical_mobius_type := by
  classical
  intro d hd f c hc
  obtain ⟨p, q, hpq, hp, hq⟩ := rat_exists_two_critical hd f
  have hother : ∃ p : DiskSpec.S, p ∈ criticalSet univ f.val ∧ p ≠ c := by
    by_cases h : p = c
    · exact ⟨q, hq, fun e => hpq (h.trans e.symm)⟩
    · exact ⟨p, hp, h⟩
  obtain ⟨p, hp, hpc⟩ := hother
  obtain ⟨v, hcv, hpv⟩ := exists_third_sphere_point c p
  let t : MobiusTriple := ⟨(c,p,v), hpc.symm, hcv, hpv⟩
  obtain ⟨hM, h0, hinfty, _, _⟩ := mobiusNormalization_unique t standardTriple
  exact ⟨p, hp, hpc, mobiusNormalization t standardTriple, hM, h0, hinfty⟩

private theorem iterate_holomorphic {d : ℕ} (f : Rat d) (n : ℕ) :
    Holomorphic (M := .sphere) (N := .sphere) univ (RatdefsSpec.ratIterate f n) := by
  obtain ⟨g, hg⟩ := rat_iterate f n
  rw [← hg]
  exact rat_holomorphic g

private theorem disk_injective_nonconstant {Y : Type} {g : ℂ → Y} {a : ℂ} {R : ℝ}
    (h : InjOn g (DiskSpec.disk a R)) : ComponentwiseNonconstant (DiskSpec.disk a R) g := by
  intro z hz heq
  have hopen : IsOpen (DiskSpec.disk a R) := isOpen_ball
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hopen z hz
  let w := z + (↑(r / 2) : ℂ)
  have hw : w ∈ ball z r := by
    rw [mem_ball, dist_eq_norm]
    dsimp only [w]
    rw [add_sub_cancel_left, Complex.norm_of_nonneg (by positivity : 0 ≤ r / 2)]
    linarith
  have hw' : w ≠ z := by
    intro he
    have : w - z = (↑(r / 2) : ℂ) := add_sub_cancel_left z _
    rw [he, sub_self] at this
    exact (Complex.ofReal_ne_zero.mpr (by positivity : r / 2 ≠ 0)) this.symm
  have hconn : IsPreconnected (DiskSpec.disk a R) := (convex_ball a R).isPreconnected
  rw [hconn.connectedComponentIn hz] at heq
  exact hw' (h (hsub hw) hz (heq (hsub hw)))

private theorem disk_sphere_degree_one {g : ℂ → DiskSpec.S} {a : ℂ} {R : ℝ}
    (hg : DiskSpec.PlaneSphereUnivalentOn (DiskSpec.disk a R) g) {z : ℂ} (hz : z ∈ DiskSpec.disk a R) :
    degree (M := .plane) (N := .sphere) g z = 1 := by
  let c := chosenChart Model.sphere (g z)
  have hg' : Holomorphic (M := .plane) (N := .sphere) (DiskSpec.disk a R) g := hg.1
  obtain ⟨r, W, φ, ψ, hr, hdeg, hzW, hsub, hpair, hzero, hpow, himage, hcount, hfiber⟩ :=
    power_normal_form (M := .plane) (N := .sphere) () c hg'
      (disk_injective_nonconstant hg.2) hz (mem_univ _) (chart_valid .sphere (g z))
  let v := chart c (g z)
  let w := v + (↑(r ^ degree (M := .plane) (N := .sphere) g z / 2) : ℂ)
  have hw : w ∈ ball v (r ^ degree (M := .plane) (N := .sphere) g z) := by
    rw [mem_ball, dist_eq_norm]
    dsimp only [w]
    rw [add_sub_cancel_left, Complex.norm_of_nonneg (by positivity)]
    linarith [pow_pos hr (degree (M := .plane) (N := .sphere) g z)]
  have hw' : w ≠ v := by
    dsimp only [w]
    intro he
    exact (Complex.ofReal_ne_zero.mpr (by positivity)) (add_left_cancel (he.trans (add_zero v).symm))
  obtain ⟨hfin, hcard⟩ := hcount w hw hw'
  have hinj : InjOn (coordinateMap (M := .plane) (N := .sphere) () c g) W := by
    intro x hx y hy he
    have hx' := (hsub hx).2
    have hy' := (hsub hy).2
    apply hg.2 hx'.1 hy'.1
    exact (chart c).injOn hx'.2 hy'.2 he
  have hle := (Set.ncard_le_one_iff hfin).2 (fun {x y} hx hy =>
    hinj hx.1 hy.1 (hx.2.trans hy.2.symm))
  omega

theorem strictPrefix_univalent_omits : strictPrefix_univalent_omits_type := by
  intro d f S a R L hS hL l hl
  have hhol : Holomorphic (M := .plane) (N := .sphere) (DiskSpec.disk a R) S := hS.1
  have hfcomp (n : ℕ) : Holomorphic (M := .plane) (N := .sphere) (DiskSpec.disk a R)
      (RatdefsSpec.ratIterate f n ∘ S) := holomorphic_comp hhol (iterate_holomorphic f n) (mapsTo_univ _ _)
  have hinj : InjOn (RatdefsSpec.ratIterate f l ∘ S) (DiskSpec.disk a R) := by
    intro x hx y hy he
    apply hL.2 hx hy
    change (f.val^[l]) (S x) = (f.val^[l]) (S y) at he
    change (f.val^[L]) (S x) = (f.val^[L]) (S y)
    rw [show L = (L-l) + l by omega, Function.iterate_add_apply, Function.iterate_add_apply, he]
  refine ⟨⟨hfcomp l, hinj⟩, ?_⟩
  intro z hz hc
  have hnc : ComponentwiseNonconstant (univ : Set DiskSpec.S) (RatdefsSpec.ratIterate f L) := by
    obtain ⟨g, hg⟩ := rat_iterate f L
    rw [← hg]
    intro x _ h
    apply rat_nonconstant g
    rw [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ] at h
    exact ⟨g.val x, funext fun y => h (mem_univ y)⟩
  have hm := degree_comp hhol (iterate_holomorphic f L) (mapsTo_univ _ _)
    (disk_injective_nonconstant hS.2) hnc hz
  rw [disk_sphere_degree_one hL hz] at hm
  have hdL : DegreeDefsSpec.localDegree (RatdefsSpec.ratIterate f L) (S z) = 1 :=
    Nat.dvd_one.mp ⟨_, hm.trans (Nat.mul_comm ..)⟩
  rw [rat_iterate_localDegree f L (S z)] at hdL
  have hdiv := Finset.dvd_prod_of_mem (fun j => DegreeDefsSpec.localDegree f.val (RatdefsSpec.ratIterate f j (S z)))
    (Finset.mem_range.mpr hl)
  rw [hdL] at hdiv
  exact (Nat.not_lt_of_ge (Nat.dvd_one.mp hdiv).le) hc.2

theorem criticalPrefix_logDeriv : criticalPrefix_logDeriv_type := by
  intro d f S a R L hS hL l hl c p hc hp M hM h0 hinfty s hs
  obtain ⟨A, hA, rfl⟩ := hM
  let G : ℂ → DiskSpec.S := mobiusMap A ∘ RatdefsSpec.ratIterate f l ∘ S
  obtain ⟨hP, homit⟩ := strictPrefix_univalent_omits f S a R L hS hL l hl
  have hG : Holomorphic (M := .plane) (N := .sphere) (DiskSpec.disk a R) G :=
    holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere) hP.1
      (mobiusMap_holomorphic A hA) (mapsTo_univ _ _)
  have hAinj := (mobiusMap_bijective A hA).1
  have hfinit z (hz : z ∈ DiskSpec.disk a R) : G z ≠ sphereInfty := by
    intro he
    have heq : RatdefsSpec.ratIterate f l (S z) = p := hAinj (he.trans hinfty.symm)
    exact homit z hz (heq ▸ hp)
  have hnonzero z (hz : z ∈ DiskSpec.disk a R) : G z ≠ sphereFinite 0 := by
    intro he
    have heq : RatdefsSpec.ratIterate f l (S z) = c := hAinj (he.trans h0.symm)
    exact homit z hz (heq ▸ hc)
  have hfin z (hz : z ∈ DiskSpec.disk a R) :
      sphereFinite (finiteCoordinate (G z)) = G z :=
    D12Complex.finiteChart.left_inv (hfinit z hz)
  let b : ℂ → ℂ := fun z => finiteCoordinate (G z) / (s : ℂ)
  have hb : DiskSpec.UnivalentOn (DiskSpec.disk a R) b := by
    refine ⟨⟨isOpen_ball, ?_⟩, ?_⟩
    · intro z hz
      have h := ((holomorphic_iff (M := .plane) (N := .sphere) (DiskSpec.disk a R) G).mp hG).2 z hz
      have hd := h.2 () .finite (mem_univ _) (hfinit z hz)
      exact hd.differentiableAt.div_const _
    · intro x hx y hy he
      have he' : finiteCoordinate (G x) = finiteCoordinate (G y) :=
        (div_left_inj' (Complex.ofReal_ne_zero.mpr hs.ne')).mp he
      apply hP.2 hx hy
      apply hAinj
      exact (hfin x hx).symm.trans ((congrArg sphereFinite he').trans (hfin y hy))
  have hbzero z (hz : z ∈ DiskSpec.disk a R) : b z ≠ 0 := by
    intro he
    have he' : finiteCoordinate (G z) = 0 :=
      (div_eq_zero_iff.mp he).resolve_right (Complex.ofReal_ne_zero.mpr hs.ne')
    exact hnonzero z hz ((hfin z hz).symm.trans (congrArg sphereFinite he'))
  refine ⟨hb, fun z hz => ⟨hbzero z hz, ?_⟩⟩
  let r := R - ‖z - a‖
  have hr : 0 < r := sub_pos.mpr (by simpa only [DiskSpec.disk, mem_ball, dist_eq_norm] using hz)
  have hsub : DiskSpec.disk z r ⊆ DiskSpec.disk a R := by
    intro w hw
    change dist w z < r at hw
    change dist w a < R
    have ht := dist_triangle w z a
    rw [dist_eq_norm z a] at ht
    dsimp only [r] at hw
    linarith
  have hbu : DiskSpec.UnivalentOn (DiskSpec.disk z r) b :=
    ⟨⟨isOpen_ball, fun w hw => hb.1.2 w (hsub hw)⟩, hb.2.mono hsub⟩
  have hq := quarter b z r hr hbu
  have hout : (0 : ℂ) ∉ DiskSpec.disk (b z) (r * ‖deriv b z‖ / 4) := by
    intro hm
    obtain ⟨w, hw, hw0⟩ := hq hm
    exact hbzero w (hsub hw) hw0
  have hle : r * ‖deriv b z‖ / 4 ≤ ‖b z‖ := by
    simpa only [DiskSpec.disk, mem_ball, dist_zero_left, not_lt] using hout
  change ‖deriv b z / b z‖ ≤ 4 / r
  rw [norm_div, div_le_div_iff₀ (norm_pos_iff.mpr (hbzero z hz)) hr]
  linarith

open private dist_zero_finite from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric

private theorem sphericalDist_positive {x y : DiskSpec.S} (h : x ≠ y) :
    0 < DiskSpec.sphericalDist x y := by
  obtain ⟨m, _, hm, _⟩ := sphericalMetric
  rw [← hm]
  exact @dist_pos _ m _ _ |>.mpr h

private theorem triple_has_separation (t : MobiusTriple) :
    ∃ ε > 0, MobiusSpec.tripleSeparation ε t := by
  let x := DiskSpec.sphericalDist t.val.1 t.val.2.1
  let y := DiskSpec.sphericalDist t.val.1 t.val.2.2
  let z := DiskSpec.sphericalDist t.val.2.1 t.val.2.2
  exact ⟨min x (min y z), lt_min (sphericalDist_positive t.property.1)
    (lt_min (sphericalDist_positive t.property.2.1) (sphericalDist_positive t.property.2.2)),
    min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩

private theorem mobius_distortion {M : DiskSpec.S → DiskSpec.S} (hM : IsMobiusTransformation M) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ x y : DiskSpec.S, DiskSpec.sphericalDist x y / K ≤
      DiskSpec.sphericalDist (M x) (M y) ∧
      DiskSpec.sphericalDist (M x) (M y) ≤ K * DiskSpec.sphericalDist x y := by
  let t := standardTriple
  have hi : Function.Injective M := by
    obtain ⟨A, hA, rfl⟩ := hM
    exact (mobiusMap_bijective A hA).1
  let u : MobiusTriple := ⟨(M t.val.1, M t.val.2.1, M t.val.2.2),
    fun e => t.property.1 (hi e), fun e => t.property.2.1 (hi e),
    fun e => t.property.2.2 (hi e)⟩
  have he := (mobiusNormalization_unique t u).2.2.2.2 M hM rfl rfl rfl
  obtain ⟨e, he0, het⟩ := triple_has_separation t
  obtain ⟨f, hf0, hfu⟩ := triple_has_separation u
  obtain ⟨K, hK, h⟩ := mobiusNormalization_biLipschitz (min e f) (lt_min he0 hf0)
  rw [he]
  exact ⟨K, hK, h t u
    ⟨(min_le_left _ _).trans het.1, (min_le_left _ _).trans het.2.1, (min_le_left _ _).trans het.2.2⟩
    ⟨(min_le_right _ _).trans hfu.1, (min_le_right _ _).trans hfu.2.1,
      (min_le_right _ _).trans hfu.2.2⟩⟩

private theorem arctan_norm_bounds (x : ℝ) (hx : 0 ≤ x) :
    Real.arctan x ≤ x ∧ min 1 x ≤ 2 * Real.arctan x := by
  have hup : MonotoneOn (fun t : ℝ => t - Real.arctan t) (Ici 0) := by
    have hd t := (hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    change 0 ≤ deriv (id - Real.arctan) t
    rw [(hd t).deriv]
    apply sub_nonneg.mpr
    rw [one_div]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg t))
  have hlo : MonotoneOn (fun t : ℝ => 2 * Real.arctan t - t) (Icc 0 1) := by
    have hd t := ((Real.hasDerivAt_arctan t).const_mul 2).sub (hasDerivAt_id t)
    refine monotoneOn_of_deriv_nonneg (convex_Icc ..) (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    obtain ⟨ht0, ht1⟩ := interior_subset ht
    change 0 ≤ deriv ((fun y => 2 * Real.arctan y) - id) t
    rw [(hd t).deriv]
    apply sub_nonneg.mpr
    rw [mul_one_div]
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr ht1) ht0]
  have h₁ := hup (show (0 : ℝ) ∈ Ici 0 by simp) hx hx
  have h₂ := hlo (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
    (show min 1 x ∈ Icc 0 1 from ⟨le_min zero_le_one hx, min_le_left _ _⟩)
    (le_min zero_le_one hx)
  simp only [Real.arctan_zero, sub_zero, mul_zero] at h₁ h₂
  have hm := Real.arctan_le_arctan_iff.mpr (min_le_right (1 : ℝ) x)
  constructor <;> linarith

theorem criticalCoordinate_truncated_comparison : criticalCoordinate_truncated_comparison_type := by
  intro M hM c hc B hB
  obtain ⟨H, hH, hDist⟩ := mobius_distortion hM
  let K : ℝ := 2 * H * max 1 B
  have hH0 : 0 < H := by linarith
  have hmax : 1 ≤ max 1 B := le_max_left _ _
  have hK : 1 ≤ K := by
    dsimp [K]
    nlinarith [mul_nonneg (show 0 ≤ H - 1 by linarith) (show 0 ≤ max 1 B - 1 by linarith)]
  refine ⟨K, hK, ?_⟩
  intro s hs hsB z hz
  obtain ⟨w, hw⟩ := (D12Complex.sphere_eq_infty_or_finite (M z)).resolve_left hz
  have hd := hDist c z
  rw [hc, hw, dist_zero_finite] at hd
  obtain ⟨m, _, hm, _⟩ := sphericalMetric
  have hsym : DiskSpec.sphericalDist z c = DiskSpec.sphericalDist c z := by
    rw [← hm, ← hm]
    exact @dist_comm _ m.toPseudoMetricSpace _ _
  rw [← hsym] at hd
  obtain ⟨hupper, hlower⟩ := arctan_norm_bounds ‖w‖ (norm_nonneg _)
  dsimp only
  rw [hw, D12Complex.finiteCoordinate_sphereFinite]
  have ha : DiskSpec.sphericalDist z c ≤ K * ‖w‖ := by
    have hh := (div_le_iff₀ hH0).mp (hd.1.trans hupper)
    have hHK : H ≤ K := by
      dsimp [K]
      nlinarith [mul_nonneg hH0.le (show 0 ≤ max 1 B - 1 by linarith)]
    exact hh.trans ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_right hHK (norm_nonneg _)))
  have hb : min 1 (‖w‖ / s) ≤ max 1 B * min 1 ‖w‖ / s := by
    by_cases he : ‖w‖ ≤ 1
    · rw [min_eq_right he]
      exact (min_le_right _ _).trans ((div_le_div_iff_of_pos_right hs).mpr
        (le_mul_of_one_le_left (norm_nonneg _) hmax))
    · rw [min_eq_left (le_of_not_ge he), mul_one]
      exact (min_le_left _ _).trans ((le_div_iff₀ hs).mpr (by
        rw [one_mul]
        exact hsB.trans (le_max_right _ _)))
  have hb' : max 1 B * min 1 ‖w‖ / s ≤ K * (DiskSpec.sphericalDist z c / s) := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff_of_pos_right hs).mpr
    calc
      max 1 B * min 1 ‖w‖ ≤ max 1 B * (2 * Real.arctan ‖w‖) :=
        mul_le_mul_of_nonneg_left hlower (by positivity)
      _ ≤ max 1 B * (2 * (H * DiskSpec.sphericalDist z c)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd.2 (by norm_num)) (by positivity)
      _ = K * DiskSpec.sphericalDist z c := by dsimp [K]; ring
  constructor
  · apply (div_le_iff₀ (show 0 < K by linarith)).mpr
    rw [mul_comm (min _ _) K, mul_min_of_nonneg _ _ (show 0 ≤ K by linarith), mul_one]
    exact le_min ((min_le_left _ _).trans hK) ((min_le_right _ _).trans (by
      rw [← mul_div_assoc]
      exact (div_le_div_iff_of_pos_right hs).mpr ha))
  · rw [mul_min_of_nonneg _ _ (show 0 ≤ K by linarith), mul_one]
    exact le_min ((min_le_left _ _).trans hK) (hb.trans hb')

theorem criticalMobius_uniform_coordinates : criticalMobius_uniform_coordinates_type := by
  classical
  intro d hd f
  let C := DegreeDefsSpec.criticalSet univ f.val
  have hchoice : ∀ c : C, ∃ (p : DiskSpec.S) (M : DiskSpec.S → DiskSpec.S),
      p ∈ C ∧ p ≠ c.val ∧ IsMobiusTransformation M ∧
      M c.val = sphereFinite 0 ∧ M p = sphereInfty := by
    intro c
    obtain ⟨p, hp, hpc, M, hM, h0, hinfty⟩ := exists_critical_mobius hd f c.val c.property
    exact ⟨p, M, hp, hpc, hM, h0, hinfty⟩
  choose p M hp using hchoice
  let pole := fun c : DiskSpec.S => if h : c ∈ C then p ⟨c, h⟩ else c
  let chart := fun c : DiskSpec.S => if h : c ∈ C then M ⟨c, h⟩ else id
  refine ⟨pole, chart, fun c hc => ?_, ?_⟩
  · have hc' : c ∈ C := hc
    simpa only [pole, chart, dite_eq_left hc'] using hp ⟨c, hc'⟩
  intro B hB
  have bounds (c : C) := criticalCoordinate_truncated_comparison (M c) (hp c).2.2.1
    c.val (hp c).2.2.2.1 B hB
  choose k hk using bounds
  obtain ⟨A, hA, _⟩ := rat_total_ramification hd f
  have hfin : C.Finite := A.finite_toSet.subset (fun c hc => (hA c).2 hc)
  have hrange : (Set.range k).Finite := by
    let : Finite C := hfin.to_subtype
    exact Set.finite_range k
  obtain ⟨K₀, hK₀⟩ := hrange.bddAbove
  let K := max 1 K₀
  have hK : 1 ≤ K := le_max_left _ _
  refine ⟨K, hK, ?_⟩
  intro c hc s hs hsB z hz
  have hc' : c ∈ C := hc
  simp only [chart, dite_eq_left hc'] at hz ⊢
  obtain ⟨hk₀, hk₁⟩ := hk ⟨c, hc⟩
  have hle : k ⟨c, hc⟩ ≤ K :=
    (hK₀ (mem_range_self ⟨c, hc⟩)).trans (le_max_right _ _)
  have hq' : 0 ≤ min 1 (DiskSpec.sphericalDist z c / s) := by
    obtain ⟨m, _, hm, _⟩ := sphericalMetric
    have hn : 0 ≤ DiskSpec.sphericalDist z c := (hm z c) ▸ @dist_nonneg _ m.toPseudoMetricSpace z c
    exact le_min zero_le_one (div_nonneg hn hs.le)
  obtain ⟨hlo, hhi⟩ := hk₁ s hs hsB z hz
  exact ⟨(div_le_div_of_nonneg_left hq' (by linarith) hle).trans hlo,
    hhi.trans (mul_le_mul_of_nonneg_right hle hq')⟩

open private real_deriv_log_norm radial_deriv radial_norm radial_representation
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Koebe

theorem logNorm_radial_distortion : logNorm_radial_distortion_type := by
  intro b a R hR hb hbound z hz
  by_cases hza : z = a
  · subst z
    simp [hR.ne', Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2), div_le_self
      (le_min zero_le_one (norm_nonneg _)) (by norm_num : (1 : ℝ) ≤ 16)]
  let r := ‖z - a‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hrR : r < R := by simpa [r, DiskSpec.disk, dist_eq_norm] using hz
  obtain ⟨u, hu, huz⟩ := radial_representation (sub_ne_zero.mpr hza)
  let path := fun t : ℝ => a + (t : ℂ) * u
  let F := fun t : ℝ => Real.log ‖b (path t)‖
  let A := fun t : ℝ => 4 * (Real.log R - Real.log (R - t))
  have hpath0 : path 0 = a := by simp [path]
  have hpathr : path r = z := by simp [path, r, huz]
  have hd t (ht : t ∈ Icc 0 r) :
      ∃ v, HasDerivAt F v t ∧ |v| ≤ 4 / (R - t) := by
    have htR := ht.2.trans_lt hrR
    have hnorm : ‖path t - a‖ = t := by
      simpa [path] using radial_norm hu ht.1
    have hp : path t ∈ DiskSpec.disk a R := by
      change dist (path t) a < R
      rwa [dist_eq_norm, hnorm]
    obtain ⟨hnz, hder⟩ := hbound _ hp
    have hd' : HasDerivAt (fun w : ℂ => b (a + w)) (deriv b (path t)) ((t : ℂ) * u) := by
      have hc := (hasDerivAt_id ((t : ℂ) * u)).const_add a
      have hdAt : HasDerivAt b (deriv b (path t)) (a + (t : ℂ) * u) :=
        (hb.2 _ hp).hasDerivAt
      convert hdAt.comp ((t : ℂ) * u) hc using 1 <;> simp [Function.comp_def]
    refine ⟨(deriv b (path t) * u / b (path t)).re, real_deriv_log_norm (radial_deriv hd') hnz, ?_⟩
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_div, norm_mul, hu, mul_one, ← norm_div]
    rwa [hnorm] at hder
  have hA t (ht : t ∈ Icc 0 r) : HasDerivAt A (4 / (R - t)) t := by
    have hpos := sub_pos.mpr (ht.2.trans_lt hrR)
    have h := ((Real.hasDerivAt_log hpos.ne').comp t ((hasDerivAt_id t).const_sub R))
    convert ((h.const_sub (Real.log R)).const_mul 4) using 1
    · ext x
      rfl
    · simp [div_eq_mul_inv]
  have hmono (sign : ℝ) (hsgn : |sign| = 1) :
      MonotoneOn (fun t => A t + sign * F t) (Icc 0 r) := by
    have hh t ht := (hA t ht).add ((hd t ht).choose_spec.1.const_mul sign)
    refine monotoneOn_of_deriv_nonneg (convex_Icc ..)
      (fun t ht => (hh t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hh t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht' := interior_subset ht
    change 0 ≤ deriv (A + fun y => sign * F y) t
    rw [(hh t ht').deriv]
    have h := (hd t ht').choose_spec.2
    have he : |sign * (hd t ht').choose| ≤ 4 / (R - t) := by
      simpa only [abs_mul, hsgn, one_mul] using h
    linarith [(abs_le.mp he).1]
  have hstart : (0 : ℝ) ∈ Icc 0 r := ⟨le_rfl, hr0⟩
  have hend : r ∈ Icc 0 r := ⟨hr0, le_rfl⟩
  have hlo := hmono 1 (by norm_num) hstart hend hr0
  have hhi := hmono (-1) (by norm_num) hstart hend hr0
  have hlog : |Real.log ‖b z‖ - Real.log ‖b a‖| ≤ 4 * Real.log (R / (R - r)) := by
    rw [Real.log_div hR.ne' (sub_pos.mpr hrR).ne', abs_le]
    dsimp only [A, F] at hlo hhi
    rw [hpath0, hpathr] at hlo hhi
    simp only [sub_zero, sub_self, mul_zero, zero_add, one_mul, neg_one_mul] at hlo hhi
    constructor <;> linarith
  refine ⟨hlog, fun hhalf => ?_⟩
  have hle : R / (R - r) ≤ 2 := by
    apply (div_le_iff₀ (sub_pos.mpr hrR)).mpr
    change r ≤ R / 2 at hhalf
    linarith
  have hhalf' := hlog.trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log (div_pos hR (sub_pos.mpr hrR)) hle) (by norm_num))
  refine ⟨hhalf', ?_⟩
  have hca : a ∈ DiskSpec.disk a R := mem_ball_self hR
  have ha0 := norm_pos_iff.mpr (hbound a hca).1
  have hz0 := norm_pos_iff.mpr (hbound z hz).1
  have hraw : ‖b a‖ / 16 ≤ ‖b z‖ := by
    apply (Real.log_le_log_iff (by positivity) hz0).mp
    rw [Real.log_div ha0.ne' (by norm_num : (16 : ℝ) ≠ 0), show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num,
      Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [(abs_le.mp hhalf').1]
  exact le_min ((div_le_iff₀ (by norm_num : (0 : ℝ) < 16)).mpr
    ((min_le_left _ _).trans (by norm_num))) ((div_le_div_iff_of_pos_right
      (by norm_num : (0 : ℝ) < 16)).mpr (min_le_right _ _) |>.trans hraw)

end YeChenII
