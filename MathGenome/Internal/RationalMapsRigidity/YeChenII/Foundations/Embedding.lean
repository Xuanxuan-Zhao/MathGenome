import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Embedding
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Tower
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Koebe
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch09.UnivalentLimits
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch10.TriplesCrossRatio
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch12.Reflection
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

noncomputable section

open Set Function Filter TopologicalSpace Topology
open scoped Topology UniformConvergence
open D12Complex.Mobius
open P202Specs.Topology P202.Topology.SubgroupCoverConstruction

namespace YeChenII
namespace Embedding

open DiskSpec PathSpaceSpec TowerSpec LoopSeparationSpec EmbeddingSpec
open D12Complex.UnivalentHolomorphicInverse

variable {U : Set S} {u : U}

structure Chart (u : U) where
  disk : CoordinateDisk U
  point : U
  path : Path.Homotopic.Quotient u point
  mem_disk : point ∈ disk.carrier
  coord : sheet path disk.carrier ≃ₜ Metric.ball disk.center disk.radius
  endpoint : EndpointChart disk (sheet path disk.carrier) coord

abbrev Chart.source (c : Chart u) := sheet c.path c.disk.carrier
abbrev Chart.target (c : Chart u) := Metric.ball c.disk.center c.disk.radius

theorem Chart.isOpen (c : Chart u) (hU : IsOpen U) : IsOpen c.source :=
  (YeChenII.PathSpace.sheet_chart hU c.disk c.path c.mem_disk).1

private theorem ball_domain (a : ℂ) {r : ℝ} (hr : 0 < r) :
    IsDomain (Metric.ball a r) :=
  ⟨⟨a, Metric.mem_ball_self hr⟩, Metric.isOpen_ball, Metric.isPreconnected_ball⟩

theorem Chart.domain (c : Chart u) : IsDomain c.target :=
  ball_domain _ c.disk.radius_pos

theorem Chart.at_basepoint (hU : IsOpen U) :
    ∃ c : Chart u, c.point = u ∧
      c.source = sheet (Path.Homotopic.Quotient.refl u) c.disk.carrier ∧ basepoint u ∈ c.source := by
  obtain ⟨B, hB, _, hb⟩ := YeChenII.PathSpace.disk_basis hU
  obtain ⟨V, hV, hu, _⟩ := hb.isOpen_iff.mp isOpen_univ u (mem_univ u)
  obtain ⟨D, rfl⟩ := hB hV
  let a := Path.Homotopic.Quotient.refl u
  obtain ⟨_, e, he⟩ := YeChenII.PathSpace.sheet_chart hU D a hu
  exact ⟨⟨D, u, a, hu, e, he⟩, rfl, rfl, center_mem_sheet ⊥ a hu⟩

theorem Chart.exists_mem (hU : IsOpen U) (x : Surface u) :
    ∃ c : Chart u, x ∈ c.source := by
  obtain ⟨a, ha⟩ := representatives U u (⊥ : Subgroup (Pi1 U u)) x
  obtain ⟨B, hB, _, hb⟩ := YeChenII.PathSpace.disk_basis hU
  obtain ⟨V, hV, hy, _⟩ := hb.isOpen_iff.mp isOpen_univ x.1 (mem_univ x.1)
  obtain ⟨D, rfl⟩ := hB hV
  let q := Path.Homotopic.Quotient.mk a
  obtain ⟨_, e, he⟩ := YeChenII.PathSpace.sheet_chart hU D q hy
  refine ⟨⟨D, x.1, q, hy, e, he⟩, ?_⟩
  change x ∈ SubgroupCover.sheet ⊥ q D.carrier
  exact Eq.mp (congrArg (fun w : Surface u => w ∈ SubgroupCover.sheet ⊥ q D.carrier) ha)
    (center_mem_sheet ⊥ q hy)

/-- Work in the finite coordinate after moving an omitted point to infinity. -/
private theorem plane_endpoint (T : PointedTower u) (n : ℕ) :
    ∃ (P : Surface u → ℂ) (p : S) (M : Coefficients),
      p ∉ T.domain n ∧ Regular M ∧ mobiusMap M p = sphereInfty ∧
      (∀ x, sphereFinite (P x) = mobiusMap M (T.endpoint n x).val) ∧
      (∀ x y, P x = P y ↔ T.endpoint n x = T.endpoint n y) ∧
      ∀ c : Chart u, ∃ F : ℂ → ℂ,
        Represents c.coord P F ∧ UnivalentOn c.target F := by
  obtain ⟨a, _, b, _, p, hp, hab, hap, hbp⟩ := T.omitsThree_domain n
  let M := normalizedCoefficients a b p
  have hM : Regular M := normalizedCoefficients_regular a b p hab hap hbp
  have hMi : mobiusMap M p = sphereInfty := (crossRatio_normalizes a b p hab hap hbp).2.2
  let P : Surface u → ℂ := fun x => D12Complex.finiteCoordinate (mobiusMap M (T.endpoint n x).val)
  have hfin (x : Surface u) : mobiusMap M (T.endpoint n x).val ≠ sphereInfty := by
    intro hx
    exact hp ((mobiusMap_bijective M hM).1 (hMi.trans hx.symm) ▸ (T.endpoint n x).property)
  have hP (x : Surface u) : sphereFinite (P x) = mobiusMap M (T.endpoint n x).val :=
    (D12Complex.sphere_eq_finiteCoordinate_of_ne_infty (hfin x)).symm
  have hEq (x y : Surface u) : P x = P y ↔ T.endpoint n x = T.endpoint n y := by
    constructor
    · intro h
      apply Subtype.ext
      apply (mobiusMap_bijective M hM).1
      rw [← hP, ← hP, h]
    · intro h
      simp only [P, h]
  refine ⟨P, p, M, hp, hM, hMi, hP, hEq, fun c => ?_⟩
  obtain ⟨G, hG, hGE⟩ := T.endpoint_holomorphic n c.disk c.path c.mem_disk c.coord c.endpoint
  let F := fun z => D12Complex.finiteCoordinate (mobiusMap M (G z))
  have hrep : Represents c.coord P F := by
    intro z
    exact congrArg (D12Complex.finiteCoordinate ∘ mobiusMap M) (hGE z)
  refine ⟨F, hrep, ⟨⟨Metric.isOpen_ball, ?_⟩, ?_⟩⟩
  · intro z hz
    have hMfin : mobiusMap M (G z) ≠ sphereInfty :=
      (hGE ⟨z, hz⟩).symm ▸ hfin (c.coord.symm ⟨z, hz⟩).val
    have hh := D12Complex.Reflection.planeSphereHolomorphicAt_comp
      ((mobiusMap_holomorphic M hM).2 _ trivial) (hG.2 z hz)
    exact (D12Complex.planeSphereHolomorphicAt_finite hh hMfin).differentiableAt
  · intro z hz w hw he
    have hEq' := (hEq (c.coord.symm ⟨z, hz⟩).val (c.coord.symm ⟨w, hw⟩).val).mp
      ((hrep ⟨z, hz⟩).symm.trans (he.trans (hrep ⟨w, hw⟩)))
    have he' := T.endpoint_injOn_sheet n c.disk c.path c.mem_disk
      (c.coord.symm ⟨z, hz⟩).property (c.coord.symm ⟨w, hw⟩).property hEq'
    exact congrArg Subtype.val (c.coord.symm.injective (Subtype.ext he'))

private theorem normalized_endpoint (T : PointedTower u) (c₀ : Chart u)
    (x₀ : c₀.source) (n : ℕ) :
    ∃ H : Surface u → ℂ,
      (∃ (p : S) (M : Coefficients) (A B : ℂ),
        p ∉ T.domain n ∧ Regular M ∧ mobiusMap M p = sphereInfty ∧ A ≠ 0 ∧
        ∀ x, sphereFinite ((H x - B) / A) = mobiusMap M (T.endpoint n x).val) ∧
      H x₀.val = 0 ∧
      (∃ F : ℂ → ℂ, Represents c₀.coord H F ∧ deriv F (c₀.coord x₀).val = 1) ∧
      (∀ x y, H x = H y ↔ T.endpoint n x = T.endpoint n y) ∧
      ∀ c : Chart u, ∃ F : ℂ → ℂ,
        Represents c.coord H F ∧ UnivalentOn c.target F := by
  obtain ⟨P, p, M, hp, hM, hMi, hP, hEq, hcoord⟩ := plane_endpoint T n
  obtain ⟨F₀, hrep, hF₀⟩ := hcoord c₀
  let z₀ := c₀.coord x₀
  let d := deriv F₀ z₀.val
  have hd : d ≠ 0 :=
    injective_holomorphic_deriv_ne_zero _ _ c₀.domain hF₀.1 hF₀.2 _ z₀.property
  let H := fun x => (P x - P x₀.val) / d
  have hRep (c : Chart u) (F : ℂ → ℂ) (hf : Represents c.coord P F) :
      Represents c.coord H (fun z => (F z - P x₀.val) / d) :=
    fun z => by simp only [H, hf z]
  have hEq' (x y : Complex) :
      (x - P x₀.val) / d = (y - P x₀.val) / d ↔ x = y := by
    rw [div_left_inj' hd, sub_left_inj]
  refine ⟨H, ⟨p, M, d⁻¹, -(P x₀.val / d), hp, hM, hMi, inv_ne_zero hd, fun x => ?_⟩,
    by simp [H], ⟨_, hRep c₀ F₀ hrep, ?_⟩, fun x y => (hEq' _ _).trans (hEq x y), ?_⟩
  · have he : (H x - -(P x₀.val / d)) / d⁻¹ = P x := by
      dsimp [H]
      field_simp
      ring
    rw [he, hP]
  · have hD := ((hF₀.1.2 _ z₀.property).hasDerivAt.sub_const (P x₀.val)).div_const d
    change deriv (fun z => (F₀ z - P x₀.val) / d) z₀.val = 1
    rw [hD.deriv]
    exact div_self hd
  · intro c
    obtain ⟨F, hf, hF⟩ := hcoord c
    exact ⟨_, hRep c F hf, ⟨⟨hF.1.1, fun z hz =>
      ((hF.1.2 z hz).sub_const _).div_const _⟩,
      fun z hz w hw he => hF.2 hz hw ((hEq' _ _).mp he)⟩⟩

private theorem exists_other_mem_open {V : Set ℂ} (hV : IsOpen V) {z : ℂ} (hz : z ∈ V) :
    ∃ w ∈ V, w ≠ z := by
  have hev : ∀ᶠ w in 𝓝[≠] z, w ∈ V :=
    mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hz)
  obtain ⟨w, hw⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨w, hw.1, hw.2⟩

private theorem Chart.exists_other {c : Chart u} {V : Set (Surface u)}
    (hV : IsOpen V) {x : Surface u} (hx : x ∈ c.source) (hxV : x ∈ V) :
    ∃ y ∈ c.source, y ∈ V ∧ y ≠ x := by
  let j : c.target → Surface u := Subtype.val ∘ c.coord.symm
  have hc : Continuous j := continuous_subtype_val.comp c.coord.symm.continuous
  have hOpen := (Metric.isOpen_ball : IsOpen c.target).isOpenMap_subtype_val _
    (hV.preimage hc)
  let z := c.coord ⟨x, hx⟩
  have hz : j z = x := congrArg Subtype.val (c.coord.symm_apply_apply ⟨x, hx⟩)
  obtain ⟨_, ⟨w, hw, rfl⟩, hne⟩ := exists_other_mem_open hOpen ⟨z, show j z ∈ V by rwa [hz], rfl⟩
  refine ⟨j w, (c.coord.symm w).property, hw, fun h => hne ?_⟩
  exact congrArg Subtype.val (c.coord.symm.injective (Subtype.ext (h.trans hz.symm)))

private theorem concentric_pair {a z w : ℂ} {R : ℝ} (hR : 0 < R)
    (hz : z ∈ Metric.ball a R) (hw : w ∈ Metric.ball a R) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ z ∈ Metric.ball a (ρ * R) ∧
      w ∈ Metric.ball a (ρ * R) := by
  let b := max (dist z a) (dist w a)
  have hb : b < R := max_lt (Metric.mem_ball.mp hz) (Metric.mem_ball.mp hw)
  have hb₀ : 0 ≤ b := dist_nonneg.trans (le_max_left _ _)
  have hbρ : b < ((b + R) / (2 * R)) * R := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity : 0 < 2 * R)]
    nlinarith
  refine ⟨(b + R) / (2 * R), by positivity, (div_lt_one (by positivity)).mpr (by linarith),
    Metric.mem_ball.mpr ((le_max_left _ _).trans_lt hbρ),
    Metric.mem_ball.mpr ((le_max_right _ _).trans_lt hbρ)⟩

/-- The lower secant bound recovers a derivative bound from two bounded values. -/
private theorem derivative_bound_of_two_values {F : ℕ → ℂ → ℂ} {a z w : ℂ} {R B : ℝ}
    (hR : 0 < R) (hF : ∀ n, UnivalentOn (Metric.ball a R) (F n))
    (hz : z ∈ Metric.ball a R) (hw : w ∈ Metric.ball a R) (hne : z ≠ w)
    (hBz : ∀ n, ‖F n z‖ ≤ B) (hBw : ∀ n, ‖F n w‖ ≤ B) :
    ∃ L : ℝ, ∀ n, ‖deriv (F n) w‖ ≤ L := by
  obtain ⟨ρ, hρ₀, hρ, hzρ, hwρ⟩ := concentric_pair hR hz hw
  obtain ⟨C, hC, hdist⟩ := koebeTwoPoint ρ hρ₀ hρ
  have hC₀ : 0 < C := by linarith
  have hd : 0 < ‖z - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  refine ⟨(B + B) * C / ‖z - w‖, fun n => (le_div_iff₀ hd).mpr ?_⟩
  have hl := (hdist (F n) a R hR (hF n) z (Metric.ball_subset_closedBall hzρ)
    w (Metric.ball_subset_closedBall hwρ)).2.2.1
  exact (div_le_iff₀ hC₀).mp (hl.trans ((norm_sub_le _ _).trans (add_le_add (hBz n) (hBw n))))

/-- Distortion with a bounded derivative at one point gives a common Lipschitz
constant on any concentric subdisk containing that point. -/
private theorem lipschitz_on_subdisk {F : ℕ → ℂ → ℂ} {a w : ℂ} {R ρ L : ℝ}
    (hR : 0 < R) (hρ₀ : 0 ≤ ρ) (hρ : ρ < 1)
    (hF : ∀ n, UnivalentOn (Metric.ball a R) (F n))
    (hw : w ∈ Metric.closedBall a (ρ * R)) (hL : ∀ n, ‖deriv (F n) w‖ ≤ L) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n z v, z ∈ Metric.closedBall a (ρ * R) →
      v ∈ Metric.closedBall a (ρ * R) → ‖F n z - F n v‖ ≤ K * ‖z - v‖ := by
  obtain ⟨C, hC, hdist⟩ := koebeTwoPoint ρ hρ₀ hρ
  have hC₀ : 0 ≤ C := by linarith
  have hL₀ : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  refine ⟨C * (C * L), by positivity, fun n z v hz hv => ?_⟩
  have hv' := (hdist (F n) a R hR (hF n) v hv w hw).2.1
  have hh := (hdist (F n) a R hR (hF n) z hz v hv).2.2.2
  exact hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hv'.trans (mul_le_mul_of_nonneg_left (hL n) hC₀)) hC₀)
    (norm_nonneg _))

private def LocallyBounded (H : ℕ → Surface u → ℂ) : Set (Surface u) :=
  {x | ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ n y, y ∈ V → ‖H n y‖ ≤ B}

private theorem isOpen_locallyBounded (H : ℕ → Surface u → ℂ) :
    IsOpen (LocallyBounded H) :=
  isOpen_iff_mem_nhds.mpr fun _ ⟨V, hV, B, hB⟩ =>
    mem_of_superset (interior_mem_nhds.mpr hV) fun _ hy =>
      ⟨interior V, isOpen_interior.mem_nhds hy, B, fun n y hz => hB n y (interior_subset hz)⟩

private theorem Chart.local_control (c : Chart u) (hU : IsOpen U)
    {H : ℕ → Surface u → ℂ} {F : ℕ → ℂ → ℂ}
    (hrep : ∀ n, Represents c.coord (H n) (F n)) (hF : ∀ n, UnivalentOn c.target (F n))
    (w : c.target) (B L : ℝ) (hB : ∀ n, ‖F n w.val‖ ≤ B)
    (hL : ∀ n, ‖deriv (F n) w.val‖ ≤ L) {x : Surface u} (hx : x ∈ c.source) :
    x ∈ LocallyBounded H ∧ EquicontinuousAt H x := by
  let z := c.coord ⟨x, hx⟩
  have hz : (c.coord.symm z).val = x := congrArg Subtype.val (c.coord.symm_apply_apply _)
  obtain ⟨ρ, hρ₀, hρ, hzρ, hwρ⟩ := concentric_pair c.disk.radius_pos z.property w.property
  obtain ⟨K, hK, hlip⟩ := lipschitz_on_subdisk c.disk.radius_pos hρ₀ hρ hF
    (Metric.ball_subset_closedBall hwρ) hL
  let V : Set (Surface u) := Subtype.val '' (Subtype.val ∘ c.coord) ⁻¹'
    (Metric.ball c.disk.center (ρ * c.disk.radius))
  have hV : IsOpen V := (c.isOpen hU).isOpenMap_subtype_val _ <|
    Metric.isOpen_ball.preimage (continuous_subtype_val.comp c.coord.continuous)
  have hxV : x ∈ V := ⟨⟨x, hx⟩, hzρ, rfl⟩
  constructor
  · refine ⟨V, hV.mem_nhds hxV, B + K * (2 * (ρ * c.disk.radius)), ?_⟩
    rintro n _ ⟨y, hy, rfl⟩
    let v := c.coord y
    have hv : v.val ∈ Metric.ball c.disk.center (ρ * c.disk.radius) := hy
    have hdist : ‖v.val - w.val‖ ≤ 2 * (ρ * c.disk.radius) := by
      rw [← dist_eq_norm]
      linarith [dist_triangle_right v.val w.val c.disk.center,
        Metric.mem_ball.mp hv, Metric.mem_ball.mp hwρ]
    have hval := hlip n v.val w.val (Metric.ball_subset_closedBall hv)
      (Metric.ball_subset_closedBall hwρ)
    have hh := (hrep n v).symm
    rw [c.coord.symm_apply_apply] at hh
    rw [hh]
    calc
      ‖F n v.val‖ ≤ ‖F n v.val - F n w.val‖ + ‖F n w.val‖ := norm_le_norm_sub_add _ _
      _ ≤ _ := by linarith [hval.trans (mul_le_mul_of_nonneg_left hdist hK), hB n]
  · rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    let V' : Set (Surface u) := Subtype.val '' (Subtype.val ∘ c.coord) ⁻¹'
      (Metric.ball z.val (ε / (K + 1)))
    have hV' : IsOpen V' := (c.isOpen hU).isOpenMap_subtype_val _ <|
      Metric.isOpen_ball.preimage (continuous_subtype_val.comp c.coord.continuous)
    have hxV' : x ∈ V' := ⟨⟨x, hx⟩, Metric.mem_ball_self (by positivity), rfl⟩
    filter_upwards [hV.mem_nhds hxV, hV'.mem_nhds hxV'] with y hy hy' n
    obtain ⟨v, hv, rfl⟩ := hy
    obtain ⟨v', hv', hvv⟩ := hy'
    have he : v' = v := Subtype.ext hvv
    subst v'
    have hd : ‖z.val - (c.coord v).val‖ < ε / (K + 1) := by
      rw [← dist_eq_norm, dist_comm]
      exact Metric.mem_ball.mp hv'
    have hc := hlip n z.val (c.coord v).val (Metric.ball_subset_closedBall hzρ)
      (Metric.ball_subset_closedBall hv)
    rw [dist_eq_norm, ← hz, ← hrep n z]
    have hh := hrep n (c.coord v)
    rw [c.coord.symm_apply_apply] at hh
    rw [← hh]
    apply hc.trans_lt
    have heps := (lt_div_iff₀ (by positivity : 0 < K + 1)).mp hd
    nlinarith [norm_nonneg (z.val - (c.coord v).val)]

private theorem chart_propagates (hU : IsOpen U) (c : Chart u)
    {H : ℕ → Surface u → ℂ} {F : ℕ → ℂ → ℂ}
    (hrep : ∀ n, Represents c.coord (H n) (F n)) (hF : ∀ n, UnivalentOn c.target (F n))
    (hMeet : (c.source ∩ LocallyBounded H).Nonempty) :
    ∀ x ∈ c.source, x ∈ LocallyBounded H ∧ EquicontinuousAt H x := by
  obtain ⟨x, hx, V, hV, B, hB⟩ := hMeet
  obtain ⟨O, hOV, hO, hxO⟩ := mem_nhds_iff.mp hV
  obtain ⟨y, hy, hyO, hyx⟩ := c.exists_other hO hx hxO
  let z := c.coord ⟨y, hy⟩
  let w := c.coord ⟨x, hx⟩
  have hBounds (v : c.source) (hv : v.val ∈ O) : ∀ n, ‖F n (c.coord v).val‖ ≤ B := by
    intro n
    have hh := hrep n (c.coord v)
    rw [c.coord.symm_apply_apply] at hh
    rw [hh]
    exact hB n _ (hOV hv)
  have hne : z.val ≠ w.val := fun h =>
    hyx (congrArg Subtype.val (c.coord.injective (Subtype.ext h)))
  obtain ⟨L, hL⟩ := derivative_bound_of_two_values c.disk.radius_pos hF z.property w.property
    hne (hBounds ⟨y, hy⟩ hyO) (hBounds ⟨x, hx⟩ hxO)
  exact fun t ht => c.local_control hU hrep hF w B L (hBounds ⟨x, hx⟩ hxO) hL ht

private theorem globally_controlled [PreconnectedSpace (Surface u)] (hU : IsOpen U)
    {H : ℕ → Surface u → ℂ}
    {F : Chart u → ℕ → ℂ → ℂ}
    (hrep : ∀ c n, Represents c.coord (H n) (F c n))
    (hF : ∀ c n, UnivalentOn c.target (F c n))
    (hbase : (LocallyBounded H).Nonempty) :
    (∀ x, ∃ B : ℝ, ∀ n, ‖H n x‖ ≤ B) ∧ Equicontinuous H := by
  have hprop (c : Chart u) := chart_propagates hU c (hrep c) (hF c)
  have hclosed : IsClosed (LocallyBounded H) := by
    apply isOpen_compl_iff.mp
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    obtain ⟨c, hxc⟩ := Chart.exists_mem hU x
    refine mem_of_superset ((c.isOpen hU).mem_nhds hxc) fun y hy hy' => ?_
    exact hx (hprop c ⟨y, hy, hy'⟩ x hxc).1
  have he := IsClopen.eq_univ ⟨hclosed, isOpen_locallyBounded H⟩ hbase
  have hAll (x : Surface u) : x ∈ LocallyBounded H := he ▸ mem_univ x
  refine ⟨fun x => ?_, fun x => ?_⟩
  · obtain ⟨V, hV, B, hB⟩ := hAll x
    exact ⟨B, fun n => hB n x (mem_of_mem_nhds hV)⟩
  · obtain ⟨c, hxc⟩ := Chart.exists_mem hU x
    exact (hprop c ⟨x, hxc, hAll x⟩ x hxc).2

private theorem surface_locallyCompact (hU : IsOpen U) : LocallyCompactSpace (Surface u) := by
  refine ⟨fun x V hV => ?_⟩
  obtain ⟨c, hx⟩ := Chart.exists_mem hU x
  let : LocallyCompactSpace c.target :=
    (Metric.isOpen_ball : IsOpen c.target).locallyCompactSpace
  let : LocallyCompactSpace c.source := c.coord.isOpenEmbedding.locallyCompactSpace
  let x' : c.source := ⟨x, hx⟩
  have hopen := (c.isOpen hU).isOpenEmbedding_subtypeVal
  obtain ⟨K, hKn, hKV, hK⟩ := local_compact_nhds
    (hopen.continuous.continuousAt (x := x') hV)
  refine ⟨Subtype.val '' K, ?_, image_subset_iff.mpr hKV, hK.image hopen.continuous⟩
  rw [← hopen.map_nhds_eq x']
  exact image_mem_map hKn

private theorem extract_limit {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [T2Space X] {H : ℕ → X → ℂ}
    (hpoint : ∀ x, ∃ B : ℝ, ∀ n, ‖H n x‖ ≤ B) (heq : Equicontinuous H) :
    ∃ (h : C(X, ℂ)) (s : ℕ → ℕ), StrictMono s ∧
      TendstoLocallyUniformly (H ∘ s) h atTop := by
  let F : ℕ → C(X, ℂ) := fun n => ⟨H n, heq.continuous n⟩
  let j := (ContinuousMap.toUniformOnFunIsCompact :
    C(X, ℂ) → X →ᵤ[{K : Set X | IsCompact K}] ℂ)
  let : T2Space (X →ᵤ[{K : Set X | IsCompact K}] ℂ) :=
    UniformOnFun.t2Space_of_covering (eq_univ_iff_forall.mpr fun x =>
      mem_sUnion_of_mem (mem_singleton x) isCompact_singleton)
  have hj : IsUniformEmbedding j := ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact
  have hclosed : IsClosedEmbedding j :=
    ⟨hj.isEmbedding, ((completeSpace_iff_isComplete_range hj.isUniformInducing).mp
      (inferInstance : CompleteSpace C(X, ℂ))).isClosed⟩
  have heq' : Equicontinuous (ContinuousMap.toFun ∘ ((↑) : range F → C(X, ℂ))) := by
    rw [equicontinuous_iff_range]
    have hEq : range (ContinuousMap.toFun ∘ ((↑) : range F → C(X, ℂ))) = range H := by
      rw [range_comp, Subtype.range_coe, ← range_comp]
      rfl
    rw [hEq]
    exact equicontinuous_iff_range.mp heq
  have hcompact : IsCompact (closure (range F)) := by
    apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (F := ContinuousMap.toFun)
      (𝔖 := {K : Set X | IsCompact K}) (fun _ hK => hK) hclosed
    · exact fun K _ => heq'.equicontinuousOn K
    · intro _ _ x _
      obtain ⟨B, hB⟩ := hpoint x
      refine ⟨Metric.closedBall 0 B, isCompact_closedBall _ _, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact mem_closedBall_zero_iff.mpr (hB n)
  obtain ⟨h, _, s, hs, hlim⟩ := hcompact.isSeqCompact (fun n => subset_closure (mem_range_self n))
  exact ⟨h, s, hs, ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hlim⟩

private def Chart.representative (c : Chart u) (h : Surface u → ℂ) (z : ℂ) : ℂ := by
  classical
  exact if hz : z ∈ c.target then h (c.coord.symm ⟨z, hz⟩).val else 0

private theorem Chart.represents_representative (c : Chart u) (h : Surface u → ℂ) :
    Represents c.coord h (c.representative h) :=
  fun z => dite_eq_left z.property

private theorem Chart.convergence (c : Chart u) {H : ℕ → Surface u → ℂ}
    {F : ℕ → ℂ → ℂ} {s : ℕ → ℕ} {h : Surface u → ℂ}
    (hF : ∀ n, Represents c.coord (H n) (F n))
    (hlim : TendstoLocallyUniformly (H ∘ s) h atTop) :
    TendstoLocallyUniformlyOn (F ∘ s) (c.representative h) atTop c.target := by
  have he := hlim.comp (Subtype.val ∘ c.coord.symm)
    (continuous_subtype_val.comp c.coord.symm.continuous)
  apply tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe.mpr
  convert he using 1
  · exact funext fun n => funext fun z => hF (s n) z
  · exact funext (c.represents_representative h)

private theorem Chart.holomorphic_limit (c : Chart u) {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ n, UnivalentOn c.target (F n))
    (hlim : TendstoLocallyUniformlyOn F f atTop c.target) : HolomorphicOn c.target f :=
  ⟨Metric.isOpen_ball, fun z hz =>
    (hlim.differentiableOn (Eventually.of_forall fun n =>
      fun v hv => ((hF n).1.2 v hv).differentiableWithinAt) Metric.isOpen_ball z hz).differentiableAt
      (Metric.isOpen_ball.mem_nhds hz)⟩

private theorem Chart.inj_or_const (c : Chart u) {F : ℕ → ℂ → ℂ} {h : Surface u → ℂ}
    (hF : ∀ n, UnivalentOn c.target (F n))
    (hlim : TendstoLocallyUniformlyOn F (c.representative h) atTop c.target) :
    InjOn h c.source ∨ ∃ a : ℂ, EqOn h (fun _ => a) c.source := by
  rcases D12Complex.UnivalentLimits.injective_or_constant _ _ _ c.domain
    (fun n => (hF n).1) (c.holomorphic_limit hF hlim)
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball).mp hlim)
    (fun n => (hF n).2) with hi | ⟨a, ha⟩
  · left
    intro x hx y hy he
    let z := c.coord ⟨x, hx⟩
    let w := c.coord ⟨y, hy⟩
    have hr (v : c.source) : c.representative h (c.coord v).val = h v.val := by
      simpa only [c.coord.symm_apply_apply] using c.represents_representative h (c.coord v)
    have hzw : z.val = w.val := hi z.property w.property
      ((hr ⟨x, hx⟩).trans (he.trans (hr ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (c.coord.injective (Subtype.ext hzw))
  · right
    refine ⟨a, fun x hx => ?_⟩
    let z := c.coord ⟨x, hx⟩
    have hh := c.represents_representative h z
    rw [show (c.coord.symm z).val = x from congrArg Subtype.val (c.coord.symm_apply_apply _)] at hh
    exact hh.symm.trans (ha z.property)

private theorem all_charts_injective [PreconnectedSpace (Surface u)] (hU : IsOpen U)
    {h : Surface u → ℂ} (hlocal : ∀ c : Chart u,
      InjOn h c.source ∨ ∃ a : ℂ, EqOn h (fun _ => a) c.source)
    (c₀ : Chart u) (x₀ : c₀.source) (hn : deriv (c₀.representative h) (c₀.coord x₀).val ≠ 0) :
    ∀ c : Chart u, InjOn h c.source := by
  let L : Set (Surface u) :=
    {x | ∃ V : Set (Surface u), IsOpen V ∧ x ∈ V ∧ ∃ a : ℂ, EqOn h (fun _ => a) V}
  have hLopen : IsOpen L := isOpen_iff_mem_nhds.mpr fun _ ⟨V, hV, hxV, a, ha⟩ =>
    mem_of_superset (hV.mem_nhds hxV) fun _ hy => ⟨V, hV, hy, a, ha⟩
  have havoid (c : Chart u) (hi : InjOn h c.source) : Disjoint c.source L := by
    rw [disjoint_left]
    rintro x hx ⟨V, hV, hxV, a, ha⟩
    obtain ⟨y, hy, hyV, hyx⟩ := c.exists_other hV hx hxV
    exact hyx (hi hy hx ((ha hyV).trans (ha hxV).symm))
  have hLclosed : IsClosed L := by
    refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun x hx => ?_)
    obtain ⟨c, hxc⟩ := Chart.exists_mem hU x
    rcases hlocal c with hi | ⟨a, ha⟩
    · exact mem_of_superset ((c.isOpen hU).mem_nhds hxc) (disjoint_left.mp (havoid c hi))
    · exact (hx ⟨c.source, c.isOpen hU, hxc, a, ha⟩).elim
  have hi₀ : InjOn h c₀.source := (hlocal c₀).resolve_right fun ⟨a, ha⟩ => by
    apply hn
    have he : c₀.representative h =ᶠ[𝓝 (c₀.coord x₀).val] fun _ => a := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (c₀.coord x₀).property] with z hz
      exact (c₀.represents_representative h ⟨z, hz⟩).trans (ha (c₀.coord.symm ⟨z, hz⟩).property)
    simpa only [deriv_const] using he.deriv_eq
  have hLempty : L = ∅ := (isClopen_iff.mp ⟨hLclosed, hLopen⟩).resolve_right fun he =>
    disjoint_left.mp (havoid c₀ hi₀) x₀.property (he ▸ mem_univ x₀.val)
  intro c
  exact (hlocal c).resolve_right fun ⟨a, ha⟩ =>
    have hmem : (c.coord.symm ⟨c.disk.center, Metric.mem_ball_self c.disk.radius_pos⟩).val ∈ L :=
      ⟨c.source, c.isOpen hU, Subtype.property _, a, ha⟩
    by simp only [hLempty, mem_empty_iff_false] at hmem

private theorem globally_injective (hU : IsOpen U) (T : PointedTower u)
    {H : ℕ → Surface u → ℂ} {F : Chart u → ℕ → ℂ → ℂ}
    {h : Surface u → ℂ} {s : ℕ → ℕ} (hs : StrictMono s)
    (heq : ∀ n x y, H n x = H n y ↔ T.endpoint n x = T.endpoint n y)
    (hrep : ∀ c n, Represents c.coord (H n) (F c n))
    (hF : ∀ c n, UnivalentOn c.target (F c n))
    (hlim : TendstoLocallyUniformly (H ∘ s) h atTop)
    (hloc : ∀ c : Chart u, InjOn h c.source) : Injective h := by
  intro x y hxy
  by_contra hne
  obtain ⟨D, E, v, w, a, b, N, hv, hw, hx, hy, hsep⟩ := T.endpoint_separates x y hne
  obtain ⟨_, e, he⟩ := YeChenII.PathSpace.sheet_chart hU E b hw
  let c : Chart u := ⟨E, w, b, hw, e, he⟩
  let f := c.representative h
  let G : ℕ → ℂ → ℂ := fun n z => F c (s (n + N)) z - H (s (n + N)) x
  let g : ℂ → ℂ := fun z => f z - h x
  have hlimF := c.convergence (hrep c) hlim
  have htail : TendstoLocallyUniformlyOn (fun n => F c (s (n + N))) f atTop c.target := by
    intro V hV z hz
    obtain ⟨W, hW, hEv⟩ := hlimF V hV z hz
    exact ⟨W, hW, (tendsto_add_atTop_nat N).eventually hEv⟩
  have hlimx := hlim.tendstoLocallyUniformlyOn.tendsto_at (mem_univ x)
  have hconst : TendstoLocallyUniformlyOn (fun n (_ : ℂ) => H (s (n + N)) x)
      (fun _ => h x) atTop c.target :=
    (hlimx.comp (tendsto_add_atTop_nat N)).tendstoUniformlyOn_const _ |>.tendstoLocallyUniformlyOn
  have hG : ∀ n, HolomorphicOn c.target (G n) := fun n =>
    ⟨Metric.isOpen_ball, fun z hz => ((hF c (s (n + N))).1.2 z hz).sub_const _⟩
  have hg : HolomorphicOn c.target g :=
    ⟨Metric.isOpen_ball, fun z hz =>
      ((c.holomorphic_limit (fun n => hF c (s n)) hlimF).2 z hz).sub_const _⟩
  have hnz : ∀ n z, z ∈ c.target → G n z ≠ 0 := by
    intro n z hz hzero
    have hn : N ≤ s (n + N) := (Nat.le_add_left N n).trans (hs.id_le (n + N))
    have hz' := hrep c (s (n + N)) ⟨z, hz⟩
    have heq' := (heq (s (n + N)) (c.coord.symm ⟨z, hz⟩).val x).mp
      (hz'.symm.trans (sub_eq_zero.mp hzero))
    exact disjoint_left.mp (hsep _ hn) (mem_image_of_mem _ hx)
      ⟨(c.coord.symm ⟨z, hz⟩).val, (c.coord.symm ⟨z, hz⟩).property, heq'⟩
  rcases D12Complex.Hurwitz.zero_free_or_identically_zero _ G g c.domain hG hg
      (htail.sub hconst) hnz with hzero | hzero
  · let z := c.coord ⟨y, hy⟩
    apply hzero z.val z.property
    have hf := c.represents_representative h z
    rw [show (c.coord.symm z).val = y from congrArg Subtype.val (c.coord.symm_apply_apply _)] at hf
    exact sub_eq_zero.mpr (hf.trans hxy.symm)
  · obtain ⟨y', hy', _, hne'⟩ := c.exists_other isOpen_univ hy (mem_univ y)
    have hc (v : c.source) : h v.val = h x := by
      have hz := c.represents_representative h (c.coord v)
      rw [c.coord.symm_apply_apply] at hz
      exact hz.symm.trans (sub_eq_zero.mp (hzero (c.coord v).property))
    exact hne' (hloc c hy' hy ((hc ⟨y', hy'⟩).trans (hc ⟨y, hy⟩).symm))

private theorem limit_openMap (hU : IsOpen U)
    {h : Surface u → ℂ} (hh : ∀ c : Chart u, UnivalentOn c.target (c.representative h)) :
    IsOpenMap h := by
  intro V hV
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨c, hxc⟩ := Chart.exists_mem hU x
  let j : c.target → Surface u := Subtype.val ∘ c.coord.symm
  let W : Set ℂ := Subtype.val '' j ⁻¹' V
  have hW : IsOpen W := (Metric.isOpen_ball : IsOpen c.target).isOpenMap_subtype_val _
    (hV.preimage (continuous_subtype_val.comp c.coord.symm.continuous))
  have hsub : W ⊆ c.target := fun _ ⟨z, _, hz⟩ => hz ▸ z.property
  have him := D12Complex.OpenMapping.image_open_of_nonconstant _ _ c.domain (hh c).1
    (not_constant_on_domain c.domain (hh c).1 (hh c).2) W hW hsub
  have hWV : c.representative h '' W ⊆ h '' V := by
    rintro _ ⟨z, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨j v, hv, (c.represents_representative h v).symm⟩
  refine mem_of_superset (him.mem_nhds ?_) hWV
  let z := c.coord ⟨x, hxc⟩
  have hz : j z = x := congrArg Subtype.val (c.coord.symm_apply_apply _)
  exact ⟨z.val, ⟨z, by rwa [show z ∈ j ⁻¹' V ↔ j z ∈ V from Iff.rfl, hz], rfl⟩,
    (c.represents_representative h z).trans (congrArg h hz)⟩

end Embedding

open YeChenII.Embedding DiskSpec PathSpaceSpec TowerSpec LoopSeparationSpec EmbeddingSpec
  D12Complex.UnivalentHolomorphicInverse in
theorem embedding : embedding_type := by
  classical
  intro U hU hC hO u T
  have hO' : ∃ a b c : S, a ∉ U ∧ b ∉ U ∧ c ∉ U ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    obtain ⟨a, ha, b, hb, c, hc, hne⟩ := hO
    exact ⟨a, b, c, ha, hb, hc, hne⟩
  obtain ⟨_, hT2, hPath, hSC, _, _, _, _, _, _, _, hCount, hBasis⟩ :=
    YeChenII.PathSpace.surface hU hC hO' u
  let : T2Space (Surface u) := hT2
  let : PathConnectedSpace (Surface u) := hPath
  let : SimplyConnectedSpace (Surface u) := hSC
  let : SecondCountableTopology (Surface u) := hBasis.secondCountableTopology hCount
  let : LocallyCompactSpace (Surface u) := surface_locallyCompact hU
  obtain ⟨c₀, hu, hSheet, h₀⟩ : ∃ c : Chart u, c.point = u ∧
      c.source = sheet (Path.Homotopic.Quotient.refl u) c.disk.carrier ∧ basepoint u ∈ c.source :=
    Chart.at_basepoint hU
  let x₀ : c₀.source := ⟨basepoint u, h₀⟩
  let z₀ := c₀.coord x₀
  choose H hMob hZero hNorm hEq hCoord using normalized_endpoint T c₀ x₀
  choose F hRep hF using fun (c : Chart u) (n : ℕ) => hCoord n c
  have hRep₀ (n : ℕ) : F c₀ n z₀.val = 0 := by
    have h := hRep c₀ n z₀
    rw [c₀.coord.symm_apply_apply] at h
    exact h.trans (hZero n)
  have hDeriv (n : ℕ) : deriv (F c₀ n) z₀.val = 1 := by
    obtain ⟨G, hG, hD⟩ := hNorm n
    have hev : F c₀ n =ᶠ[𝓝 z₀.val] G := by
      filter_upwards [Metric.isOpen_ball.mem_nhds z₀.property] with z hz
      exact (hRep c₀ n ⟨z, hz⟩).trans (hG ⟨z, hz⟩).symm
    exact hev.deriv_eq.trans hD
  have hbase : (LocallyBounded H).Nonempty := by
    refine ⟨x₀.val, (c₀.local_control hU (hRep c₀) (hF c₀) z₀ 0 1
      (fun n => by simp only [hRep₀, norm_zero, le_refl])
      (fun n => by simp only [hDeriv, norm_one, le_refl]) x₀.property).1⟩
  obtain ⟨hBounds, hEqui⟩ := globally_controlled hU hRep hF hbase
  obtain ⟨f, s, hs, hlim⟩ := extract_limit hBounds hEqui
  have hConv (c : Chart u) := c.convergence (hRep c) hlim
  have hHol (c : Chart u) := c.holomorphic_limit (fun n => hF c (s n)) (hConv c)
  have hD : deriv (c₀.representative f) z₀.val = 1 := by
    have ht := ((hConv c₀).deriv (Eventually.of_forall fun n =>
      fun z hz => ((hF c₀ (s n)).1.2 z hz).differentiableWithinAt)
      Metric.isOpen_ball).tendsto_at z₀.property
    have ht' : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop
        (𝓝 (deriv (c₀.representative f) z₀.val)) := by simpa only [comp_apply, hDeriv] using ht
    exact tendsto_nhds_unique ht' tendsto_const_nhds
  have hLocInj := all_charts_injective hU
    (fun c => c.inj_or_const (fun n => hF c (s n)) (hConv c)) c₀ x₀
    (hD.trans_ne one_ne_zero)
  have hUlimit (c : Chart u) : UnivalentOn c.target (c.representative f) := by
    refine ⟨hHol c, fun z hz w hw he => ?_⟩
    have he' := (c.represents_representative f ⟨z, hz⟩).symm.trans
      (he.trans (c.represents_representative f ⟨w, hw⟩))
    exact congrArg Subtype.val (c.coord.symm.injective (Subtype.ext
      (hLocInj c (c.coord.symm ⟨z, hz⟩).property (c.coord.symm ⟨w, hw⟩).property he')))
  have hi := globally_injective hU T hs hEq hRep hF hlim hLocInj
  have ho := limit_openMap hU hUlimit
  have hemb : IsOpenEmbedding (f : Surface u → ℂ) :=
    isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr ⟨f.continuous, hi, ho⟩
  let e := hemb.isEmbedding.toHomeomorph
  have hdom : IsDomain (range f) := ⟨⟨f x₀.val, mem_range_self _⟩,
    hemb.isOpen_range, isPreconnected_range f.continuous⟩
  have hsc : IsSimplyConnected (range f) := e.toHomotopyEquiv.simplyConnectedSpace_iff.mp hSC
  have hf₀ : f (basepoint u) = 0 := by
    have ht := hlim.tendstoLocallyUniformlyOn.tendsto_at (mem_univ (basepoint u))
    have hc : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 (f (basepoint u))) := by
      simpa only [comp_apply, show ∀ n, H n (basepoint u) = 0 from hZero] using ht
    exact tendsto_nhds_unique hc tendsto_const_nhds
  have hu₀ : u ∈ c₀.disk.carrier :=
    (congrArg (fun v : U => v ∈ c₀.disk.carrier) hu).mp c₀.mem_disk
  refine ⟨c₀.disk, c₀.source, c₀.coord, x₀, H, s, range f, e, ⟨_, hu₀, hSheet⟩,
    c₀.endpoint, rfl, hMob, fun n => ⟨hZero n, hNorm n⟩, hs, hdom, hsc, hf₀,
    ⟨_, c₀.represents_representative f, hD⟩, ?_⟩
  intro y D a ha chart hchart
  let c : Chart u := ⟨D, y, a, ha, chart, hchart⟩
  obtain ⟨g, hg, _⟩ := injective_holomorphic_inverse _ _ c.domain (hUlimit c).1 (hUlimit c).2
  exact ⟨F c, c.representative f, g, fun n => ⟨hRep c n, hF c n⟩,
    c.represents_representative f, hUlimit c,
    fun z hz => (hg.2.1.2 z hz).differentiableWithinAt, hg.2.2.2.2.1, hConv c⟩

end YeChenII
