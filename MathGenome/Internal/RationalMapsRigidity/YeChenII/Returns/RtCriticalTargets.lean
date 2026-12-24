import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtCriticalTargets
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.Lag
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Maps
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Proper
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Koebe
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Filter Function Metric Topology
open scoped Topology

namespace YeChenII

open GermSpec (Holomorphic degree criticalPoints Model chart coordinateMap)
open private holomorphic_id coordinate_degree_id identity_of_germ analytic_germ from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

private theorem iterateHolomorphic {d : ℕ} (f : Rat d) (k : ℕ) :
    Holomorphic (M := .sphere) (N := .sphere) univ (f.val^[k]) := by
  obtain ⟨g, hg⟩ := rat_iterate f k
  change g.val = f.val^[k] at hg
  rw [← hg]
  exact rat_holomorphic g

private theorem iterateComponentwiseNonconstant {d : ℕ} (f : Rat d) (k : ℕ) :
    GermSpec.ComponentwiseNonconstant (univ : Set DiskSpec.S) (f.val^[k]) := by
  obtain ⟨g, hg⟩ := rat_iterate f k
  change g.val = f.val^[k] at hg
  rw [← hg]
  apply Proper.sphere_componentwiseNonconstant
  by_contra! h
  exact rat_nonconstant g ⟨g.val DiskSpec.sphereInfty, funext fun x => h x DiskSpec.sphereInfty⟩

-- The local-degree chain rule locates a critical point along the orbit.
private theorem criticalIterateImage {d : ℕ} (f : Rat d) (k : ℕ) (x : DiskSpec.S)
    (hx : x ∈ criticalPoints (M := .sphere) (N := .sphere) univ (f.val^[k])) :
    ∃ c ∈ DegreeDefsSpec.criticalSet univ f.val, ∃ t : ℕ,
      1 ≤ t ∧ t ≤ k ∧ (f.val^[t]) c = (f.val^[k]) x := by
  induction k generalizing x with
  | zero =>
    have hid : degree (M := .sphere) (N := .sphere) id x = 1 := by
      rw [← Germs.degree_in_charts (GermSpec.chosenChart .sphere x)
        (GermSpec.chosenChart .sphere x) (holomorphic_id (M := .sphere)) (mem_univ x)
        (Germs.chart_valid .sphere x) (Germs.chart_valid .sphere x)]
      exact coordinate_degree_id (Germs.chart_valid .sphere x) (Germs.chart_valid .sphere x)
    have hx' : 1 < degree (M := .sphere) (N := .sphere) id x := hx.2
    omega
  | succ k ih =>
    rw [iterate_succ] at hx ⊢
    have hd := Germs.degree_comp (M := .sphere) (N := .sphere) (P := .sphere)
      (U := univ) (V := univ) (f := f.val) (g := f.val^[k]) (x := x)
      (rat_holomorphic f) (iterateHolomorphic f k)
      (mapsTo_univ _ _) (by simpa using iterateComponentwiseNonconstant f 1)
      (iterateComponentwiseNonconstant f k) (mem_univ x)
    have hx' := hx.2
    rw [hd] at hx'
    by_cases hc : 1 < degree (M := .sphere) (N := .sphere) f.val x
    · exact ⟨x, ⟨mem_univ _, hc⟩, k + 1, by omega, le_rfl, iterate_succ_apply _ _ _⟩
    · have hz : 1 < degree (M := .sphere) (N := .sphere) (f.val^[k]) (f.val x) := by
        by_contra! hz
        exact (not_lt_of_ge (show _ ≤ 1 from (Nat.mul_le_mul (by omega : degree (M := .sphere) (N := .sphere) f.val x ≤ 1) hz))) hx'
      obtain ⟨c, hc, t, ht, htk, he⟩ := ih (f.val x) ⟨mem_univ _, hz⟩
      exact ⟨c, hc, t, ht, htk.trans (Nat.le_succ k), he⟩

-- A branch over an avoided disk stays finite because every listed image of infinity
-- also misses the disk.
private theorem inverseOnSphereDisk {d : ℕ} (f : Rat d) {V : Set DiskSpec.S}
    (hV : IsOpen V) (hVc : IsSimplyConnected V)
    (hinfty : DiskSpec.sphereInfty ∈ DegreeDefsSpec.criticalSet univ f.val)
    {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N)
    (havoid : ∀ c ∈ DegreeDefsSpec.criticalSet univ f.val,
      ∀ t : ℕ, 1 ≤ t → t ≤ N → (f.val^[t]) c ∉ V)
    {x : DiskSpec.S} (hx : (f.val^[k]) x ∈ V) :
    ∃ g : DiskSpec.S → DiskSpec.S, g ((f.val^[k]) x) = x ∧ Holomorphic (M := .sphere) (N := .sphere) V g ∧
      RightInvOn g (f.val^[k]) V ∧ (∀ z ∈ V, g z ≠ DiskSpec.sphereInfty) ∧
      (∀ᶠ w in 𝓝 x, g ((f.val^[k]) w) = w) := by
  have hhol := iterateHolomorphic f k
  have hsub : V ⊆ univ \ ProperSpec.CriticalValues (M := .sphere) (N := .sphere)
      univ (f.val^[k]) := by
    intro z hz
    refine ⟨mem_univ _, ?_⟩
    rintro ⟨w, hw, rfl⟩
    obtain ⟨c, hc, t, ht, htk, he⟩ := criticalIterateImage f k w hw
    exact havoid c hc t ht (htk.trans hkN) (he ▸ hz)
  obtain ⟨W, g, hW, _, hpoint, hg, hmaps, _, hl, hr⟩ :=
    Proper.pointed_inverse hhol (iterateComponentwiseNonconstant f k)
      isOpen_univ isConnected_univ (Proper.sphere_proper hhol) hV hVc hsub (mem_univ x) hx
  refine ⟨g, hpoint, hg, hr, ?_, ?_⟩
  · intro z hz he
    apply havoid _ hinfty k hk hkN
    rwa [← he, hr hz]
  · have hxW : x ∈ W := hpoint ▸ hmaps hx
    exact (show ∀ᶠ w in 𝓝 x, w ∈ W from hW.mem_nhds hxW).mono fun w hw => hl hw

private theorem expNegBound {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖Complex.exp (-z)‖ ≤ Real.exp R := by
  rw [Complex.norm_exp, Complex.neg_re]
  exact Real.exp_le_exp.mpr ((neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hz))

private theorem expLowerBound {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) :
    Real.exp (-R) ≤ ‖Complex.exp (-z)‖ := by
  rw [Complex.norm_exp, Complex.neg_re]
  exact Real.exp_le_exp.mpr (neg_le_neg ((Complex.re_le_norm _).trans hz))

-- The quadratic Taylor bound controls the one-step error uniformly on a bounded orbit.
private theorem exponentialDrift {R ε δ : ℝ} {v z w : ℂ}
    (hε : 0 < ε) (hδ : δ ≤ 1) (hv : ‖v‖ = 1) (hz : ‖z‖ ≤ R)
    (hfit : ‖w - z - (ε : ℂ) * v * Complex.exp z‖ ≤ δ * ε)
    (hsmall : (Real.exp R + 1) * ε ≤ 1) :
    ‖Complex.exp (-w) - Complex.exp (-z) + (ε : ℂ) * v‖ ≤
      Real.exp R * (((Real.exp R + 1) * ε) ^ 2 + δ * ε) := by
  have hz' : ‖Complex.exp z‖ ≤ Real.exp R := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hz)
  have hn : ‖w - z‖ ≤ (Real.exp R + 1) * ε := by
    calc
      ‖w - z‖ = ‖w - z - (ε : ℂ) * v * Complex.exp z +
          (ε : ℂ) * v * Complex.exp z‖ := by congr 1; ring
      _ ≤ ‖w - z - (ε : ℂ) * v * Complex.exp z‖ +
          ‖(ε : ℂ) * v * Complex.exp z‖ := norm_add_le _ _
      _ ≤ (Real.exp R + 1) * ε := by
        rw [norm_mul, norm_mul, hv, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
        nlinarith [mul_le_mul_of_nonneg_right hδ hε.le, mul_le_mul_of_nonneg_left hz' hε.le]
  have hexp : Complex.exp (-z) * Complex.exp z = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have heq : Complex.exp (-w) - Complex.exp (-z) + (ε : ℂ) * v =
      Complex.exp (-z) * ((Complex.exp (-(w - z)) - 1 - (-(w - z))) -
        (w - z - (ε : ℂ) * v * Complex.exp z)) := by
    calc
      _ = Complex.exp (-z) * Complex.exp (-(w - z)) - Complex.exp (-z) +
          (ε : ℂ) * v * (Complex.exp (-z) * Complex.exp z) := by
        rw [hexp, mul_one, ← Complex.exp_add]
        congr 2
        ring
      _ = _ := by ring
  have herr := Complex.norm_exp_sub_one_sub_id_le
    (x := -(w - z)) (by simpa only [norm_neg] using hn.trans hsmall)
  rw [norm_neg] at herr
  rw [heq, norm_mul]
  exact mul_le_mul (expNegBound hz)
    ((norm_sub_le _ _).trans (add_le_add
      (herr.trans (pow_le_pow_left₀ (norm_nonneg _) hn 2)) hfit))
    (norm_nonneg _) (Real.exp_pos _).le

private theorem backwardOrbitDrift {L : ℕ} {ε η : ℝ} {v : ℂ} (z : ℕ → ℂ)
    (hstep : ∀ k < L,
      ‖Complex.exp (-z k) - Complex.exp (-z (k + 1)) + (ε : ℂ) * v‖ ≤ η * ε) :
    ‖Complex.exp (-z L) - (Complex.exp (-z 0) + ((L : ℝ) * ε : ℂ) * v)‖ ≤
      L * (η * ε) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hprev := ih (fun k hk => hstep k (Nat.lt_succ_of_lt hk))
    have hlast := hstep L (Nat.lt_succ_self L)
    have heq : Complex.exp (-z (L + 1)) -
        (Complex.exp (-z 0) + ((((L + 1 : ℕ) : ℝ) * ε : ℝ) : ℂ) * v) =
        (Complex.exp (-z L) - (Complex.exp (-z 0) + (((L : ℝ) * ε : ℝ) : ℂ) * v)) -
          (Complex.exp (-z L) - Complex.exp (-z (L + 1)) + (ε : ℂ) * v) := by
      push_cast
      ring
    simp only [Complex.ofReal_mul] at heq
    rw [heq]
    calc
      _ ≤ (L : ℝ) * (η * ε) + η * ε := (norm_sub_le _ _).trans (add_le_add hprev hlast)
      _ = (↑(L + 1 : ℕ) : ℝ) * (η * ε) := by push_cast; ring

private theorem targetCenterExp (v : ℂ) (hv : ‖v‖ = 1) (j : ℤ) :
    Complex.exp (-(Complex.I * (((2 * (j : ℝ) + 1) * Real.pi - v.arg : ℝ) : ℂ))) =
      -v := by
  have hv' : Complex.exp ((v.arg : ℂ) * Complex.I) = v := by
    simpa [hv] using Complex.norm_mul_exp_arg_mul_I v
  have hj : Complex.exp (-(j : ℂ) * (2 * Real.pi * Complex.I)) = 1 :=
    Complex.exp_eq_one_iff.mpr ⟨-j, by push_cast; ring⟩
  rw [show -(Complex.I * (((2 * (j : ℝ) + 1) * Real.pi - v.arg : ℝ) : ℂ)) =
    (v.arg : ℂ) * Complex.I + (-(Real.pi : ℂ) * Complex.I +
      (-(j : ℂ) * (2 * Real.pi * Complex.I))) by push_cast; ring,
    Complex.exp_add, Complex.exp_add, hj, mul_one,
    show -(Real.pi : ℂ) * Complex.I = -((Real.pi : ℂ) * Complex.I) by ring,
    Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one, hv']
  ring

private def affineFinite (y s : ℂ) (z : ℂ) : DiskSpec.S :=
  DiskSpec.sphereFinite (y + s * z)

private def affineCoordinate (y s : ℂ) (w : DiskSpec.S) : ℂ :=
  (D12Complex.finiteCoordinate w - y) / s

private theorem affineFinite_embedding (y s : ℂ) (hs : s ≠ 0) :
    IsOpenEmbedding (affineFinite y s) := by
  let H := (Homeomorph.mulLeft₀ s hs).trans (Homeomorph.addLeft y)
  exact (OnePoint.isOpenEmbedding_coe (X := ℂ)).comp H.isOpenEmbedding

private theorem affineFinite_coordinate (y s : ℂ) (hs : s ≠ 0)
    {w : DiskSpec.S} (hw : w ≠ DiskSpec.sphereInfty) :
    affineFinite y s (affineCoordinate y s w) = w := by
  cases w using OnePoint.rec with
  | infty => exact (hw rfl).elim
  | coe z =>
    change DiskSpec.sphereFinite (y + s * ((z - y) / s)) = DiskSpec.sphereFinite z
    congr 1
    field_simp
    ring

private theorem affineCoordinate_finite (y s : ℂ) (hs : s ≠ 0) (z : ℂ) :
    affineCoordinate y s (affineFinite y s z) = z := by
  change (y + s * z - y) / s = z
  field_simp
  ring

private theorem affineCoordinate_differentiable {U : Set DiskSpec.S} {g : DiskSpec.S → DiskSpec.S}
    (hg : Holomorphic (M := .sphere) (N := .sphere) U g)
    {y s : ℂ} {z : ℂ} (hz : affineFinite y s z ∈ U)
    (hgz : g (affineFinite y s z) ≠ DiskSpec.sphereInfty) :
    DifferentiableAt ℂ (fun u => affineCoordinate y s (g (affineFinite y s u))) z := by
  have h := ((Germs.holomorphic_iff (M := .sphere) (N := .sphere) U g).mp hg).2 _ hz |>.2
    D12Complex.SphereCoordinate.finite D12Complex.SphereCoordinate.finite
    (OnePoint.coe_ne_infty _) hgz
  have hd : DifferentiableAt ℂ (fun w => D12Complex.finiteCoordinate (g (DiskSpec.sphereFinite w)))
      (y + s * z) := h.differentiableAt
  exact (((hd.comp z (by fun_prop : DifferentiableAt ℂ (fun u : ℂ => y + s * u) z)).sub
    (differentiableAt_const y)).div_const s)

private theorem inverseOnAffineDisk {d : ℕ} (f : Rat d) {y s a : ℂ} (hs : s ≠ 0)
    {r : ℝ} (hr : 0 < r)
    (hinfty : DiskSpec.sphereInfty ∈ DegreeDefsSpec.criticalSet univ f.val)
    {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N)
    (havoid : ∀ c ∈ DegreeDefsSpec.criticalSet univ f.val, ∀ t : ℕ,
      1 ≤ t → t ≤ N → (f.val^[t]) c ∉ affineFinite y s '' ball a r)
    {x : ℂ} (hx : (f.val^[k]) (affineFinite y s x) = affineFinite y s a) :
    ∃ K : ℂ → ℂ, K a = x ∧ DiskSpec.UnivalentOn (ball a r) K ∧
      (∀ z ∈ ball a r, (f.val^[k]) (affineFinite y s (K z)) = affineFinite y s z) ∧
      (∀ᶠ w in 𝓝 (affineFinite y s x),
        ∀ u : ℂ, (f.val^[k]) w = affineFinite y s u → affineFinite y s (K u) = w) := by
  let V := affineFinite y s '' ball a r
  have he := affineFinite_embedding y s hs
  have hV : IsOpen V := he.isOpenMap _ isOpen_ball
  have hVc : IsSimplyConnected V := he.isEmbedding.isSimplyConnected_image.mpr (by
    let : ContractibleSpace (ball a r) :=
      (convex_ball a r).contractibleSpace ⟨a, mem_ball_self hr⟩
    exact (inferInstance : SimplyConnectedSpace (ball a r)))
  obtain ⟨g, hga, hg, hright, hfinite, hleft⟩ := inverseOnSphereDisk f hV hVc hinfty hk hkN havoid
    (x := affineFinite y s x) (by rw [hx]; exact mem_image_of_mem _ (mem_ball_self hr))
  let K := fun z => affineCoordinate y s (g (affineFinite y s z))
  have hK : ∀ z ∈ ball a r, (f.val^[k]) (affineFinite y s (K z)) = affineFinite y s z := by
    intro z hz
    have hzV : affineFinite y s z ∈ V := mem_image_of_mem _ hz
    exact (congrArg (f.val^[k]) (affineFinite_coordinate y s hs (hfinite _ hzV))).trans (hright hzV)
  refine ⟨K, ?_, ⟨⟨isOpen_ball, fun z hz => ?_⟩, ?_⟩, hK, ?_⟩
  · rw [hx] at hga
    change affineCoordinate y s (g (affineFinite y s a)) = x
    rw [hga, affineCoordinate_finite y s hs]
  · exact affineCoordinate_differentiable hg (mem_image_of_mem _ hz)
      (hfinite _ (mem_image_of_mem _ hz))
  · intro z hz w hw heq
    exact he.injective ((hK z hz).symm.trans ((congrArg ((f.val^[k]) ∘ affineFinite y s) heq).trans
      (hK w hw)))
  · have hxfin : affineFinite y s x ≠ DiskSpec.sphereInfty := OnePoint.coe_ne_infty _
    filter_upwards [hleft, isOpen_compl_singleton.mem_nhds hxfin] with w hw hwfin u hu
    change affineFinite y s (affineCoordinate y s (g (affineFinite y s u))) = w
    rw [← hu, hw, affineFinite_coordinate y s hs hwfin]

-- Apply Banach to z ↦ a - (m z - z), using a Cauchy bound for the derivative.
private theorem nearIdentityPreimage {m : ℂ → ℂ} {a : ℂ} {b : ℝ}
    (hbsmall : b < 1 / 20)
    (hm : DiskSpec.HolomorphicOn (ball a 1) m)
    (hclose : ∀ z ∈ ball a 1, ‖m z - z‖ ≤ b) :
    ∃ x ∈ closedBall a (1 / 20), m x = a ∧ ‖x - a‖ ≤ b ∧ ‖deriv m x - 1‖ ≤ 2 * b := by
  let g := fun z => m z - z
  let φ := fun z => a - g z
  let U := closedBall a (1 / 20)
  have hsub : U ⊆ ball a 1 := closedBall_subset_ball (by norm_num)
  have hg : ∀ z ∈ ball a 1, DifferentiableAt ℂ g z :=
    fun z hz => (hm.2 z hz).sub differentiableAt_id
  have hg' : ∀ z ∈ U, ‖deriv g z‖ ≤ 2 * b := by
    intro z hz
    have hsub' : closedBall z (1 / 2) ⊆ ball a 1 := by
      intro w hw
      rw [mem_ball]
      have h₁ := mem_closedBall.mp hw
      have h₂ := mem_closedBall.mp hz
      linarith [dist_triangle w z a]
    have hdc : DiffContOnCl ℂ g (ball z (1 / 2)) :=
      DifferentiableOn.diffContOnCl fun w hw => (hg w (hsub' (closure_ball_subset_closedBall hw))).differentiableWithinAt
    have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : 0 < (1 / 2 : ℝ))
      hdc (fun w hw => hclose w (hsub' (sphere_subset_closedBall hw)))
    linarith
  have hφ : MapsTo φ U U := by
    intro z hz
    have he : dist (φ z) a = ‖g z‖ := by
      rw [dist_eq_norm, show φ z - a = -g z by dsimp [φ]; ring, norm_neg]
    exact mem_closedBall.mpr (he ▸ (hclose z (hsub hz)).trans hbsmall.le)
  have hl : LipschitzOnWith (1 / 2) φ U := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    have hbound := (convex_closedBall a (1 / 20)).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => hg z (hsub hz)) hg' hy hx
    rw [dist_eq_norm, dist_eq_norm, show φ x - φ y = -(g x - g y) by dsimp [φ]; ring, norm_neg]
    exact hbound.trans (mul_le_mul_of_nonneg_right (by norm_num; linarith) (norm_nonneg _))
  have hcontract : ContractingWith (1 / 2) (hφ.restrict φ U U) :=
    ⟨by norm_num, hl.to_restrict⟩
  obtain ⟨x, hx, hfix, _, _⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete hφ hcontract
    (mem_closedBall_self (by norm_num : 0 ≤ (1 / 20 : ℝ))) (edist_ne_top _ _)
  change φ x = x at hfix
  have hxa : m x = a := by dsimp [φ, g] at hfix; linear_combination -hfix
  refine ⟨x, hx, hxa, ?_, ?_⟩
  · simpa [hxa, norm_sub_rev] using hclose x (hsub hx)
  · have hd := hg' x hx
    rwa [show deriv g x = deriv m x - 1 by
      change deriv (m - id) x = _
      rw [deriv_sub (hm.2 x (hsub hx)) differentiableAt_id, deriv_id]] at hd

private theorem affineFinite_holomorphic {U : Set ℂ} {K : ℂ → ℂ}
    (hK : DiskSpec.HolomorphicOn U K) (y s : ℂ) :
    Holomorphic (M := .plane) (N := .sphere) U (affineFinite y s ∘ K) := by
  refine (Germs.holomorphic_iff (M := .plane) (N := .sphere) U _).mpr ⟨hK.1, ?_⟩
  intro z hz
  have hd : ∀ w ∈ U, DifferentiableAt ℂ (fun u => y + s * K u) w :=
    fun w hw => (differentiableAt_const y).add ((differentiableAt_const s).mul (hK.2 w hw))
  have ha : AnalyticAt ℂ (fun u => y + s * K u) z :=
    DifferentiableOn.analyticAt (fun w hw => (hd w hw).differentiableWithinAt) (hK.1.mem_nhds hz)
  refine ⟨OnePoint.isOpenEmbedding_coe.continuous.continuousAt.comp (hd z hz).continuousAt, ?_⟩
  intro c e _ he
  cases c
  cases e with
  | finite =>
    exact analytic_germ.mpr ha
  | reciprocal =>
    have hn : y + s * K z ≠ 0 := fun h => he (congrArg DiskSpec.sphereFinite h)
    exact analytic_germ.mpr (ha.inv hn)

-- Extend the germ K ∘ T using the pointed inverse. The identity theorem then
-- propagates the single-return compatibility across the whole disk.
private theorem extendBackwardBranch {d : ℕ} (f : Rat d) {y s a : ℂ} (hs : s ≠ 0)
    {r : ℝ} (hr : 0 < r)
    (hinfty : DiskSpec.sphereInfty ∈ DegreeDefsSpec.criticalSet univ f.val)
    {p N k : ℕ} (hp : 1 ≤ p) (hkN : p * (k + 1) ≤ N)
    (havoid : ∀ c ∈ DegreeDefsSpec.criticalSet univ f.val, ∀ t : ℕ,
      1 ≤ t → t ≤ N → (f.val^[t]) c ∉ affineFinite y s '' ball a r)
    {T K : ℂ → ℂ} (hT : DiskSpec.UnivalentOn (ball a r) T)
    (hTa : T a ∈ ball a r) (hK : DiskSpec.UnivalentOn (ball a r) K)
    (hTinv : ∀ z ∈ ball a r, (f.val^[p]) (affineFinite y s (T z)) = affineFinite y s z)
    (hKinv : ∀ z ∈ ball a r, (f.val^[p * k]) (affineFinite y s (K z)) = affineFinite y s z)
    (hcompat : ∀ᶠ z in 𝓝 a, (f.val^[p]) (affineFinite y s (K (T z))) =
      affineFinite y s (K z)) :
    ∃ J : ℂ → ℂ, DiskSpec.UnivalentOn (ball a r) J ∧
      (∀ z ∈ ball a r, (f.val^[p * (k + 1)]) (affineFinite y s (J z)) = affineFinite y s z) ∧
      J =ᶠ[𝓝 a] K ∘ T ∧
      (∀ z ∈ ball a r, (f.val^[p]) (affineFinite y s (J z)) = affineFinite y s (K z)) := by
  have ha := mem_ball_self (x := a) hr
  have hiter : ∀ z ∈ ball a r, T z ∈ ball a r →
      (f.val^[p * (k + 1)]) (affineFinite y s (K (T z))) = affineFinite y s z := by
    intro z hz hTz
    rw [Nat.mul_succ, Nat.add_comm, iterate_add_apply, hKinv _ hTz, hTinv _ hz]
  have hpos : 1 ≤ p * (k + 1) := Nat.mul_pos (by omega) (by omega)
  obtain ⟨J, hJa, hJ, hJinv, hleft⟩ :=
    inverseOnAffineDisk f hs hr hinfty hpos hkN havoid (hiter a ha hTa)
  have hnear : J =ᶠ[𝓝 a] K ∘ T := by
    have hTc := (hT.1.2 a ha).continuousAt
    have hcomp : ContinuousAt (fun z => affineFinite y s (K (T z))) a :=
      (affineFinite_embedding y s hs).continuous.continuousAt.comp
        ((hK.1.2 _ hTa).continuousAt.comp hTc)
    filter_upwards [hcomp.eventually hleft, hTc.eventually (isOpen_ball.mem_nhds hTa),
      (show ∀ᶠ z in 𝓝 a, z ∈ ball a r from isOpen_ball.mem_nhds ha)] with z hz hTz hzD
    exact (affineFinite_embedding y s hs).injective (hz _ (hiter z hzD hTz))
  refine ⟨J, hJ, hJinv, hnear, ?_⟩
  have hFJ : Holomorphic (M := .plane) (N := .sphere) (ball a r)
      ((f.val^[p]) ∘ (affineFinite y s ∘ J)) :=
    Germs.holomorphic_comp (affineFinite_holomorphic hJ.1 y s) (iterateHolomorphic f p)
      (mapsTo_univ _ _)
  exact identity_of_germ hFJ (affineFinite_holomorphic hK.1 y s)
    (convex_ball a r).isPreconnected (Subset.rfl) ha (by
      filter_upwards [hnear, hcompat] with z hz hcz
      exact (congrArg ((f.val^[p]) ∘ affineFinite y s) hz).trans hcz)

private theorem inverseDerivativeBound {m T : ℂ → ℂ} {a : ℂ} {b : ℝ}
    (hb : 0 ≤ b) (hbsmall : b < 1 / 20)
    (hm : DifferentiableAt ℂ m (T a)) (hT : DifferentiableAt ℂ T a)
    (hinv : m ∘ T =ᶠ[𝓝 a] id)
    (hd : ‖deriv m (T a) - 1‖ ≤ 2 * b) : ‖deriv T a‖ ≤ 1 + 4 * b := by
  have hprod := hinv.deriv_eq
  rw [deriv_comp a hm hT, deriv_id] at hprod
  have hprod' := congrArg norm hprod
  rw [norm_mul, norm_one] at hprod'
  have hlow : 1 - 2 * b ≤ ‖deriv m (T a)‖ := by
    have h := norm_sub_le (deriv m (T a)) (deriv m (T a) - 1)
    rw [sub_sub_cancel, norm_one] at h
    linarith
  have hmul := mul_le_mul_of_nonneg_right hlow (norm_nonneg (deriv T a))
  rw [hprod'] at hmul
  apply le_of_not_gt
  intro hbad
  have hh := mul_lt_mul_of_pos_left hbad (by linarith : 0 < 1 - 2 * b)
  have h := mul_nonneg hb (show 0 ≤ 2 - 8 * b by linarith)
  nlinarith

open private univalent_deriv_ne from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Koebe

-- Bound the sum of displacement and derivative at the center by a single
-- factor exponential in the initial inverse step size.
private theorem accumulationBound {K J T : ℂ → ℂ} {a : ℂ} {b C Q : ℝ}
    (hC : 1 ≤ C) (hQ : 0 < Q) (hb : 0 ≤ b) (hbsmall : b < 1 / 20)
    (hK : DiskSpec.UnivalentOn (ball a (1 / 10)) K)
    (hT : DiskSpec.UnivalentOn (ball a (1 / 10)) T)
    (hTa : ‖T a - a‖ ≤ b) (hTd : ‖deriv T a‖ ≤ 1 + 4 * b)
    (hJ : J =ᶠ[𝓝 a] K ∘ T)
    (hdis : ‖K (T a) - K a‖ ≤ C * ‖deriv K a‖ * ‖T a - a‖)
    (hrat : ‖deriv K (T a) / deriv K a - 1‖ ≤ Q * (‖T a - a‖ / (1 / 10))) :
    ‖J a - a‖ + ‖deriv J a‖ ≤ Real.exp ((10 * Q + 4 + C) * b) *
      (‖K a - a‖ + ‖deriv K a‖) := by
  have ha : a ∈ ball a (1 / 10 : ℝ) := mem_ball_self (by norm_num)
  have hTaD : T a ∈ ball a (1 / 10 : ℝ) := by
    rw [mem_ball, dist_eq_norm]
    linarith
  have hder : deriv J a = deriv K (T a) * deriv T a := by
    rw [hJ.deriv_eq, deriv_comp a (hK.1.2 _ hTaD) (hT.1.2 _ ha)]
  have hnz := univalent_deriv_ne (by norm_num : 0 < (1 / 10 : ℝ)) hK ha
  have hrat' : ‖deriv K (T a) / deriv K a‖ ≤ 1 + (10 * Q) * b := by
    have h := norm_add_le (deriv K (T a) / deriv K a - 1) (1 : ℂ)
    rw [sub_add_cancel, norm_one] at h
    have h' := mul_le_mul_of_nonneg_left hTa hQ.le
    nlinarith
  have hKd : ‖deriv K (T a)‖ ≤ Real.exp ((10 * Q) * b) * ‖deriv K a‖ := by
    have h := hrat'.trans (by simpa [add_comm] using Real.add_one_le_exp ((10 * Q) * b))
    rwa [norm_div, div_le_iff₀ (norm_pos_iff.mpr hnz)] at h
  have hE : 1 ≤ Real.exp ((10 * Q + 4 + C) * b) := Real.one_le_exp (by positivity)
  have hboundD : ‖deriv J a‖ ≤
      Real.exp ((10 * Q + 4) * b) * ‖deriv K a‖ := by
    rw [hder, norm_mul]
    have ht : ‖deriv T a‖ ≤ Real.exp (4 * b) := hTd.trans (by
      simpa [add_comm] using Real.add_one_le_exp (4 * b))
    calc
      _ ≤ (Real.exp ((10 * Q) * b) * ‖deriv K a‖) * Real.exp (4 * b) :=
        mul_le_mul hKd ht (norm_nonneg _) (by positivity)
      _ = _ := by rw [show (10 * Q + 4) * b = (10 * Q) * b + 4 * b by ring, Real.exp_add]; ring
  have hboundW : ‖J a - a‖ ≤ ‖K a - a‖ + (C * b) * ‖deriv K a‖ := by
    rw [show J a = K (T a) from hJ.self_of_nhds]
    calc
      _ = ‖K (T a) - K a + (K a - a)‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add
        (hdis.trans (by
          rw [mul_right_comm C b]
          exact mul_le_mul_of_nonneg_left hTa (by positivity))) (le_refl _))
      _ = _ := add_comm _ _
  have hgrowth : Real.exp ((10 * Q + 4) * b) + C * b ≤
      Real.exp ((10 * Q + 4 + C) * b) := by
    have h₁ : 1 ≤ Real.exp ((10 * Q + 4) * b) := Real.one_le_exp (by positivity)
    have h₂ : 1 + C * b ≤ Real.exp (C * b) := by simpa [add_comm] using Real.add_one_le_exp (C * b)
    rw [show (10 * Q + 4 + C) * b = (10 * Q + 4) * b + C * b by ring, Real.exp_add]
    calc
      _ ≤ Real.exp ((10 * Q + 4) * b) * (1 + C * b) := by nlinarith [mul_nonneg (show 0 ≤ C * b by positivity) (sub_nonneg.mpr h₁)]
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le
  have hh₁ := mul_le_mul_of_nonneg_right hE (norm_nonneg (K a - a))
  have hh₂ := mul_le_mul_of_nonneg_right hgrowth (norm_nonneg (deriv K a))
  nlinarith

private theorem boundedBackwardOrbit
    {d : ℕ} (f : Rat d) {y s a : ℂ} (hs : s ≠ 0)
    (hinfty : DiskSpec.sphereInfty ∈ DegreeDefsSpec.criticalSet univ f.val)
    {p L : ℕ} (hp : 1 ≤ p)
    (havoid : ∀ c ∈ DegreeDefsSpec.criticalSet univ f.val, ∀ t : ℕ,
      1 ≤ t → t ≤ p * L → (f.val^[t]) c ∉ affineFinite y s '' ball a (1 / 10))
    {T : ℂ → ℂ} (hT : DiskSpec.UnivalentOn (ball a (1 / 10)) T)
    (hTinv : ∀ z ∈ ball a (1 / 10), (f.val^[p]) (affineFinite y s (T z)) =
      affineFinite y s z)
    {b C Q : ℝ} (hb : 0 ≤ b) (hbsmall : b < 1 / 20)
    (hTa : ‖T a - a‖ ≤ b) (hTd : ‖deriv T a‖ ≤ 1 + 4 * b)
    (hC : 1 ≤ C) (hQ : 0 < Q)
    (hdis : ∀ K : ℂ → ℂ, DiskSpec.UnivalentOn (ball a (1 / 10)) K →
       ‖K (T a) - K a‖ ≤ C * ‖deriv K a‖ * ‖T a - a‖)
    (hrat : ∀ K : ℂ → ℂ, DiskSpec.UnivalentOn (ball a (1 / 10)) K →
       ‖deriv K (T a) / deriv K a - 1‖ ≤ Q * (‖T a - a‖ / (1 / 10))) :
    ∃ z : ℕ → ℂ, z 0 = a ∧
      (∀ k ≤ L, ‖z k - a‖ ≤ Real.exp ((10 * Q + 4 + C) * b * L)) ∧
      ∀ k < L, (f.val^[p]) (affineFinite y s (z (k + 1))) = affineFinite y s (z k) := by
  let D := ball a (1 / 10 : ℝ)
  let B := (10 * Q + 4 + C) * b
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have ha : a ∈ D := mem_ball_self (by norm_num)
  have hTaD : T a ∈ D := by
    change dist (T a) a < _
    rw [dist_eq_norm]
    linarith
  have hTnear : ∀ᶠ z in 𝓝 a, T z ∈ D :=
    (hT.1.2 a ha).continuousAt.eventually (isOpen_ball.mem_nhds hTaD)
  have hex (l : ℕ) (hl : l ≤ L) :
      ∃ (z : ℕ → ℂ) (K : ℂ → ℂ), z 0 = a ∧ z l = K a ∧
        (∀ k ≤ l, ‖z k - a‖ ≤ Real.exp (B * k)) ∧
        (∀ k < l, (f.val^[p]) (affineFinite y s (z (k + 1))) = affineFinite y s (z k)) ∧
        DiskSpec.UnivalentOn D K ∧
        (∀ u ∈ D, (f.val^[p * l]) (affineFinite y s (K u)) = affineFinite y s u) ∧
        (∀ᶠ u in 𝓝 a, (f.val^[p]) (affineFinite y s (K (T u))) = affineFinite y s (K u)) ∧
        ‖K a - a‖ + ‖deriv K a‖ ≤ Real.exp (B * l) := by
    induction l with
    | zero =>
      refine ⟨fun _ => a, id, rfl, rfl, ?_, by simp, ⟨⟨isOpen_ball, fun _ _ =>
        differentiableAt_id⟩, fun _ _ _ _ hh => hh⟩, by simp, ?_, by simp⟩
      · intro k hk
        simpa using (Real.exp_pos (B * k)).le
      · exact (show ∀ᶠ u in 𝓝 a, u ∈ D from isOpen_ball.mem_nhds ha).mono hTinv
    | succ l ih =>
      obtain ⟨z, K, hz0, hz, hzB, hstep, hK, hKinv, hcompat, hKB⟩ := ih (Nat.le_of_succ_le hl)
      obtain ⟨J, hJ, hJinv, hnear, hJK⟩ :=
        extendBackwardBranch f hs (by norm_num : 0 < (1 / 10 : ℝ)) hinfty hp
          (Nat.mul_le_mul_left p hl) havoid hT hTaD hK hTinv hKinv hcompat
      have hJB : ‖J a - a‖ + ‖deriv J a‖ ≤ Real.exp (B * (l + 1 : ℕ)) := by
        calc
          _ ≤ Real.exp B * (‖K a - a‖ + ‖deriv K a‖) :=
            accumulationBound hC hQ hb hbsmall hK hT hTa hTd hnear (hdis K hK) (hrat K hK)
          _ ≤ Real.exp B * Real.exp (B * l) := mul_le_mul_of_nonneg_left hKB (Real.exp_pos _).le
          _ = _ := by rw [← Real.exp_add]; push_cast; ring_nf
      let z' := fun k => if k = l + 1 then J a else z k
      have heq : ∀ k ≤ l, z' k = z k := fun k hk => ite_eq_right (by omega)
      refine ⟨z', J, (heq 0 (Nat.zero_le _)).trans hz0, ite_eq_left rfl, ?_, ?_,
        hJ, hJinv, ?_, hJB⟩
      · intro k hk
        by_cases he : k = l + 1
        · subst k
          rw [show z' (l + 1) = J a from ite_eq_left rfl]
          exact le_trans (le_add_of_nonneg_right (norm_nonneg _)) hJB
        · rw [heq k (by omega)]
          exact hzB k (by omega)
      · intro k hk
        by_cases he : k = l
        · subst k
          rw [show z' (l + 1) = J a from ite_eq_left rfl, heq l le_rfl, hz]
          exact hJK a ha
        · rw [heq _ (by omega), heq _ (by omega)]
          exact hstep k (by omega)
      · filter_upwards [hnear, hTnear] with u hu hTu
        exact (hJK _ hTu).trans (congrArg (affineFinite y s) (hu.symm))
  obtain ⟨z, K, hz0, _, hzB, hstep, _⟩ := hex L le_rfl
  exact ⟨z, hz0, fun k hk => (hzB k hk).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) hB)), hstep⟩

theorem criticalTargets : RtCriticalTargetsSpec.criticalTargets_type := by
  intro ι d l f y s hs p ε v m hdata hpos hlim hv hfit j
  obtain ⟨C, hC, htwo⟩ := koebeTwoPoint (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨Q, hQ, hquot⟩ := koebeHalfDiskQuotients
  let a := Complex.I * (((2 * (j : ℝ) + 1) * Real.pi - v.arg : ℝ) : ℂ)
  have hexpa : Complex.exp (-a) = -v := targetCenterExp v hv j
  let A₀ := Real.exp (‖a‖ + 1) + 1
  have hA₀ : 0 < A₀ := by dsimp [A₀]; positivity
  let R := ‖a‖ + Real.exp ((10 * Q + 4 + C) * A₀)
  let B := Real.exp R
  have hB : 0 < B := Real.exp_pos _
  let ρ := Real.exp (-R) / 4
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  let δ := min 1 (ρ / (2 * B))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδB : B * δ ≤ ρ / 2 := by
    have := (le_div_iff₀ (show 0 < 2 * B by positivity)).mp (min_le_right 1 (ρ / (2 * B)))
    linarith
  have hsmall (r : ℝ) (hr : 0 < r) : ∀ᶠ n in l, ε n < r :=
    (tendsto_order.mp hlim).2 r hr
  filter_upwards [hpos, hfit (closedBall a 1) (isCompact_closedBall _ _) 1 one_pos,
    hfit (closedBall 0 R) (isCompact_closedBall _ _) δ hδ,
    hsmall ((1 / 20) / A₀) (by positivity), hsmall (1 / (B + 1)) (by positivity),
    hsmall (ρ / (2 * B * (B + 1) ^ 2)) (by positivity), hsmall ρ hρ] with n hn
      hlocal hglobal he₁ he₂ he₃ he₄
  by_contra hno
  let e := ε n
  let L := ⌊1 / e⌋₊
  let N := ⌊2 / e⌋₊
  let b := A₀ * e
  let E := affineFinite (y n) (s n)
  let F := f.val^[p n]
  let D := ball a (1 / 10 : ℝ)
  have he : 0 < e := hn
  have hLe : (L : ℝ) * e ≤ 1 :=
    (le_div_iff₀ he).mp (Nat.floor_le (by positivity : 0 ≤ 1 / e))
  have heL : 1 < ((L : ℝ) + 1) * e :=
    (div_lt_iff₀ he).mp (Nat.lt_floor_add_one (1 / e))
  have hLN : L ≤ N := Nat.floor_mono (by gcongr; norm_num)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hbsmall : b < 1 / 20 := by
    have := (lt_div_iff₀ hA₀).mp he₁
    simpa [b, e, mul_comm] using this
  have hp := hdata.2.2.2 n
  have hinfty := hdata.2.1
  have havoid : ∀ c ∈ DegreeDefsSpec.criticalSet univ f.val, ∀ t : ℕ,
      1 ≤ t → t ≤ p n * N → (f.val^[t]) c ∉ E '' D := by
    intro c hc t ht htn hmem
    exact hno ⟨c, hc, t, ht, htn, hmem⟩
  have hrepresentation (z : ℂ)
      (hz : LagSpec.affineLagReturn f (LagSpec.affineLagChart (y n) (s n) (hs n))
        (p n) (DiskSpec.sphereFinite z) = DiskSpec.sphereFinite (m n z)) :
      F (E z) = E (m n z) := by
    apply_fun LagSpec.affineLagChart (y n) (s n) (hs n) at hz
    exact (Equiv.apply_symm_apply _ _).symm.trans hz
  have hlocalRep : ∀ z ∈ ball a 1, F (E z) = E (m n z) :=
    fun z hz => hrepresentation z (hlocal z (ball_subset_closedBall hz)).1
  have hm : DiskSpec.HolomorphicOn (ball a 1) (m n) := by
    refine ⟨isOpen_ball, fun z hz => ?_⟩
    have h := affineCoordinate_differentiable (iterateHolomorphic f (p n))
      (y := y n) (s := s n) (z := z) (mem_univ _)
      (by change F (E z) ≠ _; rw [hlocalRep z hz]; exact OnePoint.coe_ne_infty _)
    apply h.congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact (show affineCoordinate (y n) (s n) (F (E w)) = _ from
      (congrArg (affineCoordinate (y n) (s n)) (hlocalRep w hw)).trans
        (affineCoordinate_finite _ _ (hs n) _)).symm
  have hclose : ∀ z ∈ ball a 1, ‖m n z - z‖ ≤ b := by
    intro z hz
    have hz' : ‖z‖ ≤ ‖a‖ + 1 := by
      have ht := norm_add_le (z - a) a
      rw [sub_add_cancel] at ht
      have hd : ‖z - a‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hz
      linarith
    have hZ : ‖Complex.exp z‖ ≤ Real.exp (‖a‖ + 1) := by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hz')
    have hfit' := (hlocal z (ball_subset_closedBall hz)).2
    calc
      _ = ‖m n z - z - (e : ℂ) * v * Complex.exp z +
          ((e : ℂ) * v * Complex.exp z)‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
      _ ≤ b := by
        rw [norm_mul, norm_mul, hv, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos he]
        have := mul_le_mul_of_nonneg_left hZ he.le
        dsimp [b, A₀]
        rw [one_mul] at hfit'
        change _ ≤ e at hfit'
        linarith
  obtain ⟨x, hx, hxa, hxb, hdx⟩ := nearIdentityPreimage hbsmall hm hclose
  have hx₁ : x ∈ ball a 1 := closedBall_subset_ball (by norm_num) hx
  have hfx : F (E x) = E a := (hlocalRep x hx₁).trans (congrArg E hxa)
  have hN : 1 ≤ N := by
    have he' : e < 1 := he₂.trans_le (div_le_one_of_le₀ (by linarith) (by positivity))
    apply Nat.floor_pos.mpr
    apply (le_div_iff₀ he).mpr
    linarith
  obtain ⟨T, hTx, hT, hTinv, _⟩ := inverseOnAffineDisk f (hs n)
    (by norm_num : 0 < (1 / 10 : ℝ)) hinfty hp (by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (p n) hN) havoid hfx
  have ha : a ∈ D := mem_ball_self (by norm_num)
  have hTx₁ : T a ∈ ball a 1 := hTx ▸ hx₁
  have hTclose : ‖T a - a‖ ≤ b := hTx ▸ hxb
  have hTc := (hT.1.2 a ha).continuousAt
  have hTinverse : m n ∘ T =ᶠ[𝓝 a] id := by
    filter_upwards [hTc.eventually (isOpen_ball.mem_nhds hTx₁),
      (show ∀ᶠ z in 𝓝 a, z ∈ D from isOpen_ball.mem_nhds ha)] with z hTz hz
    exact (affineFinite_embedding _ _ (hs n)).injective ((hlocalRep _ hTz).symm.trans (hTinv z hz))
  have hTd := inverseDerivativeBound hb hbsmall (hm.2 _ hTx₁) (hT.1.2 a ha)
    hTinverse (hTx ▸ hdx)
  have hTa' : T a ∈ closedBall a (1 / 10 / 2 : ℝ) := by
    rw [mem_closedBall, dist_eq_norm]
    linarith
  have ha' : a ∈ closedBall a (1 / 10 / 2 : ℝ) := mem_closedBall_self (by norm_num)
  obtain ⟨z, hz0, hzB, hstep⟩ :=
    boundedBackwardOrbit f (hs n) hinfty hp
      (fun c hc t ht htL => havoid c hc t ht (htL.trans (Nat.mul_le_mul_left (p n) hLN)))
      hT hTinv hb hbsmall hTclose hTd hC hQ
      (fun K hK => (htwo K a (1 / 10) (by norm_num) hK (T a)
        (by convert hTa' using 1; norm_num) a (by convert ha' using 1; norm_num)).2.2.2)
      (fun K hK => (hquot K a (1 / 10) (by norm_num) hK (T a) hTa' a ha').1)
  have hzR : ∀ k ≤ L, ‖z k‖ ≤ R := by
    intro k hk
    have hfac : 0 ≤ (10 * Q + 4 + C) * A₀ := by positivity
    have hle : (10 * Q + 4 + C) * b * (L : ℝ) ≤ (10 * Q + 4 + C) * A₀ := by
      dsimp [b]
      nlinarith [mul_le_mul_of_nonneg_left hLe hfac]
    have hx := (hzB k hk).trans (Real.exp_le_exp.mpr hle)
    have ht := norm_add_le (z k - a) a
    rw [sub_add_cancel] at ht
    dsimp [R]
    linarith
  have hErr : ∀ k < L,
      ‖Complex.exp (-z k) - Complex.exp (-z (k + 1)) + (e : ℂ) * v‖ ≤ ρ * e := by
    intro k hk
    have hzk := hzR (k + 1) (by omega)
    have hmem : z (k + 1) ∈ closedBall 0 R := by simpa [mem_closedBall, dist_zero_right] using hzk
    have heq : m n (z (k + 1)) = z k := (affineFinite_embedding _ _ (hs n)).injective
      ((hrepresentation _ (hglobal _ hmem).1).symm.trans (hstep k hk))
    have hsmall' : (B + 1) * e ≤ 1 := by
      have ht := (lt_div_iff₀ (show 0 < B + 1 by positivity)).mp he₂
      simpa [e, mul_comm] using ht.le
    have h := exponentialDrift he hδ₁ hv hzk (hglobal _ hmem).2 hsmall'
    rw [heq] at h
    refine h.trans ?_
    have ht := (lt_div_iff₀ (show 0 < 2 * B * (B + 1) ^ 2 by positivity)).mp he₃
    have h₂ : B * (B + 1) ^ 2 * e ≤ ρ / 2 := by change e * _ < _ at ht; linarith
    have h₃ := mul_le_mul_of_nonneg_right (add_le_add h₂ hδB) he.le
    change B * (((B + 1) * e) ^ 2 + δ * e) ≤ ρ * e
    nlinarith
  have htel := backwardOrbitDrift z hErr
  rw [hz0, hexpa] at htel
  have hoff : 0 ≤ 1 - L * e := sub_nonneg.mpr hLe
  have hterm : ‖-v + ((L : ℝ) * e : ℂ) * v‖ = 1 - L * e := by
    rw [show -v + ((L : ℝ) * e : ℂ) * v = -(((1 - L * e : ℝ) : ℂ) * v) by push_cast; ring,
      norm_neg, norm_mul, hv, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hoff]
  have hlow := expLowerBound (hzR L le_rfl)
  have hupper := norm_sub_le (Complex.exp (-z L) - (-v + ((L : ℝ) * e : ℂ) * v))
    (-(-v + ((L : ℝ) * e : ℂ) * v))
  rw [sub_neg_eq_add, sub_add_cancel, norm_neg, hterm] at hupper
  have htel' : ‖Complex.exp (-z L) - (-v + ((L : ℝ) * e : ℂ) * v)‖ ≤ L * (ρ * e) := htel
  have hle := mul_le_mul_of_nonneg_left hLe hρ.le
  change Real.exp (-R) ≤ _ at hlow
  change e < ρ at he₄
  dsimp [ρ] at *
  nlinarith

end YeChenII
