import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D02_02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Secants
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D02_01
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Operator.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace JointGeometry.GEO13_D02_02

open OrderedRing Set Filter Asymptotics
open Specs.JointGeometry.GEO13_D02_02
open Specs.JointGeometry.GEO13_Secants
open Specs.JointGeometry.GEO13_C01_06 (leftCoords rightCoords)
open scoped Topology

noncomputable section

open private timeDomain scalar_graph assemble_graph interval_definable from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D02_01
open private unitDirection continuousAt_unitDirection unitDirection_pos_smul
  left_append right_append euclideanNorm_pos euclideanNorm_unitDirection
  tendsto_append mem_cone_of_direction from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Secants

private theorem scaled_time_mem {c δ t : ℝ} (hc : 0 < c) (ht : t ∈ Ioo (-(δ / c)) (δ / c)) :
    c * t ∈ Ioo (-δ) δ := by
  rw [← neg_div] at ht
  constructor
  · simpa only [mul_comm c t] using (div_lt_iff₀ hc).mp ht.1
  · simpa only [mul_comm c t] using (lt_div_iff₀ hc).mp ht.2

private theorem semialgebraic_rescale {n : ℕ} {δ c : ℝ}
    {f : ℝ → Coordinates n} (hc : 0 < c)
    (hf : IsSemialgebraicMap (fun x : timeDomain (Ioo (-δ) δ) => f (x.val 0))) :
    IsSemialgebraicMap
      (fun x : timeDomain (Ioo (-(δ / c)) (δ / c)) => f (c * x.val 0)) := by
  let scale : (Fin (1 + n) → ℝ) → Fin (1 + n) → ℝ :=
    fun z => Fin.append (fun j => c * leftCoords z j) (rightCoords z)
  let p : Fin (1 + n) → MvPolynomial (Fin (1 + n)) ℝ :=
    Fin.addCases (fun i => MvPolynomial.C c * MvPolynomial.X (Fin.castAdd n i))
      (fun i => MvPolynomial.X (Fin.natAdd 1 i))
  have hp (z : Fin (1 + n) → ℝ) :
      (fun i => MvPolynomial.eval₂ (RingHom.id ℝ) z (p i)) = scale z := by
    funext i
    refine Fin.addCases (motive := fun i => MvPolynomial.eval₂ (RingHom.id ℝ) z (p i) =
      scale z i) (fun j => ?_) (fun j => ?_) i
    · simp [p, scale, leftCoords]
    · simp [p, scale, rightCoords]
  have hpre := GEO13_C01_06.semialgebraic_polynomial_preimage (RingHom.id ℝ) hf p
  have hscale : (fun z i => MvPolynomial.eval₂ (RingHom.id ℝ) z (p i)) = scale :=
    funext hp
  rw [hscale] at hpre
  change IsSemialgebraicOver (RingHom.id ℝ)
    (graphOn (fun x : timeDomain (Ioo (-(δ / c)) (δ / c)) => f (c * x.val 0)))
  convert hpre using 1
  ext z
  change (∃ x : timeDomain (Ioo (-(δ / c)) (δ / c)),
    Fin.append x.val (f (c * x.val 0)) = z) ↔
    ∃ x : timeDomain (Ioo (-δ) δ), Fin.append x.val (f (x.val 0)) = scale z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⟨fun j => c * x.val j, scaled_time_mem hc x.property⟩, by
      simp only [scale, left_append, right_append]⟩
  · rintro ⟨x, hx⟩
    have hx₁ : x.val = fun j => c * leftCoords z j := by
      simpa only [scale, left_append] using congrArg (leftCoords (n := 1) (m := n)) hx
    have hx₂ : f (x.val 0) = rightCoords z := by
      simpa only [scale, right_append] using congrArg (rightCoords (n := 1) (m := n)) hx
    have hz : (leftCoords (n := 1) (m := n) z) 0 ∈ Ioo (-(δ / c)) (δ / c) := by
      have h := x.property
      change x.val 0 ∈ Ioo (-δ) δ at h
      rw [hx₁] at h
      constructor
      · change -(δ / c) < leftCoords z 0
        rw [← neg_div]
        apply (div_lt_iff₀ hc).mpr
        simpa only [mul_comm _ c] using h.1
      · exact (lt_div_iff₀ hc).mpr (by simpa only [mul_comm _ c] using h.2)
    refine ⟨⟨leftCoords z, hz⟩, ?_⟩
    change Fin.append (leftCoords z) (f (c * leftCoords z 0)) = z
    rw [show c * leftCoords z 0 = x.val 0 from (congrFun hx₁ 0).symm, hx₂]
    exact Fin.append_castAdd_natAdd

private theorem analytic_rescale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {c t : ℝ} (hf : AnalyticAt ℝ f (c * t)) :
    AnalyticAt ℝ (fun s => f (c * s)) t :=
  hf.comp (analyticAt_const.mul analyticAt_id)

private theorem euclidean_bigO_iff {n : ℕ} {f : ℝ → Coordinates n} {b : ℝ → ℝ}
    {l : Filter ℝ} :
    (fun t => WithLp.toLp 2 (f t)) =O[l] b ↔ f =O[l] b := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm
  exact ⟨fun h => (e.isBigO_comp_rev f l).trans h, fun h => (e.isBigO_comp f l).trans h⟩

private theorem leading_remainder {n k : ℕ} {γ g : ℝ → Coordinates n}
    {a : Coordinates n} (hg : AnalyticAt ℝ g 0)
    (hγ : ∀ᶠ t in 𝓝 (0 : ℝ), γ t - a = t ^ k • g t) :
    (fun t => γ t - a - t ^ k • g 0) =O[𝓝 (0 : ℝ)] (fun t => t ^ (k + 1)) := by
  have hdiff : (fun t => g t - g 0) =O[𝓝 (0 : ℝ)] (fun t : ℝ => t) := by
    simpa only [sub_zero] using hg.differentiableAt.isBigO_sub
  refine ((isBigO_refl (fun t : ℝ => t ^ k) (𝓝 0)).smul hdiff).congr' ?_ ?_
  · filter_upwards [hγ] with t ht
    rw [ht, smul_sub]
  · exact Eventually.of_forall fun t => (pow_succ t k).symm

private theorem nash_arc_of_cone {n : ℕ} {S : Set (Coordinates n)} {a v : Coordinates n}
    (hS : IsSemialgebraic S) (hv : v ≠ 0) (h : v ∈ tangentCone S a) :
    HasNashLeadingTerm S a v := by
  rcases h with hzero | ⟨r, hr, u, hu, rfl⟩
  · exact (hv hzero).elim
  obtain ⟨δ, z, hδ, hzA, hzN, hz0, hzS, _⟩ :=
    GEO13_D02_01.analyticNashCurveSelection (GEO13_Secants.secantGraph_semialgebraic hS) hu.2
  let γ : ℝ → Coordinates n := fun t => leftCoords (z t)
  let w : ℝ → Coordinates n := fun t => rightCoords (z t)
  have hγA : AnalyticOnNhd ℝ γ (Ioo (-δ) δ) :=
    analyticOnNhd_pi_iff.mpr fun j => analyticOnNhd_pi_iff.mp hzA (Fin.castAdd n j)
  have hγ0 : γ 0 = a := by rw [show γ 0 = leftCoords (z 0) from rfl, hz0, left_append]
  have hw0 : w 0 = u := by rw [show w 0 = rightCoords (z 0) from rfl, hz0, right_append]
  have hγS (t : ℝ) (ht : t ∈ Ioo 0 δ) :
      γ t ∈ S ∧ γ t ≠ a ∧ w t = unitDirection (γ t - a) := hzS t ht
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  let l : Filter ℝ := 𝓝[Ioo 0 δ] 0
  let : NeBot l := left_nhdsWithin_Ioo_neBot hδ
  have hl : l ≤ 𝓝 (0 : ℝ) := nhdsWithin_le_nhds
  have hlt : ∀ᶠ t in l, t ∈ Ioo 0 δ := self_mem_nhdsWithin
  have hnonzero : ¬ ∀ᶠ t in 𝓝 (0 : ℝ), γ t - a = 0 := by
    intro he
    have hn : ∀ᶠ t in l, False := by
      filter_upwards [he.filter_mono hl, hlt] with t ht ht'
      exact (hγS t ht').2.1 (sub_eq_zero.mp ht)
    exact Filter.eventually_const.mp hn
  have hA : AnalyticAt ℝ (fun t => γ t - a) 0 := (hγA 0 h0).sub analyticAt_const
  obtain ⟨k, g, hg, hgn, he⟩ := hA.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hnonzero
  have he' : ∀ᶠ t in 𝓝 (0 : ℝ), γ t - a = t ^ k • g t := by
    simpa only [sub_zero] using he
  have hk : 0 < k := by
    by_contra! hk
    have he0 := he'.self_of_nhds
    rw [Nat.eq_zero_of_le_zero hk, pow_zero, one_smul, hγ0, sub_self] at he0
    exact hgn he0.symm
  have hwA : AnalyticAt ℝ w 0 :=
    analyticAt_pi_iff.mpr fun j => analyticAt_pi_iff.mp (hzA 0 h0) (Fin.natAdd n j)
  have hwlim : Tendsto w l (𝓝 u) := hw0 ▸ hwA.continuousAt.tendsto.mono_left hl
  have hdlim : Tendsto (fun t => unitDirection (g t)) l (𝓝 (unitDirection (g 0))) :=
    (continuousAt_unitDirection hgn).tendsto.comp (hg.continuousAt.tendsto.mono_left hl)
  have heq : (fun t => unitDirection (g t)) =ᶠ[l] w := by
    filter_upwards [he'.filter_mono hl, hlt] with t ht ht'
    rw [(hγS t ht').2.2, ht, unitDirection_pos_smul (pow_pos ht'.1 _)]
  have hu' : unitDirection (g 0) = u := tendsto_nhds_unique (hdlim.congr' heq) hwlim
  let c : ℝ := (r / euclideanNorm (g 0)) ^ ((k : ℝ)⁻¹)
  have hnorm := euclideanNorm_pos hgn
  have hc : 0 < c := Real.rpow_pos_of_pos (div_pos hr hnorm) _
  have hck : c ^ k = r / euclideanNorm (g 0) :=
    Real.rpow_inv_natCast_pow (div_nonneg hr.le hnorm.le) hk.ne'
  let Γ : ℝ → Coordinates n := fun t => γ (c * t)
  let G : ℝ → Coordinates n := fun t => c ^ k • g (c * t)
  refine ⟨δ / c, Γ, k, div_pos hδ hc, hk, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact analytic_rescale (hγA (c * t) (scaled_time_mem hc ht))
  · have hzNc := semialgebraic_rescale hc hzN
    apply assemble_graph (interval_definable _ _)
    intro j
    exact scalar_graph (h := fun t => z (c * t)) hzNc (Fin.castAdd n j)
  · simpa only [Γ, mul_zero] using hγ0
  · intro t ht
    refine (hγS (c * t) ⟨mul_pos hc ht.1, ?_⟩).1
    simpa only [mul_comm c t] using (lt_div_iff₀ hc).mp ht.2
  · have hG : AnalyticAt ℝ G 0 := by
      have hg' : AnalyticAt ℝ g (c * 0) := by simpa only [mul_zero] using hg
      exact (analytic_rescale hg').const_smul (c := c ^ k)
    have hG0 : G 0 = r • u := by
      rw [← hu']
      simp only [G, mul_zero, hck, div_eq_mul_inv, smul_smul]
    rw [← hG0]
    apply euclidean_bigO_iff.mpr
    apply leading_remainder hG
    have htend : Tendsto (fun t : ℝ => c * t) (𝓝 0) (𝓝 0) := by
      simpa only [id_eq, mul_zero] using
        (tendsto_const_nhds (x := c)).mul (tendsto_id (x := 𝓝 (0 : ℝ)))
    filter_upwards [htend.eventually he'] with t ht
    change γ (c * t) - a = t ^ k • (c ^ k • g (c * t))
    rw [ht, mul_pow, smul_smul, mul_comm]

private theorem cone_of_nash_arc {n : ℕ} {S : Set (Coordinates n)} {a v : Coordinates n}
    (hv : v ≠ 0) (h : HasNashLeadingTerm S a v) : v ∈ tangentCone S a := by
  obtain ⟨δ, γ, k, hδ, _, hγA, _, hγ0, hγS, hrem⟩ := h
  let l : Filter ℝ := 𝓝[Ioo 0 δ] 0
  let : NeBot l := left_nhdsWithin_Ioo_neBot hδ
  have hl : l ≤ 𝓝 (0 : ℝ) := nhdsWithin_le_nhds
  have hlt : ∀ᶠ t in l, t ∈ Ioo 0 δ := self_mem_nhdsWithin
  have hsmall := (euclidean_bigO_iff.mp hrem).trans_isLittleO (isLittleO_pow_pow (𝕜 := ℝ) (Nat.lt_succ_self k))
  have hR := (hsmall.mono hl).tendsto_inv_smul_nhds_zero
  have hsum := hR.add (tendsto_const_nhds (x := v))
  rw [zero_add] at hsum
  let q : ℝ → Coordinates n := fun t => (t ^ k)⁻¹ • (γ t - a)
  have hq : Tendsto q l (𝓝 v) := by
    apply hsum.congr'
    filter_upwards [hlt] with t ht
    have hp : t ^ k ≠ 0 := (pow_pos ht.1 k).ne'
    dsimp only [q]
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hp, one_smul, sub_add_cancel]
  have hγlim : Tendsto γ l (𝓝 a) := by
    rw [← hγ0]
    exact ((hγA 0 ⟨neg_lt_zero.mpr hδ, hδ⟩).continuousAt.tendsto).mono_left hl
  have hunit := (continuousAt_unitDirection hv).tendsto.comp hq
  apply mem_cone_of_direction hv
  refine ⟨euclideanNorm_unitDirection hv, ?_⟩
  apply mem_closure_of_tendsto (tendsto_append hγlim hunit)
  filter_upwards [hlt, hq.eventually_ne hv] with t ht ht'
  change leftCoords (Fin.append (γ t) (unitDirection (q t))) ∈ S ∧
    leftCoords (Fin.append (γ t) (unitDirection (q t))) ≠ a ∧
    rightCoords (Fin.append (γ t) (unitDirection (q t))) =
      unitDirection (leftCoords (Fin.append (γ t) (unitDirection (q t))) - a)
  rw [left_append, right_append]
  refine ⟨hγS t ht, fun he => ht' (by simp [q, he]), ?_⟩
  exact unitDirection_pos_smul (inv_pos.mpr (pow_pos ht.1 k)) _

theorem cone_nash_leading_term : ConeNashLeadingTerm := by
  intro n S a v hS _ hv
  exact ⟨nash_arc_of_cone hS hv, cone_of_nash_arc hv⟩

theorem secant_conclusions : SecantConclusions :=
  ⟨fun _ _ hS => GEO13_Secants.secantGraph_semialgebraic hS,
   fun _ _ => GEO13_Secants.directions_closed,
   fun _ _ hS => GEO13_Secants.directions_semialgebraic hS,
   fun _ _ hS ha => GEO13_Secants.cone_closed_semialgebraic hS ha,
   fun _ _ _ hS ha hv => GEO13_Secants.cone_sequence hS ha hv,
   fun _ _ ha => GEO13_Secants.directions_isolated ha⟩

end

end JointGeometry.GEO13_D02_02
