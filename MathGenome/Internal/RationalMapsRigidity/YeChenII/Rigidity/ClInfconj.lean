import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClInfconj
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClMotionhomeo
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClVelocity
import Mathlib.Analysis.Complex.RemovableSingularity
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Filter Metric D12Complex
open scoped Topology

namespace YeChenII

open DiskSpec (S)
open RatdefsSpec (Rat ratIterate)
open DynSpec (fatouSet)
open ClBallSpec (ParameterBall)
open ClRecorddefsSpec (BasinRecords BasinPhase ConstantBasinDataDisk)
open ClSectionSpec (SectionAlong sectionIn sectionValueIn sphereMapIn sphereDifferential
  infinitesimalConjugacy familyDerivative)
open ClInfconjSpec

open private coordinate_open coordinate_inverse_continuous coordinate_target
  degreeCoordinate_source tangentChange_self from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClSection
open private velocity_hasDerivAt from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClVelocity
open private germ_iff_analytic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Mobius

private theorem basinDiskParameter_at {d : ℕ} {B : ParameterBall d} {R : BasinRecords B}
    {base : R.toBasinCoordinates.domain} (D : ConstantBasinDataDisk R base)
    {t : ℂ} (ht : t ∈ ball 0 D.radius) :
    basinDiskParameter D t = ⟨D.parameter t, D.mapsTo ht⟩ := by
  unfold basinDiskParameter
  rw [dite_eq_left ht]

private theorem basinDiskParameter_zero {d : ℕ} {B : ParameterBall d} {R : BasinRecords B}
    {base : R.toBasinCoordinates.domain} (D : ConstantBasinDataDisk R base) :
    basinDiskParameter D 0 = base := by
  rw [basinDiskParameter_at D (mem_ball_self D.radius_pos)]
  exact Subtype.ext D.at_zero

private theorem motion_on_complex_disk {r : ℝ} (hr : 0 < r)
    {k : ClParamdefsSpec.ParameterSpace 1 → S → S}
    (hk : ClParamdefsSpec.IsHolomorphicMotion 0 r 0 univ (fun t x => k t x.val))
    (hc : Continuous (fun p : ball (0 : ClParamdefsSpec.ParameterSpace 1) r × S =>
      k p.1.val p.2)) :
    DiskMotion r (fun t => k ((OrthonormalBasis.singleton (Fin 1) ℂ).repr t)) := by
  let e := (OrthonormalBasis.singleton (Fin 1) ℂ).repr
  have hb (s : ℂ) : e s ∈ ball 0 r ↔ s ∈ ball 0 r := by
    have he := e.dist_map s (0 : ℂ)
    rw [e.map_zero] at he
    exact mem_ball.trans ((congrArg (· < r) he).to_iff.trans mem_ball.symm)
  let g : ball (0 : ℂ) r → ball (0 : ClParamdefsSpec.ParameterSpace 1) r :=
    fun t => ⟨e t, (hb t).mpr t.property⟩
  have hg : Continuous g := (e.continuous.comp continuous_subtype_val).subtype_mk _
  have hj : Continuous (fun p : ball (0 : ℂ) r × S => k (e p.1.val) p.2) :=
    hc.comp ((hg.comp continuous_fst).prodMk continuous_snd)
  have hcont : ContinuousOn (fun p : ℂ × S => k (e p.1) p.2) (ball 0 r ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hj.comp (((continuous_fst.comp continuous_subtype_val).subtype_mk (fun x => x.property.1)).prodMk
      (continuous_snd.comp continuous_subtype_val))
  refine ⟨hr, hcont, ?_, ?_, ?_⟩
  · intro t ht x y hxy
    exact congrArg Subtype.val (hk.2.1 (e t) ((hb t).mpr ht)
      (a₁ := ⟨x, mem_univ x⟩) (a₂ := ⟨y, mem_univ y⟩) hxy)
  · funext x
    change k (e 0) x = x
    rw [e.map_zero]
    exact hk.2.2.1 ⟨x, mem_univ x⟩
  · intro x
    refine ⟨isOpen_ball, fun t ht => ?_⟩
    obtain ⟨c, V, hV, htV, _, hmap, hdiff⟩ :=
      (hk.2.2.2 ⟨x, mem_univ x⟩).2 (e t) ((hb t).mpr ht)
    have ht' : t ∈ e ⁻¹' V := htV
    have hV' := hV.preimage e.continuous
    have hslice : ContinuousAt (fun s : ℂ => k (e s) x) t :=
      (hcont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hs => ⟨hs, mem_univ _⟩)).continuousAt (isOpen_ball.mem_nhds ht)
    refine ⟨hslice, c, hmap htV, ⟨e ⁻¹' V, ht', hV', fun a ha => ?_⟩⟩
    exact (hdiff.differentiableAt (hV.mem_nhds ha)).comp a
      e.toContinuousLinearEquiv.differentiable.differentiableAt

private theorem joint_target_chart {A : ℂ × ℂ → S} {q : ℂ × ℂ} {e a : SphereCoordinate}
    (ha : A q ∈ (sphereCoordinate a).source)
    (he : ∀ᶠ v in 𝓝 q, A v ∈ (sphereCoordinate e).source)
    (hA : ∀ᶠ v in 𝓝 q, DifferentiableAt ℂ (sphereCoordinate e ∘ A) v) :
    (∀ᶠ v in 𝓝 q, A v ∈ (sphereCoordinate a).source) ∧
      ∀ᶠ v in 𝓝 q, DifferentiableAt ℂ (sphereCoordinate a ∘ A) v := by
  have hinv : A =ᶠ[𝓝 q] (sphereCoordinate e).symm ∘ (sphereCoordinate e ∘ A) :=
    he.mono fun v hv => ((sphereCoordinate e).left_inv hv).symm
  have hc : ContinuousAt A q := by
    apply ((coordinate_inverse_continuous e).continuousAt.comp
      hA.self_of_nhds.continuousAt).congr
    exact hinv.symm
  have ha' := hc (coordinate_open a |>.mem_nhds ha)
  refine ⟨ha', ?_⟩
  filter_upwards [he, ha', hA, hinv.eventuallyEq_nhds] with v hev hav hv hie
  let T := fun w => sphereCoordinate a ((sphereCoordinate e).symm w)
  have ht : DifferentiableAt ℂ T (sphereCoordinate e (A v)) :=
    (sphereCoordinate_transition e a (A v) hev hav).differentiableAt
  exact (ht.comp v hv).congr_of_eventuallyEq (hie.fun_comp (sphereCoordinate a))

private theorem joint_family_chart {d : ℕ} {B : ParameterBall d} {R : BasinRecords B}
    {base : R.toBasinCoordinates.domain} (D : ConstantBasinDataDisk R base)
    (p : S) (c a : SphereCoordinate) (hc : p ∈ (sphereCoordinate c).source)
    (ha : (R.toBasinCoordinates.rat base).val p ∈ (sphereCoordinate a).source) :
    let F := fun t => (R.toBasinCoordinates.rat (basinDiskParameter D t)).val
    ∀ᶠ v in 𝓝 ((0 : ℂ), sphereCoordinate c p),
      F v.1 ((sphereCoordinate c).symm v.2) ∈ (sphereCoordinate a).source ∧
        DifferentiableAt ℂ (fun q : ℂ × ℂ =>
          sphereCoordinate a (F q.1 ((sphereCoordinate c).symm q.2))) v := by
  intro F
  let C := R.toBasinCoordinates
  let hd : 1 ≤ d := le_trans (by decide : 1 ≤ 2) B.degree_ge_two
  obtain ⟨G, hG, hloc⟩ := ratIterate_jointHolomorphic hd B.chart 1 c
  let z := sphereCoordinate c p
  have hcoef : base.val ∈ ClParamdefsSpec.rationalChartDomain B.chart :=
    B.ball_subset_chart (C.subset_ball base.property)
  obtain ⟨e, V, hV, h0V, _, hmaps, hdiff⟩ :=
    hloc (base.val, z) ⟨hcoef, (sphereCoordinate c).map_source hc⟩
  let P : ℂ × ℂ → ClParamdefsSpec.ParameterSpace (2 * d + 1) × ℂ :=
    fun q => (D.parameter q.1, q.2)
  have hPD : ∀ᶠ q : ℂ × ℂ in 𝓝 (0, z), q.1 ∈ ball 0 D.radius :=
    continuous_fst.continuousAt (ball_mem_nhds 0 D.radius_pos)
  have hD₀ : ContinuousAt D.parameter 0 :=
    D.holomorphic.continuousOn.continuousAt (ball_mem_nhds 0 D.radius_pos)
  have hPc : ContinuousAt P (0, z) :=
    (hD₀.comp_of_eq continuous_fst.continuousAt rfl).prodMk continuous_snd.continuousAt
  have hPV : ∀ᶠ q in 𝓝 (0, z), P q ∈ V :=
    hPc (hV.mem_nhds (by simpa [P, D.at_zero] using h0V))
  let A : ℂ × ℂ → S := fun q => F q.1 ((sphereCoordinate c).symm q.2)
  have hEq : A =ᶠ[𝓝 (0, z)] G ∘ P := by
    filter_upwards [hPD] with q hq
    have hbq : D.parameter q.1 ∈ ClParamdefsSpec.rationalChartDomain B.chart :=
      B.ball_subset_chart (C.subset_ball (D.mapsTo hq))
    rw [show (G ∘ P) q = G (D.parameter q.1, q.2) by rfl,
      hG ⟨D.parameter q.1, hbq⟩]
    change F q.1 ((sphereCoordinate c).symm q.2) = _
    simp only [F, basinDiskParameter_at D hq]
    rfl
  have hA : ∀ᶠ q in 𝓝 (0, z), DifferentiableAt ℂ (sphereCoordinate e ∘ A) q := by
    filter_upwards [hPD, hPV, hEq.eventuallyEq_nhds] with q hq hqV heq
    have hp : DifferentiableAt ℂ P q :=
      ((D.holomorphic.differentiableAt (isOpen_ball.mem_nhds hq)).comp q
        differentiableAt_fst).prodMk differentiableAt_snd
    exact ((hdiff.differentiableAt (hV.mem_nhds hqV)).comp q hp).congr_of_eventuallyEq
      (heq.fun_comp (sphereCoordinate e))
  have he : ∀ᶠ q in 𝓝 (0, z), A q ∈ (sphereCoordinate e).source := by
    filter_upwards [hPV, hEq] with q hq heq
    exact heq ▸ hmaps hq
  have ha' : A (0, z) ∈ (sphereCoordinate a).source := by
    simpa only [A, z, (sphereCoordinate c).left_inv hc, F, basinDiskParameter_zero D] using ha
  exact (joint_target_chart ha' he hA).1.and (joint_target_chart ha' he hA).2

/-- A parameter derivative of a jointly holomorphic scalar germ is holomorphic
in the second variable. Use locally uniform convergence of difference quotients. -/
private theorem analytic_partial_deriv {G : ℂ × ℂ → ℂ} {z : ℂ}
    (hG : ∀ᶠ v in 𝓝 (0, z), DifferentiableAt ℂ G v) :
    AnalyticAt ℂ (fun w => deriv (fun t => G (t, w)) 0) z := by
  obtain ⟨U, hUdiff, hU, hzU⟩ := _root_.mem_nhds_iff.mp hG
  obtain ⟨A, W, hA, h0A, hW, hzW, hAW⟩ := mem_nhds_prod_iff'.mp (hU.mem_nhds hzU)
  obtain ⟨r, hr, hrA⟩ := Metric.mem_nhds_iff.mp (hA.mem_nhds h0A)
  obtain ⟨s, hs, hsW⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hzW)
  let K := closedBall (0 : ℂ) (r / 2) ×ˢ closedBall z (s / 2)
  have hKU : K ⊆ U := fun v hv =>
    hAW ⟨hrA (closedBall_subset_ball (by linarith) hv.1),
      hsW (closedBall_subset_ball (by linarith) hv.2)⟩
  have hdiff : DifferentiableOn ℂ G U := fun v hv => (hUdiff hv).differentiableWithinAt
  let g (v : ℂ × ℂ) := fderiv ℂ G v (1, 0)
  have hg : ContinuousOn g K :=
    ((holomorphicFDerivContinuous hU hdiff).clm_apply continuousOn_const).mono hKU
  have hg' (t w : ℂ) (htw : (t, w) ∈ U) :
      HasDerivAt (fun a => G (a, w)) (g (t, w)) t := by
    exact (hUdiff htw).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t w))
  let V := ball z (s / 2)
  have hvk {w : ℂ} (hw : w ∈ V) : w ∈ closedBall z (s / 2) := ball_subset_closedBall hw
  let Q (t w : ℂ) := (G (t, w) - G (0, w)) / t
  have hlim : TendstoUniformlyOn Q (fun w => deriv (fun t => G (t, w)) 0) (𝓝[≠] 0) V := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨δ, hδ, hnear⟩ := Metric.uniformContinuousOn_iff.mp
      (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).uniformContinuousOn_of_continuous
        hg) (ε / 2) (by positivity)
    have hout : ∀ᶠ t : ℂ in 𝓝[≠] 0, t ∈ ball 0 (min (r / 2) (δ / 2)) :=
      nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) (lt_min (by positivity) (by positivity)))
    filter_upwards [hout, self_mem_nhdsWithin] with t ht ht0
    have htn : t ≠ 0 := ht0
    intro w hw
    let L := closedBall (0 : ℂ) ‖t‖
    have htR : ‖t‖ < min (r / 2) (δ / 2) := by simpa [dist_eq_norm] using ht
    have hmem (a : ℂ) (ha : a ∈ L) : (a, w) ∈ K := by
      refine ⟨closedBall_subset_closedBall (htR.le.trans (min_le_left _ _)) ha, hvk hw⟩
    have h0L : (0 : ℂ) ∈ L := mem_closedBall_self (norm_nonneg _)
    have htL : t ∈ L := by simp [L, dist_eq_norm]
    let H : ℂ → ℂ := (fun a => G (a, w)) - (fun a => a * g (0, w))
    have hH (a : ℂ) (ha : a ∈ L) :
        HasDerivAt H (g (a, w) - g (0, w)) a := by
      simpa only [H, one_mul, id_eq] using
        (hg' a w (hKU (hmem a ha))).sub ((hasDerivAt_id a).mul_const (g (0, w)))
    have hbound (a : ℂ) (ha : a ∈ L) : ‖deriv H a‖ ≤ ε / 2 := by
      rw [(hH a ha).deriv]
      apply le_of_lt
      have ha' : ‖a‖ ≤ ‖t‖ := by simpa [L, dist_eq_norm] using ha
      have hdist : dist (a, w) (0, w) < δ := by
        simp only [Prod.dist_eq, dist_self, dist_zero_right, max_eq_left (norm_nonneg a)]
        linarith [ha', htR.trans_le (min_le_right _ _)]
      simpa only [dist_eq_norm] using hnear _ (hmem a ha) _ (hmem 0 h0L) hdist
    have hbd := (convex_closedBall (0 : ℂ) ‖t‖).norm_image_sub_le_of_norm_deriv_le
      (fun a ha => (hH a ha).differentiableAt) hbound h0L htL
    rw [(hg' 0 w (hKU (hmem 0 h0L))).deriv, dist_comm, dist_eq_norm]
    have hh : Q t w - g (0, w) = (H t - H 0) / t := by
      simp only [Q, H, Pi.sub_apply]
      field_simp [htn]
      ring
    rw [hh, norm_div]
    exact ((div_le_iff₀ (norm_pos_iff.mpr htn)).2 (by simpa using hbd)).trans_lt (by linarith)
  have hQ : ∀ᶠ t : ℂ in 𝓝[≠] 0, DifferentiableOn ℂ (Q t) V := by
    filter_upwards [nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ)
      (ball_mem_nhds (0 : ℂ) (by positivity : 0 < r / 2))] with t ht
    have hslice (a : ℂ) (ha : a ∈ closedBall (0 : ℂ) (r / 2)) :
        DifferentiableOn ℂ (fun w => G (a, w)) V :=
      hdiff.comp ((differentiable_const _).prodMk differentiable_id).differentiableOn
        (fun w hw => hKU ⟨ha, hvk hw⟩)
    exact ((hslice t (ball_subset_closedBall ht)).sub
      (hslice 0 (mem_closedBall_self (by positivity)))).div_const t
  exact (hlim.tendstoLocallyUniformlyOn.differentiableOn hQ isOpen_ball).analyticAt
    (ball_mem_nhds z (by positivity))

private theorem partial_chain_rule {G : ℂ × ℂ → ℂ} {u : ℂ → ℂ} {v : ℂ}
    (hG : DifferentiableAt ℂ G (0, u 0)) (hu : HasDerivAt u v 0) :
    HasDerivAt (fun t => G (t, u t))
      (deriv (fun t => G (t, u 0)) 0 + deriv (fun z => G (0, z)) (u 0) * v) 0 := by
  let L := fderiv ℂ G (0, u 0)
  have h1 : HasDerivAt (fun t => G (t, u 0)) (L (1, 0)) 0 :=
    hG.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 _))
  have h2 : HasDerivAt (fun z => G (0, z)) (L (0, 1)) (u 0) :=
    hG.hasFDerivAt.comp_hasDerivAt (u 0) ((hasDerivAt_const (u 0) _).prodMk
      (hasDerivAt_id (u 0)))
  have h := hG.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_id 0).prodMk hu)
  rw [h1.deriv, h2.deriv]
  have he : L (1, v) = L (1, 0) + L (0, 1) * v := by
    conv_lhs => rw [← show (1, 0) + v • ((0, 1) : ℂ × ℂ) = (1, v) by simp]
    rw [map_add, map_smul, smul_eq_mul, mul_comm v]
  exact h.congr_deriv he

private theorem conjugacy_derivative {d : ℕ} {B : ParameterBall d} {R : BasinRecords B}
    {base : R.toBasinCoordinates.domain} (D : ConstantBasinDataDisk R base)
    {r : ℝ} {h : ℂ → S → S} (hh : DiskMotion r h)
    (conj : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ p,
      h t ((R.toBasinCoordinates.rat base).val p) =
        (R.toBasinCoordinates.rat (basinDiskParameter D t)).val (h t p)) :
    infinitesimalConjugacy (R.toBasinCoordinates.rat base).val (motionVelocity h) =
      familyDerivative (fun t => (R.toBasinCoordinates.rat (basinDiskParameter D t)).val) 0 := by
  let f := (R.toBasinCoordinates.rat base).val
  let F := fun t => (R.toBasinCoordinates.rat (basinDiskParameter D t)).val
  have hF : F 0 = f := by simp only [F, f, basinDiskParameter_zero D]
  have hbase := hh.2.2.2.1
  funext p
  let c := DegreeDefsSpec.degreeCoordinate p
  let a := DegreeDefsSpec.degreeCoordinate (f p)
  have hc : p ∈ (sphereCoordinate c).source := degreeCoordinate_source p
  have ha : f p ∈ (sphereCoordinate a).source := degreeCoordinate_source (f p)
  let u := fun t => sphereCoordinate c (h t p)
  let G := fun q : ℂ × ℂ => sphereCoordinate a (F q.1 ((sphereCoordinate c).symm q.2))
  have hu₀ : u 0 = sphereCoordinate c p := by simp only [u, hbase, id_eq]
  have hu : HasDerivAt u (motionVelocity h p) 0 := by
    simpa only [ClSectionSpec.sectionValueIn, id_eq, tangentChange_self, one_mul, c, a] using velocity_hasDerivAt hh hc
  have hG : DifferentiableAt ℂ G (0, u 0) := by
    rw [hu₀]
    exact (joint_family_chart D p c a hc ha).self_of_nhds.2
  have hcomp := partial_chain_rule hG hu
  have hδ : deriv (fun t => G (t, u 0)) 0 = familyDerivative F 0 p := by
    simp only [G, hu₀, (sphereCoordinate c).left_inv hc, ClSectionSpec.familyDerivative, hF, a]
  have hD : deriv (fun z => G (0, z)) (u 0) = sphereDifferential f p := by
    simp only [G, hu₀, hF, ClSectionSpec.sphereDifferential, c, a]
    rfl
  rw [hδ, hD] at hcomp
  have hsource : ∀ᶠ t in 𝓝 (0 : ℂ), h t p ∈ (sphereCoordinate c).source := by
    have ht := (hh.2.2.2.2 p).2 0 (mem_ball_self hh.1)
    exact ht.1 (by simpa only [hbase, id_eq] using (coordinate_open c).mem_nhds hc)
  have heq : (fun t => G (t, u t)) =ᶠ[𝓝 (0 : ℂ)]
      (fun t => sphereCoordinate a (h t (f p))) := by
    filter_upwards [hsource, conj] with t ht hco
    change sphereCoordinate a (F t ((sphereCoordinate c).symm (sphereCoordinate c (h t p)))) = _
    rw [(sphereCoordinate c).left_inv ht, hco p]
  have hleft : HasDerivAt (fun t => sphereCoordinate a (h t (f p))) (motionVelocity h (f p)) 0 := by
    simpa only [ClSectionSpec.sectionValueIn, id_eq, tangentChange_self, one_mul, c, a] using velocity_hasDerivAt hh ha
  have he := hleft.unique (hcomp.congr_of_eventuallyEq heq.symm)
  change motionVelocity h (f p) - sphereDifferential f p * motionVelocity h p = familyDerivative F 0 p
  rw [he, add_sub_cancel_right]

private theorem holomorphic_phase_velocity {d : ℕ} {B : ParameterBall d} {R : BasinRecords B}
    {base : R.toBasinCoordinates.domain} (D : ConstantBasinDataDisk R base)
    {r : ℝ} {h : ℂ → S → S} (hh : DiskMotion r h) (hrD : r ≤ D.radius)
    (phase : ∀ t ∈ ball 0 r, ∀ (j : BasinPhase B) p,
      p ∈ (R.phaseChart j).disk base.val (R.phaseRadius j.1) →
      h t p = ((R.phaseChart j).chart.symm
        ((basinDiskParameter D t).val, ((R.phaseChart j).chart (base.val, p)).2)).2) :
    HolomorphicVectorFieldOn (R.toBasinCoordinates.trappingSet base) (motionVelocity h) := by
  intro p hp c hc
  obtain ⟨g, hg, _, hformula⟩ := basinDiskConjugacy D
  obtain ⟨a, e, V, ha, hV, hzV, hmaps, hdiff⟩ :=
    hg 0 (mem_ball_self D.radius_pos) p hp
  have agree (t : ℂ) (ht : t ∈ ball 0 r) (x : S)
      (hx : x ∈ R.toBasinCoordinates.trappingSet base) : h t x = g t x := by
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    rw [phase t ht j x hj, (hformula t (ball_subset_ball hrD ht)).1 j x hj,
      basinDiskParameter_at D (ball_subset_ball hrD ht)]
  let z := sphereCoordinate c p
  let P : ℂ × ℂ → ℂ × ℂ := fun q => (q.1, sphereCoordinate a ((sphereCoordinate c).symm q.2))
  have hP0 : P (0, z) = (0, sphereCoordinate a p) := by
    simp only [P, z, (sphereCoordinate c).left_inv hc]
  have hPa : ∀ᶠ q : ℂ × ℂ in 𝓝 (0, z), (sphereCoordinate c).symm q.2 ∈ (sphereCoordinate a).source :=
    ((coordinate_inverse_continuous c).comp continuous_snd).continuousAt
      ((coordinate_open a).mem_nhds (by simpa only [Function.comp_apply, z, (sphereCoordinate c).left_inv hc] using ha))
  have hTrans : DifferentiableAt ℂ (fun w => sphereCoordinate a ((sphereCoordinate c).symm w)) z :=
    (sphereCoordinate_transition c a p hc ha).differentiableAt
  have hPc : ContinuousAt P (0, z) :=
    continuous_fst.continuousAt.prodMk (hTrans.continuousAt.comp_of_eq continuous_snd.continuousAt rfl)
  have hPV : ∀ᶠ q in 𝓝 (0, z), P q ∈ V := hPc (hV.mem_nhds (hP0.symm ▸ hzV))
  have hpr : ∀ᶠ q : ℂ × ℂ in 𝓝 (0, z), q.1 ∈ ball 0 r :=
    continuous_fst.continuousAt (ball_mem_nhds 0 hh.1)
  let H : ℂ × ℂ → S := fun q => h q.1 ((sphereCoordinate c).symm q.2)
  let J : ℂ × ℂ → S := fun q => g q.1 ((sphereCoordinate a).symm q.2)
  have hEq : H =ᶠ[𝓝 (0, z)] J ∘ P := by
    filter_upwards [hPa, hPV, hpr] with q hqa hqV hqr
    have hmem := (hmaps _ hqV).2.2.1
    change (sphereCoordinate a).symm (sphereCoordinate a ((sphereCoordinate c).symm q.2)) ∈ _ at hmem
    rw [(sphereCoordinate a).left_inv hqa] at hmem
    change h q.1 ((sphereCoordinate c).symm q.2) =
      g q.1 ((sphereCoordinate a).symm (sphereCoordinate a ((sphereCoordinate c).symm q.2)))
    rw [(sphereCoordinate a).left_inv hqa]
    exact agree q.1 hqr _ hmem
  have he : ∀ᶠ q in 𝓝 (0, z), H q ∈ (sphereCoordinate e).source := by
    filter_upwards [hPV, hEq] with q hq hqe
    exact hqe ▸ (hmaps _ hq).2.2.2
  have ha' : H (0, z) ∈ (sphereCoordinate c).source := by
    simpa only [H, z, hh.2.2.2.1, id_eq, (sphereCoordinate c).left_inv hc] using hc
  have hdiff' : ∀ᶠ q in 𝓝 (0, z), DifferentiableAt ℂ (sphereCoordinate e ∘ H) q := by
    filter_upwards [hPa, hPV, hEq.eventuallyEq_nhds] with q hqa hqV heq
    have hc' := (sphereCoordinate c).map_target (coordinate_target c q.2)
    have hw := (sphereCoordinate_transition c a ((sphereCoordinate c).symm q.2) hc' hqa).differentiableAt
    rw [(sphereCoordinate c).right_inv (coordinate_target c q.2)] at hw
    have hp : DifferentiableAt ℂ P q :=
      differentiableAt_fst.prodMk (hw.comp q differentiableAt_snd)
    exact ((hdiff.differentiableAt (hV.mem_nhds hqV)).comp q hp).congr_of_eventuallyEq
      (heq.fun_comp (sphereCoordinate e))
  have han := analytic_partial_deriv (joint_target_chart ha' he hdiff').2
  refine han.congr (Eventually.of_forall fun w => ?_)
  exact (velocity_hasDerivAt hh ((sphereCoordinate c).map_target
    (coordinate_target c w))).deriv

open private rat_componentwiseNonconstant from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Ram

private theorem critical_iff_chart_deriv {d : ℕ} (f : Rat d) {p : S}
    {c a : SphereCoordinate} (hc : p ∈ (sphereCoordinate c).source)
    (ha : f.val p ∈ (sphereCoordinate a).source) :
    p ∈ DegreeDefsSpec.criticalSet univ f.val ↔
      deriv (sphereMapIn f.val c a) (sphereCoordinate c p) = 0 :=
  (Germs.derivative_order (M := .sphere) (N := .sphere) c a
    (rat_holomorphic f) (rat_componentwiseNonconstant f) (mem_univ p) hc ha).2

private theorem holomorphic_family_derivative {d : ℕ} {B : ParameterBall d} {R : BasinRecords B}
    {base : R.toBasinCoordinates.domain} (D : ConstantBasinDataDisk R base)
    (p : S) (c a : SphereCoordinate) (hc : p ∈ (sphereCoordinate c).source)
    (ha : (R.toBasinCoordinates.rat base).val p ∈ (sphereCoordinate a).source) :
    let F := fun t => (R.toBasinCoordinates.rat (basinDiskParameter D t)).val
    AnalyticAt ℂ (sectionIn (F 0) c a (familyDerivative F 0)) (sphereCoordinate c p) := by
  intro F
  let z := sphereCoordinate c p
  let G := fun q : ℂ × ℂ => sphereCoordinate a (F q.1 ((sphereCoordinate c).symm q.2))
  have hj : ∀ᶠ v : ℂ × ℂ in 𝓝 (0, z),
      F v.1 ((sphereCoordinate c).symm v.2) ∈ (sphereCoordinate a).source ∧
        DifferentiableAt ℂ G v := joint_family_chart D p c a hc ha
  have han := analytic_partial_deriv (hj.mono (fun _ h => h.2))
  have hevent : ∀ᶠ w in 𝓝 z, ∀ᶠ t in 𝓝 (0 : ℂ),
      F t ((sphereCoordinate c).symm w) ∈ (sphereCoordinate a).source ∧
      DifferentiableAt ℂ G (t, w) := by
    rw [nhds_prod_eq] at hj
    obtain ⟨_, ht, _, hw, htw⟩ := Filter.eventually_prod_iff.mp hj
    exact hw.mono fun _ h => ht.mono fun _ h' => htw h' h
  refine han.congr ?_
  filter_upwards [hevent] with w hw
  let q := (sphereCoordinate c).symm w
  have hw' : F 0 q ∈ (sphereCoordinate a).source := hw.self_of_nhds.1
  have hdiff : ∀ᶠ t in 𝓝 (0 : ℂ),
      DifferentiableAt ℂ (fun s => sphereCoordinate a (F s q)) t :=
    hw.mono fun t ht => by
      have hjoint : DifferentiableAt ℂ G (t, w) := ht.2
      have hline : DifferentiableAt ℂ (fun s : ℂ => (s, w)) t :=
        differentiableAt_id.prodMk (differentiableAt_const w)
      have hcom : DifferentiableAt ℂ (G ∘ (fun s : ℂ => (s, w))) t :=
        hjoint.comp t hline
      exact hcom
  have hcont : ContinuousAt (fun t => F t q) 0 :=
    ((coordinate_inverse_continuous a).continuousAt.comp hdiff.self_of_nhds.continuousAt).congr
      (hw.mono fun t ht => (sphereCoordinate a).left_inv ht.1)
  have hhol : PlaneSphereHolomorphicAt (fun t => F t q) 0 :=
    (planeSphereHolomorphicAt_iff_chart _ _ a hw').2
      ⟨hcont, germ_iff_analytic.mpr (Complex.analyticAt_iff_eventually_differentiableAt.mpr hdiff)⟩
  exact (familyDerivative_in F 0 q a hhol hw').symm

private theorem holomorphic_velocity_preimage {d : ℕ} {B : ParameterBall d} {R : BasinRecords B}
    {base : R.toBasinCoordinates.domain} (D : ConstantBasinDataDisk R base)
    {r : ℝ} {h : ℂ → S → S} (hh : DiskMotion r h)
    (heq : infinitesimalConjugacy (R.toBasinCoordinates.rat base).val (motionVelocity h) =
      familyDerivative (fun t => (R.toBasinCoordinates.rat (basinDiskParameter D t)).val) 0)
    {U : Set S} (hU : IsOpen U) (hX : HolomorphicVectorFieldOn U (motionVelocity h)) :
    HolomorphicVectorFieldOn ((R.toBasinCoordinates.rat base).val ⁻¹' U) (motionVelocity h) := by
  let C := R.toBasinCoordinates
  let f := C.rat base
  let X := motionVelocity h
  let F := fun t => (C.rat (basinDiskParameter D t)).val
  have hF : F 0 = f.val := by simp only [F, f, basinDiskParameter_zero D]
  let K := DegreeDefsSpec.criticalSet univ f.val
  have hK : K.Finite := by
    have hK' : range (fun i => B.criticalPoint i base.val) = K :=
      B.critical_exhaustive ⟨base.val, C.subset_ball base.property⟩
    rw [← hK']
    exact finite_range _
  have hf : Continuous f.val := continuous_iff_continuousAt.mpr
    fun p => ((rat_holomorphic f).2 p (mem_univ _)).1
  have hreg (p : S) (hp : f.val p ∈ U) (hn : p ∉ K) (c : SphereCoordinate)
      (hc : p ∈ (sphereCoordinate c).source) :
      AnalyticAt ℂ (sectionIn id c c X) (sphereCoordinate c p) := by
    let a := DegreeDefsSpec.degreeCoordinate (f.val p)
    have ha : f.val p ∈ (sphereCoordinate a).source := degreeCoordinate_source (f.val p)
    let z := sphereCoordinate c p
    let M := sphereMapIn f.val c a
    have hM : AnalyticAt ℂ M z :=
      germ_iff_analytic.mp (((sphereHolomorphicAt_iff_charts f.val p c a hc ha).mp
        ((rat_holomorphic f).2 p (mem_univ _))).2)
    have htarget := hX (f.val p) hp a ha
    have hMz : M z = sphereCoordinate a (f.val p) := by
      simp only [M, z, sphereMapIn, (sphereCoordinate c).left_inv hc]
    have hnum := ((show AnalyticAt ℂ (sectionIn id a a X) (M z) by rwa [hMz]).comp hM).sub
      (show AnalyticAt ℂ (sectionIn f.val c a (familyDerivative F 0)) z from
        hF ▸ holomorphic_family_derivative D p c a hc ha)
    have hden : deriv M z ≠ 0 := fun hz => hn ((critical_iff_chart_deriv f hc ha).mpr hz)
    refine (hnum.div hM.deriv hden).congr ?_
    have hcont := (coordinate_inverse_continuous c).continuousAt (x := z)
    have hsrc : ∀ᶠ w in 𝓝 z, f.val ((sphereCoordinate c).symm w) ∈ (sphereCoordinate a).source :=
      (hf.continuousAt.comp hcont) ((coordinate_open a).mem_nhds
        (by simpa only [Function.comp_apply, z, (sphereCoordinate c).left_inv hc] using ha))
    filter_upwards [hsrc, hM.deriv.continuousAt.eventually_ne hden] with w hw hwd
    let q := (sphereCoordinate c).symm w
    have hcq : q ∈ (sphereCoordinate c).source :=
      (sphereCoordinate c).map_target (coordinate_target c w)
    have hq := infinitesimalConjugacy_in f.val (rat_holomorphic f) X q c a hcq hw
    rw [heq, (sphereCoordinate c).right_inv (coordinate_target c w)] at hq
    have hq' : sectionIn f.val c a (familyDerivative F 0) w =
        sectionIn id a a X (M w) - deriv M w * sectionIn id c c X w := by
      have hInv := (sphereCoordinate a).left_inv hw
      change ClSectionSpec.sectionValueIn f.val a (familyDerivative F 0) q =
        ClSectionSpec.sectionValueIn id a X ((sphereCoordinate a).symm (M w)) -
          deriv M w * ClSectionSpec.sectionValueIn id c X q
      have hInv' : (sphereCoordinate a).symm (M w) = f.val q := hInv
      rwa [hInv']
    apply (div_eq_iff hwd).2
    simp only [Pi.sub_apply, Function.comp_apply, hq']
    ring
  intro p hp c hc
  change f.val p ∈ U at hp
  let z := sphereCoordinate c p
  have hz : (sphereCoordinate c).symm z = p := (sphereCoordinate c).left_inv hc
  have hnK : ∀ᶠ w in 𝓝 z, (sphereCoordinate c).symm w ∉ K \ {p} :=
    (coordinate_inverse_continuous c).continuousAt
      ((hK.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp [hz]))
  have hnU : ∀ᶠ w in 𝓝 z, f.val ((sphereCoordinate c).symm w) ∈ U :=
    (hf.comp (coordinate_inverse_continuous c)).continuousAt (hU.mem_nhds (by simpa only [Function.comp_apply, hz] using hp))
  refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
    (motionVelocity_continuous hh c).1.continuousAt
  filter_upwards [hnK.filter_mono nhdsWithin_le_nhds, hnU.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with w hwK hwU hwz
  let q := (sphereCoordinate c).symm w
  have hcw := (sphereCoordinate c).right_inv (coordinate_target c w)
  have hqp : q ≠ p := by
    intro he
    exact hwz (hcw.symm.trans (congrArg (sphereCoordinate c) he))
  have hw' := hreg q hwU (fun hq => hwK ⟨hq, hqp⟩) c
    ((sphereCoordinate c).map_target (coordinate_target c w))
  exact (hcw ▸ hw').differentiableAt

theorem basinInfinitesimalConjugacy : basinInfinitesimalConjugacy_type := by
  intro d B R base D C f X₀ b F c hexh
  obtain ⟨r, hr, hrD, k, hk, hkcont, hprops⟩ := basinMotionHomeomorph D hexh
  let e := (OrthonormalBasis.singleton (Fin 1) ℂ).repr
  let h : ℂ → S → S := fun t => k (e t)
  have hh : DiskMotion r h := motion_on_complex_disk hr hk hkcont
  have hc₀ (i : Fin (2 * d - 2)) : c i 0 = B.criticalPoint i base.val := by
    simp only [c, b, basinDiskParameter_zero D]
  have props (t : ℂ) (ht : t ∈ ball 0 r) :
      (∃ H : S ≃ₜ S, ∀ p, H p = h t p) ∧
      (∀ p, h t (f.val p) = F t (h t p)) ∧
      (∀ (j : BasinPhase B) p,
        p ∈ (C.phaseChart j).disk base.val (C.phaseRadius j.1) →
        h t p = ((C.phaseChart j).chart.symm
          ((b t).val, ((C.phaseChart j).chart (base.val, p)).2)).2) ∧
      ∀ i, h t (c i 0) = c i t := by
    have ht' : e t ∈ ball (0 : ClParamdefsSpec.ParameterSpace 1) r := by
      have he := e.dist_map t (0 : ℂ)
      rw [e.map_zero] at he
      exact mem_ball.mpr (he.symm ▸ mem_ball.mp ht)
    obtain ⟨hH, hconj, hphase, _, hlabels, _⟩ :=
      hprops ⟨e t, ball_subset_ball hrD ht'⟩ ht'
    rw [show b t = ⟨D.parameter t, D.mapsTo (ball_subset_ball hrD ht)⟩ from
      basinDiskParameter_at D (ball_subset_ball hrD ht)]
    have het : (OrthonormalBasis.singleton (Fin 1) ℂ).repr.symm (e t) = t :=
      e.symm_apply_apply t
    refine ⟨hH, ?_, ?_, ?_⟩
    · simpa only [F, b, h, basinDiskParameter_at D (ball_subset_ball hrD ht), het]
        using hconj
    · simpa only [h, het] using hphase
    · intro i
      rw [hc₀]
      simpa only [c, b, h, basinDiskParameter_at D (ball_subset_ball hrD ht), het]
        using hlabels i
  have heq := conjugacy_derivative D hh
    (show ∀ᶠ t in 𝓝 (0 : ℂ), _ from
      Filter.Eventually.mono (ball_mem_nhds (0 : ℂ) hr) fun t ht => (props t ht).2.1)
  let X := motionVelocity h
  have hX₀ : HolomorphicVectorFieldOn X₀ X :=
    holomorphic_phase_velocity D hh hrD (fun t ht => (props t ht).2.2.1)
  have hf : Continuous f.val := continuous_iff_continuousAt.mpr
    fun p => ((rat_holomorphic f).2 p (mem_univ _)).1
  have hOpen : IsOpen X₀ :=
    isOpen_iUnion (fun j => BasinPhaseChart.isOpen_disk _ (C.contains_closedBall base j))
  have hpre (n : ℕ) : HolomorphicVectorFieldOn (ratIterate f n ⁻¹' X₀) X := by
    induction n with
    | zero => exact hX₀
    | succ n ih =>
      have hopen := hOpen.preimage (hf.iterate n)
      exact holomorphic_velocity_preimage D hh heq hopen ih
  refine ⟨r, hrD, h, hh, props, (fun a => (motionVelocity_continuous hh a).1), heq, ?_,
    hpre, ?_⟩
  · intro i
    have hcEq : (fun t => h t (c i 0)) =ᶠ[𝓝 (0 : ℂ)] c i :=
      Filter.Eventually.mono (ball_mem_nhds (0 : ℂ) hr) fun t ht => (props t ht).2.2.2 i
    refine ⟨(hcEq.fun_comp (sphereCoordinate (DegreeDefsSpec.degreeCoordinate (c i 0)))).deriv_eq, ?_⟩
    have hcrit : c i 0 ∈ DegreeDefsSpec.criticalSet univ f.val := by
      have hK : range (fun j => B.criticalPoint j base.val) =
          DegreeDefsSpec.criticalSet univ f.val :=
        B.critical_exhaustive ⟨base.val, C.subset_ball base.property⟩
      rw [hc₀, ← hK]
      exact ⟨i, rfl⟩
    have hzero : sphereDifferential f.val (c i 0) = 0 :=
      (critical_iff_chart_deriv f (degreeCoordinate_source (c i 0))
        (degreeCoordinate_source (f.val (c i 0)))).mp hcrit
    have hi := congrFun heq (c i 0)
    change X (f.val (c i 0)) - sphereDifferential f.val (c i 0) * X (c i 0) = _ at hi
    simpa only [hzero, zero_mul, sub_zero] using hi
  · intro p hp
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hexh ▸ hp)
    exact hpre n p hn

end YeChenII
