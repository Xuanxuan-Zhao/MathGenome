import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClDriftgrowth
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.Annulus
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.Params
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Complex.Arg
import Batteries.Tactic.OpenPrivate

open Set Filter Function MeasureTheory
open scoped BigOperators Topology Interval
open D12Complex (SphereCoordinate sphereCoordinate)

noncomputable section

namespace YeChenII

open ClDriftgrowthSpec (ratDisk_tangent_holomorphic_type annulusIterate_drift_type
  annulusIterate_drift_integral_type)
open ClSectionSpec (sphereMapIn)
open ClParamdefsSpec (CoefficientIndex pairCoefficients normalizedCoefficients rationalChartDomain
  ratInCoefficientChart)
open ClRotationSpec (roundAnnulus)
open GermSpec

abbrev HolomorphicRatDisk : ClDriftgrowthSpec.HolomorphicRatDisk_type :=
  @ClDriftgrowthSpec.HolomorphicRatDisk
abbrev pullVectorField := ClDriftgrowthSpec.pullVectorField

open private analytic_germ from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private coordinate_open coordinate_inverse_continuous coordinate_target degreeCoordinate_source
  deriv_chart_comp from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClSection
open private projectivePoint_continuousAt coeffEvaluation from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.Params
open private rat_iterate_holomorphic cyclePhase cyclePhase_norm cycle_forward annulus_mul_mem
  sphere_subset_annulus plane_chart_analytic rat_chart_deriv_ne_zero rat_nonconstant_on_sphere contourIntegrand
  contourIntegrand_analytic biholomorphic_deriv_product from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.Annulus
open private stored_coefficient from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClQuadCalc

private theorem chart_projective (c : SphereCoordinate) (z : ℂ) :
    (sphereCoordinate c).symm z =
      match c with
      | .finite => RatdefsSpec.projectivePoint z 1
      | .reciprocal => RatdefsSpec.projectivePoint 1 z := by
  cases c with
  | finite =>
    change D12Complex.sphereFinite z = RatdefsSpec.projectivePoint z 1
    simp [RatdefsSpec.projectivePoint, DiskSpec.sphereFinite]
  | reciprocal =>
    change D12Complex.infinityParametrization z = RatdefsSpec.projectivePoint 1 z
    by_cases hz : z = 0 <;>
      simp [D12Complex.infinityParametrization,
        RatdefsSpec.projectivePoint, hz, DiskSpec.sphereFinite, DiskSpec.sphereInfty]

private theorem projective_finite {a b : ℂ} (hb : b ≠ 0) :
    sphereCoordinate .finite (RatdefsSpec.projectivePoint a b) = a / b := by
  simp [RatdefsSpec.projectivePoint, hb, sphereCoordinate, D12Complex.finiteChart,
    D12Complex.finiteCoordinate, DiskSpec.sphereFinite, D12Complex.sphereFinite]

private theorem projective_reciprocal {a b : ℂ} :
    sphereCoordinate .reciprocal (RatdefsSpec.projectivePoint a b) = b / a := by
  by_cases hb : b = 0
  · simp [RatdefsSpec.projectivePoint, hb, sphereCoordinate, D12Complex.infinityChart,
      D12Complex.infinityCoordinate, DiskSpec.sphereInfty, D12Complex.sphereInfty]
  · simp [RatdefsSpec.projectivePoint, hb, sphereCoordinate, D12Complex.infinityChart,
      D12Complex.infinityCoordinate, DiskSpec.sphereFinite, D12Complex.sphereFinite, inv_div]

private theorem normalized_analytic {d : ℕ} (i : CoefficientIndex d)
    {t : ℂ → rationalChartDomain i} (ht : AnalyticAt ℂ (fun τ => (t τ).val) 0)
    (k : CoefficientIndex d) :
    AnalyticAt ℂ (fun τ => normalizedCoefficients i (t τ).val k) 0 := by
  induction k using Fin.succAboveCases i with
  | x =>
    have hconst : (fun τ => normalizedCoefficients i (t τ).val i) = fun _ => (1 : ℂ) :=
      by
        funext τ
        exact @Fin.insertNth_apply_same (2 * d + 1) (fun _ => ℂ) i 1 (WithLp.ofLp (t τ).val)
    rw [hconst]
    exact analyticAt_const
  | p j =>
    let L := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (2 * d + 1) => ℂ)
    let P : ParameterSpace (2 * d + 1) →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj j).comp L.toContinuousLinearMap
    have heq : (fun τ => normalizedCoefficients i (t τ).val (i.succAbove j)) =
        P ∘ (fun τ => (t τ).val) :=
      by
        funext τ
        exact @Fin.insertNth_apply_succAbove (2 * d + 1) (fun _ => ℂ) i 1
          (WithLp.ofLp (t τ).val) j
    rw [heq]
    exact (P.analyticAt _).comp ht

private theorem evaluate_analytic {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E} {a : E → CoefficientIndex d → ℂ} {u v : E → ℂ}
    (ha : ∀ i, AnalyticAt ℂ (fun z => a z i) x)
    (hu : AnalyticAt ℂ u x) (hv : AnalyticAt ℂ v x) :
    AnalyticAt ℂ (fun z => coeffEvaluation (a z, (u z, v z))) x := by
  let j : Fin (d + 1) ⊕ Fin (d + 1) ≃ CoefficientIndex d :=
    finSumFinEquiv.trans (finCongr (by omega))
  have h (i : CoefficientIndex d) (k : Fin (d + 1)) :
      AnalyticAt ℂ (fun z => a z i * (u z ^ (k : ℕ) * v z ^ (d - (k : ℕ)))) x :=
    (ha i).mul ((hu.pow _).mul (hv.pow _))
  apply AnalyticAt.prod
  · change AnalyticAt ℂ (fun z =>
      ∑ k : Fin (d + 1), a z (j (.inl k)) * (u z ^ (k : ℕ) * v z ^ (d - (k : ℕ)))) x
    exact Finset.analyticAt_fun_sum _ fun k _ => h _ k
  · change AnalyticAt ℂ (fun z =>
      ∑ k : Fin (d + 1), a z (j (.inr k)) * (u z ^ (k : ℕ) * v z ^ (d - (k : ℕ)))) x
    exact Finset.analyticAt_fun_sum _ fun k _ => h _ k

private theorem disk_chart {d : ℕ} {g : ℂ → Rat d} (hg : HolomorphicRatDisk g)
    (c e : SphereCoordinate) (z : ℂ)
    (he : (g 0).val ((sphereCoordinate c).symm z) ∈ (sphereCoordinate e).source) :
    ContinuousAt (fun w : ℂ × ℂ => (g w.1).val ((sphereCoordinate c).symm w.2)) (0, z) ∧
      AnalyticAt ℂ (fun w : ℂ × ℂ => sphereCoordinate e ((g w.1).val
        ((sphereCoordinate c).symm w.2))) (0, z) := by
  obtain ⟨i, t, ht, hgt⟩ := hg
  let u : ℂ → ℂ := match c with | .finite => id | .reciprocal => fun _ => 1
  let v : ℂ → ℂ := match c with | .finite => fun _ => 1 | .reciprocal => id
  have huv (w : ℂ) : (u w, v w) ≠ 0 := by cases c <;> simp [u, v, Prod.ext_iff]
  let P : ℂ × ℂ → ℂ × ℂ := fun w =>
    coeffEvaluation (normalizedCoefficients i (t w.1).val, (u w.2, v w.2))
  have hP : AnalyticAt ℂ P (0, z) := by
    apply evaluate_analytic
    · have hfst : AnalyticAt ℂ (Prod.fst : ℂ × ℂ → ℂ) (0, z) := analyticAt_fst
      exact fun k => (normalized_analytic i ht k).comp_of_eq hfst rfl
    · cases c
      · exact analyticAt_snd
      · exact analyticAt_const
    · cases c
      · exact analyticAt_const
      · exact analyticAt_snd
  have hne : P (0, z) ≠ 0 := by
    have ha := (t 0).property (u z) (v z) (huv z)
    intro hZero
    obtain ha | hb := ha
    · exact ha (congrArg Prod.fst hZero)
    · exact hb (congrArg Prod.snd hZero)
  have hEq :
      (fun w : ℂ × ℂ => RatdefsSpec.projectivePoint (P w).1 (P w).2) =ᶠ[𝓝 (0, z)]
        (fun w => (g w.1).val ((sphereCoordinate c).symm w.2)) := by
    filter_upwards [continuous_fst.continuousAt.eventually hgt] with w hw
    change g w.1 = ratInCoefficientChart _ i (t w.1) at hw
    have hrep : (sphereCoordinate c).symm w.2 =
        RatdefsSpec.projectivePoint (u w.2) (v w.2) := by
      cases c <;> exact chart_projective _ _
    rw [hw, hrep]
    let M : RatdefsSpec.AdmissiblePair d :=
      ⟨(pairCoefficients d).symm (normalizedCoefficients i (t w.1).val), (t w.1).property⟩
    exact (evalHomogeneousPair_projectivePoint M _ _ (huv w.2)).symm
  refine ⟨((projectivePoint_continuousAt hne).comp hP.continuousAt).congr_of_eventuallyEq hEq.symm,
    ?_⟩
  have he' : RatdefsSpec.projectivePoint (P (0, z)).1 (P (0, z)).2 ∈
      (sphereCoordinate e).source := by
    have hh : RatdefsSpec.projectivePoint (P (0, z)).1 (P (0, z)).2 =
        (g 0).val ((sphereCoordinate c).symm z) := hEq.self_of_nhds
    rwa [hh]
  have hfst : AnalyticAt ℂ (fun w => (P w).1) (0, z) := analyticAt_fst.comp hP
  have hsnd : AnalyticAt ℂ (fun w => (P w).2) (0, z) := analyticAt_snd.comp hP
  apply AnalyticAt.congr _ (hEq.fun_comp (sphereCoordinate e))
  cases e with
  | finite =>
    have hb : (P (0, z)).2 ≠ 0 := by
      intro hb
      simp [RatdefsSpec.projectivePoint, hb, sphereCoordinate, D12Complex.finiteChart,
        DiskSpec.sphereInfty] at he'
    refine (hfst.div hsnd hb).congr ?_
    filter_upwards [hsnd.continuousAt.eventually_ne hb] with w hw
    exact (projective_finite hw).symm
  | reciprocal =>
    have ha : (P (0, z)).1 ≠ 0 := by
      intro ha
      have hb : (P (0, z)).2 ≠ 0 := fun hb => hne (Prod.ext ha hb)
      simp [RatdefsSpec.projectivePoint, ha, hb, sphereCoordinate, D12Complex.infinityChart,
        DiskSpec.sphereFinite, D12Complex.sphereFinite] at he'
    exact (hsnd.div hfst ha).congr (Eventually.of_forall fun _ => projective_reciprocal.symm)

private theorem deriv_along_pair {H : ℂ × ℂ → ℂ} {z : ℂ}
    (hH : DifferentiableAt ℂ H (0, z)) {u : ℂ → ℂ} (hu : DifferentiableAt ℂ u 0)
    (huz : u 0 = z) :
    deriv (fun τ => H (τ, u τ)) 0 =
      deriv (fun τ => H (τ, z)) 0 + deriv (fun w => H (0, w)) z * deriv u 0 := by
  let L := fderiv ℂ H (0, z)
  have hd : HasFDerivAt H L (0, u 0) := huz ▸ hH.hasFDerivAt
  have h₁ := (hd.comp_hasDerivAt 0 ((hasDerivAt_id (0 : ℂ)).prodMk hu.hasDerivAt)).deriv
  have h₂ := (hH.hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_id (0 : ℂ)).prodMk (hasDerivAt_const (0 : ℂ) z))).deriv
  have h₃ := (hH.hasFDerivAt.comp_hasDerivAt z
    ((hasDerivAt_const z (0 : ℂ)).prodMk (hasDerivAt_id z))).deriv
  change deriv (fun τ => H (τ, u τ)) 0 = L (1, deriv u 0) at h₁
  change deriv (fun τ => H (τ, z)) 0 = L (1, 0) at h₂
  change deriv (fun w => H (0, w)) z = L (0, 1) at h₃
  rw [h₁, h₂, h₃, show (1, deriv u 0) = (1, 0) + deriv u 0 • ((0 : ℂ), (1 : ℂ)) by simp,
    map_add, map_smul, smul_eq_mul, mul_comm (deriv u 0)]

private theorem deriv_slice {H : ℂ × ℂ → ℂ} {z : ℂ}
    (hH : AnalyticAt ℂ H (0, z)) :
    AnalyticAt ℂ (fun w => deriv (fun τ => H (τ, w)) 0) z := by
  have hZ : AnalyticAt ℂ (fun w : ℂ => ((0 : ℂ), w)) z := by fun_prop
  have hA := ((ContinuousLinearMap.apply ℂ ℂ (1, 0)).analyticAt _).comp (hH.fderiv.comp hZ)
  refine hA.congr ?_
  filter_upwards [hZ.continuousAt hH.eventually_analyticAt] with w hw
  exact (hw.differentiableAt.hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_id (0 : ℂ)).prodMk (hasDerivAt_const (0 : ℂ) w))).deriv.symm

theorem ratDisk_tangent_holomorphic : ratDisk_tangent_holomorphic_type := by
  intro d g hg p c e hc he
  let z := sphereCoordinate c p
  let H := fun w : ℂ × ℂ => sphereCoordinate e ((g w.1).val ((sphereCoordinate c).symm w.2))
  have hz : (sphereCoordinate c).symm z = p := (sphereCoordinate c).left_inv hc
  have hH := (disk_chart hg c e z (by rwa [hz])).2
  refine (deriv_slice hH).congr ?_
  have hnear : ∀ᶠ w in 𝓝 z, (g 0).val ((sphereCoordinate c).symm w) ∈
      (sphereCoordinate e).source := by
    have hC : ContinuousAt (fun w : ℂ => ((0 : ℂ), w)) z := by fun_prop
    exact ((disk_chart hg c e z (by rwa [hz])).1.comp hC)
      ((coordinate_open e).mem_nhds (by
        change (g 0).val ((sphereCoordinate c).symm z) ∈ (sphereCoordinate e).source
        rwa [hz]))
  filter_upwards [hnear] with w hw
  let q := (sphereCoordinate c).symm w
  have hW := disk_chart hg c e w hw
  have hC : AnalyticAt ℂ (fun τ : ℂ => (τ, w)) 0 := by fun_prop
  have hh : D12Complex.PlaneSphereHolomorphicAt (fun τ => (g τ).val q) 0 :=
    ⟨hW.1.comp_of_eq hC.continuousAt rfl, e, hw,
      analytic_germ.mpr (hW.2.comp_of_eq hC rfl)⟩
  exact (familyDerivative_in (fun τ => (g τ).val) 0 q e hh hw).symm

private theorem sphereMap_analytic {F : S → S} (hF : SphereHolomorphicOn univ F)
    {p : S} {c e : SphereCoordinate} (hc : p ∈ (sphereCoordinate c).source)
    (he : F p ∈ (sphereCoordinate e).source) :
    AnalyticAt ℂ (sphereMapIn F c e) (sphereCoordinate c p) :=
  analytic_germ.mp (((Germs.holomorphic_iff (M := .sphere) (N := .sphere) univ F).mp
    hF).2 p (mem_univ _) |>.2 c e hc he)

private theorem sphereDifferential_comp {F G : S → S}
    (hF : SphereHolomorphicOn univ F) (hG : SphereHolomorphicOn univ G) (p : S) :
    sphereDifferential (G ∘ F) p = sphereDifferential G (F p) * sphereDifferential F p := by
  let a := DegreeDefsSpec.degreeCoordinate p
  let b := DegreeDefsSpec.degreeCoordinate (F p)
  let c := DegreeDefsSpec.degreeCoordinate (G (F p))
  let x := sphereCoordinate a p
  have ha := degreeCoordinate_source p
  have hb := degreeCoordinate_source (F p)
  have hc := degreeCoordinate_source (G (F p))
  have hi := (sphereCoordinate a).left_inv ha
  let J := F ∘ (sphereCoordinate a).symm
  have hJ : J x = F p := congrArg F hi
  have hC : ContinuousAt J x :=
    ((hF.2 p (mem_univ _)).1.comp_of_eq (coordinate_inverse_continuous a).continuousAt hi)
  have hA := (sphereMap_analytic hF ha hb).differentiableAt
  have hB := (sphereMap_analytic hG hb hc).differentiableAt
  have h := deriv_chart_comp (F := J) (g := G) (t := x) (c := b) (d := c) hC
    (by rwa [hJ]) hA (by rwa [hJ])
  rw [hJ] at h
  exact h

private theorem sphereDifferential_id (p : S) : sphereDifferential id p = 1 := by
  let c := DegreeDefsSpec.degreeCoordinate p
  have h : sphereMapIn id c c = id :=
    funext fun z => (sphereCoordinate c).right_inv (coordinate_target c z)
  change deriv (sphereMapIn id c c) _ = 1
  rw [h, deriv_id]

private theorem disk_comp {d : ℕ} {g : ℂ → Rat d} (hg : HolomorphicRatDisk g)
    {u : ℂ → S} (hu : ContinuousAt u 0)
    (hu' : AnalyticAt ℂ (fun τ => sphereCoordinate (DegreeDefsSpec.degreeCoordinate (u 0))
      (u τ)) 0) :
    let F : ℂ → S := fun τ => (g τ).val (u τ)
    let e := DegreeDefsSpec.degreeCoordinate (F 0)
    (ContinuousAt F 0 ∧ AnalyticAt ℂ (fun τ => sphereCoordinate e (F τ)) 0) ∧
      deriv (fun τ => sphereCoordinate e (F τ)) 0 =
        familyDerivative (fun τ => (g τ).val) 0 (u 0) +
          sphereDifferential (g 0).val (u 0) *
            deriv (fun τ => sphereCoordinate (DegreeDefsSpec.degreeCoordinate (u 0)) (u τ)) 0 := by
  dsimp only
  let c := DegreeDefsSpec.degreeCoordinate (u 0)
  let e := DegreeDefsSpec.degreeCoordinate ((g 0).val (u 0))
  let v := fun τ => sphereCoordinate c (u τ)
  have hc := degreeCoordinate_source (u 0)
  have he := degreeCoordinate_source ((g 0).val (u 0))
  have h0 : (sphereCoordinate c).symm (v 0) = u 0 := (sphereCoordinate c).left_inv hc
  let H := fun w : ℂ × ℂ => sphereCoordinate e ((g w.1).val ((sphereCoordinate c).symm w.2))
  obtain ⟨hC, hA⟩ := disk_chart hg c e (v 0) (by rwa [h0])
  have hv : AnalyticAt ℂ (fun τ : ℂ => (τ, v τ)) 0 := analyticAt_id.prod hu'
  have heq : (fun τ => (g τ).val ((sphereCoordinate c).symm (v τ))) =ᶠ[𝓝 0]
      (fun τ => (g τ).val (u τ)) := by
    filter_upwards [hu ((coordinate_open c).mem_nhds hc)] with τ hτ
    exact congrArg (g τ).val ((sphereCoordinate c).left_inv hτ)
  refine ⟨⟨(hC.comp_of_eq hv.continuousAt rfl).congr_of_eventuallyEq heq.symm,
    (hA.comp_of_eq hv rfl).congr (heq.fun_comp (sphereCoordinate e))⟩, ?_⟩
  have hchain := deriv_along_pair (H := H) hA.differentiableAt hu'.differentiableAt rfl
  have hh := (heq.fun_comp (sphereCoordinate e)).deriv_eq
  change deriv (fun τ => H (τ, v τ)) 0 = deriv (fun τ => sphereCoordinate e ((g τ).val (u τ))) 0 at hh
  change deriv (fun τ => H (τ, v τ)) 0 = _ at hchain
  rw [hh] at hchain
  simp only [H, h0] at hchain
  exact hchain

private theorem disk_iterate_analytic {d : ℕ} {g : ℂ → Rat d} (hg : HolomorphicRatDisk g)
    (n : ℕ) (p : S) :
    let u := fun τ => ratIterate (g τ) n p
    ContinuousAt u 0 ∧ AnalyticAt ℂ (fun τ =>
      sphereCoordinate (DegreeDefsSpec.degreeCoordinate (u 0)) (u τ)) 0 := by
  change ContinuousAt (fun τ => ((g τ).val^[n]) p) 0 ∧
    AnalyticAt ℂ (fun τ => sphereCoordinate (DegreeDefsSpec.degreeCoordinate (((g 0).val^[n]) p))
      (((g τ).val^[n]) p)) 0
  induction n with
  | zero => simpa only [iterate_zero, id_eq] using
      ⟨continuousAt_const, analyticAt_const (v := sphereCoordinate (DegreeDefsSpec.degreeCoordinate p) p)⟩
  | succ n ih =>
    simp only [iterate_succ_apply']
    exact (disk_comp hg ih.1 ih.2).1

private theorem iterate_velocity {d : ℕ} {g : ℂ → Rat d} (hg : HolomorphicRatDisk g)
    (n : ℕ) (p : S) :
    familyDerivative (fun τ => ratIterate (g τ) (n + 1)) 0 p =
      familyDerivative (fun τ => (g τ).val) 0 (ratIterate (g 0) n p) +
        sphereDifferential (g 0).val (ratIterate (g 0) n p) *
          familyDerivative (fun τ => ratIterate (g τ) n) 0 p := by
  have h := disk_iterate_analytic hg n p
  change deriv (fun τ => sphereCoordinate (DegreeDefsSpec.degreeCoordinate
    (((g 0).val^[n+1]) p)) (((g τ).val^[n+1]) p)) 0 = _
  simp only [iterate_succ_apply']
  exact (disk_comp hg h.1 h.2).2

private theorem iterate_differential_succ {d : ℕ} (f : Rat d) (n : ℕ) (p : S) :
    sphereDifferential (ratIterate f (n + 1)) p =
      sphereDifferential f.val (ratIterate f n p) * sphereDifferential (ratIterate f n) p := by
  change sphereDifferential (f.val^[n+1]) p = _
  rw [iterate_succ']
  exact sphereDifferential_comp (rat_iterate_holomorphic f n) (rat_holomorphic f) p

private theorem iterate_drift {d : ℕ} {g : ℂ → Rat d} (hg : HolomorphicRatDisk g)
    (p : S) (hReg : ∀ j : ℕ, sphereDifferential (g 0).val (ratIterate (g 0) j p) ≠ 0)
    (n : ℕ) :
    let f := g 0
    let Y : SectionAlong id := fun x =>
      familyDerivative (fun τ => (g τ).val) 0 x / sphereDifferential f.val x
    familyDerivative (fun τ => ratIterate (g τ) n) 0 p /
        sphereDifferential (ratIterate f n) p =
      ∑ j ∈ Finset.range n, pullVectorField (ratIterate f j) Y p := by
  have hD (k : ℕ) : sphereDifferential (ratIterate (g 0) k) p ≠ 0 := by
    induction k with
    | zero => exact (sphereDifferential_id p).symm ▸ one_ne_zero
    | succ k ih => rw [iterate_differential_succ]; exact mul_ne_zero (hReg k) ih
  dsimp only
  induction n with
  | zero =>
    change deriv (fun _ : ℂ => sphereCoordinate (DegreeDefsSpec.degreeCoordinate p) p) 0 /
      sphereDifferential id p = ∑ j ∈ Finset.range 0, _
    simp
  | succ n ih =>
    rw [iterate_velocity hg, iterate_differential_succ, Finset.sum_range_succ, ← ih]
    change (_ + _ * _) / (_ * _) = _ / _ + (_ / _) / _
    field_simp [hReg n, hD n]
    ring

private theorem chart_pos (h : ClAnnulusdefsSpec.IsRotationAnnulusChart f U m r R φ ψ multiplier) :
    0 < m := h.1.2.1

private def cycleIndex {m : ℕ} (hm : 0 < m) (j : ℕ) : Fin m := ⟨j % m, Nat.mod_lt _ hm⟩

private theorem cycleIndex_succ {m : ℕ} (hm : 0 < m) (j : ℕ) :
    cycleIndex hm (j+1) = annulusCycleNext (cycleIndex hm j) := by
  apply Fin.ext
  exact (Nat.mod_add_mod j m 1).symm

private theorem cycleIndex_zero {m : ℕ} (hm : 0 < m) : (cycleIndex hm 0).val = 0 :=
  Nat.zero_mod _

private theorem cycleTrace_zero {d m : ℕ} (f : Rat d) (φ : ℂ → S) (hm : 0 < m) :
    annulusCycleChart f φ (cycleIndex hm 0) = φ := by
  funext z
  change (f.val^[0 % m]) (φ z) = φ z
  simp

private theorem orbit_contour {d m : ℕ} {f : Rat d} {U : Set S} {r R s : ℝ}
    {φ : ℂ → S} {ψ : S → ℂ} {multiplier : ℂ}
    (h : IsRotationAnnulusChart f U m r R φ ψ multiplier)
    (hs : IsAnnulusContourRadius f m φ r R s) {p : S} (hp : p ∈ annulusCircle φ s) (j : ℕ) :
    ratIterate f j p ∈ annulusCircle (annulusCycleChart f φ (cycleIndex (chart_pos h) j)) s := by
  induction j with
  | zero => rwa [cycleTrace_zero]
  | succ j ih =>
    rw [cycleIndex_succ]
    change (f.val^[j+1]) p ∈ annulusCircle
      (annulusCycleChart f φ (annulusCycleNext (cycleIndex (chart_pos h) j))) s
    rw [iterate_succ_apply']
    exact ((annulusContours_geometry h hs).2 (cycleIndex (chart_pos h) j)).2.2.2.2.2.2.1.mapsTo ih

theorem annulusIterate_drift : annulusIterate_drift_type := by
  intro d m g U r R s φ ψ multiplier hg h hs N _ p hp
  apply iterate_drift hg p
  intro j
  have hc := orbit_contour h hs hp j
  have hcrit := (annulusContours_geometry h hs).2 (cycleIndex (chart_pos h) j) |>.2.2.2.2.1
  exact rat_chart_deriv_ne_zero (g 0) (fun hm => Set.disjoint_left.mp hcrit hc hm)
    (degreeCoordinate_source _) (degreeCoordinate_source _)

private theorem contourIntegrand_section {V : Set S} (F : ℂ → S)
    (q : SphereQuadraticDifferential V) (X : SectionAlong id) {z : ℂ} (hz : F z ∈ V) :
    contourIntegrand F (sphereQuadraticContract q (sectionVectorField X)) z =
      q.coefficient ⟨F z, hz⟩ * X (F z) *
        deriv (sphereCoordinate (DegreeDefsSpec.degreeCoordinate (F z)) ∘ F) z := by
  rw [contourIntegrand, dite_eq_left hz]
  change q.coefficient ⟨F z, hz⟩ * vectorFieldSection (sectionVectorField X) (F z) * _ = _
  rw [show vectorFieldSection (sectionVectorField X) = X from sphereVectorFieldEquiv.right_inv X]

private theorem stored_pull_coefficient {U V : Set S} (f : S → S)
    (q : SphereQuadraticDifferential V) {p : S} (hp : p ∈ U) (hy : f p ∈ V) :
    (sphereQuadraticPull f q).coefficient ⟨p, hp⟩ =
      q.coefficient ⟨f p, hy⟩ * sphereDifferential f p ^ 2 := by
  let c := DegreeDefsSpec.degreeCoordinate p
  let e := DegreeDefsSpec.degreeCoordinate (f p)
  have hx := (sphereCoordinate c).left_inv (degreeCoordinate_source p)
  change ClQuadSpec.planeSphereQuadraticPull (f ∘ (sphereCoordinate c).symm) q
    (sphereCoordinate c p) = _
  unfold ClQuadSpec.planeSphereQuadraticPull ClQuadSpec.quadraticPull
  simp only [Function.comp_apply, hx]
  exact congrArg (fun w => w * sphereDifferential f p ^ 2) (stored_coefficient q ⟨f p, hy⟩)

private theorem contour_transport {d m : ℕ} {f : Rat d} {U : Set S} {r R : ℝ}
    {φ : ℂ → S} {ψ : S → ℂ} {multiplier : ℂ}
    (h : IsRotationAnnulusChart f U m r R φ ψ multiplier)
    (j : Fin m) (X : SectionAlong id) {z : ℂ} (hz : z ∈ roundAnnulus r R) :
    let F := annulusCycleChart (m := m) f φ
    let Q := annulusCycleQuadratic (m := m) f φ r R
    let k := annulusCycleNext j
    let a := cyclePhase j multiplier
    contourIntegrand (F j) (sphereQuadraticContract (Q j)
      (sectionVectorField (pullVectorField f.val X))) z =
    a * contourIntegrand (F k) (sphereQuadraticContract (Q k) (sectionVectorField X)) (a * z) := by
  dsimp only
  let F := annulusCycleChart (m := m) f φ
  let Q := annulusCycleQuadratic (m := m) f φ r R
  let V := annulusCycleDomain (m := m) f φ r R
  let k := annulusCycleNext j
  let a := cyclePhase j multiplier
  let p := F j z
  let c := DegreeDefsSpec.degreeCoordinate p
  let e := DegreeDefsSpec.degreeCoordinate (f.val p)
  have ha : ‖a‖ = 1 := cyclePhase_norm j h.2.2.2.2.2.2.2.2.1
  have hw : a * z ∈ roundAnnulus r R := annulus_mul_mem ha hz
  have heq : f.val p = F k (a * z) := cycle_forward h j hz
  have hp : p ∈ V j := ⟨z, hz, rfl⟩
  have hy : F k (a * z) ∈ V k := ⟨a * z, hw, rfl⟩
  have hc := degreeCoordinate_source p
  have he := degreeCoordinate_source (f.val p)
  have hj := (annulusCycle_conformal h).2 j |>.2.1
  have hk := (annulusCycle_conformal h).2 k |>.2.1
  have hA := (plane_chart_analytic hj hz hc).differentiableAt
  have hB := (sphereMap_analytic (rat_holomorphic f) hc he).differentiableAt
  have hchain := deriv_chart_comp (F := F j) (g := f.val) (c := c) (d := e)
    (hj.2 z hz).1 hc hA hB
  have hlocal : (fun w => sphereCoordinate e (f.val (F j w))) =ᶠ[𝓝 z]
      (fun w => sphereCoordinate e (F k (a * w))) :=
    (show ∀ᶠ w in 𝓝 z, w ∈ roundAnnulus r R from hj.1.mem_nhds hz).mono fun _ hw => congrArg (sphereCoordinate e) (cycle_forward h j hw)
  rw [hlocal.deriv_eq] at hchain
  have he' : F k (a * z) ∈ (sphereCoordinate e).source := heq ▸ he
  have haD : HasDerivAt (fun w : ℂ => a * w) a z := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id z).const_mul a
  have hrot := ((plane_chart_analytic hk hw he').differentiableAt.hasDerivAt.comp z haD).deriv
  change deriv (fun w => sphereCoordinate e (F k (a * w))) z = _ at hrot
  rw [hrot] at hchain
  have hpull := stored_pull_coefficient f.val (Q k) hp (heq.symm ▸ hy)
  have hQ : sphereQuadraticPull (U := V j) f.val (Q k) = Q j :=
    (annulusQuadratic_invariant h j).2.2
  rw [hQ] at hpull
  have hD : sphereDifferential f.val p ≠ 0 := by
    obtain ⟨G, hG, hm, _, hinv⟩ := (annulusCycle_conformal h).2 j |>.2.2.2.2.2.2.2
    have hf := (annulusCycle_conformal h).2 j |>.2.2.2.2.2.2.1
    have hprod := biholomorphic_deriv_product (M := .sphere) (N := .sphere)
      hf hG hm hinv.1 hp hc he
    exact fun hd => by
      change _ * sphereDifferential f.val p = 1 at hprod
      rw [hd, mul_zero] at hprod
      exact zero_ne_one hprod
  rw [contourIntegrand_section _ _ _ hp, contourIntegrand_section _ _ _ hy, hpull]
  change _ * (X (f.val p) / sphereDifferential f.val p) * _ = _
  rw [← mul_assoc, pow_two, mul_assoc ((Q k).coefficient ⟨f.val p, _⟩),
    mul_assoc (sphereDifferential f.val p), mul_div_cancel₀ _ hD]
  have hchain' :
      deriv (sphereCoordinate e ∘ F k) (a * z) * a =
        sphereDifferential f.val p * deriv (sphereCoordinate c ∘ F j) z := hchain
  rw [show DegreeDefsSpec.degreeCoordinate (F k (a * z)) = e from
    congrArg DegreeDefsSpec.degreeCoordinate heq.symm]
  calc
    _ = (Q k).coefficient ⟨f.val p, heq.symm ▸ hy⟩ * X (f.val p) *
          (sphereDifferential f.val p * deriv (sphereCoordinate c ∘ F j) z) := by ring
    _ = _ := by
      rw [← hchain']
      have hCoeff : (Q k).coefficient ⟨f.val p, heq.symm ▸ hy⟩ =
          (Q k).coefficient ⟨F k (a * z), hy⟩ :=
        congrArg (Q k).coefficient (Subtype.ext heq)
      rw [hCoeff, show X (f.val p) = X (F k (a * z)) from congrArg X heq]
      change _ = a * ((Q k).coefficient ⟨F k (a * z), hy⟩ * X (F k (a * z))) *
        deriv (sphereCoordinate e ∘ F k) (a * z)
      ring

private theorem pull_iterate_succ {d : ℕ} (f : Rat d) (X : SectionAlong id) (n : ℕ) :
    pullVectorField (ratIterate f (n + 1)) X =
      pullVectorField f.val (pullVectorField (ratIterate f n) X) := by
  funext p
  have h : ratIterate f (n + 1) = ratIterate f n ∘ f.val := iterate_succ _ _
  rw [h]
  change X (ratIterate f n (f.val p)) / sphereDifferential (ratIterate f n ∘ f.val) p =
    (X (ratIterate f n (f.val p)) / sphereDifferential (ratIterate f n) (f.val p)) /
      sphereDifferential f.val p
  have hd := sphereDifferential_comp (rat_holomorphic f) (rat_iterate_holomorphic f n) p
  change sphereDifferential (ratIterate f n ∘ f.val) p = _ at hd
  rw [hd, div_div]
  rfl

private theorem pull_iterate_zero {d : ℕ} (f : Rat d) (X : SectionAlong id) :
    pullVectorField (ratIterate f 0) X = X := by
  funext p
  change X p / sphereDifferential id p = X p
  rw [sphereDifferential_id, div_one]

private theorem circle_mul_mem {s : ℝ} {a z : ℂ} (ha : ‖a‖ = 1)
    (hz : z ∈ Metric.sphere (0 : ℂ) s) : a * z ∈ Metric.sphere (0 : ℂ) s := by
  simpa [Metric.mem_sphere, dist_zero_right, norm_mul, ha] using hz

private theorem circleIntegral_rotate (W : ℂ → ℂ) (s : ℝ) {a : ℂ} (ha : ‖a‖ = 1) :
    circleIntegral (fun z => a * W (a * z)) 0 s = circleIntegral W 0 s := by
  let θ := Complex.arg a
  have hθ : Complex.exp ((θ : ℂ) * Complex.I) = a := by
    simpa [θ, ha] using Complex.norm_mul_exp_arg_mul_I a
  have hrot (t : ℝ) : circleMap 0 s (t + θ) = a * circleMap 0 s t := by
    simp only [circleMap, zero_add, Complex.ofReal_add, add_mul, Complex.exp_add, hθ]
    ring
  let G : ℝ → ℂ := fun t => (circleMap 0 s t * Complex.I) * W (circleMap 0 s t)
  have hper : Periodic G (2 * Real.pi) := fun t => by
    dsimp [G]
    rw [periodic_circleMap 0 s t]
  calc
    _ = ∫ t in 0..2 * Real.pi, G (t + θ) := by
      unfold circleIntegral
      apply intervalIntegral.integral_congr
      intro t _
      simp only [G, hrot, deriv_circleMap, smul_eq_mul]
      ring
    _ = ∫ t in θ..θ + 2 * Real.pi, G t := by
      rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (2 * Real.pi) θ]
    _ = circleIntegral W 0 s := by
      simpa only [zero_add, G, circleIntegral, deriv_circleMap, smul_eq_mul, sub_zero] using
        hper.intervalIntegral_add_eq θ 0

private theorem cycleNext_add {m : ℕ} (h : 0 < m) (j : Fin m) (n : ℕ) :
    cycleIndex h ((annulusCycleNext j).val + n) = cycleIndex h (j.val + (n+1)) := by
  apply Fin.ext
  change ((j.val + 1) % m + n) % m = (j.val + (n+1)) % m
  rw [Nat.mod_add_mod]
  congr 1
  omega

private theorem sum_cycle {m : ℕ} (hm : 0 < m) (A : Fin m → ℂ) (N : ℕ) :
    (∑ i ∈ Finset.range (m * N), A (cycleIndex hm i)) = (N : ℂ) * ∑ j, A j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun i => A (cycleIndex hm (m * N + i))) m]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    apply Fin.ext
    simp [cycleIndex, Nat.add_mod, Nat.mod_eq_of_lt i.isLt]

theorem annulusIterate_drift_integral : annulusIterate_drift_integral_type := by
  classical
  intro d m g U r R s φ ψ multiplier hg h hs N hN
  dsimp only
  let f := g 0
  let hm := chart_pos h
  let j₀ := cycleIndex hm 0
  let F := annulusCycleChart (m := m) f φ
  let Q := annulusCycleQuadratic (m := m) f φ r R
  let Y : holomorphicSections f.val := ⟨_, ratDisk_tangent_holomorphic g hg⟩
  let X : SectionAlong id := fun p => Y.val p / sphereDifferential f.val p
  let W := fun n j => contourIntegrand (F j) (sphereQuadraticContract (Q j)
    (sectionVectorField (pullVectorField (ratIterate f n) X)))
  have hsub := sphere_subset_annulus hs.1 hs.2.1
  have hs₀ : 0 ≤ s := (lt_of_le_of_lt h.2.1 hs.1).le
  have hZero (j) : W 0 j = contourIntegrand (F j)
      (sphereQuadraticContract (Q j) (annulusTangentQuotient f Y.val)) := by
    dsimp only [W]
    rw [pull_iterate_zero]
    rfl
  have hStep (n j) :
      EqOn (W (n+1) j) (fun z => cyclePhase j multiplier *
        W n (annulusCycleNext j) (cyclePhase j multiplier * z)) (Metric.sphere 0 s) := by
    intro z hz
    dsimp only [W]
    rw [pull_iterate_succ]
    exact contour_transport h j _ (hsub hz)
  have hCont (n : ℕ) (j : Fin m) : ContinuousOn (W n j) (Metric.sphere 0 s) := by
    induction n generalizing j with
    | zero =>
      rw [hZero]
      intro z hz
      have hF := (annulusCycle_conformal h).2 j |>.2.1
      obtain ⟨k, hk, hfk, _, hi⟩ := (annulusCycle_conformal h).2 j |>.2.2.2.2.2.2.2
      have hf := (annulusCycle_conformal h).2 j |>.2.2.2.2.2.2.1
      have hregular : ∀ᶠ w in 𝓝 z, F j w ∉ criticalSet univ f.val := by
        filter_upwards [hF.1.mem_nhds (hsub hz)] with w hw hcrit
        have hp : F j w ∈ annulusCycleDomain f φ r R j := ⟨w, hw, rfl⟩
        have hc := degreeCoordinate_source (F j w)
        have he := degreeCoordinate_source (f.val (F j w))
        have hprod := biholomorphic_deriv_product (M := .sphere) (N := .sphere)
          hf hk hfk hi.1 hp hc he
        have hd := (Germs.derivative_order (M := .sphere) (N := .sphere) _ _
          (rat_holomorphic f) (by
            exact rat_nonconstant_on_sphere f) (mem_univ _) hc he).2.mp hcrit
        rw [hd, mul_zero] at hprod
        exact zero_ne_one hprod
      exact (contourIntegrand_analytic f hF (mapsTo_image _ _)
        (annulusQuadratic_invariant h j).1 Y (hsub hz) hregular).continuousAt.continuousWithinAt
    | succ n ih =>
      have ha := cyclePhase_norm j h.2.2.2.2.2.2.2.2.1
      have hC : Continuous (fun z : ℂ => cyclePhase j multiplier * z) := by fun_prop
      exact (continuousOn_const.mul ((ih (annulusCycleNext j)).comp hC.continuousOn
        (fun _ hz => circle_mul_mem ha hz))).congr (hStep n j)
  have hInt (n : ℕ) (j : Fin m) :
      circleIntegral (W n j) 0 s =
        circleIntegral (W 0 (cycleIndex hm (j.val + n))) 0 s := by
    induction n generalizing j with
    | zero =>
      have hj : cycleIndex hm (j.val + 0) = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
      rw [hj]
    | succ n ih =>
      rw [circleIntegral.integral_congr hs₀ (hStep n j),
        circleIntegral_rotate _ _ (cyclePhase_norm j h.2.2.2.2.2.2.2.2.1),
        ih, cycleNext_add]
  have hφ : F j₀ = φ := cycleTrace_zero f φ hm
  let Z : SectionAlong id := fun p =>
    familyDerivative (fun τ => ratIterate (g τ) (m * N)) 0 p /
      sphereDifferential (ratIterate f (m * N)) p
  refine ⟨Y.property, ?_⟩
  change (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    circleIntegral (contourIntegrand φ (sphereQuadraticContract (Q j₀) (sectionVectorField Z))) 0 s =
      (N : ℂ) * annulusRotationFunctional f m φ r R s Y
  have hEq : EqOn (contourIntegrand φ (sphereQuadraticContract (Q j₀) (sectionVectorField Z)))
      (∑ j ∈ Finset.range (m * N), W j j₀) (Metric.sphere 0 s) := by
    intro z hz
    have hZ := annulusIterate_drift g hg h hs N hN (φ z) ⟨z, hz, rfl⟩
    have hp : φ z ∈ annulusCycleDomain f φ r R j₀ := ⟨z, hsub hz, congrFun hφ z⟩
    rw [contourIntegrand_section _ _ _ hp]
    have hs' (n : ℕ) : W n j₀ z = (Q j₀).coefficient ⟨φ z, hp⟩ *
        pullVectorField (ratIterate f n) X (φ z) *
        deriv (sphereCoordinate (DegreeDefsSpec.degreeCoordinate (φ z)) ∘ φ) z := by
      unfold W
      generalize hF : F j₀ = J at hφ ⊢
      subst J
      exact contourIntegrand_section _ _ _ hp
    change Z (φ z) = ∑ j ∈ Finset.range (m * N), pullVectorField (ratIterate f j) X (φ z) at hZ
    rw [hZ, Finset.mul_sum, Finset.sum_mul, Finset.sum_apply]
    exact Finset.sum_congr rfl fun n _ => (hs' n).symm
  rw [circleIntegral.integral_congr hs₀ hEq]
  simp only [Finset.sum_apply]
  rw [circleIntegral.integral_fun_sum (fun i _ => (hCont i j₀).circleIntegrable hs₀)]
  let A : Fin m → ℂ := fun j => circleIntegral (W 0 j) 0 s
  have hcycle : (∑ i ∈ Finset.range (m * N), circleIntegral (W i j₀) 0 s) =
      (N : ℂ) * ∑ j, A j := by
    rw [← sum_cycle hm A N]
    apply Finset.sum_congr rfl
    intro n _
    simpa only [j₀, cycleIndex_zero, zero_add] using hInt n j₀
  rw [hcycle]
  have hI : annulusRotationFunctional f m φ r R s Y =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∑ j, A j := by
    unfold A
    simp_rw [hZero]
    rfl
  rw [hI]
  ring

end YeChenII
