import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.MobiusCounts
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.CountingBridge
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch23.MeromorphicOmittedNormality
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter D12Complex D12Complex.Mobius
open scoped Topology Classical
namespace FourVolumeAnalysis.Nevanlinna
open private coordinate_open coordinate_inverse_continuous from MathGenome.Internal.ComplexAnalysis.D12Complex.Ch07.SphereHolomorphic

theorem mobiusToInfinity : Expected.mobiusToInfinity := by
  intro a
  induction a using OnePoint.rec with
  | infty => exact ⟨1, by simp [Regular], by rw [mobiusMap_one]; rfl⟩
  | coe z =>
    refine ⟨!![0, 1; 1, -z], by simp [Regular, Matrix.det_fin_two], ?_⟩
    simp [mobiusMap, spherePair]

private def chart (p : RiemannSphere) : SphereCoordinate :=
  if p = sphereInfty then .reciprocal else .finite

private lemma mem_chart (p : RiemannSphere) :
    p ∈ (sphereCoordinate (chart p)).source := by
  unfold chart
  split
  next h => subst p; exact OnePoint.infty_ne_coe 0
  next h => exact h

private lemma mult_chart (F : Map) (z : ℂ)
    (h : PlaneSphereHolomorphicAt F z) :
    multiplicity F (F z) z =
      ((analyticOrderAt (fun w => sphereCoordinate (chart (F z)) (F w) -
        sphereCoordinate (chart (F z)) (F z)) z).map (Nat.cast : ℕ → ℤ)).untop₀.toNat := by
  simp only [multiplicity, Expected.multiplicity, ite_true, chart]
  by_cases hz : F z = sphereInfty
  · simp only [hz, ite_true]
    have ha : AnalyticAt ℂ (fun w => infinityCoordinate (F w)) z :=
      ((planeSphereHolomorphicAt_iff_chart F z .reciprocal
        (by rw [hz]; exact OnePoint.infty_ne_coe 0)).mp h).2.analyticAt
    have he : (fun w => infinityCoordinate (F w)) = (scalarFinitePart F)⁻¹ := by
      funext w
      change infinityCoordinate (F w) = (finiteCoordinate (F w))⁻¹
      rw [finiteCoordinate_eq_inv_infinityCoordinate, inv_inv]
    change (-(meromorphicOrderAt (scalarFinitePart F) z).untop₀).toNat =
      ((analyticOrderAt (fun w => infinityCoordinate (F w) - 0) z).map
        (Nat.cast : ℕ → ℤ)).untop₀.toNat
    simp only [sub_zero]
    rw [← ha.meromorphicOrderAt_eq, he, meromorphicOrderAt_inv]
    cases meromorphicOrderAt (scalarFinitePart F) z <;> simp
  · simp only [hz, ite_false]
    exact congrArg (fun n : WithTop ℤ => n.untop₀.toNat)
      (((planeSphereHolomorphicAt_finite h hz).analyticAt.sub
        (analyticAt_const (v := finiteCoordinate (F z)))).meromorphicOrderAt_eq)

private lemma chart_order (L I : RiemannSphere → RiemannSphere)
    (hL : SphereHolomorphicOn univ L) (hI : SphereHolomorphicOn univ I)
    (hi : Function.LeftInverse I L) (F : Map) (z : ℂ)
    (hF : PlaneSphereHolomorphicAt F z) :
    analyticOrderAt (fun w => sphereCoordinate (chart (L (F z))) (L (F w)) -
      sphereCoordinate (chart (L (F z))) (L (F z))) z =
    analyticOrderAt (fun w => sphereCoordinate (chart (F z)) (F w) -
      sphereCoordinate (chart (F z)) (F z)) z := by
  let p := F z
  let c := chart p
  let d := chart (L p)
  let C := sphereCoordinate c
  let D := sphereCoordinate d
  have hc : p ∈ C.source := mem_chart _
  have hd : L p ∈ D.source := mem_chart _
  let g := fun w => C (F w)
  let u := fun x => D (L (C.symm x))
  let v := fun y => C (I (D.symm y))
  have hg : AnalyticAt ℂ g z :=
    ((planeSphereHolomorphicAt_iff_chart F z c hc).mp hF).2.analyticAt
  have hu : AnalyticAt ℂ u (g z) :=
    ((sphereHolomorphicAt_iff_charts L p c d hc hd).mp (hL.2 p trivial)).2.analyticAt
  have he : u (g z) = D (L p) := by
    change D (L (C.symm (C p))) = _
    rw [C.left_inv hc]
  have hv : AnalyticAt ℂ v (u (g z)) := by
    rw [he]
    exact ((sphereHolomorphicAt_iff_charts I (L p) d c hd
      (by rw [hi p]; exact hc)).mp (hI.2 _ trivial)).2.analyticAt
  have ht : ContinuousAt (L ∘ C.symm) (g z) := by
    apply ContinuousAt.comp _ (coordinate_inverse_continuous c).continuousAt
    change ContinuousAt L (C.symm (C p))
    rw [C.left_inv hc]
    exact (hL.2 p trivial).1
  have hvu : v ∘ u =ᶠ[𝓝 (g z)] id := by
    have hm : (L ∘ C.symm) (g z) ∈ D.source := by
      change L (C.symm (C p)) ∈ D.source
      rwa [C.left_inv hc]
    filter_upwards [ht ((coordinate_open d).mem_nhds hm)] with x hx
    change C (I (D.symm (D (L (C.symm x))))) = x
    change L (C.symm x) ∈ D.source at hx
    rw [D.left_inv hx, hi, C.right_inv (by dsimp [C]; cases c <;> trivial)]
  have hne : deriv u (g z) ≠ 0 := by
    have hder := hvu.deriv_eq
    rw [deriv_comp _ hv.differentiableAt hu.differentiableAt, deriv_id] at hder
    intro hzero
    simp [hzero] at hder
  have hsub : AnalyticAt ℂ (fun x => u x - u (g z)) (g z) := hu.sub analyticAt_const
  refine Eq.trans (analyticOrderAt_congr (g := (fun x => u x - u (g z)) ∘ g) ?_) ?_
  · filter_upwards [hF.1 ((coordinate_open c).mem_nhds hc)] with w hw
    change D (L (F w)) - D (L p) = D (L (C.symm (C (F w)))) - u (g z)
    rw [C.left_inv hw, he]
  · rw [hsub.analyticOrderAt_comp hg, hu.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hne,
      one_mul]

theorem mobiusCounts : Expected.mobiusCounts := by
  intro M hM F hF
  obtain ⟨hL, hI, hi, _⟩ := mobiusMap_biholomorphic M hM
  have hP := scalarMeromorphic_planeSphereHolomorphic hF.1
  have hQ := MeromorphicOmittedNormality.planeSphereHolomorphicOn_comp hL hP
  obtain ⟨x, y, hxy⟩ := hF.2
  have hn : (mobiusMap M ∘ F) x ≠ (mobiusMap M ∘ F) y := hi.injective.ne hxy
  constructor
  · refine ⟨plane_scalarMeromorphic_of_no_infty_germ hQ
      (plane_no_infty_germ ⟨univ_nonempty, isOpen_univ, isPreconnected_univ⟩ hQ ?_), x, y, hn⟩
    intro he
    exact hn ((he (mem_univ x)).trans (he (mem_univ y)).symm)
  intro a
  have hm : ∀ z, multiplicity (mobiusMap M ∘ F) (mobiusMap M a) z = multiplicity F a z := by
    intro z
    by_cases hz : F z = a
    · subst a
      change multiplicity (mobiusMap M ∘ F) ((mobiusMap M ∘ F) z) z = _
      rw [mult_chart (mobiusMap M ∘ F) z (hQ.2 z trivial), mult_chart F z (hP.2 z trivial)]
      simp only [Function.comp_apply]
      rw [chart_order _ _ hL hI hi F z (hP.2 z trivial)]
    · simp only [multiplicity, Expected.multiplicity, Function.comp_apply,
        ite_eq_right (hi.injective.ne hz), ite_eq_right hz]
  refine ⟨hm, ?_, ?_⟩
  · funext r
    unfold Expected.counting
    rw [show Expected.multiplicity (mobiusMap M ∘ F) (mobiusMap M a) =
        Expected.multiplicity F a from funext hm]
  · funext r
    unfold Expected.reducedCounting
    rw [show Expected.multiplicity (mobiusMap M ∘ F) (mobiusMap M a) =
        Expected.multiplicity F a from funext hm]

end FourVolumeAnalysis.Nevanlinna
