import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.LatIndependent
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.LatTime
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtJointMinimum
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.CylIntegral
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.LatTime
open Filter Set MeasureTheory Function
open scoped Topology

noncomputable section

set_option maxHeartbeats 1500000

namespace YeChenII

open DiskSpec CoefficientSpec DegreeDefsSpec RatdefsSpec LimitSpec MobiusSpec
open RtTranslationsSpec RtJointStepsSpec RtJointMinimumSpec RtTwoSpec RtCylDataSpec
open CylIntegralSpec

open private local_degree_conjugacy rat_componentwise_nonconstant from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Deform

private def markedCoordinate (p q : MobiusTriple) : S ≃ₜ S where
  toFun := mobiusNormalization p q
  invFun := mobiusNormalization q p
  left_inv := (mobiusNormalization_inverse p q).2.2.1
  right_inv := (mobiusNormalization_inverse p q).2.2.2
  continuous_toFun := continuous_iff_continuousAt.mpr fun x =>
    ((mobiusNormalization_inverse p q).1.2 x trivial).1
  continuous_invFun := continuous_iff_continuousAt.mpr fun x =>
    ((mobiusNormalization_inverse p q).2.1.2 x trivial).1

private theorem affineMap_exists {d : ℕ} (hd : 2 ≤ d) (g : Rat d)
    (p q : MobiusTriple) (hp₀ : p.val.1 ∈ criticalSet univ g.val)
    (hp₁ : p.val.2.1 ∈ criticalSet univ g.val) (hq₀ : q.val.1 = sphereInfty)
    (hq₁ : q.val.2.1 = sphereFinite 0) :
    ∃ f : AffineReturnMap,
      f.degree = d ∧ f.finiteCriticalPoint = 0 ∧
        f.map.val = markedCoordinate p q ∘ g.val ∘ (markedCoordinate p q).symm := by
  let H := markedCoordinate p q
  have hM (a b : MobiusTriple) : ∃ r : Rat 1, r.val = mobiusNormalization a b := by
    obtain ⟨M, hM, he⟩ := (mobiusNormalization_unique a b).1
    exact (degree_one_iff_mobius _).2 ⟨M, hM, he⟩
  obtain ⟨A, hA⟩ := hM p q
  obtain ⟨B, hB⟩ := hM q p
  obtain ⟨gB, hgB⟩ := rat_comp g B
  obtain ⟨AgB, hAgB⟩ := rat_comp A gB
  have castRat {m n : ℕ} (e : m = n) (r : Rat m) : ∃ r' : Rat n, r'.val = r.val := by
    subst n
    exact ⟨r, rfl⟩
  obtain ⟨f, hf⟩ := castRat (show 1 * (d * 1) = d by simp) AgB
  have hf : f.val = H ∘ g.val ∘ H.symm := by
    rw [hf, hAgB, hgB, hA, hB]
    rfl
  have hdeg (x : S) : DegreeDefsSpec.localDegree f.val (H x) = DegreeDefsSpec.localDegree g.val x :=
    local_degree_conjugacy H (rat_holomorphic g) (rat_holomorphic f)
      (rat_componentwise_nonconstant g) (rat_componentwise_nonconstant f) hf x
  have hmark₀ : H p.val.1 = sphereInfty :=
    (mobiusNormalization_unique p q).2.1.trans hq₀
  have hmark₁ : H p.val.2.1 = sphereFinite 0 :=
    (mobiusNormalization_unique p q).2.2.1.trans hq₁
  have hc₀ : sphereInfty ∈ criticalSet univ f.val := by
    refine ⟨trivial, ?_⟩
    rw [← hmark₀, hdeg]
    exact hp₀.2
  have hc₁ : sphereFinite 0 ∈ criticalSet univ f.val := by
    refine ⟨trivial, ?_⟩
    rw [← hmark₁, hdeg]
    exact hp₁.2
  exact ⟨⟨d, hd, f, 0, hc₀, hc₁⟩, rfl, rfl, hf⟩


private theorem iterate_markedCoordinate {d : ℕ} {g : Rat d} {f : AffineReturnMap}
    {p q : MobiusTriple}
    (hf : f.map.val = markedCoordinate p q ∘ g.val ∘ (markedCoordinate p q).symm)
    (j : ℕ) (x : S) :
    (f.map.val^[j]) x = markedCoordinate p q
      ((g.val^[j]) ((markedCoordinate p q).symm x)) := by
  let H := markedCoordinate p q
  have hs : Semiconj H.symm f.map.val g.val := by
    intro x
    have hf' : f.map.val = H ∘ g.val ∘ H.symm := hf
    simp only [hf', comp_apply, Homeomorph.symm_apply_apply]
  have he := hs.iterate_right j x
  apply H.symm.injective
  change H.symm ((f.map.val^[j]) x) = H.symm (H ((g.val^[j]) (H.symm x)))
  rw [Homeomorph.symm_apply_apply]
  exact he


private theorem sphereFinite_finiteChart_of_ne {x : S} (h : x ≠ sphereInfty) :
    sphereFinite (finiteChart x) = x := by
  induction x using OnePoint.rec with
  | infty => exact (h rfl).elim
  | coe z => rfl

private theorem finiteChart_mem {x : S} (h : x ≠ sphereInfty) :
    x ∈ finiteChart.source := by
  rw [← sphereFinite_finiteChart_of_ne h]
  exact OnePoint.coe_ne_infty _

private theorem returnStep_eq {f : S → S} {k : ℕ} {p : ℂ}
    (h : (f^[k]) (sphereFinite p) ≠ sphereInfty) :
    RtTwoSpec.returnStep f k p = finiteChart ((f^[k]) (sphereFinite p)) - p := by
  unfold RtTwoSpec.returnStep
  rw [← sphereFinite_finiteChart_of_ne h]
  rfl

private theorem realizedScale {f : S → S} {k : ℕ} {p s e : ℂ} (hs : s ≠ 0)
    (h : (f^[k]) (RtTwoSpec.returnChart p s e) ≠ sphereInfty) :
    RtTwoSpec.returnStep f k (p + s * e) = s * (RtTwoSpec.normalizedReturn f k p s e - e) := by
  rw [returnStep_eq h]
  unfold RtTwoSpec.normalizedReturn
  simp only [RtTwoSpec.returnChart]
  field_simp
  ring

/-- A small change of center removes earlier returns to infinity. -/
private theorem finiteEarlierReturns (f : AffineReturnMap) (h k : ℕ)
    (ht : RtTwoSpec.ReturnTimes h k) (p s : ℂ) (hs : s ≠ 0)
    (hshort : (f.map.val^[k]) (sphereFinite p) ≠ sphereInfty)
    (hnear : ‖RtTwoSpec.normalizedReturn f.map.val k p s 0 - 1‖ < 1 / 8)
    (hearlier : ∀ j : ℕ, 0 < j → j < h →
      (f.map.val^[j]) (sphereFinite p) = sphereInfty ∨
        (3 / 4 : ℝ) ≤ ‖RtTwoSpec.normalizedReturn f.map.val j p s 0‖) :
    ∃ e : ℂ, ‖e‖ < 1 / 24 ∧
      RtTwoSpec.EarlierReturnDisplacement f.map.val h k (p + s * e) := by
  let F := fun (j : ℕ) (e : ℂ) => (f.map.val^[j]) (RtTwoSpec.returnChart p s e)
  have hF (j : ℕ) : Continuous (F j) :=
    ((continuous_iff_continuousAt.mpr fun x =>
      ((Germs.holomorphic_iff (M := .sphere) (N := .sphere) univ f.map.val).mp
        (rat_holomorphic f.map)).2 x (mem_univ x) |>.1).iterate j).comp
      (D12Complex.continuous_sphereFinite.comp (continuous_const.add (continuous_const.mul continuous_id)))
  have hF₀ (j : ℕ) : F j 0 = (f.map.val^[j]) (sphereFinite p) := by
    simp [F, RtTwoSpec.returnChart]
  let badDisk := sphereFinite '' Metric.closedBall p ((2 / 3 : ℝ) * ‖s‖)
  have hclosed : IsClosed badDisk :=
    ((isCompact_closedBall p _).image D12Complex.continuous_sphereFinite).isClosed
  have hout (j : ℕ) (hj : 0 < j) (hjh : j < h) : F j 0 ∉ badDisk := by
    rw [hF₀]
    rcases hearlier j hj hjh with he | he
    · rw [he]
      rintro ⟨x, _, hx⟩
      exact OnePoint.coe_ne_infty x hx
    · rintro ⟨x, hx, heq⟩
      -- Use the finite representative with the affine scale at the origin.
      have hv : RtTwoSpec.normalizedReturn f.map.val j p s 0 = (x - p) / s := by
        simp only [RtTwoSpec.normalizedReturn, RtTwoSpec.returnChart, mul_zero, add_zero, ← heq]
        rfl
      rw [hv, norm_div] at he
      have hdist : ‖x - p‖ ≤ (2 / 3 : ℝ) * ‖s‖ := by
        simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
      have := (le_div_iff₀ (norm_pos_iff.mpr hs)).mp he
      linarith [norm_pos_iff.mpr hs]
  have hsep : ∀ᶠ e in 𝓝 (0 : ℂ), ∀ j ∈ Ioo 0 h, F j e ∉ badDisk :=
    (finite_Ioo 0 h).eventually_all.2 fun j hj =>
      (hF j).continuousAt.eventually (hclosed.isOpen_compl.mem_nhds (hout j hj.1 hj.2))
  have hcfin : ContinuousAt (fun e => finiteChart (F k e)) 0 := by
    have hz : F k 0 ∈ finiteChart.source := finiteChart_mem ((hF₀ k).trans_ne hshort)
    exact (D12Complex.continuousOn_finiteCoordinate.continuousAt
      ((isClosed_singleton (x := sphereInfty)).isOpen_compl.mem_nhds hz)).comp (hF k).continuousAt
  have hratio : ∀ᶠ e in 𝓝 (0 : ℂ),
      ‖RtTwoSpec.normalizedReturn f.map.val k p s e - e - 1‖ < 1 / 8 := by
    have hc : ContinuousAt (fun e => ‖RtTwoSpec.normalizedReturn f.map.val k p s e - e - 1‖) 0 := by
      change ContinuousAt (fun e => ‖(finiteChart (F k e) - p) / s - e - 1‖) 0
      exact ((((hcfin.sub continuousAt_const).div_const s).sub continuousAt_id).sub
        continuousAt_const).norm
    apply hc.eventually (isOpen_Iio.mem_nhds _)
    simpa only [mem_Iio, sub_zero] using hnear
  let poles := ⋃ j ∈ Ioo 0 h, {e : ℂ | F j e = sphereInfty}
  have hpoles : poles.Finite := by
    apply (finite_Ioo 0 h).biUnion
    intro j hj
    obtain ⟨g, hg⟩ := rat_iterate f.map j
    have hi : Injective (RtTwoSpec.returnChart p s) := by
      intro x y he
      have hh := OnePoint.coe_injective he
      change p + s * x = p + s * y at hh
      exact mul_left_cancel₀ hs (add_left_cancel hh)
    have hset : {e : ℂ | F j e = sphereInfty} =
        (RtTwoSpec.returnChart p s) ⁻¹' {x | g.val x = sphereInfty} := by
      ext e
      rw [mem_preimage, mem_ofPred_eq, hg]
      rfl
    rw [hset]
    exact (rat_fibers_finite g sphereInfty).preimage hi.injOn
  let good : Set ℂ := {e | (∀ j ∈ Ioo 0 h, F j e ∉ badDisk) ∧
      ‖RtTwoSpec.normalizedReturn f.map.val k p s e - e - 1‖ < 1 / 8 ∧ ‖e‖ < 1 / 24}
  have hgood : good ∈ 𝓝 (0 : ℂ) := by
    have hb : Metric.ball (0 : ℂ) (1 / 24) ∈ 𝓝 0 := Metric.ball_mem_nhds _ (by norm_num)
    filter_upwards [hsep, hratio, hb] with e h₁ h₂ h₃
    exact ⟨h₁, h₂, by simpa [Metric.mem_ball, dist_eq_norm] using h₃⟩
  obtain ⟨e, he, hnot⟩ : ∃ e ∈ good, e ∉ poles := by
    by_contra! hc
    exact (infinite_of_mem_nhds _ hgood) (hpoles.subset hc)
  have hfinite (j : ℕ) (hj : 0 < j) (hjh : j < h) : F j e ≠ sphereInfty := by
    intro hjp
    exact hnot (mem_iUnion₂.mpr ⟨j, ⟨hj, hjh⟩, hjp⟩)
  refine ⟨e, he.2.2, fun j hj hjh => ?_⟩
  let z := finiteChart (F j e)
  have hz : F j e = sphereFinite z := (sphereFinite_finiteChart_of_ne (hfinite j hj hjh)).symm
  have hzout : (2 / 3 : ℝ) * ‖s‖ < ‖z - p‖ := by
    by_contra! hc
    exact he.1 j ⟨hj, hjh⟩ ⟨z, Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]), hz.symm⟩
  have hσ : ‖RtTwoSpec.normalizedReturn f.map.val k p s e - e‖ ≤ 9 / 8 := by
    have h := norm_add_le (RtTwoSpec.normalizedReturn f.map.val k p s e - e - 1) 1
    rw [sub_add_cancel, norm_one] at h
    linarith [he.2.1]
  refine ⟨z, hz, ?_⟩
  rw [realizedScale hs (hfinite k ht.1 ht.2), norm_mul]
  have hre := norm_sub_le (z - (p + s * e)) (-(s * e))
  rw [norm_neg, norm_mul, show z - (p + s * e) - -(s * e) = z - p by ring] at hre
  have h₁ := mul_le_mul_of_nonneg_left hσ (norm_nonneg s)
  have h₂ := mul_le_mul_of_nonneg_left he.2.2.le (norm_nonneg s)
  linarith [norm_nonneg s]

private theorem changeAffineScale (f : S → S) (j : ℕ) (p s e σ z : ℂ)
    (hs : s ≠ 0) (hσ : σ ≠ 0) :
    RtTwoSpec.returnChart (p + s * e) (s * σ) z = RtTwoSpec.returnChart p s (e + σ * z) ∧
    RtTwoSpec.normalizedReturn f j (p + s * e) (s * σ) z - z =
      (RtTwoSpec.normalizedReturn f j p s (e + σ * z) - (e + σ * z)) / σ := by
  have he : RtTwoSpec.returnChart (p + s * e) (s * σ) z = RtTwoSpec.returnChart p s (e + σ * z) := by
    simp only [RtTwoSpec.returnChart]
    congr 1
    ring
  refine ⟨he, ?_⟩
  simp only [RtTwoSpec.normalizedReturn, he]
  field_simp
  ring

private theorem divisionError (a v σ : ℂ) (θ ε : ℝ)
    (hδε : 2 * (θ + θ * ‖v‖) ≤ ε)
    (ha : ‖a - v‖ < θ) (hσ : ‖σ - 1‖ < θ) (hσ' : (1 / 2 : ℝ) < ‖σ‖)
    (hε : 0 < ε) :
    ‖a / σ - v‖ < ε := by
  have hne := norm_pos_iff.mp (by linarith : 0 < ‖σ‖)
  rw [show a / σ - v = ((a - v) + (1 - σ) * v) / σ by field_simp; ring, norm_div]
  apply (div_lt_iff₀ (norm_pos_iff.mpr hne)).2
  have hb := norm_add_le (a - v) ((1 - σ) * v)
  rw [norm_mul, norm_sub_rev (1 : ℂ)] at hb
  have hc := mul_le_mul_of_nonneg_right hσ.le (norm_nonneg v)
  have hd := mul_lt_mul_of_pos_left hσ' hε
  linarith

private def AffineStepEstimates {ι : Type*} (L : Filter ι)
    (f : ι → AffineReturnMap) (h k : ι → ℕ) (p s : ι → ℂ) (η : ι → ℝ) (v : ℂ) : Prop :=
  ∀ R ≥ (2 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ i in L, 0 < η i ∧
      ∀ z ∈ Metric.closedBall 0 R,
        ((f i).map.val^[h i]) (RtTwoSpec.returnChart (p i) (s i) z) ≠ sphereInfty ∧
        ((f i).map.val^[k i]) (RtTwoSpec.returnChart (p i) (s i) z) ≠ sphereInfty ∧
        ‖(RtTwoSpec.normalizedReturn (f i).map.val (h i) (p i) (s i) z - z) / (η i : ℂ) - v‖ < ε ∧
        ‖RtTwoSpec.normalizedReturn (f i).map.val (k i) (p i) (s i) z - (z + 1)‖ < ε

private theorem displacementChartLimits {ι : Type*} {L : Filter ι}
    (f : ι → AffineReturnMap) (h k : ι → ℕ) (ht : ∀ i, RtTwoSpec.ReturnTimes (h i) (k i))
    (p s : ι → ℂ) (η : ι → ℝ) (v : ℂ)
    (hη : Tendsto η L (𝓝 0)) (hs : ∀ᶠ i in L, s i ≠ 0)
    (hstep : AffineStepEstimates L f h k p s η v)
    (hsep : ∀ᶠ i in L, ∀ j : ℕ, 0 < j → j < h i →
      ((f i).map.val^[j]) (sphereFinite (p i)) = sphereInfty ∨
        (3 / 4 : ℝ) ≤ ‖RtTwoSpec.normalizedReturn (f i).map.val j (p i) (s i) 0‖) :
    ∃ r : ι → CylinderReturn,
      (∀ i, (r i).affineMap = f i) ∧ (∀ i, (r i).h = h i) ∧
      CylinderInput L r ∧ SmallLongReturn L r η v := by
  classical
  have hex : ∀ᶠ i in L, ∃ e : ℂ, ‖e‖ < 1 / 24 ∧
      RtTwoSpec.EarlierReturnDisplacement (f i).map.val (h i) (k i) (p i + s i * e) := by
    filter_upwards [hs, hsep, hstep 2 le_rfl (1 / 8) (by norm_num)] with i hsi hse hst
    obtain ⟨_, hfin, _, hnear⟩ := hst.2 0 (Metric.mem_closedBall_self (by norm_num))
    exact finiteEarlierReturns (f i) _ _ (ht i) _ _ hsi
      (by simpa [RtTwoSpec.returnChart] using hfin) (by simpa only [zero_add] using hnear) hse
  let e (i : ι) : ℂ := if H : ∃ z : ℂ, ‖z‖ < 1 / 24 ∧
      RtTwoSpec.EarlierReturnDisplacement (f i).map.val (h i) (k i) (p i + s i * z)
      then Classical.choose H else 0
  have he : ∀ᶠ i in L, ‖e i‖ < 1 / 24 ∧
      RtTwoSpec.EarlierReturnDisplacement (f i).map.val (h i) (k i) (p i + s i * e i) :=
    hex.mono fun i hi => by simpa only [e, dite_eq_left hi] using Classical.choose_spec hi
  let r (i : ι) : CylinderReturn := ⟨f i, h i, k i, ht i, p i + s i * e i⟩
  let σ (i : ι) := RtTwoSpec.normalizedReturn (f i).map.val (k i) (p i) (s i) (e i) - e i
  let d₀ (i : ι) := RtTwoSpec.returnStep (f i).map.val (k i) (r i).p
  have hσ (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in L, ‖σ i - 1‖ < ε := by
    filter_upwards [he, hstep 2 le_rfl ε hε] with i hei hi
    have hmem : e i ∈ Metric.closedBall 0 2 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith [hei.1]
    have hh := (hi.2 _ hmem).2.2.2
    convert hh using 2
    simp only [σ]
    ring
  have hσbounds : ∀ᶠ i in L, (1 / 2 : ℝ) < ‖σ i‖ ∧ ‖σ i‖ ≤ 2 :=
    (hσ (1 / 2) (by norm_num)).mono fun i hi => by
      have ha := norm_add_le (σ i - 1) 1
      have hc := norm_add_le (σ i) (1 - σ i)
      rw [sub_add_cancel, norm_one] at ha
      rw [show σ i + (1 - σ i) = 1 by ring, norm_sub_rev (1 : ℂ), norm_one] at hc
      exact ⟨by linarith, by linarith⟩
  have hscale : ∀ᶠ i in L, d₀ i = s i * σ i := by
    filter_upwards [he, hs, hstep 2 le_rfl 1 zero_lt_one] with i hei hsi hi
    have hmem : e i ∈ Metric.closedBall 0 2 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith [hei.1]
    exact realizedScale hsi (hi.2 _ hmem).2.1
  let N (j : ι → ℕ) (i : ι) := RtTwoSpec.normalizedReturn (f i).map.val (j i) (r i).p (d₀ i)
  let Dom (j : ι → ℕ) (i : ι) := RtTwoSpec.normalizedReturnDomain (f i).map.val (j i) (r i).p (d₀ i)
  have hlocal (K : Set ℂ) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ i in L, K ⊆ Dom h i ∧ K ⊆ Dom k i ∧
        ∀ z ∈ K, ‖(N h i z - z) / (η i : ℂ) - v‖ < ε ∧
          ‖N k i z - (z + 1)‖ < ε := by
    obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    let R := 2 + 2 * |M|
    let θ := ε / (4 * (1 + ‖v‖))
    have hθ : 0 < θ := by dsimp [θ]; positivity
    have hθv : 2 * (θ + θ * ‖v‖) ≤ ε := by
      have hh : 2 * (θ + θ * ‖v‖) = ε / 2 := by
        dsimp [θ]
        field_simp
        ring
      linarith
    have hθ1 : 2 * (θ + θ * ‖(1 : ℂ)‖) ≤ ε := by
      rw [norm_one]
      have hh : θ * (4 * (1 + ‖v‖)) = ε :=
        div_mul_cancel₀ _ (by positivity)
      nlinarith [mul_nonneg hθ.le (norm_nonneg v)]
    filter_upwards [hs, he, hσbounds, hσ θ hθ, hscale,
      hstep R (by dsimp [R]; linarith [abs_nonneg M]) θ hθ] with i hsi hei hσι hδ hdi hst
    have hσne : σ i ≠ 0 := norm_pos_iff.mp (by linarith [hσι.1])
    have heval (z : ℂ) (hz : z ∈ K) : e i + σ i * z ∈ Metric.closedBall 0 R := by
      have hb := hM hz
      rw [Metric.mem_closedBall, dist_zero_right] at hb ⊢
      have hnorm := norm_add_le (e i) (σ i * z)
      rw [norm_mul] at hnorm
      have hprod := mul_le_mul hσι.2 (hb.trans (le_abs_self M)) (norm_nonneg _) (by norm_num)
      dsimp [R]
      linarith [hei.1]
    have hchang (j : ι → ℕ) (z : ℂ) :=
      changeAffineScale (f i).map.val (j i) (p i) (s i) (e i) (σ i) z hsi hσne
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      change d₀ i ≠ 0 ∧ _ ∈ finiteChart.source
      rw [hdi]
      exact ⟨mul_ne_zero hsi hσne,
        finiteChart_mem (by simpa only [r, (hchang h z).1] using (hst.2 _ (heval z hz)).1)⟩
    · intro z hz
      change d₀ i ≠ 0 ∧ _ ∈ finiteChart.source
      rw [hdi]
      exact ⟨mul_ne_zero hsi hσne,
        finiteChart_mem (by simpa only [r, (hchang k z).1] using (hst.2 _ (heval z hz)).2.1)⟩
    · intro z hz
      let x := e i + σ i * z
      have hh (j : ι → ℕ) : N j i z - z =
          (RtTwoSpec.normalizedReturn (f i).map.val (j i) (p i) (s i) x - x) / σ i := by
        simpa only [N, r, hdi] using (hchang j z).2
      have hw := hst.2 _ (heval z hz)
      constructor
      · rw [hh h, div_right_comm]
        exact divisionError _ _ _ θ ε hθv hw.2.2.1 hδ hσι.1 hε
      · rw [show N k i z - (z + 1) = (N k i z - z) - 1 by ring, hh k]
        exact divisionError _ _ _ θ ε hθ1
          (by rw [sub_sub]; exact hw.2.2.2) hδ hσι.1 hε
  refine ⟨r, fun _ => rfl, fun _ => rfl, ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, he.mono fun _ hi => hi.2⟩, ?_⟩
  · intro K hK _
    exact (hlocal K hK 1 zero_lt_one).mono fun _ hi => hi.1
  · intro K hK _ ε hε
    have hsmall := (Metric.tendsto_nhds.mp hη) (ε / (1 + ‖v‖)) (by positivity)
    filter_upwards [hlocal K hK 1 zero_lt_one, hsmall, hstep 2 le_rfl 1 zero_lt_one] with i hi hηi hposη z hz
    rw [dist_eq_norm]
    change ‖N h i z - z‖ < ε
    let a := (N h i z - z) / (η i : ℂ)
    have ha : ‖a‖ ≤ 1 + ‖v‖ := by
      have hh := norm_add_le (a - v) v
      rw [sub_add_cancel] at hh
      linarith [(hi.2.2 z hz).1]
    have heq : N h i z - z = a * (η i : ℂ) := by
      exact (div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hposη.1.ne')).symm
    rw [heq, norm_mul, Complex.norm_real]
    have hpos : 0 < 1 + ‖v‖ := by positivity
    have hsmall' : ‖η i‖ * (1 + ‖v‖) < ε :=
      (lt_div_iff₀ hpos).mp (by simpa [Real.dist_eq] using hηi)
    exact (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans_lt
      (by simpa only [mul_comm] using hsmall')
  · intro K hK _
    exact (hlocal K hK 1 zero_lt_one).mono fun _ hi => hi.2.1
  · intro K hK _ ε hε
    exact (hlocal K hK ε hε).mono fun i hi z hz => by
      rw [dist_eq_norm]
      exact (hi.2.2 z hz).2
  · intro K hK ε hε
    exact (hlocal K hK ε hε).mono fun i hi z hz => (hi.2.2 z hz).1

set_option maxHeartbeats 1600000 in
theorem limitingTranslationsDependent_conditional
    (shortTimes : LatTimeSpec.shortTranslationTimes_type) :
    LatIndependentSpec.limitingTranslationsDependent_type := by
  intro d hd f μ U R Y p u A B ν hlim hind
  obtain ⟨phase, r, Z, h, k, δ, D, b, c, hdata, hμ, hh, hD, hb, hc, hdet, htrans, hrecord⟩ :=
    shortTimes U hlim hind
  let I := freeFilter U
  obtain ⟨μ₁, _, hμbound, hμinv, hμ₁⟩ :=
    RtDeformations.phase_normalization hd I f μ phase r Z hlim.1 (fun n => (hdata n).2.1) hμ
  obtain ⟨p₁, q₁, B₁, C₁, short, T, _, _, hq₀, hq₁, _, _, _, _, _, _, hfixed,
      hv, hη, hstep, hsep⟩ :=
    RtJointMinimum.joint_earlier_return_bound hd U U f μ₁ r Z h k δ D b c
      hμbound hμinv hdata hh hD hμ₁ hb hc hdet htrans hrecord
  let L := RtTwoSpec.successiveReturnFilter U U
  let v := stepDirection short B₁ C₁
  let η := fun i : ℕ × ℕ => stepScale short i.1 (‖b i.2‖ / D i.2)
  have hfixed' (l : ℕ) (hl : 1 ≤ l) :
      p₁.val.1 ∈ criticalSet univ (T l).g.val ∧
      p₁.val.2.1 ∈ criticalSet univ (T l).g.val ∧
      ∀ n, deriv ((T l).Z p₁ q₁ Z n) 0 ≠ 0 := by
    obtain ⟨_, _, _, _, _, _, _, _, h₀, h₁, _, _, hderiv, _⟩ := hfixed l hl
    exact ⟨h₀, h₁, fun n => (hderiv n).2.2⟩
  have hfexists (l : ℕ) :
      ∃ F : AffineReturnMap, F.degree = d ∧ F.finiteCriticalPoint = 0 ∧
        F.map.val = markedCoordinate p₁ q₁ ∘ (T (max 1 l)).g.val ∘
          (markedCoordinate p₁ q₁).symm := by
    obtain ⟨ha, hb, _⟩ := hfixed' (max 1 l) (le_max_left _ _)
    exact affineMap_exists hd _ p₁ q₁ ha hb hq₀ hq₁
  choose F hFdeg hFzero hF using hfexists
  let p₀ := fun i : ℕ × ℕ => (T i.1).Z p₁ q₁ Z i.2 0
  let s₀ := fun i : ℕ × ℕ => deriv ((T i.1).Z p₁ q₁ Z i.2) 0
  have hL : ∀ᶠ i : ℕ × ℕ in L, 1 ≤ i.1 := by
    change ∀ᶠ i in (freeFilter U).curry (freeFilter U), 1 ≤ i.1
    rw [Filter.eventually_curry_iff]
    exact (eventually_ge_atTop (1 : ℕ)).filter_mono U.property |>.mono
      (fun _ hl => Eventually.of_forall fun _ => hl)
  have hconj (i : ℕ × ℕ) (hi : 1 ≤ i.1) (j : ℕ) (z : ℂ) :
      ((F i.1).map.val^[j]) (RtTwoSpec.returnChart (p₀ i) (s₀ i) z) =
        (T i.1).returnPoint p₁ q₁ Z j i.2 z := by
    apply iterate_markedCoordinate
    simpa only [max_eq_right hi] using hF i.1
  have hnorm (i : ℕ × ℕ) (hi : 1 ≤ i.1) (j : ℕ) (z : ℂ) :
      RtTwoSpec.normalizedReturn (F i.1).map.val j (p₀ i) (s₀ i) z =
        (T i.1).returnMap p₁ q₁ Z j i.2 z := by
    rw [RtTwoSpec.normalizedReturn, hconj i hi]
    rfl
  have hpos : ∀ᶠ i in L, 0 < η i := (hstep 2 le_rfl 1 zero_lt_one).mono fun _ hi => hi.1
  have hsteps : AffineStepEstimates L (fun i => F i.1) (fun i => h i.2)
      (fun i => k i.2) p₀ s₀ η v := by
    intro M hM ε hε
    filter_upwards [hL, hstep M hM ε hε] with i hi hMi
    exact ⟨hMi.1, fun z hz => by
      simpa only [hconj i hi, hnorm i hi] using hMi.2 z hz⟩
  have hs : ∀ᶠ i in L, s₀ i ≠ 0 :=
    hL.mono fun i hi => (hfixed' i.1 hi).2.2 i.2
  have hsep' : ∀ᶠ i in L, ∀ j : ℕ, 0 < j → j < h i.2 →
      ((F i.1).map.val^[j]) (sphereFinite (p₀ i)) = sphereInfty ∨
        (3 / 4 : ℝ) ≤ ‖RtTwoSpec.normalizedReturn (F i.1).map.val j (p₀ i) (s₀ i) 0‖ := by
    filter_upwards [hL, hsep (1 / 4) (by norm_num)] with i hi hse j hj hjh
    have h₀ : RtTwoSpec.returnChart (p₀ i) (s₀ i) 0 = sphereFinite (p₀ i) := by simp [RtTwoSpec.returnChart]
    rw [← h₀, hconj i hi, hnorm i hi]
    convert hse j hj hjh using 2
    norm_num
  obtain ⟨ret, hrmap, hrh, hinput, hsmall⟩ :=
    displacementChartLimits (fun i : ℕ × ℕ => F i.1) (fun i => h i.2) (fun i => k i.2)
      (fun i => ⟨(hdata i.2).2.2.2.1, (hdata i.2).2.2.2.2.1⟩) p₀ s₀ η v hη hs
      hsteps hsep'
  have hsetup : RtTwoSpec.SuccessiveReturnSetup F U U (fun l n => (ret (l, n)).h) := by
    refine ⟨⟨d, 0, fun l => ⟨(hFdeg l).le, by rw [hFzero l, norm_zero]⟩⟩, ?_⟩
    exact Eventually.of_forall fun l => by simpa only [hrh] using hh
  have hvne : v ≠ 0 := by
    have hv' : v.im ≠ 0 := hv
    intro he
    exact hv' (by rw [he, Complex.zero_im])
  have hzero := cylIntegral F U U ret η v hrmap hsetup hinput hpos hη hsmall hvne
  rw [one_div, Complex.inv_im, div_eq_zero_iff] at hzero
  exact hzero.elim (fun he => hv (neg_eq_zero.mp he))
    (fun he => (Complex.normSq_pos.mpr hvne).ne' he)

end YeChenII

theorem _root_.«YeChenII».«limitingTranslationsDependent» : _root_.«YeChenII».«LatIndependentSpec».«limitingTranslationsDependent_type» :=
  @_root_.«YeChenII».«limitingTranslationsDependent_conditional» (@_root_.«YeChenII».«shortTranslationTimes»)
