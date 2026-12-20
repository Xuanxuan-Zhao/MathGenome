import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.SingleLevelStep
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.SliceBumps
import MathGenome.Internal.RiemannianGeometry01.Geo0701.PseudoScalarCalculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Slope
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Geo0702.Causal.SingleLevelStep

open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.TangentData
  SmoothManifolds.TangentBundleData
open SmoothManifolds (ScalarContDiffAt scalarContDiffAt_iff scalarContDiffAt_of_chart)
open P202.MetricData (tangentStructure tangentRealization)
open P202.ConnectionData (tangentBundle)
open Geo0701.PseudoMetricData.Specs (PseudoMetric gradient differential)
open Geo0701.PseudoMetricData (gradient_pairing)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.TimeFunctions
open Specs.Geo0702.Causal.SingleLevelStep
open Set Filter
open scoped Topology

universe u

noncomputable section

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

open private smoothScalar scalarSmooth scalar_derivative_chart gradient_zero_at_zero past_smul
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.SliceBumps

private theorem scalar_continuous (f : GlobalSmooth S) : Continuous f.val :=
  continuous_iff_continuousAt.mpr fun p =>
    ((scalarContDiffAt_iff _ _ _ _).mp (scalarSmooth f p)).1

private theorem gradient_ext (g : PseudoMetric S) (f : GlobalSmooth S) (p : M)
    (w : TangentSpace S p) (h : ∀ v, differential f p v = g.form p w v) :
    gradient g f p = w := by
  apply sub_eq_zero.mp
  apply (g.nondegenerate p).1
  intro v
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, gradient_pairing, h v]

private theorem gradient_locally_constant (g : PseudoMetric S) (f : GlobalSmooth S)
    (p : M) (r : ℝ) (h : (fun _ => r) =ᶠ[𝓝 p] f.val) :
    gradient g f p = 0 := by
  obtain ⟨d, hd, hp⟩ := S.smoothStructure.property.1.1 p
  apply gradient_ext
  intro v
  rw [scalar_derivative_chart f p d hd hp isOpen_univ (mem_univ _)
    contDiffOn_const h]
  simp [show (fun _ : Euclidean n => r) = Function.const _ r from rfl]

private theorem composed_smoothAt (f : GlobalSmooth S) (p : M) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ScalarContDiffAt ⊤ S.smoothStructure.val (φ ∘ f.val) p := by
  obtain ⟨d, hd, hp⟩ := S.smoothStructure.property.1.1 p
  obtain ⟨W, hW, hpW, F, hF, he⟩ :=
    ((scalarContDiffAt_iff _ _ _ _).mp (scalarSmooth f p)).2 d hd hp
  exact scalarContDiffAt_of_chart S.smoothStructure.property.1 hd hp
    ⟨W, hW, hpW, φ ∘ F, hφ.comp_contDiffOn hF, he.mono fun y hy => congrArg φ hy⟩

private theorem gradient_comp_local (g : PseudoMetric S) (f k : GlobalSmooth S)
    (p : M) (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (heq : φ ∘ f.val =ᶠ[𝓝 p] k.val) :
    gradient g k p = deriv φ (f.val p) • gradient g f p := by
  obtain ⟨d, hd, hp⟩ := S.smoothStructure.property.1.1 p
  obtain ⟨W, hW, hpW, F, hF, he⟩ :=
    ((scalarContDiffAt_iff _ _ _ _).mp (scalarSmooth f p)).2 d hd hp
  have hD := (hφ.differentiable (by simp) (F (d p).val)).hasDerivAt.comp_hasFDerivAt
    (d p).val ((hF.contDiffAt (hW.mem_nhds hpW)).differentiableAt (by simp)).hasFDerivAt
  have hcomp : (fun y => (φ ∘ F) (d y).val) =ᶠ[𝓝 p] φ ∘ f.val :=
    he.mono fun y hy => congrArg φ hy
  have hrep := hcomp.trans heq
  apply gradient_ext
  intro v
  rw [scalar_derivative_chart k p d hd hp hW hpW (hφ.comp_contDiffOn hF) hrep,
    hD.fderiv, map_smul, LinearMap.smul_apply, gradient_pairing,
    scalar_derivative_chart f p d hd hp hW hpW hF he, he.eq_of_nhds]
  rfl

private theorem isOpen_past_gradient (X : Spacetime S) (f : GlobalSmooth S) :
    IsOpen {p | gradient X.metric.toPseudoMetric f p ∈ X.timeOrientation.past p} := by
  let := (tangentStructure S).topology
  let g := X.metric.toPseudoMetric
  have hs := Geo0701.PseudoScalarCalculus.gradient_smooth g f
  have hneg : Continuous (fun p => (⟨p, -gradient g f p⟩ :
      Bundle.TotalSpace (Euclidean n) (TangentSpace S))) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have h := SmoothManifolds.SectionExtension.section_smul_smoothAt (tangentBundle S)
      (SmoothManifolds.ScalarContDiffAt.const ⊤ S.smoothStructure.val (-1) p) (hs p)
    simpa only [neg_one_smul] using h.1
  have hto : Continuous (fun q : Bundle.TotalSpace (Euclidean n) (TangentSpace S) =>
      (⟨q.proj, q.snd⟩ : TotalSpace S)) :=
    continuous_iff_continuousAt.mpr fun q => ((tangentRealization S).smooth_to_original q).1
  exact X.timeOrientation.open_future.preimage (hto.comp hneg)

private theorem past_or_zero_smul {g : LorentzMetric S} (o : TimeOrientation g) (p : M)
    {v : TangentSpace S p} (hv : v = 0 ∨ v ∈ o.past p) {r : ℝ} (hr : 0 ≤ r) :
    r • v = 0 ∨ r • v ∈ o.past p := by
  rcases hr.eq_or_lt with h | h
  · simp [← h]
  rcases hv with hv | hv
  · simp [hv]
  exact Or.inr (past_smul o p hv h)

private theorem past_add {g : LorentzMetric S} (o : TimeOrientation g) (p : M)
    {v w : TangentSpace S p} (hv : v ∈ o.past p) (hw : w = 0 ∨ w ∈ o.past p) :
    v + w ∈ o.past p := by
  let := fiberTopology S p
  rcases hw with hw | hw
  · simpa [hw] using hv
  exact (ConeAlgebra.coneConvexity o p).2.2.2 v hv w (subset_closure hw)

private theorem quotient_smoothAt (H G : GlobalSmooth S) (p : M)
    (hp : H.val p + G.val p ≠ 0) :
    ScalarContDiffAt ⊤ S.smoothStructure.val (fun q => 2 * H.val q / (H.val q + G.val q) - 1) p := by
  have hh := scalarSmooth H p
  have hg := scalarSmooth G p
  have c (r : ℝ) := SmoothManifolds.ScalarContDiffAt.const ⊤ S.smoothStructure.val r p
  have hinv := SmoothManifolds.ScalarContDiffAt.inv
    (SmoothManifolds.ScalarContDiffAt.add hh hg) hp
  exact SmoothManifolds.ScalarContDiffAt.add
    (SmoothManifolds.ScalarContDiffAt.mul (SmoothManifolds.ScalarContDiffAt.mul (c 2) hh) hinv)
    (c (-1))

private theorem gradient_quotient_local (g : PseudoMetric S) (H G f : GlobalSmooth S) (p : M)
    (hp : H.val p + G.val p ≠ 0)
    (heq : (fun q => 2 * H.val q / (H.val q + G.val q) - 1) =ᶠ[𝓝 p] f.val) :
    gradient g f p =
      (2 * G.val p / (H.val p + G.val p)^2) • gradient g H p +
      (2 * H.val p / (H.val p + G.val p)^2) • (-gradient g G p) := by
  obtain ⟨d, hd, hpd⟩ := S.smoothStructure.property.1.1 p
  obtain ⟨W, hW, hpW, A, hA, heA⟩ :=
    ((scalarContDiffAt_iff _ _ _ _).mp (scalarSmooth H p)).2 d hd hpd
  obtain ⟨Z, hZ, hpZ, B, hB, heB⟩ :=
    ((scalarContDiffAt_iff _ _ _ _).mp (scalarSmooth G p)).2 d hd hpd
  let x := (d p).val
  let Q := (W ∩ Z) ∩ {z | A z + B z ≠ 0}
  have hQ : IsOpen Q := ((hA.mono inter_subset_left).add
    (hB.mono inter_subset_right)).continuousOn.isOpen_inter_preimage (hW.inter hZ)
      isClosed_singleton.isOpen_compl
  have hx : A x + B x ≠ 0 := by
    rwa [show A x = H.val p from heA.eq_of_nhds, show B x = G.val p from heB.eq_of_nhds]
  have hxQ : x ∈ Q := ⟨⟨hpW, hpZ⟩, hx⟩
  have hsA := hA.mono (show Q ⊆ W from fun _ h => h.1.1)
  have hsB := hB.mono (show Q ⊆ Z from fun _ h => h.1.2)
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => 2 * A z / (A z + B z) - 1) Q :=
    ((contDiffOn_const.mul hsA).div (hsA.add hsB) fun z hz => hz.2).sub contDiffOn_const
  have he : (fun y => 2 * A (d y).val / (A (d y).val + B (d y).val) - 1) =ᶠ[𝓝 p] f.val := by
    filter_upwards [heA, heB, heq] with q ha hb hq
    rw [ha, hb, hq]
  have hDA := ((hA.contDiffAt (hW.mem_nhds hpW)).differentiableAt (by simp)).hasFDerivAt
  have hDB := ((hB.contDiffAt (hZ.mem_nhds hpZ)).differentiableAt (by simp)).hasFDerivAt
  have hInv := (hasDerivAt_inv hx).comp_hasFDerivAt x (hDA.add hDB)
  have hD := ((hDA.const_mul 2).fun_mul hInv).sub_const (1 : ℝ)
  change HasFDerivAt (fun z => (2 * A z) * (A z + B z)⁻¹ - 1) _ x at hD
  apply gradient_ext
  intro v
  rw [scalar_derivative_chart f p d hd hpd hQ hxQ hs he]
  change fderiv ℝ (fun z => (2 * A z) * (A z + B z)⁻¹ - 1) x _ = _
  rw [hD.fderiv, map_add, LinearMap.add_apply, map_smul, map_smul, map_neg (g.form p) (gradient g G p),
    LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.neg_apply,
    gradient_pairing, gradient_pairing,
    scalar_derivative_chart H p d hd hpd hW hpW hA heA,
    scalar_derivative_chart G p d hd hpd hZ hpZ hB heB]
  simp only [add_apply, smul_apply, Pi.add_apply,
    smul_eq_mul, Function.comp_apply]
  rw [← heA.eq_of_nhds, ← heB.eq_of_nhds]
  field_simp [show A (d p).val + B (d p).val ≠ 0 from hx]
  ring

/-- Saturate the future bump and glue it to the constant on the past side. -/
private theorem saturated_future_bump
    (X : Spacetime S) (t : M → ℝ) (ht : Continuous t) (c : ℝ) (U : Set M)
    (hUc : {p | t p ≤ c} ⊆ U) (J : GlobalSmooth S)
    (hJlevel : ∀ p, t p = c → 1 < J.val p)
    (hJsupp : tsupport J.val ⊆ U)
    (hJnonneg : ∀ p, 0 ≤ J.val p)
    (hJgrad : ∀ p, c ≤ t p → 0 < J.val p →
      gradient X.metric.toPseudoMetric J p ∈ X.timeOrientation.future p) :
    ∃ G : GlobalSmooth S, tsupport G.val ⊆ U ∧ (∀ p, 0 ≤ G.val p) ∧
      (∀ p, t p ≤ c → G.val p = 1) ∧
      ∀ p, -gradient X.metric.toPseudoMetric G p = 0 ∨
        -gradient X.metric.toPseudoMetric G p ∈ X.timeOrientation.past p := by
  classical
  let χ := Real.smoothTransition
  let F : M → ℝ := fun p => if t p ≤ c then 1 else χ (J.val p)
  have hf_const (p : M) (hp : t p ≤ c) : (fun _ => (1 : ℝ)) =ᶠ[𝓝 p] F := by
    rcases hp.lt_or_eq with hlt | he
    · filter_upwards [ht.continuousAt.eventually_lt continuousAt_const hlt] with q hq
      exact (ite_eq_left hq.le).symm
    · have hlt := hJlevel p he
      filter_upwards [continuousAt_const.eventually_lt (scalar_continuous J).continuousAt hlt]
        with q hq
      change 1 = (if t q ≤ c then 1 else Real.smoothTransition (J.val q))
      rw [Real.smoothTransition.one_of_one_le hq.le]
      split <;> rfl
  have hf_comp (p : M) (hp : c < t p) : χ ∘ J.val =ᶠ[𝓝 p] F := by
    filter_upwards [continuousAt_const.eventually_lt ht.continuousAt hp] with q hq
    exact (ite_eq_right hq.not_ge).symm
  let G := smoothScalar F (fun p => by
    by_cases hp : t p ≤ c
    · exact (SmoothManifolds.ScalarContDiffAt.const ⊤ S.smoothStructure.val 1 p).congr
        (hf_const p hp)
    · exact (composed_smoothAt J p χ Real.smoothTransition.contDiff).congr
        (hf_comp p (lt_of_not_ge hp)))
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · intro p hp
    by_contra hpu
    have hcp : c < t p := lt_of_not_ge (fun h => hpu (hUc h))
    have hJzero := notMem_tsupport_iff_eventuallyEq.mp (fun h => hpu (hJsupp h))
    have hGzero : G.val =ᶠ[𝓝 p] 0 := by
      filter_upwards [hJzero, hf_comp p hcp] with q hq he
      change F q = 0
      rw [← he, Function.comp_apply, show J.val q = 0 from hq]
      exact Real.smoothTransition.zero
    exact (notMem_tsupport_iff_eventuallyEq.mpr hGzero) hp
  · intro p
    change 0 ≤ (if t p ≤ c then 1 else χ (J.val p))
    split
    · exact zero_le_one
    · exact Real.smoothTransition.nonneg _
  · intro p hp
    exact ite_eq_left hp
  · intro p
    by_cases hp : t p ≤ c
    · rw [gradient_locally_constant _ G p 1 (hf_const p hp)]
      exact Or.inl (neg_zero (G := TangentSpace S p))
    · rw [gradient_comp_local _ J G p χ Real.smoothTransition.contDiff
        (hf_comp p (lt_of_not_ge hp)),
        ← smul_neg (deriv χ (J.val p)) (gradient X.metric.toPseudoMetric J p)]
      apply past_or_zero_smul X.timeOrientation p
      · rcases (hJnonneg p).eq_or_lt with hz | hpos
        · rw [gradient_zero_at_zero _ J p hJnonneg hz.symm]
          exact Or.inl (neg_zero (G := TangentSpace S p))
        · exact Or.inr (by
            change -(-gradient X.metric.toPseudoMetric J p) ∈ X.timeOrientation.future p
            rw [neg_neg (gradient X.metric.toPseudoMetric J p)]
            exact hJgrad p (le_of_lt (lt_of_not_ge hp)) hpos)
      · exact Real.smoothTransition.monotone.deriv_nonneg

theorem singleLevelStep : SingleLevelStepType.{u} := by
  intro n M _ S X hX t ht a c b hac hcb
  classical
  let g := X.metric.toPseudoMetric
  let o := X.timeOrientation
  have htc : Continuous t := ht.1.1
  obtain ⟨H, hHlevel, hHsupp, hHnonneg, hHgrad⟩ :=
    SliceBumps.pastSliceBump X hX t ht c {p | a < t p}
      (isOpen_lt continuous_const htc) (fun p hp => show a < t p by rwa [hp])
  let U : Set M := ({p | t p < c} ∪ {p | 0 < H.val p} ∩
    {p | gradient g H p ∈ o.past p}) ∩ {p | t p < b}
  have hU : IsOpen U :=
    ((isOpen_lt htc continuous_const).union
      ((isOpen_lt continuous_const (scalar_continuous H)).inter
        (isOpen_past_gradient X H))).inter (isOpen_lt htc continuous_const)
  have hUc : {p | t p ≤ c} ⊆ U := by
    intro p hp
    change t p ≤ c at hp
    refine ⟨?_, hp.trans_lt hcb⟩
    rcases hp.lt_or_eq with hlt | he
    · exact Or.inl hlt
    · have hpos := zero_lt_one.trans (hHlevel p he)
      exact Or.inr ⟨hpos, hHgrad p hp hpos⟩
  have hlevelU : {p | t p = c} ⊆ U := fun _ hp => hUc (le_of_eq hp)
  obtain ⟨J, hJlevel, hJsupp, hJnonneg, hJgrad⟩ :=
    SliceBumps.futureSliceBump X hX t ht c U hU hlevelU
  obtain ⟨G, hGsupp, hGnonneg, hGone, hGgrad⟩ :=
    saturated_future_bump X t htc c U hUc J hJlevel hJsupp hJnonneg hJgrad
  have hden (p : M) (hp : p ∈ U) : 0 < H.val p + G.val p := by
    rcases hp.1 with hlt | hright
    · rw [hGone p (le_of_lt hlt)]
      linarith [hHnonneg p]
    · exact add_pos_of_pos_of_nonneg hright.1 (hGnonneg p)
  let Q : M → ℝ := fun p => 2 * H.val p / (H.val p + G.val p) - 1
  let F : M → ℝ := fun p => if p ∈ U then Q p else 1
  have hFquot (p : M) (hp : p ∈ U) : Q =ᶠ[𝓝 p] F := by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact (ite_eq_left hq).symm
  have hFone (p : M) (hp : p ∉ U) : (fun _ => (1 : ℝ)) =ᶠ[𝓝 p] F := by
    have hz := notMem_tsupport_iff_eventuallyEq.mp (fun h => hp (hGsupp h))
    filter_upwards [hz] with q hq
    by_cases hqu : q ∈ U
    · have hd := hden q hqu
      have hzq : G.val q = 0 := hq
      rw [hzq, add_zero] at hd
      change 1 = (if q ∈ U then Q q else 1)
      rw [ite_eq_left hqu]
      change 1 = 2 * H.val q / (H.val q + G.val q) - 1
      rw [hzq, add_zero, mul_div_cancel_right₀ _ hd.ne']
      norm_num
    · exact (ite_eq_right hqu).symm
  let f := smoothScalar F (fun p => by
    by_cases hp : p ∈ U
    · exact (quotient_smoothAt H G p (hden p hp).ne').congr (hFquot p hp)
    · exact (SmoothManifolds.ScalarContDiffAt.const ⊤ S.smoothStructure.val 1 p).congr
        (hFone p hp))
  have hcalc (p : M) (hp : p ∈ U) :
      gradient g f p =
        (2 * G.val p / (H.val p + G.val p)^2) • gradient g H p +
        (2 * H.val p / (H.val p + G.val p)^2) • (-gradient g G p) :=
    gradient_quotient_local g H G f p (hden p hp).ne' (hFquot p hp)
  have hsecond (p : M) :
      (2 * H.val p / (H.val p + G.val p)^2) • (-gradient g G p) = 0 ∨
      (2 * H.val p / (H.val p + G.val p)^2) • (-gradient g G p) ∈ o.past p :=
    past_or_zero_smul o p (hGgrad p)
      (div_nonneg (mul_nonneg (by norm_num) (hHnonneg p)) (sq_nonneg _))
  let V := {p | gradient g f p ∈ o.past p}
  refine ⟨V, f, isOpen_past_gradient X f, ?_, ?_, ?_, ?_, ?_, fun _ hp => hp⟩
  · intro p hp
    have hpu := hlevelU hp
    change gradient g f p ∈ o.past p
    rw [hcalc p hpu]
    refine past_add o p (past_smul o p (hHgrad p (le_of_eq hp)
      (zero_lt_one.trans (hHlevel p hp))) ?_) (hsecond p)
    exact div_pos (mul_pos (by norm_num) (by rw [hGone p (le_of_eq hp)]; norm_num))
      (pow_pos (hden p hpu) 2)
  · intro p _
    change F p ∈ Icc (-1) 1
    by_cases hp : p ∈ U
    · change (if p ∈ U then Q p else 1) ∈ Icc (-1) 1
      rw [ite_eq_left hp]
      have hl : 0 ≤ 2 * H.val p / (H.val p + G.val p) :=
        div_nonneg (mul_nonneg (by norm_num) (hHnonneg p)) (hden p hp).le
      have hu : 2 * H.val p / (H.val p + G.val p) ≤ 2 :=
        (div_le_iff₀ (hden p hp)).mpr (by linarith [hGnonneg p])
      exact ⟨by dsimp [Q]; linarith, by dsimp [Q]; linarith⟩
    · change (if p ∈ U then Q p else 1) ∈ Icc (-1) 1
      rw [ite_eq_right hp]
      exact ⟨by norm_num, le_rfl⟩
  · intro p hp
    have hpU : p ∈ U := hUc (hp.trans hac.le)
    have hpH : H.val p = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hp.not_gt (hHsupp h))
    change (if p ∈ U then Q p else 1) = -1
    simp [hpU, Q, hpH]
  · intro p hp
    have hn : p ∉ U := fun hu => hp.not_gt hu.2
    exact ite_eq_right hn
  · intro p
    change gradient g f p = 0 ∨ gradient g f p ∈ o.past p
    by_cases hp : p ∈ U
    · have hfirst : gradient g H p = 0 ∨ gradient g H p ∈ o.past p := by
        rcases hp.1 with hlt | hright
        · rcases (hHnonneg p).eq_or_lt with hz | hpos
          · exact Or.inl (gradient_zero_at_zero _ H p hHnonneg hz.symm)
          · exact Or.inr (hHgrad p (show t p ≤ c from le_of_lt hlt) hpos)
        · exact Or.inr hright.2
      have hscaled := past_or_zero_smul o p hfirst (r := 2 * G.val p /
        (H.val p + G.val p)^2)
        (div_nonneg (mul_nonneg (by norm_num) (hGnonneg p)) (sq_nonneg _))
      rw [hcalc p hp]
      rcases hscaled with hz | hv
      · rw [hz, zero_add]
        exact hsecond p
      · exact Or.inr (past_add o p hv (hsecond p))
    · exact Or.inl (gradient_locally_constant _ f p 1 (hFone p hp))

end

end Geo0702.Causal.SingleLevelStep
