import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.WeakHalfTrace
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.HalfDensity

noncomputable section
open MeasureTheory Filter
open scoped Topology ContDiff
namespace JointExpansions.AN19.Flat
open P102.U4 P102.Trace
variable {n : ℕ}

theorem halfTuple (u : H1 n) : ∃ w : HalfSobolev n ℂ 2,
    sobolevUnderlying w = u.val.1 ∧
    ∀ i, sobolevDerivative w ⟨{i}, by simp⟩ = u.val.2 i := by
  let v : SobolevTuple ℂ (halfSpace n) 1 2 :=
    WithLp.toLp 1 (fun α => match α.val.sort (· ≤ ·) with
      | [] => u.val.1
      | i :: _ => u.val.2 i)
  have vz : v (zeroSobolevIndex (n+1) 1) = u.val.1 := by
    simp [v, zeroSobolevIndex]; rfl
  have vi (i : Fin (n+1)) : v ⟨{i}, by simp⟩ = u.val.2 i := by simp [v]; rfl
  refine ⟨⟨v, (mem_sobolevSubmodule_iff _ _ _ _).mpr ?_⟩, vz, vi⟩
  intro α φ
  by_cases hz : α.val = 0
  · have ha : α = zeroSobolevIndex (n+1) 1 := Subtype.ext hz
    rw [hz, ha]
    simp [testPartialWord]
  have hc := α.property
  have hn := Multiset.card_eq_zero.not.mpr hz
  obtain ⟨j,hj⟩ := Multiset.card_eq_one.mp (show α.val.card = 1 by omega)
  have ha : α = ⟨{j}, by simp⟩ := Subtype.ext hj
  rw [hj, ha, vi, vz]
  erw [lpTestPairing_eq_integral, lpTestPairing_eq_integral]
  simp only [Multiset.card_singleton, pow_one, neg_one_mul, Multiset.sort_singleton,
    testPartialWord_coe, partialWord, coordinateVector, EuclideanSpace.basisFun_apply]
  exact u.property j φ φ.contDiff φ.hasCompactSupport φ.tsupport_subset

def boundaryChange (n : ℕ) : E n ≃ᵐ Boundary n :=
  (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.trans (boundaryCoordinates n)

theorem boundaryChange_point (y : E n) (t : ℝ) :
    P102.Trace.point n (boundaryChange n y) t = Flat.point y t := by
  apply (splitLast n).injective
  rw [splitLast_point]
  apply Prod.ext
  · exact point_height n _ _
  · ext i
    change P102.Trace.point n (boundaryChange n y) t ((Fin.last n).succAbove i) = y i
    simp only [P102.Trace.point, ACL.line, ExpandedFA.Sobolev.Lines.coordinateLine,
      dite_eq_right (Fin.succAbove_ne _ _)]
    exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) (finSuccAboveEquiv (Fin.last n)) (fun j => y j) i

theorem physicalTrace : Expected.physicalTrace := by
  intro n hn u
  obtain ⟨w,hw,hd⟩ := halfTuple u
  obtain ⟨B,hB,_⟩ := exists_slice_representative_with_control (by simp) w
  have he : MeasurePreserving (boundaryChange n) volume volume :=
    (boundaryCoordinates_measurePreserving n).comp (PiLp.volume_preserving_ofLp (Fin n))
  let L : BoundaryLp n ℂ 2 →ₗᵢ[ℂ] ySpace n := Lp.compMeasurePreservingₗᵢ ℂ _ he
  have hL (t : ℝ) : ⇑(L (B t)) =ᵐ[volume] fun y => B t (boundaryChange n y) :=
    Lp.coeFn_compMeasurePreserving _ he
  refine ⟨L ∘ B,w,B,boundaryChange n,⟨L.continuous.comp_continuousOn hB.1, ?_⟩,
    hw,hd,he,boundaryChange_point,hL,hB,slice_hasVerticalBoundaryValues (by simp) hB,?_⟩
  · filter_upwards [hB.2] with t ht
    apply (hL t).trans
    filter_upwards [he.quasiMeasurePreserving.ae ht] with y hy
    rw [boundaryChange_point,hw] at hy
    exact hy
  · intro hz
    apply flat_zero_trace_density n hn ℂ 2 (by simp) w
    apply (flat_zero_trace_slice_bridge n hn ℂ 2 (by simp) w B hB).mpr
    exact L.injective (hz.trans (map_zero L).symm)

open ExpandedFA.Sobolev.Lines
open Set

theorem timeAC {f g : ℝ → ℂ} (h : weakTime f g) :
    ∃ v, f =ᵐ[halfLine] v ∧ ACL.LocallyAC v (Ioi 0) ∧
      ∀ᵐ t ∂halfLine, HasDerivAt v (g t) t := by
  let Z : (ℝ → ℂ) → ℝ → ℂ := (Ioi (0:ℝ)).indicator
  have mem (u : ℝ → ℂ) (hu : MemLp u 2 halfLine) :
      LocallyIntegrable (Z u) volume :=
    ((memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr hu).locallyIntegrable
      (by norm_num)
  have eq (u : ℝ → ℂ) (ψ : ℝ → ℝ) :
      (∫ t, ψ t • Z u t) = ∫ t, u t * (ψ t : ℂ) ∂halfLine := by
    rw [show halfLine = volume.restrict (Ioi (0:ℝ)) from rfl, ← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht : 0 < t <;> simp [Z, indicator, ht, Complex.real_smul, mul_comm]
  have hw (ψ : ℝ → ℝ) (hp : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
      (hs : tsupport ψ ⊆ Ioi 0) :
      (∫ t, ψ t • Z g t) = -(∫ t, deriv ψ t • Z f t) := by
    rw [eq,eq]
    have hd : deriv (fun t => (ψ t : ℂ)) = fun t => Complex.ofReal (deriv ψ t) := by
      funext t
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
        (hp.differentiable (by simp) t).hasDerivAt).deriv
    have ht : tsupport (fun t => (ψ t : ℂ)) ⊆ tsupport ψ :=
      tsupport_comp_subset (g := Complex.ofRealCLM) (map_zero _) ψ
    have hk : HasCompactSupport (fun t => (ψ t : ℂ)) := hc.of_isClosed_subset (isClosed_tsupport _) ht
    have hh := h.2.2 (fun t => (ψ t : ℂ)) (Complex.ofRealCLM.contDiff.comp hp) hk (ht.trans hs)
    rw [hd] at hh
    exact hh
  obtain ⟨v,hv,ha,hd⟩ := exists_locallyAC_of_integral_deriv isOpen_Ioi
    (mem f h.1) (mem g h.2.1) hw
  refine ⟨v,?_,ha,?_⟩
  · filter_upwards [hv, ae_restrict_mem measurableSet_Ioi] with t ht hi
    simpa only [Z, indicator_of_mem hi] using ht
  · filter_upwards [hd, ae_restrict_mem measurableSet_Ioi] with t ht hi
    simpa only [Z, indicator_of_mem hi] using ht


theorem timeBound {f g : ℝ → ℂ} (h : weakTime f g) (k : ℝ) (hk : 0 < k) :
    ∀ᵐ t ∂halfLine, k * ‖f t‖^2 ≤
      k^2 * (∫ s, ‖f s‖^2 ∂halfLine) + ∫ s, ‖g s‖^2 ∂halfLine := by
  obtain ⟨v,hv,ha,hd⟩ := timeAC h
  have hm := h.1.aestronglyMeasurable.congr hv
  have hf := (memLp_two_iff_integrable_sq_norm hm).mp (h.1.ae_eq hv)
  have hg := (memLp_two_iff_integrable_sq_norm (h.2.1).aestronglyMeasurable).mp h.2.1
  let D := fun s => 2 * inner ℝ (v s) (g s)
  let A := fun s => k^2 * ‖v s‖^2 + ‖g s‖^2
  have hi : Integrable A halfLine := (hf.const_mul _).add hg
  have bound (s : ℝ) : k * ‖D s‖ ≤ A s := by
    simp only [D, A, norm_mul, Real.norm_ofNat]
    have hp := norm_inner_le_norm (𝕜 := ℝ) (v s) (g s)
    nlinarith [mul_le_mul_of_nonneg_left hp hk.le, sq_nonneg (k * ‖v s‖ - ‖g s‖)]
  have hdint : Integrable D halfLine := by
    apply (hi.div_const k).mono' (aestronglyMeasurable_const.mul (hm.inner (h.2.1).aestronglyMeasurable))
    filter_upwards with s
    exact (le_div_iff₀ hk).mpr (by rw [mul_comm]; exact bound s)
  have hac : ACL.LocallyAC (fun t => ‖v t‖ ^ 2) (Ioi 0) := by
    intro a b hab
    have hn := lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval (ha a b hab)
    simp_rw [sq]
    exact hn.mul hn
  have hder : ∀ᵐ s ∂halfLine, HasDerivAt (fun t => ‖v t‖ ^ 2) (D s) s :=
    hd.mono fun _ hs => hs.norm_sq
  have he : k^2 * (∫ s, ‖f s‖^2 ∂halfLine) + (∫ s, ‖g s‖^2 ∂halfLine) =
      ∫ s, A s ∂halfLine := by
    have eq : (∫ s, ‖f s‖^2 ∂halfLine) = ∫ s, ‖v s‖^2 ∂halfLine :=
      integral_congr_ae (hv.mono fun _ hx => by simp only [hx])
    rw [eq, ← integral_const_mul, ← integral_add (hf.const_mul _) hg]
  rw [he]
  filter_upwards [hv,ae_restrict_mem measurableSet_Ioi] with a hva ha0
  rw [hva]
  change 0 < a at ha0
  by_contra! hbad
  let c := k * ‖v a‖^2 - ∫ s, A s ∂halfLine
  have hc : 0 < c := sub_pos.mpr hbad
  have htail : IntegrableOn (fun _ => c) (Ioi a) volume := by
    apply ((hf.const_mul k).mono_measure
      (Measure.restrict_mono (Ioi_subset_Ioi ha0.le) le_rfl)).mono' aestronglyMeasurable_const
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hb
    change a < b at hb
    have hsub : uIcc a b ⊆ Ioi (0:ℝ) := by
      rw [uIcc_of_le hb.le]
      exact fun s h => ha0.trans_le h.1
    have heq := vertical_integral_eq_sub hac hder ha0 (ha0.trans hb)
      (hdint.mono_measure (Measure.restrict_mono hsub le_rfl))
    rw [intervalIntegral.integral_of_le hb.le] at heq
    have hm' : volume.restrict (Ioc a b) ≤ halfLine :=
      Measure.restrict_mono (fun s h => ha0.trans h.1) le_rfl
    have hle : k * ‖‖v b‖^2 - ‖v a‖^2‖ ≤ ∫ s, A s ∂halfLine := by
      rw [← heq]
      refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hk.le).trans ?_
      rw [← integral_const_mul]
      exact (integral_mono ((hdint.mono_measure hm').norm.const_mul k)
        (hi.mono_measure hm') bound).trans (integral_mono_measure hm'
          (Eventually.of_forall fun s => (mul_nonneg hk.le (norm_nonneg _)).trans (bound s)) hi)
    rw [Real.norm_eq_abs] at hle
    rw [Real.norm_of_nonneg hc.le]
    dsimp [c]
    nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs (‖v b‖^2 - ‖v a‖^2)) hk.le]
  simp [integrableOn_const_iff, Real.volume_Ioi, hc.ne'] at htail

theorem squareWeight (v : E n → ℂ) (x : E n) :
    ‖sobolevWeight (1/2) v x‖ ^ 2 = kappa x * ‖v x‖ ^ 2 := by
  unfold sobolevWeight kappa
  rw [← Real.sqrt_eq_rpow, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (by unfold rho; positivity)]

theorem aeWeight {T : ySpace n ≃L[ℂ] ySpace n} {u : H1 n} {S : ℝ → ySpace n}
    {F G : E n → ℝ → ℂ} (hs : representsSlices u S) (h : firstSlices T u F G)
    (hi : Integrable (moment 1 F)) (hj : Integrable (moment 0 G)) :
    ∀ᵐ t ∂halfLine, ∀ᵐ x, ‖sobolevWeight (1/2) (T (S t)) x‖^2 ≤
      moment 1 F x + moment 0 G x := by
  let A := moment 1 F + moment 0 G
  have ha : AEStronglyMeasurable A volume := (hi.add hj).aestronglyMeasurable
  have hf := h.1.1.aestronglyMeasurable
  let B := ha.mk A
  let V := hf.mk (Function.uncurry F)
  have hm : MeasurableSet {p : E n × ℝ | kappa p.1 * ‖V p‖^2 ≤ B p.1} := by
    have hb : Measurable B := ha.stronglyMeasurable_mk.measurable
    have hv : Measurable V := hf.stronglyMeasurable_mk.measurable
    unfold kappa rho
    apply measurableSet_le <;> fun_prop
  have ht : ∀ᵐ t ∂halfLine, ∀ᵐ x, kappa x * ‖V (x,t)‖^2 ≤ B x := by
    apply (Measure.ae_ae_comm (p := fun x t => kappa x * ‖V (x,t)‖^2 ≤ B x) hm).mp
    filter_upwards [h.2.2, ha.ae_eq_mk, Measure.ae_ae_of_ae_prod hf.ae_eq_mk] with x hx he hv
    filter_upwards [timeBound hx (kappa x) (by unfold kappa rho; positivity),hv] with t htx hvt
    change F x t = V (x,t) at hvt
    change A x = B x at he
    rw [← hvt, ← he]
    simpa [A,moment] using htx
  filter_upwards [hs.2,h.1.2,ht,right_ae hf.ae_eq_mk] with t hst hft hbt hvt
  obtain ⟨m,hm⟩ := hft
  have he : S t = m.toLp _ := Lp.ext (hst.trans m.coeFn_toLp.symm)
  rw [he]
  filter_upwards [hm,hbt,hvt,ha.ae_eq_mk] with x hx hb hv ha'
  change F x t = V (x,t) at hv
  rw [squareWeight,hx,hv]
  exact hb.trans_eq ha'.symm

theorem ySubseq {v : ℕ → ySpace n} {w : ySpace n} (h : Tendsto v atTop (𝓝 w)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ x, Tendsto (fun j => v (σ j) x) atTop (𝓝 (w x)) := by
  have hm : TendstoInMeasure volume (fun j => ⇑(v j)) atTop ⇑w :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
      ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp h)
  exact hm.exists_seq_tendsto_ae

theorem allWeight {U : ℝ → ySpace n} {A : E n → ℝ}
    (hu : ContinuousOn U (Ici 0))
    (h : ∀ᵐ t ∂halfLine, ∀ᵐ x, ‖sobolevWeight (1/2) (U t) x‖^2 ≤ A x)
    (t : ℝ) (ht : 0 ≤ t) :
    ∀ᵐ x, ‖sobolevWeight (1/2) (U t) x‖^2 ≤ A x := by
  let P := fun t => ∀ᵐ x, ‖sobolevWeight (1/2) (U t) x‖^2 ≤ A x
  have hd : Dense {t | 0 < t → P t} :=
    Measure.dense_of_ae ((ae_restrict_iff' measurableSet_Ioi).mp h)
  have hc := closure_minimal (hd.open_subset_closure_inter (isOpen_Ioi (a := (0:ℝ)))) isClosed_closure
  rw [closure_Ioi] at hc
  obtain ⟨r,hr,hl⟩ := mem_closure_iff_seq_limit.mp (hc ht)
  have hl' : Tendsto r atTop (𝓝[Ici 0] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨hl,Eventually.of_forall fun j => Ioi_subset_Ici_self (hr j).1⟩
  obtain ⟨σ,_,he⟩ := ySubseq ((hu t ht).tendsto.comp hl')
  have hb : ∀ j, P (r (σ j)) := fun j => (hr (σ j)).2 (hr (σ j)).1
  filter_upwards [he,ae_all_iff.mpr hb] with x hx hbx
  exact le_of_tendsto (((tendsto_const_nhds (x := (rho x ^ (1/2:ℝ)))).smul hx).norm.pow 2) (Eventually.of_forall hbx)

theorem weightMem {v : ySpace n} {A : E n → ℝ} (hi : Integrable A)
    (h : ∀ᵐ x, ‖sobolevWeight (1/2) v x‖^2 ≤ A x) :
    MemLp (sobolevWeight (1/2) v) 2 volume := by
  have hm : AEStronglyMeasurable (sobolevWeight (1/2) v) volume := by
    have hc : Continuous (fun x : E n => Real.sqrt (rho x)) := by unfold rho; fun_prop
    unfold sobolevWeight
    simp_rw [← Real.sqrt_eq_rpow]
    exact hc.aestronglyMeasurable.smul (Lp.aestronglyMeasurable v)
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  apply hi.mono' (hm.norm.pow _)
  simpa only [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)] using h

theorem dominatedY {v : ℕ → ySpace n} {w : ySpace n} {A : E n → ℝ}
    (hi : Integrable A) (hb : ∀ j, ∀ᵐ x, ‖v j x‖^2 ≤ A x)
    (hw : ∀ᵐ x, ‖w x‖^2 ≤ A x)
    (he : ∀ᵐ x, Tendsto (fun j => v j x) atTop (𝓝 (w x))) :
    Tendsto v atTop (𝓝 w) := by
  let F := fun j x => ‖(v j - w) x‖ ^ 2
  have hm (j : ℕ) : AEStronglyMeasurable (F j) volume :=
    (Lp.aestronglyMeasurable _).norm.pow _
  have hd (j : ℕ) : ∀ᵐ x, ‖F j x‖ ≤ 4 * A x := by
    filter_upwards [hb j,hw,Lp.coeFn_sub (v j) w] with x hx hy hz
    simp only [F, hz, Pi.sub_apply, Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_le_sq₀ (norm_nonneg (v j x - w x)) (add_nonneg (norm_nonneg (v j x))
      (norm_nonneg (w x))) |>.mpr (norm_sub_le (v j x) (w x)), sq_nonneg (‖v j x‖ - ‖w x‖)]
  have hl : ∀ᵐ x, Tendsto (fun j => F j x) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [he,ae_all_iff.mpr (fun j => Lp.coeFn_sub (v j) w)] with x hx hs
    simp only [F,hs,Pi.sub_apply]
    simpa using ((hx.sub (tendsto_const_nhds (x := w x))).norm.pow 2)
  have hl' := tendsto_integral_of_dominated_convergence (f := fun _ => 0) _ hm
    (hi.const_mul 4) hd hl
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [F, lp_square, integral_zero, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _),
    dist_eq_norm] using hl'.sqrt

theorem weightedCurve {U : ℝ → ySpace n} {A : E n → ℝ}
    (hu : ContinuousOn U (Ici 0)) (hi : Integrable A)
    (h : ∀ᵐ t ∂halfLine, ∀ᵐ x, ‖sobolevWeight (1/2) (U t) x‖^2 ≤ A x) :
    ∃ W : ℝ → ySpace n, ContinuousOn W (Ici 0) ∧
      ∀ t : ℝ, 0 ≤ t →
        ⇑(W t) =ᵐ[volume] sobolevWeight (1/2) (U t) ∧
        ‖W t‖ ^ 2 ≤ ∫ x, A x := by
  have ha := allWeight hu h
  let W : ℝ → ySpace n := fun t =>
    if ht : 0 ≤ t then (weightMem hi (ha t ht)).toLp _ else 0
  have hw (t : ℝ) (ht : 0 ≤ t) : ⇑(W t) =ᵐ[volume] sobolevWeight (1/2) (U t) := by
    unfold W
    rw [dite_eq_left ht]
    exact MemLp.coeFn_toLp _
  have hb (t : ℝ) (ht : 0 ≤ t) : ∀ᵐ x, ‖W t x‖^2 ≤ A x := by
    filter_upwards [hw t ht,ha t ht] with x hx hy
    rwa [hx]
  refine ⟨W,?_,fun t ht => ⟨hw t ht,?_⟩⟩
  · rw [continuousOn_iff_continuous_domRestrict,continuous_iff_continuousAt]
    intro t
    apply tendsto_of_subseq_tendsto
    intro r hr
    have hc := continuousOn_iff_continuous_domRestrict.mp hu
    obtain ⟨σ,_,he⟩ := ySubseq ((hc.tendsto t).comp hr)
    refine ⟨σ,dominatedY hi (fun j => hb _ (r (σ j)).property) (hb _ t.property) ?_⟩
    filter_upwards [he, hw _ t.property, ae_all_iff.mpr (fun j => hw _ (r (σ j)).property)]
      with x hx ht hs
    change Tendsto (fun j => W (r (σ j)) x) atTop (𝓝 (W t x))
    simp only [hs,ht,sobolevWeight]
    exact tendsto_const_nhds.smul hx
  · rw [← lp_square]
    exact integral_mono_ae ((memLp_two_iff_integrable_sq_norm
      (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)) hi (hb t ht)

theorem weightedTrace : Expected.weightedTrace := by
  intro n _
  obtain ⟨T,ht,h1,_⟩ := fourierEstimates n
  refine ⟨T,ht,?_⟩
  intro u S hs
  obtain ⟨F,G,hfg,hi,hj,he⟩ := h1 u
  have hu : ContinuousOn (T ∘ S) (Ici 0) := T.continuous.comp_continuousOn hs.1
  have h := weightedCurve hu (hi.add hj) (aeWeight hs hfg hi hj)
  rw [← he]
  unfold energy
  rw [← integral_add hi hj]
  exact h

end JointExpansions.AN19.Flat
