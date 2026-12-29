import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.ComplexBounds
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C01_PRODUCT_CAUCHY
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C01_05
import Mathlib.Analysis.Complex.Schwarz

noncomputable section
open Set Metric Filter FourVolumes.AN05
open scoped Topology
namespace FourVolumes.EQ02.ComplexBounds
variable {n d : ℕ} {U : Set (Point n d)} {f : ℝ → Cn n → Cn d → Cn n}

lemma stateDiff (hs : Slices U f) (z : Point n d) (hz : z ∈ U) :
    HasFDerivAt (fun x => f z.1.1 x z.2) (stateD f z) z.1.2 := by
  apply DifferentiableAt.hasFDerivAt
  obtain ⟨ho, hh⟩ := hs z.1.1
  have hm : Fin.append z.1.2 z.2 ∈
      {w : Cn (n+d) | ((z.1.1, fun i => w (i.castAdd d)), fun j => w (j.natAdd n)) ∈ U} := by
    simpa [Fin.append_left, Fin.append_right] using hz
  have ha : DifferentiableAt ℂ (fun x : Cn n => Fin.append x z.2) z.1.2 := by
    apply differentiableAt_pi.mpr
    intro i
    cases i using Fin.addCases with
    | left i => simp only [Fin.append_left]; exact differentiableAt_apply _ _
    | right j => simp only [Fin.append_right]; exact differentiableAt_const _
  apply differentiableAt_pi.mpr
  intro j
  have hj := (powerDifferentiable (hh j)).differentiableAt (ho.mem_nhds hm)
  simpa [Function.comp_def, Fin.append_left, Fin.append_right] using hj.comp z.1.2 ha

private def shift (z : Point n d) (v : Cn n) : Point n d :=
  ((z.1.1,z.1.2 + v),z.2)

private def slice (f : ℝ → Cn n → Cn d → Cn n) (z : Point n d) (v : Cn n) :=
  f z.1.1 (z.1.2 + v) z.2

private lemma sliceDiff (hs : Slices U f) (z : Point n d) (v : Cn n)
    (hv : shift z v ∈ U) :
    HasFDerivAt (slice f z) (stateD f (shift z v)) v := by
  have h := (stateDiff hs (shift z v) hv).comp v
    ((hasFDerivAt_id (𝕜 := ℂ) v).const_add z.1.2)
  simpa [shift, Function.comp_def, slice, id] using h

private lemma estimate {g : Cn n → Cn n} {a : Cn n} {r M : ℝ}
    (hr : 0 < r) (hd : DifferentiableOn ℂ g (ball a r))
    (hb : ∀ x ∈ ball a r, ‖g x‖ ≤ M) :
    ‖fderiv ℂ g a‖ ≤ (M + M) / r := by
  refine Complex.norm_fderiv_le_div_of_mapsTo_ball hd (fun x hx => ?_) hr
  rw [mem_closedBall, dist_eq_norm_sub]
  exact (norm_sub_le _ _).trans (add_le_add (hb x hx) (hb a (mem_ball_self hr)))

@[simp] private lemma shift_zero (z : Point n d) : shift z 0 = z := by
  simp [shift]

lemma stateContinuous (ho : IsOpen U)
    (hc : ContinuousOn (fun z => f z.1.1 z.1.2 z.2) U) (hs : Slices U f) :
    ContinuousOn (stateD f) U := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  have hshift : Continuous (shift z) := by unfold shift; fun_prop
  obtain ⟨r,hr,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hshift.continuousAt (x := 0) (ho.mem_nhds (by simpa using hz)))
  change closedBall 0 r ⊆ shift z ⁻¹' U at hball
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε * r / 4
  have hδ : 0 < δ := by unfold δ; positivity
  -- Compactness makes the comparison uniform in the state increment.
  have hu : ∀ᶠ w in 𝓝 z, ∀ v ∈ closedBall (0 : Cn n) r,
      shift w v ∈ U ∧ ‖slice f w v - slice f z v‖ < δ := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro v hv
    have ha : ContinuousAt (fun q : Point n d × Cn n => shift q.1 q.2) (z,v) := by
      unfold shift
      fun_prop
    have hb : ContinuousAt (fun q : Point n d × Cn n => shift z q.2) (z,v) :=
      hshift.continuousAt.comp continuousAt_snd
    have hfv := hc.continuousAt (ho.mem_nhds (show shift z v ∈ U from hball hv))
    have hd : ContinuousAt (fun q : Point n d × Cn n =>
        ‖slice f q.1 q.2 - slice f z q.2‖) (z,v) :=
      ((hfv.comp (f := fun q : Point n d × Cn n => shift q.1 q.2) ha).sub (hfv.comp (f := fun q : Point n d × Cn n => shift z q.2) hb)).norm
    exact (ha.eventually (ho.eventually_mem (hball hv))).and
      (hd.eventually (gt_mem_nhds (by simpa using hδ)))
  filter_upwards [hu] with w hw
  let g := fun v => slice f w v - slice f z v
  have dg (v) (hv : v ∈ closedBall (0 : Cn n) r) :
      HasFDerivAt g (stateD f (shift w v) - stateD f (shift z v)) v :=
    (sliceDiff hs w v (hw v hv).1).sub (sliceDiff hs z v (hball hv))
  have he := estimate (g := g) (a := 0) (M := δ) hr
    (fun v hv => (dg v (ball_subset_closedBall hv)).differentiableAt.differentiableWithinAt)
    (fun v hv => (hw v (ball_subset_closedBall hv)).2.le)
  rw [(dg 0 (mem_closedBall_self hr.le)).fderiv, shift_zero, shift_zero] at he
  rw [dist_eq_norm_sub]
  exact he.trans_lt ((div_lt_iff₀ hr).mpr (by unfold δ; linarith [mul_pos hε hr]))

theorem bounds : boundsSpec := by
  intro n d U f ho hc hs
  have hd := stateContinuous ho hc hs
  refine ⟨stateDiff hs, hd, fun K hK hk => hk.exists_bound_of_continuousOn (hd.mono hK), ?_, ?_⟩
  · intro K r M hr h z hz
    exact estimate (g := fun x => f z.1.1 x z.2) hr
      (fun x hx => (stateDiff hs ((z.1.1,x),z.2) (h z hz x hx).1).differentiableAt.differentiableWithinAt)
      (fun x hx => (h z hz x hx).2)
  · exact C01_05.derivativeBound U f ho hc (fun z => (stateD f z).restrictScalars ℝ)
      ((ContinuousLinearMap.restrictScalarsL ℂ (Cn n) (Cn n) ℝ ℝ).continuous.comp_continuousOn hd)
      (fun z hz => (stateDiff hs z hz).restrictScalars ℝ)

/-- The time and parameter sets need no shrinking for a state derivative estimate. -/
lemma smallerProduct (ho : IsOpen U)
    (hc : ContinuousOn (fun z => f z.1.1 z.1.2 z.2) U) (hs : Slices U f)
    (T : Set ℝ) (P : Set (Cn d)) (a : Cn n) (s r : Polyradius n)
    (hr : ∀ i, s.val i < r.val i) (M : ℝ)
    (hb : ∀ z ∈ (T ×ˢ closedPolydisc a r) ×ˢ P, z ∈ U ∧ ‖f z.1.1 z.1.2 z.2‖ ≤ M) :
    ∃ ρ : ℝ, 0 < ρ ∧ (∀ i, s.val i + ρ < r.val i) ∧
      ∀ z ∈ (T ×ˢ closedPolydisc a s) ×ˢ P, ‖stateD f z‖ ≤ (M + M) / ρ := by
  obtain ⟨ρ,hρ,hm⟩ := FourVolumes.AN05.Power.margin hr
  refine ⟨ρ,hρ,hm, (bounds U f ho hc hs).2.2.2.1 _ ρ M hρ ?_⟩
  intro z hz x hx
  exact hb ((z.1.1,x),z.2) ⟨⟨hz.1.1, fun i =>
    (FourVolumes.AN05.Power.enlarge hm hz.1.2 hx i).le⟩,hz.2⟩

end FourVolumes.EQ02.ComplexBounds
