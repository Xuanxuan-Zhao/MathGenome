import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ActionMinimum
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LengthEnergy

noncomputable section
open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter
open Real (smoothTransition)
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
open IndexGeometry.GEO12.ReducedLength IndexGeometry.GEO12.ActionMinimum
namespace IndexGeometry.GEO12.Support.LengthEnergy
variable {M : Manifold} {g : ℝ → RiemannianMetric M} {T t₀ t : ℝ} {p x : M}

private theorem sameSpeed {c d : ℝ → M} {r : ℝ} (he : c =ᶠ[𝓝 r] d)
    (k : RiemannianMetric M) : speedSq k c univ r = speedSq k d univ r := by
  let S := {s | c s = d s}
  have hs : S ∈ 𝓝 r := he
  have H := speedSq_congr (show EqOn c d S from fun _ h => h) k (mem_of_mem_nhds hs)
  simpa only [speedSq, velocity, mfderivWithin_of_mem_nhds hs, mfderivWithin_univ] using H

set_option maxHeartbeats 800000 in
private theorem nearbyTail (h : Closed M) (hg : IsFlow g (Ico 0 T)) (ht : t₀ ∈ Ico 0 T)
    (x : M) {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (hv' : ∀ r, v r ∈ Icc (0:ℝ) 1)
    (L : ℝ) :
    ∃ B : ℝ, ∀ᶠ y in 𝓝 x, ∃ d : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) M.model ∞ d ∧
      (∀ r, v r = 0 → d r = x) ∧ (∀ r, v r = 1 → d r = y) ∧
      ∀ r ∈ Icc 0 L, speedSq (g t₀) d univ r ≤ B := by
  let e := extChartAt M.model x
  have hx : M.model.IsInteriorPoint x := by
    apply (M.model.isInteriorPoint_or_isBoundaryPoint x).resolve_right
    change x ∉ M.model.boundary M
    simp [h.2]
  have ht' : e.target ∈ 𝓝 (e x) := mem_interior_iff_mem_nhds.mp
    (M.model.isInteriorPoint_iff.mp hx)
  obtain ⟨ε,hε,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ht'
  let S := Metric.closedBall (e x) ε
  have hk : IsCompact (e.symm '' S) := (isCompact_closedBall _ _).image_of_continuousOn
    ((continuousOn_extChartAt_symm x).mono hball)
  have hka : e.symm '' S ⊆ e.source := image_subset_iff.mpr fun _ hz => e.map_target (hball hz)
  obtain ⟨C,hC,H⟩ := coordQuad_bounds hg.1 (isCompact_singleton (x := t₀))
    (singleton_subset_iff.mpr ht) hk (a := x) hka
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := 0) (b := L)).exists_bound_of_continuousOn
    (hv.continuous_deriv (by simp)).continuousOn
  refine ⟨C * (D * ε)^2, ?_⟩
  have he : ContinuousAt e x := continuousAt_extChartAt x
  filter_upwards [(show IsOpen e.source from isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x),
    he (Metric.closedBall_mem_nhds _ hε)] with y hy hy'
  let w := e y - e x
  let q := fun r => e x + v r • w
  have hq : ContDiff ℝ ∞ q := contDiff_const.add (hv.smul contDiff_const)
  have hm : ∀ r, q r ∈ S := by
    intro r
    have hh := convex_closedBall (e x) ε (Metric.mem_closedBall_self hε.le)
      (show e y ∈ S from hy') (sub_nonneg.mpr (hv' r).2) (hv' r).1 (sub_add_cancel _ _)
    convert hh using 1
    unfold q w
    module
  let d := e.symm ∘ q
  have hd : ContMDiff 𝓘(ℝ, ℝ) M.model ∞ d := by
    rw [← contMDiffOn_univ]
    exact (contMDiffOn_extChartAt_symm x).comp hq.contMDiff.contMDiffOn (fun r _ => hball (hm r))
  refine ⟨d,hd,?_,?_,?_⟩
  · intro r hr
    simpa [d,q,hr] using e.left_inv (mem_extChartAt_source x)
  · intro r hr
    simpa [d,q,hr,w] using e.left_inv hy
  intro r hr
  have hdS : d r ∈ e.symm '' S := ⟨_,hm r,rfl⟩
  have hed : extChartAt M.model x ∘ d = q := funext fun s => e.right_inv (hball (hm s))
  have hder : deriv q r = deriv v r • w :=
    (((hv.differentiable (by simp) r).hasDerivAt.smul_const w).const_add (e x)).deriv
  unfold speedSq
  rw [← coordQuad_components _ (hka hdS), velocity_components univ_mem hd.continuous.continuousOn
    (hka hdS), hed, hder]
  apply (H t₀ rfl _ hdS _).1.trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  rw [norm_smul]
  exact mul_le_mul (hD r hr) (show ‖w‖ ≤ ε by simpa [Metric.mem_closedBall,dist_eq_norm,w] using hy')
    (norm_nonneg _) ((norm_nonneg _).trans (hD r hr))

set_option maxHeartbeats 800000 in
private theorem comparisonCurves (h : Closed M) (hg : IsFlow g (Ico 0 T))
    (ht : t₀ ∈ Ico 0 T) (hx : x ∈ connectedComponent p) {a : ℝ} (ha : 0 < a) (L : ℝ) :
    ∃ B : ℝ, ∀ᶠ y in 𝓝 x, ∃ c : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) M.model ∞ c ∧
      c 0 = p ∧ (∀ r, 4*a ≤ r → c r = y) ∧ ∀ r ∈ Icc 0 L, speedSq (g t₀) c univ r ≤ B := by
  obtain ⟨f,hf,hp,hx'⟩ := smooth_path h hx zero_lt_one
  let u := fun r : ℝ => smoothTransition (r/a)
  let v := fun r : ℝ => smoothTransition (r/a-3)
  have hu : ContDiff ℝ ∞ u := Real.smoothTransition.contDiff.comp
    (by fun_prop : ContDiff ℝ ∞ (fun r : ℝ => r/a))
  have hv : ContDiff ℝ ∞ v := Real.smoothTransition.contDiff.comp
    (by fun_prop : ContDiff ℝ ∞ (fun r : ℝ => r/a-3))
  have hc := hf.comp hu.contMDiff
  have hm : MapsTo (fun _ : ℝ => t₀) univ (Ico 0 T) := fun _ _ => ht
  obtain ⟨A,hA⟩ := (isCompact_Icc (a := 0) (b := L)).exists_bound_of_continuousOn
    ((continuous_speedSq hg.1 continuousOn_const hm hc.contMDiffOn uniqueDiffOn_univ).mono
      (subset_univ _))
  obtain ⟨B,hB⟩ := nearbyTail h hg ht x hv (fun _ =>
    ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩) L
  refine ⟨max A B, ?_⟩
  filter_upwards [hB] with y hy
  obtain ⟨d,hd,h₀,h₁,hD⟩ := hy
  have he : f ∘ u =ᶠ[𝓝 (2*a)] d := by
    filter_upwards [Ioo_mem_nhds (show a < 2*a by linarith) (show 2*a < 3*a by linarith)]
      with r hr
    have hu' : u r = 1 := Real.smoothTransition.one_of_one_le ((le_div_iff₀ ha).mpr (by linarith [hr.1]))
    have hv' : v r = 0 := Real.smoothTransition.zero_of_nonpos
      (sub_nonpos.mpr ((div_le_iff₀ ha).mpr hr.2.le))
    rw [Function.comp_apply,hu',hx',h₀ r hv']
  let c := (Iic (2*a)).piecewise (f ∘ u) d
  refine ⟨c,hc.piecewise_Iic hd he,?_,?_,?_⟩
  · simp [c,u,hp,show (0:ℝ) ≤ 2*a by positivity]
  · intro r hr
    have hv' : v r = 1 := Real.smoothTransition.one_of_one_le
      (by linarith [(le_div_iff₀ ha).mpr hr])
    exact (piecewise_eq_of_notMem _ _ _ (show r ∉ Iic (2*a) from not_le.mpr (show 2*a < r by linarith))).trans
      (h₁ r hv')
  intro r hr
  by_cases hr' : r < 2*a
  · have eq : c =ᶠ[𝓝 r] f ∘ u := by
      filter_upwards [gt_mem_nhds hr'] with s hs
      exact piecewise_eq_of_mem _ _ _ (show s ∈ Iic (2*a) from le_of_lt hs)
    rw [sameSpeed eq]
    exact ((le_abs_self _).trans (by simpa using hA r hr)).trans (le_max_left _ _)
  · have eq : c =ᶠ[𝓝 r] d := by
      rcases (le_of_not_gt hr').eq_or_lt with h'|h'
      · subst r
        filter_upwards [he] with s hs
        simp only [c,Set.piecewise,hs,ite_self]
      · filter_upwards [lt_mem_nhds h'] with s hs
        exact piecewise_eq_of_notMem _ _ _ (show s ∉ Iic (2*a) from not_le.mpr hs)
    rw [sameSpeed eq]
    exact (hD r hr).trans (le_max_right _ _)

private theorem compareEnergy {b C A B L : ℝ} {E F G : ℝ → ℝ}
    (hb : 0 ≤ b) (hl : b ≤ L) (hC : 0 < C)
    (he : IntegrableOn E (Icc 0 b)) (hf : IntegrableOn F (Icc 0 b))
    (hg : IntegrableOn G (Icc 0 b))
    (hm : (∫ r in Icc 0 b, F r) ≤ ∫ r in Icc 0 b, G r)
    (h₁ : ∀ r ∈ Icc 0 b, E r ≤ 2*C*(F r + A))
    (h₂ : ∀ r ∈ Icc 0 b, G r ≤ B) :
    (∫ r in Icc 0 b, E r) ≤ 2*C*(L*|B+A|) := by
  have ha : IntegrableOn (fun _ => A) (Icc 0 b) := continuousOn_const.integrableOn_Icc
  have hB : IntegrableOn (fun _ => B) (Icc 0 b) := continuousOn_const.integrableOn_Icc
  have h := setIntegral_mono_on he ((hf.integrable.add ha).const_mul (2*C)) measurableSet_Icc h₁
  have h' := hm.trans (setIntegral_mono_on hg hB measurableSet_Icc h₂)
  simp only [integral_const_mul,Pi.add_apply,integral_add hf ha] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (add_le_add_left h' _).trans
  simp only [setIntegral_const,Real.volume_real_Icc,sub_zero,max_eq_left hb,smul_eq_mul,← mul_add]
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) hb).trans
    (mul_le_mul_of_nonneg_right hl (abs_nonneg _))

private theorem curveSpeed {b : ℝ} (hb : 0 < b) {c : ℝ → M}
    (hc : ContMDiff 𝓘(ℝ, ℝ) M.model ∞ c) (r : ℝ) (hr : r ∈ Icc 0 b) (k : RiemannianMetric M) :
    speedSq k c (Icc 0 b) r = speedSq k c univ r := by
  unfold speedSq velocity
  rw [mfderivWithin_univ,mfderivWithin_eq_mfderiv (uniqueDiffOn_Icc hb r hr).uniqueMDiffWithinAt
    (hc.mdifferentiable (by simp) r)]

set_option maxHeartbeats 1200000 in
theorem localEnergy : Specs.IndexGeometry.GEO12.Support.LengthEnergy.localEnergy := by
  intro M g T t₀ p t x h hg hd
  have ht : 0 < t₀ := hd.1.trans_lt hd.2.1
  have ht' : t₀ ∈ Ico 0 T := ⟨ht.le,hd.2.2.1⟩
  have hd₀ : RegularDomain T t₀ p 0 x := ⟨le_rfl,ht,ht'.2,hd.2.2.2⟩
  obtain ⟨R,hR,hsc⟩ := scalar_bound h hg hd₀
  have hs : Icc 0 t₀ ⊆ Ico 0 T := fun _ hz => ⟨hz.1,hz.2.trans_lt ht'.2⟩
  obtain ⟨C,hC,H⟩ := metric_comparison h hg.1 isCompact_Icc hs
  let L := Real.sqrt t₀
  let a := Real.sqrt (backwardTime t₀ t) / 5
  have ha : 0 < a := div_pos (Real.sqrt_pos.mpr (sub_pos.mpr hd.2.1)) (by norm_num)
  obtain ⟨D,hD⟩ := comparisonCurves h hg ht' hd.2.2.2 ha L
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp hD
  let A := 2*t₀*R
  let B := C*D/2 + A
  let K := 2*C*(L*|B+A|)
  let J := {u : ℝ | 4*a < Real.sqrt (t₀-u)}
  have hj : IsOpen J := isOpen_lt continuous_const (by fun_prop)
  have hjt : t ∈ J := by
    change 4*a < Real.sqrt (backwardTime t₀ t)
    unfold a at ha ⊢
    linarith
  refine ⟨J,U,max 1 K,hj,hjt,ho,hx,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro u hu y hy hd' γ hγ he
  obtain ⟨d,hdm,hp,hy',hbound⟩ := hU hy
  let b := Real.sqrt (backwardTime t₀ u)
  let I := Icc 0 b
  let c := fun r : ℝ => γ (r^2)
  have hb : 0 < b := Real.sqrt_pos.mpr (sub_pos.mpr hd'.2.1)
  have hl : b ≤ L := Real.sqrt_le_sqrt (sub_le_self _ hd'.1)
  have hc : RootAdmissible g t₀ p u y c := (toRoot (sub_pos.mpr hd'.2.1) hγ).1
  have hda : RootAdmissible g t₀ p u y d := by
    refine ⟨hp,hy' b (le_of_lt hu),curveAC_of_smooth hdm.contMDiffOn,?_⟩
    have hm : MapsTo (fun _ : ℝ => t₀) I (Ico 0 T) := fun _ _ => ht'
    exact (continuous_speedSq hg.1 continuousOn_const hm hdm.contMDiffOn
      (uniqueDiffOn_Icc hb)).integrableOn_Icc
  have hm := root_minimality h hg hd' he hda
  obtain ⟨hcK,hcV⟩ := root_terms_integrable h hg hd' hc
  obtain ⟨hdK,hdV⟩ := root_terms_integrable h hg hd' hda
  have htime : ∀ r ∈ I, t₀-r^2 ∈ Icc 0 t₀ := by
    intro r hr
    exact ⟨sub_nonneg.mpr ((pow_le_pow_left₀ hr.1 (hr.2.trans hl) 2).trans_eq
      (Real.sq_sqrt ht.le)),sub_le_self _ (sq_nonneg _)⟩
  have hv : ∀ z : ℝ → M, ∀ r ∈ I, |potentialTerm g t₀ z r| ≤ A := by
    intro z r hr
    have hr' := htime r hr
    unfold potentialTerm A
    rw [abs_mul,abs_of_nonneg (show 0 ≤ 2*r^2 by positivity)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (sub_nonneg.mp hr'.1) (by norm_num))
      (hsc _ hr' _) (abs_nonneg _) (by positivity)
  refine ⟨hc.2.2.2,le_trans ?_ (le_max_right _ _)⟩
  apply compareEnergy (A := A) (B := B) hb.le hl hC hc.2.2.2
    (hcK.integrable.add hcV) (hdK.integrable.add hdV) hm
  · intro r hr
    have h₁ : speedSq (g t₀) c I r ≤ C * speedSq (g (t₀-r^2)) c I r :=
      H _ _ (right_mem_Icc.mpr ht.le) _ (htime r hr) (velocity c I r)
    have h₂ : 0 ≤ potentialTerm g t₀ c r + A := by linarith only [(abs_le.mp (hv c r hr)).1]
    change speedSq (g t₀) c I r ≤ 2*C*(speedSq (g (t₀-r^2)) c I r / 2 + potentialTerm g t₀ c r + A)
    linarith only [h₁,mul_nonneg hC.le h₂]
  · intro r hr
    have h₁ : speedSq (g (t₀-r^2)) d I r ≤ C * speedSq (g t₀) d I r :=
      H _ _ (htime r hr) _ (right_mem_Icc.mpr ht.le) (velocity d I r)
    have h₂ : speedSq (g t₀) d I r ≤ D :=
      (curveSpeed hb hdm r hr _).trans_le (hbound r ⟨hr.1,hr.2.trans hl⟩)
    exact add_le_add (div_le_div_of_nonneg_right
      (h₁.trans (mul_le_mul_of_nonneg_left h₂ hC.le)) (by norm_num)) (abs_le.mp (hv d r hr)).2

end IndexGeometry.GEO12.Support.LengthEnergy
