import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.RegularJets
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C04_REGULAR_RESIDUAL
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C04_REGULAR_COEFFICIENTS
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue

namespace JointExpansions.AN15
open Set Metric JointExpansions.AN15.ODE
open private kernel_lt from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C04_REGULAR_RESIDUAL
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
private lemma commonField {N : ℕ} {T : ℝ} {F : ℝ → E × ℝ → E} {v : ℕ → ℝ → E}
    (hf : RegularField N T F (v 0))
    (hv : ∀ i < N+1, ContinuousOn (v i) (Icc 0 T)) :
    ∃ r > (0:ℝ), ∃ L ≥ (0:ℝ), ∃ d > (0:ℝ), ∀ e ∈ Ioc 0 d,
      ∃ U, closedTube T r (jetSum v (N+1) e) ⊆ U ∧ U ⊆ Icc 0 T ×ˢ univ ∧
        RelativeField T U (fun t x => F t (x,e)) ∧
        ∀ t ∈ Icc 0 T, ∀ x y, ‖x - jetSum v (N+1) e t‖ ≤ r →
          ‖y - jetSum v (N+1) e t‖ ≤ r → ‖F t (x,e) - F t (y,e)‖ ≤ L * ‖x-y‖ := by
  obtain ⟨W,ho,hg,hs,hc⟩ := hf
  let K := (fun t => (t,v 0 t,(0:ℝ))) '' Icc 0 T
  have hk : IsCompact K := isCompact_Icc.image_of_continuousOn
    (continuousOn_id.prodMk ((hv 0 (by omega)).prodMk continuousOn_const))
  obtain ⟨a,ha,hw⟩ := hk.exists_cthickening_subset_open ho (image_subset_iff.mpr hg)
  have hK : IsCompact (cthickening a K ∩ (Icc 0 T ×ˢ (univ : Set (E × ℝ)))) :=
    hk.cthickening.inter_right (isClosed_Icc.prod isClosed_univ)
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn
    ((hc 1 (by omega)).mono (inter_subset_inter hw (Subset.refl _)))
  have hp := half_pos ha
  obtain ⟨d,hd,htube⟩ := Jets.tube hv (by omega)
    (isOpen_thickening (δ := a/2) (E := K))
    (fun t ht => self_subset_thickening hp K (mem_image_of_mem _ ht))
  let L := max B 0
  have hL : 0 ≤ L := le_max_right _ _
  refine ⟨a/2,hp,L,hL,d,hd,?_⟩
  intro e he
  let g := fun p : ℝ × E => (p.1,p.2,e)
  have cg : Continuous g := by unfold g; fun_prop
  let V := g ⁻¹' thickening a K
  have hV : IsOpen V := isOpen_thickening.preimage cg
  let U := (Icc 0 T ×ˢ (univ : Set E)) ∩ V
  have sub : closedTube T (a/2) (jetSum v (N+1) e) ⊆ U := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    refine ⟨⟨ht,trivial⟩,?_⟩
    obtain ⟨z,hz,hz'⟩ := mem_thickening_iff.mp (htube (t,e) ⟨ht,he.1.le,he.2⟩)
    refine mem_thickening_iff.mpr ⟨z,hz,?_⟩
    have hdist : dist (g (t,x)) (t,jetPath v (N+1) t e) ≤ a/2 := by
      simp only [g,jetPath,Prod.dist_eq,dist_self,max_le_iff]
      exact ⟨hp.le,by rwa [dist_eq_norm],hp.le⟩
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt hdist hz').trans_eq
      (add_halves a))
  have inside {p} (h : p ∈ U) : g p ∈ cthickening a K :=
    thickening_subset_cthickening _ _ h.2
  have lip (t : ℝ) (ht : t ∈ Icc 0 T) (S : Set E) (cs : Convex ℝ S)
      (hS : ∀ x ∈ S, (t,x) ∈ U) (x y : E) (hx : x ∈ S) (hy : y ∈ S) :
      ‖F t (x,e) - F t (y,e)‖ ≤ L * ‖x-y‖ := by
    have inK (z : E × ℝ) (hz : z ∈ S ×ˢ ({e} : Set ℝ)) : (t,z) ∈ cthickening a K := by
      rcases z with ⟨w,b⟩
      obtain ⟨hw',rfl : b = e⟩ := hz
      exact inside (p := (t,w)) (hS w hw')
    have h := (cs.prod (convex_singleton e)).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (f := F t) (C := L)
      (fun z hz => (hs t ht z (hw (inK z hz))).differentiableAt (by simp))
      (fun z hz => by
        have h := hB (t,z) ⟨inK z hz,ht,trivial⟩
        rw [norm_iteratedFDeriv_one] at h
        exact h.trans (le_max_left _ _))
      (show (y,e) ∈ S ×ˢ ({e} : Set ℝ) from ⟨hy,rfl⟩)
      (show (x,e) ∈ S ×ˢ ({e} : Set ℝ) from ⟨hx,rfl⟩)
    simpa [Prod.norm_def] using h
  refine ⟨U,sub,inter_subset_left,⟨⟨V,hV,rfl⟩,?_,?_⟩,?_⟩
  · let A := ContinuousLinearMap.id ℝ ((E × ℝ) [×0]→L[ℝ] E)
    have h := A.continuous_uncurry_of_multilinear.comp_continuousOn
      (((hc 0 (by omega)).comp (cg.continuousOn (s := U))
        (fun p hp => ⟨hw (inside hp),hp.1.1,trivial⟩)).prodMk
          (continuousOn_const (c := (0 : Fin 0 → E × ℝ))))
    apply h.congr
    intro p _
    simp [A,g,iteratedFDeriv_zero_apply]
  · intro s ξ h
    obtain ⟨b,hb,hsub⟩ := Metric.isOpen_iff.mp hV _ h.2
    have box : (ball s b ∩ Icc 0 T) ×ˢ ball ξ b ⊆ U := by
      rintro ⟨t,x⟩ ⟨⟨ht,ht'⟩,hx⟩
      exact ⟨⟨ht',trivial⟩,hsub (by rw [mem_ball,Prod.dist_eq]; exact max_lt ht hx)⟩
    refine ⟨b,b,L,hb,hb,hL,box,?_⟩
    intro t ht x hx y hy
    exact lip t ht.2 _ (convex_ball ξ b) (fun _ h => box ⟨ht,h⟩) x y hx hy
  · intro t ht x y hx hy
    apply lip t ht _ (convex_closedBall (jetSum v (N+1) e t) (a/2))
    · exact fun z hz => sub ⟨ht,by rwa [mem_closedBall,dist_eq_norm] at hz⟩
    · rwa [mem_closedBall,dist_eq_norm]
    · rwa [mem_closedBall,dist_eq_norm]

private lemma stability {T r L B C q : ℝ} {w dw : ℝ → E} {U : Set (ℝ × E)}
    {G : ℝ → E → E} {z : E} (hT : 0 < T) (hr : 0 < r) (hL : 0 ≤ L)
    (hB : 0 < B) (hC : 0 < C) (hq : 0 < q)
    (hw : C1OnInterval 0 T w dw) (sub : closedTube T r w ⊆ U)
    (hu : U ⊆ Icc 0 T ×ˢ univ) (hf : RelativeField T U G)
    (lip : ∀ t ∈ Icc 0 T, ∀ x y, ‖x - w t‖ ≤ r → ‖y - w t‖ ≤ r →
      ‖G t x - G t y‖ ≤ L * ‖x-y‖)
    (init : initialError z w ≤ B*q)
    (res : ∀ t ∈ Icc 0 T, ‖residual G w dw t‖ ≤ C*q)
    (small : (Real.exp (L*T) * (B + T*C) + 1) * q < r) :
    ∃ y, SolvesIVP 0 T 0 G z y ∧ c1ErrorLE 0 T y (fun t => G t (y t)) w dw
      (((1+L) * (Real.exp (L*T) * (B + T*C) + 1) + C) * q) := by
  let D := Real.exp (L*T) * (B + T*C) + 1
  have hD : 0 < D := by unfold D; positivity
  have center (t : ℝ) : ‖w t - w t‖ ≤ r := by simpa using hr.le
  have cg : ContinuousOn (fun t => G t (w t)) (Icc 0 T) :=
    hf.2.1.comp (continuousOn_id.prodMk (C1OnInterval.continuousOn hw))
      (fun t ht => sub ⟨ht,center t⟩)
  have cc : ContinuousOn (fun t => ‖residual G w dw t‖) (Icc 0 T) := (hw.1.sub cg).norm
  have bound : Real.exp (L*T) * (initialError z w +
      ∫ s in (0:ℝ)..T, ‖residual G w dw s‖) < D*q := by
    have hi := intervalIntegral.integral_mono_on hT.le
      (cc.intervalIntegrable_of_Icc hT.le) (show IntervalIntegrable (fun _ => C*q) MeasureTheory.volume 0 T from intervalIntegrable_const) res
    rw [intervalIntegral.integral_const, sub_zero,smul_eq_mul] at hi
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add init hi)
      (Real.exp_pos _).le) ?_
    unfold D
    linarith
  obtain ⟨y,hy,_,err⟩ := regularResidual univ T r L w dw U G z isOpen_univ
    hT hr hL hw (fun _ _ => trivial) sub hu hf lip (bound.trans small)
  have val (t : ℝ) (ht : t ∈ Icc 0 T) : ‖y t - w t‖ ≤ D*q :=
    (err t ht).trans (kernel_lt hL (show 0 ≤ initialError z w from norm_nonneg _)
      cc (fun _ => norm_nonneg _) bound t ht).le
  refine ⟨y,hy,hy.2.2,hw,?_,?_⟩
  · intro t ht
    apply (val t ht).trans
    apply mul_le_mul_of_nonneg_right _ hq.le
    change D ≤ (1+L)*D + C
    nlinarith
  · intro t ht
    have tri := dist_triangle (G t (y t)) (G t (w t)) (dw t)
    simp only [dist_eq_norm] at tri
    rw [norm_sub_rev (G t (w t)) (dw t)] at tri
    have hl := lip t ht _ _ ((val t ht).trans small.le) (center t)
    refine tri.trans ((add_le_add (hl.trans (mul_le_mul_of_nonneg_left (val t ht) hL))
      (res t ht)).trans ?_)
    change L * (D*q) + C*q ≤ ((1+L)*D+C)*q
    linarith [mul_pos hD hq]

theorem regularCoefficients : ODE.regularCoefficientsExpected := by
  intro E _ _ _ N T hT F x v₀ xin h₀ hf hin
  obtain ⟨B,hB,b,hb,init⟩ := hin
  obtain ⟨v,hv,hu,C,hC,c,hc,res⟩ := regularJets N hT F x v₀ h₀ hf
  have cv (i : ℕ) (hi : i < N+1) : ContinuousOn (v i) (Icc 0 T) :=
    C1OnInterval.continuousOn (Jets.coeff_c1 h₀ hf hv (Nat.le_of_lt_succ hi))
  obtain ⟨r,hr,L,hL,d,hd,field⟩ := commonField (v := v) (by rwa [hv.1]) cv
  let D := Real.exp (L*T) * (B + T*C) + 1
  have hD : 0 < D := by unfold D; positivity
  have cont : ContinuousAt (fun e : ℝ => D * e^(N+1)) 0 := by fun_prop
  obtain ⟨a,ha,small⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (cont.eventually_lt (continuousAt_const (y := r)) (by simpa using hr))
  refine ⟨v,hv,hu,(1+L)*D+C,by positivity,min (min a b) (min c d),by positivity,?_⟩
  intro e he
  obtain ⟨he,he'⟩ := he
  simp only [le_min_iff] at he'
  obtain ⟨⟨ea,eb⟩,ec,ed⟩ := he'
  obtain ⟨dv,hw,hw'⟩ := res e ⟨he,ec⟩
  obtain ⟨U,sub,hs,rel,lip⟩ := field e ⟨he,ed⟩
  have hinit : initialError (xin e) (jetSum v (N+1) e) ≤ B * e^(N+1) := by
    have eq : jetSum v (N+1) e 0 = ∑ i ∈ Finset.range (N+1), e^i • x i := by
      apply Finset.sum_congr rfl
      intro i hi
      have h : v i 0 = x i := by
        rcases i.eq_zero_or_pos with rfl | hp
        · rw [hv.1,h₀.2.1]
        · exact (hv.2 i hp (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).2.1
      rw [h]
    unfold initialError ODE.initialError
    rw [eq]
    exact init e ⟨he,eb⟩
  have sm : D * e^(N+1) < r := small (show e ∈ closedBall (0:ℝ) a by
    simpa [mem_closedBall,Real.dist_eq,abs_of_pos he] using ea)
  obtain ⟨y,sol,err⟩ := stability hT hr hL hB hC (pow_pos he (N+1)) hw sub hs rel lip
    hinit hw' sm
  exact ⟨y,dv,sol,err⟩

end JointExpansions.AN15
