import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.KernelCauchy
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC06_04
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.KernelInterior

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff ENNReal
namespace IndexGeometry.GEO12.KernelCauchy
open Geometry RicciFlow Sobolev Parabolic.Systems IndexGeometry.GEO12.Localization Flat Higher

variable {M : Manifold} {D : Set (X M)} {I : Set ℝ} {v : Fn M ℝ}

def differential (M : Manifold) (I : Set ℝ) (v : Fn M ℝ) (p : X M × ℝ) :=
  (fderiv ℝ (fun x => v (x,p.2)) p.1).coprod
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (dt M I v p))

lemma joint_derivative (hc : Convex ℝ I) (hs : Spatial M D I v)
    (ht : Temporal M D I v) (hd : ContinuousOn (dt M I v) (D ×ˢ I))
    (p : X M × ℝ) (hp : p ∈ D ×ˢ I) :
    HasFDerivWithinAt v (differential M I v p) (D ×ˢ I) p := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε he
  have e := half_pos he
  obtain ⟨δ,hδ,hb⟩ := Metric.continuousWithinAt_iff.mp (hd p hp) _ e
  have hx := (hs p hp).hasFDerivAt
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hx
  have hfst : Tendsto Prod.fst (𝓝[D ×ˢ I] p) (𝓝 p.1) :=
    (continuous_fst.tendsto p).mono_left nhdsWithin_le_nhds
  filter_upwards [eventually_mem_nhdsWithin,hfst.eventually (hx e),
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p hδ)] with q hq hq' hdist
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hdist
  let J := I ∩ Metric.ball p.2 δ
  have hj : Convex ℝ J := hc.inter (convex_ball _ _)
  have htime : ∀ t ∈ J, HasDerivWithinAt (fun s => v (q.1,s) - s * dt M I v p)
      (dt M I v (q.1,t) - dt M I v p) J t := by
    intro t ht'
    have h := ((ht (q.1,t) ⟨hq.1,ht'.1⟩).hasDerivWithinAt.mono
      (show J ⊆ I from inter_subset_left)).sub
        ((hasDerivWithinAt_id t J).mul_const (dt M I v p))
    simpa [dt] using! h
  have hbound : ∀ t ∈ J, ‖dt M I v (q.1,t) - dt M I v p‖ ≤ ε/2 := by
    intro t ht'
    rw [← dist_eq_norm]
    exact (@hb (q.1,t) ⟨hq.1,ht'.1⟩ (by rw [Prod.dist_eq]; exact max_lt hdist.1 ht'.2)).le
  have h := hj.norm_image_sub_le_of_norm_hasDerivWithin_le htime hbound
    (show p.2 ∈ J from ⟨hp.2,Metric.mem_ball_self hδ⟩)
    (show q.2 ∈ J from ⟨hq.2,hdist.2⟩)
  let A := fderiv ℝ (fun x => v (x,p.2)) p.1
  have hx' : ‖v (q.1,p.2) - v p - A (q.1-p.1)‖ ≤ ε/2 * ‖q.1-p.1‖ := hq'
  change ‖v q - v p - (A (q.1-p.1) + (q.2-p.2)*dt M I v p)‖ ≤ _
  rw [show v q - v p - (A (q.1-p.1) + (q.2-p.2)*dt M I v p) =
    (v (q.1,p.2) - v p - A (q.1-p.1)) +
    (v q - q.2 * dt M I v p - (v (q.1,p.2) - p.2 * dt M I v p)) by ring]
  refine (norm_add_le _ _).trans ((add_le_add hx' h).trans ?_)
  have h₁ : ‖q.1-p.1‖ ≤ ‖q-p‖ := le_max_left _ _
  have h₂ : ‖q.2-p.2‖ ≤ ‖q-p‖ := le_max_right _ _
  nlinarith

lemma joint_finite {α : ℝ} (ha : 0 < α) (ho : IsOpen D)
    (hc : Convex ℝ I) (hi : UniqueDiffOn ℝ I) (n : ℕ)
    {k : ℕ} {B : ℝ} (hk : 2*n ≤ k) (hv : Jets M D I k α B v) :
    ContDiffOn ℝ n v (D ×ˢ I) := by
  induction n generalizing v k with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact Comparison.continuous_bound ha hv.val
  | succ n ih =>
    obtain ⟨_,hs,hx⟩ := hv.space (by omega)
    obtain ⟨ht,ht'⟩ := hv.time (by omega)
    have hd := joint_derivative hc hs ht (Comparison.continuous_bound ha ht'.val)
    have hu := ho.uniqueDiffOn.prod hi
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_apply hu]
    refine ⟨fun p hp => (hd p hp).differentiableWithinAt,by simp,?_⟩
    intro e
    have he : ContDiffOn ℝ n (Higher.dx M e.1 v) (D ×ˢ I) := by
      by_cases h : e.1 = 0
      · unfold Higher.dx; simp only [h,map_zero]; exact contDiffOn_const
      have h1 : ‖‖e.1‖⁻¹ • e.1‖ ≤ 1 := by
        rw [norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
      apply ((ih (k := k-1) (by omega) (hx _ h1)).const_smul ‖e.1‖).congr
      intro p _
      simp only [Higher.dx,map_smul,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr h),one_smul]
    apply (he.add ((ih (k := k-2) (by omega) ht').const_smul e.2)).congr
    intro p hp
    rw [(hd p hp).fderivWithin (hu p hp)]
    rfl

/-- Gain joint smoothness without shrinking the time interval. -/
theorem smooth_on_cylinder {x : X M} {r R a b α l L S : ℝ}
    (ha : 0 < α) (ha' : α < 1) (hab : a < b) (hr : 0 < r) (hrR : r < R)
    (hl : 0 < l) (hL : l ≤ L) (hS : 0 ≤ S)
    (A : Coeff M ℝ 1)
    (hA : ∀ k, ∃ H, 0 ≤ H ∧ bounds (Metric.ball x R) (Icc a b) k α l L H A)
    (he : solves (Metric.ball x R) (Icc a b) A (fun _ => v) (fun _ _ => 0))
    (hv : Regular (M := M) (Metric.ball x R) (Icc a b) 2 v ∧
      localNorm (M := M) (Metric.ball x R) (Icc a b) 2 α v < ⊤ ∧
      supCost (M := M) (Metric.ball x R ×ˢ Icc a b) v ≤ ENNReal.ofReal S)
    (hz : ∀ k, ∃ Z, 0 ≤ Z ∧ controlled (M := M) (Metric.ball x R) (Icc a b)
      (k+2) α Z (fun p => v (p.1,a))) :
    ContDiffOn ℝ ∞ v (Metric.ball x r ×ˢ Icc a b) := by
  apply contDiffOn_infty.mpr
  intro n
  let k := 2*n
  let δ := min 1 (R-r)
  have hd : 0 < δ := lt_min one_pos (sub_pos.mpr hrR)
  have hT := sub_pos.mpr hab
  obtain ⟨H,hH,hA'⟩ := hA k
  obtain ⟨Z,hZ,hz'⟩ := hz k
  obtain ⟨C,m,hC,h⟩ := local_schauder M ℝ 1 k α l L H (b-a) ha ha' hl hL hH hT
  have hreg := h x r R a b a δ hr ⟨hd,min_le_left _ _⟩
    (by have : δ ≤ R-r := min_le_right _ _; linarith) le_rfl hab le_rfl (.inl rfl)
    A hA' (fun _ => v) (fun _ _ => 0) he 0 S Z le_rfl hS hZ
    (fun _ => KernelInterior.zero_control M _ _ _ _) (fun _ => hv) (fun _ _ => hz') 0
  simp only [ite_true,zero_add] at hreg
  obtain ⟨B,_,hj⟩ := controlled_to_jets M ℝ (k+2) α (b-a) ha ha' hT
  exact joint_finite ha Metric.isOpen_ball (convex_Icc a b) (uniqueDiffOn_Icc hab) n
    (k := k+2) (by unfold k; omega)
    (hj x r a b (C * (δ⁻¹)^m * (S + Z)) hab le_rfl (by positivity) v hreg)

open Parabolic.C06_04

theorem homogeneous {E : SmoothBundle M ℝ} (G : Background E)
    {T α l L : ℝ} (ht : 0 < T) {A : LinearData E}
    (hA : LinearSystem G (Icc 0 T) α l L A)
    {z : Field E} (hz : E.SectionOn univ z) :
    ∃ w, Solution G (Icc 0 T) α A 0 z w := by
  have ha := hA.1
  have hb := hA.2.1
  have hc := hA.2.2.2.2.1
  have hu (c : ℝ) : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun _ => c) 0 (Icc 0 T) t :=
    fun t _ => hasDerivWithinAt_const _ _ _
  obtain ⟨P,hP⟩ := ODE.time_bound M (d := fun _ => 0) ht ha hb (hu 1) continuousOn_const
  obtain ⟨Q,hQ⟩ := ODE.time_bound M (d := fun _ => 0) ht ha hb (hu 0) continuousOn_const
  have hz' := Modes.product_holder G ht ha hb hz (hu 1) hP hQ
  simp only [one_smul] at hz'
  obtain ⟨_,_,solve⟩ := parabolic_estimate G α l L
    (coefficientNorm G.atlas (Icc 0 T) α A).toReal T ha hb hA.2.2.1 hA.2.2.2.1
    ENNReal.toReal_nonneg ht
  obtain ⟨w,hw,_⟩ := solve T ⟨ht,le_rfl⟩ A hA (by rw [ENNReal.ofReal_toReal hc.ne])
    0 (zero_holder G _ 0 ha hb).1 z hz'
  exact ⟨w,hw⟩

def Evolution (g : ℝ → RiemannianMetric M) (T c : ℝ) (φ : M → ℝ) :=
  ∃ v : ℝ → M → ℝ,
    ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => v p.1 p.2) (Icc 0 T ×ˢ univ) ∧
    v 0 = φ ∧
    ∀ s ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun r => v r x)
      (laplacian (g s) (v s) x - c * scalar (g s) x * v s x) (Icc 0 T) s

lemma change_time {J : Set ℝ} {ρ : ℝ → ℝ} (hr : ContDiff ℝ ∞ ρ)
    (hm : MapsTo ρ I J) {U : Set M} {v : ℝ → M → ℝ}
    (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => v p.1 p.2) (J ×ˢ U)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => v (ρ p.1) p.2) (I ×ˢ U) :=
  hv.comp ((hr.contMDiff.comp_contMDiffOn contMDiffOn_fst).prodMk contMDiffOn_snd)
    (fun _ hp => ⟨hm hp.1,hp.2⟩)

lemma change_metric_time {J : Set ℝ} {ρ : ℝ → ℝ} (hr : ContDiff ℝ ∞ ρ)
    (hm : MapsTo ρ I J) {g : ℝ → RiemannianMetric M} (hg : SmoothMetrics g J) :
    SmoothMetrics (g ∘ ρ) I := by
  intro U ho X Y hx hy
  exact change_time (v := fun t x => (g t).g x (X x) (Y x)) hr hm (hg U ho X Y hx hy)

def DensityLaw (g : ℝ → RiemannianMetric M) (T c : ℝ) :=
  ∀ x : M, ∀ e : Frame M x, ∀ t ∈ Icc 0 T,
    c * derivWithin (fun s => Real.log (volumeDensity (g s) x e)) (Icc 0 T) t =
      c * scalar (g t) x

theorem reduction
    (solve : ∀ {N : Manifold}, Closed N → ∀ (T : ℝ), 0 < T →
      ∀ (g : ℝ → RiemannianMetric N), SmoothMetrics g (Icc 0 T) →
      ∀ (c : ℝ) (φ : N → ℝ), ScalarOn N univ φ → DensityLaw g T c → Evolution g T c φ) :
    result := by
  intro N hn _ g a b hab hg _ _ φ hφ
  have ht := sub_pos.mpr hab
  constructor
  · let ρ := fun s : ℝ => b-s
    have hr : ContDiff ℝ ∞ ρ := contDiff_const.sub contDiff_id
    have hm : MapsTo ρ (Icc 0 (b-a)) (Icc a b) := by
      rintro s ⟨hs,hs'⟩
      exact ⟨by unfold ρ; linarith,by unfold ρ; linarith⟩
    have hm' : MapsTo ρ (Icc a b) (Icc 0 (b-a)) := by
      rintro s ⟨hs,hs'⟩
      exact ⟨by unfold ρ; linarith,by unfold ρ; linarith⟩
    have law : DensityLaw (g ∘ ρ) (b-a) 1 := by
      intro x e t ht'
      have hρ : HasDerivWithinAt ρ (-1) (Icc 0 (b-a)) t :=
        (hasDerivWithinAt_id t _).const_sub b
      have hd := (MetricVariation.volumeFlow x hg (hm ht') e).comp t hρ hm
      have hn : volumeDensity (g (ρ t)) x e ≠ 0 :=
        (Real.sqrt_pos.mpr (SmoothManifolds.MetricVolumeResults.bilinear_gram_posDef
          ((g (ρ t)).g x) ((g (ρ t)).symm x) ((g (ρ t)).positive x) e).det_pos).ne'
      simp only [one_mul]
      exact ((hd.log hn).congr_deriv (show
        -scalar (g (ρ t)) x * volumeDensity (g (ρ t)) x e * -1 /
          volumeDensity (g (ρ t)) x e = scalar (g (ρ t)) x by field_simp)).derivWithin
            (uniqueDiffOn_Icc ht t ht')
    obtain ⟨v,hv,h0,hd⟩ := solve hn _ ht _ (change_metric_time hr hm hg.1) 1 φ hφ law
    refine ⟨v ∘ ρ,⟨change_time (v := v) hr hm' hv,?_⟩,fun x => by simp [ρ,h0]⟩
    intro t h x
    have hρ : HasDerivWithinAt ρ (-1) (Icc a b) t :=
      (hasDerivWithinAt_id t _).const_sub b
    simpa [Function.comp_def,ρ,neg_sub,sub_eq_add_neg,add_comm,add_left_comm,add_assoc]
      using (hd _ (hm' h) x).comp t hρ hm'
  · have hm : MapsTo (fun s => a+s) (Icc 0 (b-a)) (Icc a b) := by
      rintro s ⟨hs,hs'⟩
      exact ⟨by linarith,by linarith⟩
    have hm' : MapsTo (fun s => s-a) (Icc a b) (Icc 0 (b-a)) := by
      rintro s ⟨hs,hs'⟩
      exact ⟨by linarith,by linarith⟩
    obtain ⟨v,hv,h0,hd⟩ := solve hn _ ht _
      (change_metric_time (contDiff_const.add contDiff_id) hm hg.1) 0 φ hφ (by intro x e s hs; simp)
    refine ⟨fun t => v (t-a),change_time (v := v) (contDiff_id.sub contDiff_const) hm' hv,
      fun x => by simp [h0],?_⟩
    intro t h x
    have hρ : HasDerivWithinAt (fun s => s-a) 1 (Icc a b) t :=
      (hasDerivWithinAt_id t _).sub_const a
    simpa [Function.comp_def] using (hd _ (hm' h) x).comp t hρ hm'

def line (M : Manifold) : SmoothBundle M ℝ where
  rank := 1
  fiber _ := ℝ
  patch _ := univ
  opened _ := isOpen_univ
  covers _ := trivial
  coord _ _ := (LinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
  transition _ _ _ _ := contMDiffOn_const

lemma line_section {U : Set M} {f : M → ℝ} :
    (line M).SectionOn U f ↔ ScalarOn M U f := by
  constructor
  · intro h x hx
    exact (h x ⟨0,by exact Nat.zero_lt_one⟩).mono (show U ⊆ U ∩ univ from fun _ hy => ⟨hy,trivial⟩) x hx
  · intro h a i
    exact h.mono inter_subset_left

def flatConnection (M : Manifold) : (line M).Connection where
  D s x := (mfderiv M.model 𝓘(ℝ,ℝ) (show M → ℝ from s) x).toLinearMap
  smooth := by
    intro U ho s X hs hX
    apply line_section.mpr
    intro x hx
    have ht := ((line_section.mp hs).contMDiffAt (ho.mem_nhds hx)).contMDiffAt_tangentMap
      (X := (⟨x,X x⟩ : TangentBundle M.model M)) (m := ∞) (by simp)
    exact ((contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ,ℝ)).contMDiffAt.comp x
      (ht.comp x (hX.contMDiffAt (ho.mem_nhds hx)))).contMDiffWithinAt
  locality := by
    intro U ho s t _ _ h x hx
    have he : (show M → ℝ from s) =ᶠ[𝓝 x] t := Filter.Eventually.mono ((show ∀ᶠ y in 𝓝 x, y ∈ U from ho.mem_nhds hx)) h
    exact congrArg ContinuousLinearMap.toLinearMap
      (he.mfderiv_eq (I := M.model) (I' := 𝓘(ℝ,ℝ)))
  add := by
    intro U ho s t hs ht x hx
    have h := ((line_section.mp hs).contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp)
    have k := ((line_section.mp ht).contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp)
    apply LinearMap.ext
    intro v
    exact DFunLike.congr_fun (h.hasMFDerivAt.add k.hasMFDerivAt).mfderiv v
  leibniz := by
    intro U ho f s hf hs x hx v
    have h := (hf.contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp)
    have k := ((line_section.mp hs).contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp)
    change mfderiv M.model 𝓘(ℝ,ℝ) (f * (show M → ℝ from s)) x v =
      (@id ℝ (mfderiv M.model 𝓘(ℝ,ℝ) f x v)) * (show ℝ from s x) +
      f x * (@id ℝ (mfderiv M.model 𝓘(ℝ,ℝ) (show M → ℝ from s) x v))
    rw [(h.hasMFDerivAt.mul k.hasMFDerivAt).mfderiv]
    change f x * (@id ℝ (mfderiv M.model 𝓘(ℝ,ℝ) (show M → ℝ from s) x v)) +
      (show ℝ from s x) * (@id ℝ (mfderiv M.model 𝓘(ℝ,ℝ) f x v)) = _
    ring

def background (hc : Closed M) (g : RiemannianMetric M) : Background (line M) :=
  ⟨hc,g,flatConnection M,Classical.choice (Scale.partition_exists hc (line M))⟩

open Parabolic.Reference IndexGeometry.GEO12.Localization.Charts
open KernelInterior
def matrix (g : ℝ → RiemannianMetric M) (a : M) (p : X M × ℝ) :=
  gram (g p.2) ((chart a).symm p.1) (chartBasis a ((chart a).symm p.1))

lemma entries_smooth {g : ℝ → RiemannianMetric M} (hg : SmoothMetrics g I) (a : M) :
    ContDiffOn ℝ ∞ (fun p i j => matrix g a p i j)
      (domain (line M) a univ ×ˢ I) := by
    refine contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => ?_
    have hs : ContMDiffOn 𝓘(ℝ,X M × ℝ) M.model ∞
        (fun p => (chart a).symm p.1) (domain (line M) a univ ×ˢ I) :=
      (contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) a).comp
        contDiffOn_fst.contMDiffOn (fun _ h => (domain_target h.1).1)
    exact ((hg _ (isOpen_extChartAt_source a) _ _
      (SymbolRules.chartFrame a i) (SymbolRules.chartFrame a j)).comp
      (contDiffOn_snd.contMDiffOn.prodMk hs)
      (fun _ h => ⟨h.2,(domain_target h.1).2.1⟩)).contDiffOn

open scoped Matrix.Norms.Operator in
theorem inverse_smooth {g : ℝ → RiemannianMetric M} (hg : SmoothMetrics g I) (a : M) :
    ContDiffOn ℝ ∞ (fun p : X M × ℝ => invMetric (g p.2) a p.1)
      (domain (line M) a univ ×ˢ I) := by
  let V := Ix M
  let T := fun p : X M × ℝ => gram (g p.2) ((chart a).symm p.1)
    (chartBasis a ((chart a).symm p.1))
  let L : (V → V → ℝ) →L[ℝ] Matrix V V ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℝ).toLinearMap
  have ht := entries_smooth hg a
  refine contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => ?_
  let R : Matrix V V ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap _ _ i j)
  intro p hp
  have hinv : ContDiffAt ℝ ∞ Ring.inverse (T p) := by
    obtain ⟨u,hu⟩ := (Matrix.isUnit_iff_isUnit_det (T p)).mpr
      (isUnit_iff_ne_zero.mpr (gram_pos (g p.2) a _).det_pos.ne')
    rw [← hu]
    exact contDiffAt_ringInverse ℝ u
  have h : ContDiffAt ℝ ∞ (R ∘ Ring.inverse ∘ L) (fun i j => T p i j) :=
    R.contDiff.contDiffAt.comp _ (ContDiffAt.comp (f := L) _ hinv L.contDiff.contDiffAt)
  simp only [invMetric,Matrix.nonsing_inv_eq_ringInverse]
  exact h.comp_contDiffWithinAt p (ht p hp)

theorem uniform_ellipticity {g : ℝ → RiemannianMetric M} {T : ℝ}
    (hg : SmoothMetrics g (Icc 0 T)) (G : Background (line M)) :
    ∃ l L : ℝ, 0 < l ∧ l ≤ L ∧ ∀ j, ∀ p ∈ core G.atlas j ×ˢ Icc 0 T, ∀ z : X M,
      l * Parabolic.Reference.sq z ≤ quad (invMetric (g p.2) (G.atlas.center j) p.1) z ∧
      quad (invMetric (g p.2) (G.atlas.center j) p.1) z ≤ L * Parabolic.Reference.sq z := by
  let S := ⋃ j, (fun p : X M × ℝ => invMetric (g p.2) (G.atlas.center j) p.1) ''
    (core G.atlas j ×ˢ Icc 0 T)
  have hc : IsCompact S := isCompact_iUnion fun j =>
    ((core_compact G j).prod isCompact_Icc).image_of_continuousOn
      ((inverse_smooth hg _).continuousOn.mono (prod_mono (core_sub G j) Subset.rfl))
  have hp : ∀ A ∈ S, Positive (M := M) A := by
    intro A h
    obtain ⟨j,y,_,rfl⟩ := mem_iUnion.mp h
    exact inv_pos _ _ _
  obtain ⟨l,L,hl,hL,h⟩ := elliptic_compact hc hp
  exact ⟨l,L,hl,hL,fun j y hy => h _ (mem_iUnion.mpr ⟨j,y,hy,rfl⟩)⟩

lemma smooth_control {R T α : ℝ} {x : X M} (hR : 0 < R) (hT : 0 < T)
    (ha : 0 < α) (hb : α < 1)
    (hf : ContDiffOn ℝ ∞ v (Metric.closedBall x R ×ˢ Icc 0 T)) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ controlled (M := M) (Metric.ball x R) (Icc 0 T) k α C v := by
  have hc : UniqueDiffOn ℝ (Metric.closedBall x R) :=
    uniqueDiffOn_convex (convex_closedBall _ _)
      ⟨x,mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ hR)⟩
  have ht := uniqueDiffOn_Icc hT
  have hd : UniqueDiffOn ℝ (Metric.ball x R) := Metric.isOpen_ball.uniqueDiffOn
  have h := (KernelInterior.JetBounds.fixed (hc.prod ht)
    ((isCompact_closedBall _ _).prod isCompact_Icc) hf).mono (hd.prod ht)
      (prod_mono Metric.ball_subset_closedBall Subset.rfl)
  obtain ⟨C,hC,hb'⟩ := h.norm_bound (M := M) hd ht
    ((convex_ball x R).prod (convex_Icc _ _)) k α ha hb
  exact ⟨C,hC,((h.regular (M := M) hd ht k).and hb').exists.choose_spec⟩

theorem evolution_of_system {T α l L c : ℝ} (ht : 0 < T)
    (G : Background (line M)) {A : LinearData (line M)}
    (hA : LinearSystem G (Icc 0 T) α l L A)
    {g : ℝ → RiemannianMetric M}
    (hop : ∀ t ∈ Icc 0 T, ∀ f : M → ℝ, ScalarOn M univ f → ∀ x,
      linearAt G A x t f x = laplacian (g t) f x - c * scalar (g t) x * f x)
    {φ : M → ℝ} (hφ : ScalarOn M univ φ)
    (hs : ∀ w, Solution G (Icc 0 T) α A 0 φ w →
      ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => (show ℝ from w p.1 p.2)) (Icc 0 T ×ˢ univ)) :
    Evolution g T c φ := by
  obtain ⟨w,hw⟩ := homogeneous G ht hA (line_section.mpr hφ)
  have h := hs w hw
  refine ⟨w,h,hw.2.1,?_⟩
  intro t htm x
  have hs' : ScalarOn M univ (w t) :=
    h.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ _ => ⟨htm,trivial⟩)
  have hd : ContDiffOn ℝ ∞ (fun s => (show ℝ from w s x)) (Icc 0 T) :=
    (h.comp (contMDiffOn_id.prodMk contMDiffOn_const) (fun _ hy => ⟨hy,trivial⟩)).contDiffOn
  have hd' := hd.differentiableOn (by simp) t htm
  have e : derivWithin (fun s => (show ℝ from w s x)) (Icc 0 T) t =
      timeDerivative (Icc 0 T) w t x :=
    Bundle.time_chart x x w (uniqueDiffOn_Icc ht t htm) (fun _ => hd') ⟨0,Nat.zero_lt_one⟩
  have eq := congrFun (sub_eq_zero.mp (hw.2.2 t htm)) x
  have key := e.trans (eq.trans (hop t htm (w t) hs' x))
  rw [← key]
  exact hd'.hasDerivWithinAt

open IndexGeometry.GEO12.Localization.Bundle
variable {G : Background (line M)} {T α l L : ℝ} {A : LinearData (line M)}

def SmoothData (A : LinearData (line M)) (T : ℝ) :=
  ∀ a, let S := domain (line M) a univ ×ˢ Icc 0 T
       ContDiffOn ℝ ∞ (A.A a) S ∧ ContDiffOn ℝ ∞ (A.B a) S ∧ ContDiffOn ℝ ∞ (A.C a) S

lemma smooth_family {x : X M} {R : ℝ} (hr : 0 < R) (ht : 0 < T)
    (ha : 0 < α) (hb : α < 1) (k : ℕ) {ι : Type} [Fintype ι]
    (f : ι → Fn M ℝ) (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (Metric.closedBall x R ×ˢ Icc 0 T)) :
    ∃ H, 0 ≤ H ∧ ∀ B, H ≤ B → ∀ i,
      controlled (M := M) (Metric.ball x R) (Icc 0 T) k α B (f i) := by
  choose C hc h using fun i => smooth_control hr ht ha hb (hf i) k
  refine ⟨∑ i, C i,Finset.sum_nonneg (fun i _ => hc i),fun B hB i => ⟨(h i).1,?_⟩⟩
  exact (h i).2.trans (ENNReal.ofReal_le_ofReal
    ((Finset.single_le_sum (f := C) (fun j _ => hc j) (Finset.mem_univ i)).trans hB))

lemma corrected_all (P : SchauderCover G) (j : Fin P.count)
    {W : Correction (line M)} (hw : W.smooth (Metric.closedBall (P.center j) (P.R j)))
    (ht : 0 < T) (hA : LinearSystem G (Icc 0 T) α l L A) (hs : SmoothData A T) (k : ℕ) :
    ∃ H, 0 ≤ H ∧ bounds (outer P j) (Icc 0 T) k α l L H (corrected P j W A) := by
  let S := Metric.closedBall (P.center j) (P.R j) ×ˢ Icc 0 T
  have hsub : S ⊆ domain (line M) (frame P j) univ ×ˢ Icc 0 T :=
    prod_mono (P.inside j) Subset.rfl
  have h₁ := (hs (frame P j)).1.mono hsub
  have h₂ := (hs (frame P j)).2.1.mono hsub
  have h₃ := (hs (frame P j)).2.2.mono hsub
  have hfirst : MapsTo Prod.fst S (Metric.closedBall (P.center j) (P.R j)) := fun _ h => h.1
  have hr := (P.pos j).trans (P.margin j)
  let Q := corrected P j W A
  let J := Fin (line M).rank
  have a (i r) : ContDiffOn ℝ ∞ (fun p => Q.A p i r) S :=
    contDiffOn_pi.mp (contDiffOn_pi.mp h₁ i) r
  have b (i u w) : ContDiffOn ℝ ∞ (fun p => Q.B p i u w) S := by
    refine (contDiffOn_pi.mp (contDiffOn_pi.mp (contDiffOn_pi.mp h₂ i) u) w).add ?_
    exact ContDiffOn.sum fun m _ => ContDiffOn.sum fun n _ =>
      (a m n).mul ((hw.2.1 m n i u w).comp contDiffOn_fst hfirst)
  have c (u w) : ContDiffOn ℝ ∞ (fun p => Q.C p u w) S := by
    refine ((contDiffOn_pi.mp (contDiffOn_pi.mp h₃ u) w).add ?_).add ?_
    · exact ContDiffOn.sum fun m _ => ContDiffOn.sum fun n _ =>
        (a m n).mul ((hw.2.2 m n u w).comp contDiffOn_fst hfirst)
    · exact ContDiffOn.sum fun m _ => ContDiffOn.sum fun z _ =>
        (contDiffOn_pi.mp (contDiffOn_pi.mp (contDiffOn_pi.mp h₂ m) u) z).mul
          ((hw.1 m z w).comp contDiffOn_fst hfirst)
  obtain ⟨X,hx,ax⟩ := smooth_family hr ht hA.1 hA.2.1 k
    (fun i : Ix M × Ix M => fun p => Q.A p i.1 i.2) (fun i => a _ _)
  obtain ⟨Y,hy,by'⟩ := smooth_family hr ht hA.1 hA.2.1 k
    (fun i : Ix M × J × J => fun p => Q.B p i.1 i.2.1 i.2.2) (fun i => b _ _ _)
  obtain ⟨Z,hz,cz⟩ := smooth_family hr ht hA.1 hA.2.1 k
    (fun i : J × J => fun p => Q.C p i.1 i.2) (fun i => c _ _)
  refine ⟨X+Y+Z,by positivity,fun p hp => hA.2.2.2.2.2.1 (P.index j) p
    ⟨outer_core P j (Metric.ball_subset_closedBall hp.1),hp.2⟩,
    fun i r => ax _ (by linarith) (i,r),fun i u w => by' _ (by linarith) (i,u,w),
    fun u w => cz _ (by linarith) (u,w)⟩

theorem solution_smooth (ht : 0 < T) (hA : LinearSystem G (Icc 0 T) α l L A)
    (hs : SmoothData A T) {φ : M → ℝ} (hφ : ScalarOn M univ φ)
    (w : Parabolic.Systems.Path (line M)) (hw : Solution G (Icc 0 T) α A 0 φ w) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (show ℝ from w p.1 p.2)) (Icc 0 T ×ˢ univ) := by
  obtain ⟨P⟩ := exists_schauderCover G
  obtain ⟨W,hW⟩ := formulas G
  obtain ⟨U,hU,hu⟩ := chart_control P α T hA.1 hA.2.1 ht
  have hv := hu 0 T ht (by simp) 2 (.inr rfl) w hw.1 _ ENNReal.toReal_nonneg
    (ENNReal.ofReal_toReal hw.1.2.2.2.1.ne).ge
  obtain ⟨S,hS,hsup⟩ := chart_sup P
  intro p hp
  obtain ⟨j,hx,hy⟩ := P.covers p.2
  let a := frame P j
  let u : Fin (line M).rank := ⟨0,Nat.zero_lt_one⟩
  let f := rawComponents P w j u
  obtain ⟨V,hV,hrep⟩ := represents_of_formula P (fun a => ⟨W a,hW a⟩) j
  have he := raw_solves P ht hA hw.2.2 j hrep (fun i => (hv j i).1)
  have h0 : ContDiffOn ℝ ∞ (fun y => φ ((chart a).symm y))
      (Metric.closedBall (P.center j) (P.R j)) :=
    (hφ.comp ((contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) a).mono
      (fun _ hy => (domain_target (P.inside j hy)).1)) (mapsTo_univ _ _)).contDiffOn
  have hinit : ContDiffOn ℝ ∞ (fun q : X M × ℝ => f (q.1,0))
      (Metric.closedBall (P.center j) (P.R j) ×ˢ Icc 0 T) := by
    apply (h0.comp contDiffOn_fst (fun _ h => h.1)).congr
    intro q _
    change (show ℝ from w 0 ((chart a).symm q.1)) = _
    rw [hw.2.1]
    rfl
  let B := (Parabolic.Systems.holderNorm G.atlas (Icc 0 T) 2 α w).toReal
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  have hcost : supCost (M := M) (outer P j ×ˢ Icc 0 T) f ≤ ENNReal.ofReal (S*B) := by
    rw [ENNReal.ofReal_mul hS.le, show ENNReal.ofReal B = _ from
      ENNReal.ofReal_toReal hw.1.2.2.2.1.ne]
    exact (hsup _ w j u).trans (mul_le_mul_right (sup_le_norm G _ w α) _)
  have hf : ContDiffOn ℝ ∞ f (Metric.ball (P.center j) (P.r j) ×ˢ Icc 0 T) :=
    smooth_on_cylinder hA.1 hA.2.1 ht (P.pos j) (P.margin j) hA.2.2.1 hA.2.2.2.1
      (mul_nonneg hS.le hB) (corrected P j V A) (corrected_all P j hV ht hA hs) he
      ⟨(hv j u).1,(hv j u).2.trans_lt ENNReal.ofReal_lt_top,hcost⟩
      (fun k => smooth_control ((P.pos j).trans (P.margin j)) ht hA.1 hA.2.1 hinit (k+2))
  let O := (chart a).source ∩ (chart a) ⁻¹' Metric.ball (P.center j) (P.r j)
  have hc : ContMDiffOn M.model 𝓘(ℝ,X M) ∞ (chart a) (chart a).source := by
    rw [show (chart a).source = _ from extChartAt_source (I := M.model) a]
    exact contMDiffOn_extChartAt
  have ho : IsOpen O := hc.continuousOn.isOpen_inter_preimage
    (isOpen_extChartAt_source a) Metric.isOpen_ball
  have hmap : ContMDiffOn (𝓘(ℝ,ℝ).prod M.model) 𝓘(ℝ,X M × ℝ) ∞
      (fun q : ℝ × M => (chart a q.2,q.1)) (Icc 0 T ×ˢ O) :=
    (hc.comp contMDiffOn_snd (fun _ h => h.2.1)).prodMk_space contMDiffOn_fst
  have hlocal := hf.contMDiffOn.comp hmap (fun _ h => ⟨h.2.2,h.1⟩)
  have hx' : p.2 ∈ O := ⟨hx.1,hy⟩
  apply ContMDiffWithinAt.mono_of_mem_nhdsWithin (s := Icc 0 T ×ˢ O)
  · apply ContMDiffOn.congr hlocal _ p ⟨hp.1,hx'⟩
    intro q hq
    change (show ℝ from w q.1 q.2) = w q.1 ((chart a).symm (chart a q.2))
    rw [(chart a).left_inv hq.2.1]
  · filter_upwards [eventually_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (continuous_snd.continuousAt (ho.mem_nhds hx'))]
      with q hq hoq using ⟨hq.1,hoq⟩

lemma slab_cost {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set (X M)} (hk : IsCompact K) (ho : IsOpen D) (hs : K ⊆ D)
    {f : X M × ℝ → E} (hf : ContDiffOn ℝ ∞ f (D ×ˢ Icc 0 T))
    (ha : 0 < α) (hb : α < 1) :
    supCost (M := M) (K ×ˢ Icc 0 T) f < ⊤ ∧
    seminorm (M := M) (K ×ˢ Icc 0 T) α f < ⊤ := by
  have hl : LocallyLipschitzOn (K ×ˢ Icc 0 T) f := by
    intro p hp
    obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp ho p.1 (hs hp.1)
    have hm := hf.mono (prod_mono hr' (Subset.refl (Icc 0 T)))
    obtain ⟨C,U,hU,hu⟩ := ((hm p ⟨Metric.mem_ball_self hr,hp.2⟩).of_le
      (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).exists_lipschitzOnWith
        ((convex_ball _ _).prod (convex_Icc _ _))
    refine ⟨C,U,?_,hu⟩
    apply nhdsWithin_le_of_mem ?_ hU
    filter_upwards [eventually_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (continuous_fst.continuousAt (Metric.ball_mem_nhds p.1 hr))]
      with q hq hq' using ⟨hq',hq.2⟩
  have hc := hk.prod (isCompact_Icc (a := (0:ℝ)) (b := T))
  obtain ⟨C,hC⟩ := hl.exists_lipschitzOnWith_of_compact hc
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn
    (hf.continuousOn.mono (prod_mono hs Subset.rfl))
  have h (x) (hx : x ∈ K ×ˢ Icc 0 T) := (hB x hx).trans (le_abs_self B)
  constructor
  · exact lt_of_le_of_lt (iSup_le fun x => iSup_le fun hx =>
      ENNReal.ofReal_le_ofReal (h x hx)) ENNReal.ofReal_lt_top
  refine lt_of_le_of_lt (b := ENNReal.ofReal ((C:ℝ)+2*|B|)) ?_ ENNReal.ofReal_lt_top
  refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy =>
    iSup_le fun hne => ENNReal.ofReal_le_ofReal ?_
  apply KernelInterior.JetBounds.holder_ratio (abs_nonneg B) C.coe_nonneg h
    (fun x hx y hy => by rw [← dist_eq_norm]; exact hC.dist_le_mul x hx y hy)
    hx hy (par_pos hne) ha.le hb.le
  intro hd
  unfold Parabolic.Systems.distance at hd ⊢
  rw [Prod.dist_eq,Real.dist_eq]
  have h₀ : 0 ≤ dist x.1 y.1 := dist_nonneg
  have h₁ := Real.sqrt_nonneg |x.2-y.2|
  exact max_le (by linarith) (by nlinarith [Real.sq_sqrt (abs_nonneg (x.2-y.2))])

lemma finite_cost (G : Background (line M)) (hs : SmoothData A T)
    (ha : 0 < α) (hb : α < 1) :
    coefficientNorm G.atlas (Icc 0 T) α A < ⊤ := by
  apply ENNReal.sum_lt_top.mpr
  intro j _
  let a := G.atlas.center j
  have H {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X M × ℝ → E}
      (hf : ContDiffOn ℝ ∞ f (domain (line M) a univ ×ˢ Icc 0 T)) :=
    slab_cost (core_compact G j) (domain_open G.closed a) (core_sub G j) hf ha hb
  obtain ⟨h1,h2⟩ := H (hs a).1
  obtain ⟨h3,h4⟩ := H (hs a).2.1
  obtain ⟨h5,h6⟩ := H (hs a).2.2
  simp only [ENNReal.add_lt_top]
  exact ⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩

lemma extend_scalar (hc : Closed M) {U : Set M} (ho : IsOpen U) {x : M} (hx : x ∈ U)
    {f : M → ℝ} (hf : ScalarOn M U f) :
    ∃ F : M → ℝ, ScalarOn M univ F ∧ f =ᶠ[𝓝 x] F := by
  letI := hc.1
  obtain ⟨χ,h0,h1,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed M.model
    (n := ⊤) ho.isClosed_compl (isClosed_singleton (x := x))
    (disjoint_singleton_right.mpr (not_not.mpr hx))
  refine ⟨fun y => χ y * f y,?_,?_⟩
  · intro y _
    by_cases hy : y ∈ U
    · exact (χ.contMDiff.contMDiffAt.mul (hf.contMDiffAt (ho.mem_nhds hy))).contMDiffWithinAt
    have he : (fun z => χ z * f z) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [h0.filter_mono (nhds_le_nhdsSet (show y ∈ Uᶜ from hy))] with z hz
      simp [hz]
    exact (contMDiffAt_const.congr_of_eventuallyEq he).contMDiffWithinAt
  · filter_upwards [h1.filter_mono (nhds_le_nhdsSet (mem_singleton x))] with y hy
    simp [hy]

lemma scalar_locality (G : Background (line M)) {x a : M} (hx : x ∈ patch (line M) a)
    (A : LinearData (line M)) (t : ℝ) {f F : M → ℝ}
    (hf : ScalarOn M univ F) (he : f =ᶠ[𝓝 x] F) :
    linearAt G A a t f x = linearAt G A a t F x := by
  obtain ⟨W,hW⟩ := formulas G
  apply operator_contact (hW a) hx _ A t
  intro i
  have h : ContDiffAt ℝ 2 (localField (E := line M) a F i) (chart a x) :=
    (local_smooth G hx isOpen_univ (mem_univ x) (line_section.mpr hf) i).of_le (by simp)
  have hh : Contact (chart a x) (localField (E := line M) a F i) (localField (E := line M) a F i) :=
    ⟨h,h,rfl,rfl,rfl⟩
  apply hh.congr _ EventuallyEq.rfl
  have hn : (chart a).target ∈ 𝓝 (chart a x) :=
    mem_of_superset (chart_domain_nhds G.closed hx) fun _ h => (domain_target h).1
  have ht := ((contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) a).contMDiffAt hn).continuousAt
  have hlim : Tendsto (chart a).symm (𝓝 (chart a x)) (𝓝 x) := by
    simpa only [chart, (extChartAt M.model a).left_inv hx.1] using ht.tendsto
  exact he.comp_tendsto hlim

lemma log_smooth {g : ℝ → RiemannianMetric M} (hg : SmoothMetrics g I) (a : M) :
    ContDiffOn ℝ ∞ (logDensity M (matrix g a)) (domain (line M) a univ ×ˢ I) := by
  have hd : ContDiffOn ℝ ∞ (fun p => (matrix g a p).det) (domain (line M) a univ ×ˢ I) := by
    simp only [Matrix.det_apply,Units.smul_def,zsmul_eq_mul]
    apply ContDiffOn.sum
    intro σ _
    apply contDiffOn_const.mul
    generalize (Finset.univ : Finset (Fin M.dim)) = s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact contDiffOn_const
    | insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (contDiffOn_pi.mp (contDiffOn_pi.mp (entries_smooth hg a) _) _).mul ih
  have hp (p : X M × ℝ) : 0 < (matrix g a p).det := (gram_pos (g p.2) a _).det_pos
  exact (hd.sqrt (fun p _ => (hp p).ne')).log (fun p _ => (Real.sqrt_pos.mpr (hp p)).ne')

lemma partial_smooth (hd : IsOpen D) (hi : UniqueDiffOn ℝ I)
    (hf : ContDiffOn ℝ ∞ v (D ×ˢ I)) :
    (∀ j, ContDiffOn ℝ ∞ (spatialRate M v j) (D ×ˢ I)) ∧
    ContDiffOn ℝ ∞ (timeRate M I v) (D ×ˢ I) := by
  have he : ContDiffOn ℝ ∞ (fderivWithin ℝ v (D ×ˢ I)) (D ×ˢ I) :=
    hf.fderivWithin (hd.uniqueDiffOn.prod hi) (by simp)
  constructor
  · intro j
    apply (he.clm_apply (contDiffOn_const (c := ((Pi.single j 1,0) : X M × ℝ)))).congr
    intro p hp
    have hu : HasFDerivAt (fun x : X M => (x,p.2)) (ContinuousLinearMap.inl ℝ (X M) ℝ) p.1 :=
      (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
    have h := (hf.differentiableOn (by simp) p hp).hasFDerivWithinAt.comp p.1
      hu.hasFDerivWithinAt (show MapsTo (fun x => (x,p.2)) D (D ×ˢ I) from fun _ hx => ⟨hx,hp.2⟩)
    exact DFunLike.congr_fun (h.hasFDerivAt (hd.mem_nhds hp.1)).fderiv (Pi.single j 1)
  · apply (he.clm_apply (contDiffOn_const (c := ((0,1) : X M × ℝ)))).congr
    intro p hp
    have hu : HasFDerivAt (fun s : ℝ => (p.1,s)) (ContinuousLinearMap.inr ℝ (X M) ℝ) p.2 :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    have h := (hf.differentiableOn (by simp) p hp).hasFDerivWithinAt.comp p.2
      hu.hasFDerivWithinAt (show MapsTo (fun s => (p.1,s)) I (D ×ˢ I) from fun _ ht => ⟨hp.1,ht⟩)
    exact DFunLike.congr_fun (h.fderivWithin (hi _ hp.2)) 1

abbrev Corr (M : Manifold) := M → Correction (line M)
variable {g : ℝ → RiemannianMetric M} {W : Corr M}

def drift (g : ℝ → RiemannianMetric M) (W : Corr M) (a : M)
    (p : X M × ℝ) (k : Ix M) (u w : Fin (line M).rank) :=
  (heatOperator M univ (matrix g a)).B p k 0 0 -
    ∑ i, ∑ j, invMetric (g p.2) a p.1 i j * (W a).gradient i j k u w p.1

def system (g : ℝ → RiemannianMetric M) (T c : ℝ) (W : Corr M) :
    LinearData (line M) where
  A a p := invMetric (g p.2) a p.1
  B := drift g W
  C a p u w := c * (heatOperator M (Icc 0 T) (matrix g a)).C p 0 0 -
    (∑ i, ∑ j, invMetric (g p.2) a p.1 i j * (W a).value i j u w p.1) -
    ∑ i, ∑ z, drift g W a p i u z * (W a).firstOrder i z w p.1

lemma system_smooth (hc : Closed M) (ht : 0 < T) (hg : SmoothMetrics g (Icc 0 T))
    (c : ℝ) (hw : ∀ a, (W a).smooth (domain (line M) a univ)) :
    SmoothData (system g T c W) T := by
  intro a S
  have hD := domain_open (E := line M) hc a
  have hI := uniqueDiffOn_Icc ht
  have hfst : MapsTo Prod.fst S (domain (line M) a univ) := fun _ h => h.1
  have ha (i j) : ContDiffOn ℝ ∞ (fun p => invMetric (g p.2) a p.1 i j) S :=
    contDiffOn_pi.mp (contDiffOn_pi.mp (inverse_smooth hg a) i) j
  have hl := partial_smooth hD hI (log_smooth hg a)
  have hb (k u w) : ContDiffOn ℝ ∞ (fun p => drift g W a p k u w) S := by
    unfold drift heatOperator volumeDrift
    refine (ContDiffOn.add ?_ ?_).sub ?_
    · exact ContDiffOn.sum fun i _ => (partial_smooth hD hI (ha i k)).1 i
    · exact ContDiffOn.sum fun i _ => (hl.1 i).mul (ha i k)
    · exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
        (ha i j).mul (((hw a).2.1 i j k u w).comp contDiffOn_fst hfst)
  refine ⟨inverse_smooth hg a,contDiffOn_pi.mpr fun k => contDiffOn_pi.mpr fun u =>
    contDiffOn_pi.mpr fun w => hb k u w,contDiffOn_pi.mpr fun u => contDiffOn_pi.mpr fun w => ?_⟩
  refine ((contDiffOn_const.mul hl.2.neg).sub ?_).sub ?_
  · exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      (ha i j).mul (((hw a).2.2 i j u w).comp contDiffOn_fst hfst)
  · exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun z _ =>
      (hb i u z).mul (((hw a).1 i z w).comp contDiffOn_fst hfst)

def pull (a : M) (f : M → ℝ) : Fn M ℝ := fun z => f ((chart a).symm z.1)

lemma lap_coordinates (hc : Closed M) (hg : SmoothMetrics g (Icc 0 T)) (a : M)
    {p : X M × ℝ} (hp : p ∈ domain (line M) a univ ×ˢ Icc 0 T)
    {f : M → ℝ} (hf : ScalarOn M univ f) :
    laplacian (g p.2) f ((chart a).symm p.1) =
      (∑ i, ∑ j, invMetric (g p.2) a p.1 i j *
        d2 (M := M) (f ∘ (chart a).symm) p.1 i j) +
      ∑ j, (heatOperator M univ (matrix g a)).B p j 0 0 *
        spatialRate M (pull a f) j p := by
  let D := domain (line M) a univ
  have ho : IsOpen D := domain_open hc a
  have hn (y) (hy : y ∈ D) : (chart a).target ∈ 𝓝 y :=
    mem_of_superset (ho.mem_nhds hy) fun _ h => (domain_target h).1
  have hs (y) (hy : y ∈ D) : ContMDiffAt 𝓘(ℝ,X M) M.model ∞ (chart a).symm y :=
    (contMDiffOn_extChartAt_symm (I := M.model) a).contMDiffAt (hn y hy)
  have hd : ContDiffAt ℝ ∞ (fun y => pull a f (y,p.2)) p.1 :=
    ((hf.contMDiffAt univ_mem).comp _ (hs _ hp.1)).contDiffAt
  have ha (i j) : DifferentiableAt ℝ (fun x => (matrix g a (x,p.2))⁻¹ i j) p.1 := by
    have hi := contDiffOn_pi.mp (contDiffOn_pi.mp (inverse_smooth hg a) i) j
    exact ((hi.comp (contDiffOn_id.prodMk contDiffOn_const)
      (show MapsTo (fun x => (x,p.2)) D (D ×ˢ Icc 0 T) from fun _ h => ⟨h,hp.2⟩)).contDiffAt
        (ho.mem_nhds hp.1)).differentiableAt (by simp)
  have he : 1 * laplacian (g p.2) f ((chart a).symm p.1) =
      traceFlux M (matrix g a) (pull a f) p +
        ∑ j, volumeDrift M (matrix g a) j p * spatialRate M (pull a f) j p := by
    rw [← logFlux]
    apply scaled_lap rfl (g p.2) hf 1 one_pos (fun y => matrix g a (y,p.2)) _
      (flux_diff (P := matrix g a) (v := pull a f) (z := p) hd ha)
    filter_upwards [ho.mem_nhds hp.1] with y hy
    refine ⟨hs y hy,(gram_pos (g p.2) a _).det_pos,?_,fun i => rfl⟩
    rw [one_smul]
    ext i j
    have eq (k) : mfderiv 𝓘(ℝ, X M) M.model (chart a).symm y (Pi.single k 1) =
        chartBasis a ((chart a).symm y) k :=
      (inverse_frame (mem_interior_iff_mem_nhds.mpr (hn _ hy)) k).trans
        (HeatCoordinateConnection.coord_eq a k _ (domain_target hy).2.1)
    simp only [Matrix.of_apply,eq]
    rfl
  rw [one_mul,trace_expand (P := matrix g a) (v := pull a f) (z := p) hd ha,add_assoc] at he
  simp only [heatOperator,add_mul,Finset.sum_add_distrib]
  exact he

def unitIndex (M : Manifold) : Fin (line M).rank := ⟨0,Nat.zero_lt_one⟩

lemma line_sum (f : Fin (line M).rank → ℝ) : ∑ i, f i = f (unitIndex M) :=
  Fin.sum_univ_one (show Fin 1 → ℝ from f)

set_option maxHeartbeats 1200000 in
lemma system_at (hg : SmoothMetrics g (Icc 0 T))
    (hw : ∀ a, ChartFormula G a (W a)) {c : ℝ} (hl : DensityLaw g T c)
    (a : M) {t : ℝ} (ht : t ∈ Icc 0 T) {f : M → ℝ} (hf : ScalarOn M univ f)
    {y : X M} (hy : y ∈ domain (line M) a univ) :
    let x := (chart a).symm y
    linearAt G (system g T c W) a t f x =
      laplacian (g t) f x - c * scalar (g t) x * f x := by
  intro x
  let E := line M
  let u := unitIndex M
  let L := system g T c W
  have hr : chart a x = y := (chart a).right_inv (domain_target hy).1
  have he := (hw a).2 y hy f (fun i => by
    have hh := local_smooth G (domain_target hy).2 isOpen_univ (mem_univ x)
      (line_section.mpr hf) i
    rw [show chart a ((chart a).symm y) = y from hr] at hh
    exact hh.of_le (by simp))
  have hx : E.coord a x (f x) = fun w => localField (E := E) a f w y := rfl
  have expansion :
      E.coord a x (linearAt G L a t f x) u =
      (∑ i, ∑ j, L.A a (y,t) i j * d2 (M := M) (localField (E := E) a f u) y i j) +
      (∑ k, ∑ w, (L.B a (y,t) k u w + ∑ i, ∑ j, L.A a (y,t) i j *
        (W a).gradient i j k u w y) * spatialPartial (E := E) a f y k w) +
      ∑ w, (L.C a (y,t) u w + (∑ i, ∑ j, L.A a (y,t) i j * (W a).value i j u w y) +
        ∑ i, ∑ z, L.B a (y,t) i u z * (W a).firstOrder i z w y) *
          localField (E := E) a f w y := by
    dsimp only [x,E] at hr hx ⊢
    simp only [linearAt,hr,Parabolic.Systems.principal,map_add,map_sum,map_smul,
      LinearEquiv.apply_symm_apply,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,act,he.1,he.2,hx]
    exact expand_sums (L.A a (y,t)) (fun i => L.B a (y,t) i u) (L.C a (y,t) u)
      (fun i j k w => (W a).gradient i j k u w y) (fun i j w => (W a).value i j u w y)
      (fun i z w => (W a).firstOrder i z w y)
      (d2 (M := M) (localField (E := E) a f u) y) (spatialPartial (E := E) a f y)
      (fun w => localField (E := E) a f w y)
  have hC : c * (heatOperator M (Icc 0 T) (matrix g a)).C (y,t) 0 0 =
      -(c * scalar (g t) x) := by
    change c * -derivWithin (fun s => Real.log (volumeDensity (g s) x (chartBasis a x)))
      (Icc 0 T) t = _
    rw [mul_neg,hl x _ t ht]
  have hB (k w) : L.B a (y,t) k u w + (∑ i, ∑ j, L.A a (y,t) i j *
       (W a).gradient i j k u w y) = (heatOperator M univ (matrix g a)).B (y,t) k 0 0 :=
    sub_add_cancel _ _
  have hZ (w) : L.C a (y,t) u w + (∑ i, ∑ j, L.A a (y,t) i j * (W a).value i j u w y) +
        (∑ i, ∑ z, L.B a (y,t) i u z * (W a).firstOrder i z w y) =
      -(c * scalar (g t) x) := by
    rw [← hC]
    dsimp only [L,system]
    ring
  simp only [hB,hZ] at expansion
  simp only [E,line_sum] at expansion
  change E.coord a x (linearAt G L a t f x) u = laplacian (g t) f x - c * scalar (g t) x * f x
  rw [expansion,neg_mul,← sub_eq_add_neg]
  exact congrArg (· - c * scalar (g t) x * f x)
    (lap_coordinates G.closed hg a (p := (y,t)) ⟨hy,ht⟩ hf).symm

theorem result_theorem : result := by
  apply reduction
  intro N hc T ht g hg c φ hφ hl
  let G := background hc (g 0)
  obtain ⟨W,hW⟩ := formulas G
  let A := system g T c W
  have hs : SmoothData A T := system_smooth hc ht hg c (fun a => (hW a).1)
  have op (a x : N) (hx : x ∈ patch (line N) a) (t : ℝ) (ht' : t ∈ Icc 0 T)
      (f : N → ℝ) (hf : ScalarOn N univ f) :
      linearAt G A a t f x = laplacian (g t) f x - c * scalar (g t) x * f x := by
    have hy : chart a x ∈ domain (line N) a univ := ⟨x,⟨hx,trivial⟩,rfl⟩
    let P := fun z : N => (show ℝ from linearAt G A a t f z) =
      laplacian (g t) f z - c * scalar (g t) z * f z
    exact Eq.mp (congrArg P ((chart a).left_inv hx.1)) (system_at hg hW hl a ht' hf hy)
  have xx (x : N) : x ∈ patch (line N) x := ⟨mem_extChartAt_source x,trivial⟩
  obtain ⟨l,L,hl',hL,hb⟩ := uniform_ellipticity hg G
  have hA : LinearSystem G (Icc 0 T) (1/2) l L A := by
    refine ⟨by norm_num,by norm_num,hl',hL,finite_cost G hs (by norm_num) (by norm_num),
      fun j p hp => ⟨inv_pos _ _ _,hb j p hp⟩,?_⟩
    intro a x hx t ht' v U ho hu hv
    obtain ⟨F,hF,he⟩ := extend_scalar hc ho hu (line_section.mp hv)
    rw [scalar_locality G hx A t hF he,scalar_locality G (xx x) A t hF he,
      op a x hx t ht' F hF,op x x (xx x) t ht' F hF]
  exact evolution_of_system ht G hA (fun t ht' f hf x => op x x (xx x) t ht' f hf)
    hφ (solution_smooth ht hA hs hφ)

end IndexGeometry.GEO12.KernelCauchy
