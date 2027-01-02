import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SingularChoice
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MetricTransport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
open scoped Manifold ContDiff Topology ENNReal
open Filter Set MeasureTheory
namespace IndexGeometry.GEO12.SingularChoice
open Geometry RicciFlow Pointed Transport.Native
set_option maxHeartbeats 1600000
variable {M N : Manifold}

variable {a : ℝ} (ha : 0 < a) (g : RiemannianMetric M)
def scale (ha : 0 < a) (g : RiemannianMetric M) : RiemannianMetric M where
  g x := a • g.g x
  symm x v w := congrArg (a * ·) (g.symm x v w)
  positive x v hv := mul_pos ha (g.positive x v hv)
  smooth U hU X Y hX hY := ((contDiff_const (c := a)).mul (contDiff_id (E := ℝ) (𝕜 := ℝ))).contMDiff.comp_contMDiffOn (g.smooth U hU X Y hX hY)

theorem scale_apply (x : M) (v w : Tangent M x) :
    (scale ha g).g x v w = a * g.g x v w := rfl

theorem invGram (x : M) :
    (gram (scale ha g) x (basis x))⁻¹ = a⁻¹ • (gram g x (basis x))⁻¹ := by
  letI := invertibleOfNonzero ha.ne'
  have eq : gram (scale ha g) x (basis x) = a • gram g x (basis x) := by ext; rfl
  rw [eq, Matrix.inv_smul _ _ (isUnit_iff_ne_zero.mpr (gramPositive g x (basis x)).det_pos.ne'),
    invOf_eq_inv]

include ha in
theorem dscale (x : M) (f : M → ℝ) (v : Tangent M x) :
    d (fun y => a * f y) x v = a * d f x v := by
  change mvfderiv M.model ((fun _ => a) * f) x v = a * mvfderiv M.model f x v
  by_cases hf : MDifferentiableAt M.model 𝓘(ℝ, ℝ) f x
  · rw [mvfderiv_mul mdifferentiableAt_const hf, mvfderiv_const]
    simp
  have hn : ¬ MDifferentiableAt M.model 𝓘(ℝ, ℝ) ((fun _ => a) * f) x := by
    intro h
    apply hf
    have he := (mdifferentiableAt_const (I := M.model) (c := a⁻¹)).mul h
    simpa only [show (fun _ : M => a⁻¹) * ((fun _ => a) * f) = f from
      funext fun y => inv_mul_cancel_left₀ ha.ne' (f y)] using he
  simp [mvfderiv, mfderiv, hf, hn]

theorem lcscale (Y : TangentField M) (x : M) (v : Tangent M x) :
    leviCivita (scale ha g) Y x v = leviCivita g Y x v := by
  have hk (w : Tangent M x) : koszul (scale ha g) Y x v w = a * koszul g Y x v w := by
    simp only [koszul, scale_apply, dscale ha]
    ring
  simp only [leviCivita, sharp, invGram ha g, Matrix.smul_apply, smul_eq_mul, hk,
    ← mul_assoc, mul_right_comm a⁻¹ _ a, inv_mul_cancel₀ ha.ne', one_mul]

theorem rmScale (x : M) (u v w z : Tangent M x) :
    rm (scale ha g) x u v w z = a * rm g x u v w z := by
  have en : nabla (scale ha g) = nabla g := by funext X Y y; exact lcscale ha g Y y _
  simp only [rm, curvature, en, scale_apply]

theorem traceScale (x : M) (B : Tangent M x → Tangent M x → ℝ) (b : ℝ) :
    traceMetric (scale ha g) x (fun u v => b * B u v) = b / a * traceMetric g x B := by
  simp only [traceMetric, invGram ha g, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem ricciScale (x : M) (v w : Tangent M x) :
    ricci (scale ha g) x v w = ricci g x v w := by
  simp only [ricci, rmScale ha g, traceScale ha g, div_self ha.ne', one_mul]

theorem normScale (x : M) : rmNorm (scale ha g) x = rmNorm g x / a := by
  have hh : a * a / a / a / a / a = 1 / a ^ 2 := by field_simp
  unfold rmNorm
  simp only [rmScale ha g, mul_mul_mul_comm a _ a, traceScale ha g, hh]
  rw [one_div, inv_mul_eq_div, Real.sqrt_div' _ (sq_nonneg a), Real.sqrt_sq ha.le]

variable {T H C c : ℝ} {f : ℝ → RiemannianMetric M}

def short (ha : 0 < a) (f : ℝ → RiemannianMetric M) (T H r : ℝ) :=
  scale ha (f (T + (r - H) / a))

theorem shortFlow (hf : IsFlow f (Ico 0 T)) (hb : TypeIBound f T C)
    (h : H < a * T) : IsFlow (short ha f T H) (Ico 0 H) ∧
    TypeIBound (short ha f T H) H C := by
  let u := fun r => T + (r - H) / a
  have hm : MapsTo u (Ico 0 H) (Ico 0 T) := by
    intro r hr
    dsimp [u]
    constructor
    · have := (le_div_iff₀ ha).mpr (show -T * a ≤ r - H by linarith [hr.1])
      linarith
    · exact add_lt_of_neg_right _ (div_neg_of_neg_of_pos (sub_neg.mpr hr.2) ha)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro U ho X Y hX hY
    have hu : ContDiff ℝ ∞ u := contDiff_const.add ((contDiff_id.sub contDiff_const).div_const _)
    have hu' : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ u (Ico 0 H) := hu.contMDiff.contMDiffOn
    have hid : ContMDiffOn M.model M.model ∞ id U := contMDiffOn_id
    have hh := (hf.1 U ho X Y hX hY).comp (hu'.prodMap hid)
      (fun _ hz => ⟨hm hz.1, hz.2⟩)
    exact ((contDiff_const (c := a)).mul (contDiff_id (E := ℝ) (𝕜 := ℝ))).contMDiff.comp_contMDiffOn hh
  · intro r hr x v w
    have hu : HasDerivAt u (1 / a) r :=
      (((hasDerivAt_id' r).sub_const H).div_const a).const_add T
    have hh := ((hf.2 _ (hm hr) x v w).comp r hu.hasDerivWithinAt hm).const_mul a
    unfold short
    rw [ricciScale]
    convert hh using 1
    · rfl
    dsimp [u]
    field_simp
  · intro r hr x
    unfold short
    rw [normScale]
    refine (div_le_div_of_nonneg_right (hb _ (hm hr) x) ha.le).trans ?_
    rw [div_div, show (T - u r) * a = H - r by dsimp [u]; field_simp; ring]

theorem speedSmall (p : M) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ w : M × Model M in 𝓝 (p, 0),
      Real.sqrt (g.g w.1 (Geometry.extend p ((tangentSpaceCastModel M.model p).symm w.2) w.1)
        (Geometry.extend p ((tangentSpaceCastModel M.model p).symm w.2) w.1)) < ε := by
  let B := basis p
  let V := fun y : Model M => (tangentSpaceCastModel M.model p).symm y
  let X := fun i => Geometry.extend p (B i)
  let b := fun i j (x : M) => g.g x (X i x) (X j x)
  have hb (i j) : ContinuousAt (b i j) p :=
    (g.smooth _ (isOpen_extChartAt_source p) _ _ (extend_smooth p (B i))
      (extend_smooth p (B j))).continuousOn.continuousAt (extChartAt_source_mem_nhds p)
  have ex (y : Model M) (x : M) :
      Geometry.extend p (V y) x = ∑ i, y i • X i x := by
    have eq : V y = ∑ i, y i • B i := by
      exact (B.equivFun_symm_apply y)
    rw [eq]
    let L := (mfderiv M.model 𝓘(ℝ, Model M) (extChartAt M.model p) x).inverse.comp (mfderiv M.model 𝓘(ℝ, Model M) (extChartAt M.model p) p)
    change L (∑ i, y i • B i) = ∑ i, y i • L (B i)
    rw [map_sum]; simp only [map_smul]
  let S := fun w : M × Model M => ∑ i, ∑ j, w.2 i * (w.2 j * b j i w.1)
  have hc : ContinuousAt S (p, 0) := by
    unfold ContinuousAt S
    apply tendsto_finsetSum
    intro i _
    apply tendsto_finsetSum
    intro j _
    exact ((continuous_apply i).comp continuous_snd).continuousAt.mul
      (((continuous_apply j).comp continuous_snd).continuousAt.mul
        ((hb j i).comp' (f := Prod.fst) (x := (p, (0 : Model M))) continuousAt_fst))
  filter_upwards [hc.sqrt.eventually (gt_mem_nhds (show Real.sqrt (S (p, 0)) < ε by simpa [S]))] with w hw
  change Real.sqrt (g.g w.1 (Geometry.extend p (V w.2) w.1) (Geometry.extend p (V w.2) w.1)) < ε
  rw [ex]
  simpa only [S, b, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum] using hw

theorem smallDistance (p : M) (hp : M.model.IsInteriorPoint p) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ x in 𝓝 p, distance g p x < ENNReal.ofReal ε := by
  let e := extChartAt M.model p
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp (speedSmall g p (ε/2) (by positivity))
  have ht : e.target ∈ 𝓝 (e p) := mem_interior_iff_mem_nhds.mp (M.model.isInteriorPoint_iff.mp hp)
  have hi : ContinuousAt e.symm (e p) :=
    (contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) p).continuousOn.continuousAt ht
  have ep : e.symm (e p) = p := e.left_inv (mem_extChartAt_source p)
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem ht (hi.preimage_mem_nhds (ep.symm ▸ hU)))
  have ec : ContinuousAt e p := continuousAt_extChartAt p
  have hv : Tendsto (fun x => e x - e p) (𝓝 p) (𝓝 0) := by
    simpa using ec.tendsto.sub_const (e p)
  filter_upwards [hv hV, ec.preimage_mem_nhds (Metric.ball_mem_nhds (e p) hδ),
    extChartAt_source_mem_nhds (I := M.model) p] with x hx hδx hsrc
  let v := e x - e p
  let l := fun t : ℝ => e p + t • v
  have hl (t : ℝ) (h : t ∈ Geometry.unitInterval) : l t ∈ e.target ∩ e.symm ⁻¹' U := by
    apply hs
    rw [Metric.mem_ball, dist_eq_norm, show l t - e p = t • v by simp [l], norm_smul,
      Real.norm_eq_abs, abs_of_nonneg h.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg v) h.2)
      (by simpa [Metric.mem_ball, dist_eq_norm, v] using hδx)
  have hd : ContDiff ℝ 1 l := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Model M) 1 l := hd.contMDiff
  let γ := e.symm ∘ l
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) M.model 1 γ Geometry.unitInterval :=
    (contMDiffOn_extChartAt_symm p).comp hm.contMDiffOn (fun t h => (hl t h).1)
  have h0 : γ 0 = p := by simp [γ,l,ep]
  have h1 : γ 1 = x := by simp [γ,l,v, e.left_inv hsrc]
  refine lt_of_le_of_lt (iInf_le_of_le γ (iInf_le_of_le hγ (iInf_le_of_le h0
    (iInf_le_of_le h1 le_rfl)))) ?_
  refine lt_of_le_of_lt (b := ∫⁻ _ in Geometry.unitInterval, ENNReal.ofReal (ε/2)) ?_ ?_
  · apply setLIntegral_mono' measurableSet_Icc
    intro t ht'
    have hu := (uniqueDiffOn_Icc (show (0:ℝ) < 1 by norm_num)).uniqueMDiffOn t ht'
    have hv' : velocity γ Geometry.unitInterval t =
        Geometry.extend p ((tangentSpaceCastModel M.model p).symm v) (γ t) := by
      have hmt := (hm t).mdifferentiableAt one_ne_zero
      unfold velocity γ
      rw [mfderivWithin_comp t (mdifferentiableWithinAt_extChartAt_symm (hl t ht').1)
        hmt.mdifferentiableWithinAt (fun s h => extChartAt_target_subset_range _ (hl s h).1) hu]
      unfold Geometry.unitInterval
      rw [mfderivWithin_eq_mfderiv hu hmt, mfderiv_eq_fderiv]
      have der : HasDerivAt l v t := by
        simpa [l] using (((hasDerivAt_id' t).smul_const v).const_add (e p))
      unfold Geometry.extend components
      apply Eq.symm
      apply (isInvertible_mfderiv_extChartAt (e.map_target (hl t ht').1)).inverse_apply_eq.mpr
      rw [mfderiv_extChartAt_self]
      have hid := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (hl t ht').1
      have eq := DFunLike.congr_fun hid v
      have de : fderiv ℝ l t 1 = v := by rw [der.hasFDerivAt.fderiv]; simp
      change v = (_ : _ →L[ℝ] _) ((mfderivWithin 𝓘(ℝ, Model M) M.model e.symm (range M.model) (l t)) (fderiv ℝ l t 1))
      rw [de]
      exact eq.symm
    rw [hv']
    exact ENNReal.ofReal_le_ofReal (le_of_lt (hUV (show (γ t, v) ∈ U ×ˢ V from ⟨(hl t ht').2,hx⟩)))
  · rw [setLIntegral_const]
    simp [Geometry.unitInterval, Real.volume_Icc, ENNReal.ofReal_lt_ofReal_iff he, he] <;> linarith

theorem samples (p : M) (hp : M.model.IsInteriorPoint p)
    {q : ℕ → M} {t : ℕ → ℝ} (hc : 0 < c) (hH : 0 < H)
    (hq : Tendsto q atTop (𝓝 p)) (ht : Tendsto t atTop (𝓝 T))
    (hs : ∀ i, t i ∈ Ico 0 T ∧ c / (T - t i) ≤ rmNorm (f (t i)) (q i)) :
    ∀ᶠ i in atTop, Sample p q t T c a H H (short ha f T H) i := by
  have hu : Tendsto (fun i => a * (T - t i)) atTop (𝓝 0) := by
    simpa using (ht.const_sub T).const_mul a
  filter_upwards [hq.eventually (smallDistance (short ha f T H 0) p hp H hH),
    hu.eventually (gt_mem_nhds (half_pos hH)), hu.eventually (gt_mem_nhds
      (show 0 < c * H^2 by positivity))] with i hi hi' hi''
  let b := H - a * (T - t i)
  have hti := sub_pos.mpr (hs i).1.2
  have hgap : H - b = a * (T - t i) := sub_sub_cancel _ _
  have hg : 0 < H - b := hgap.symm ▸ mul_pos ha hti
  have hq' : c ≤ rmNorm (short ha f T H b) (q i) * (H - b) := by
    unfold short
    rw [normScale, show T + (b - H) / a = t i by unfold b; field_simp; ring, hgap,
      ← mul_assoc, div_mul_cancel₀ _ ha.ne']
    exact (div_le_iff₀ hti).mp (hs i).2
  refine ⟨hi, by change H / 2 < b; linarith, sub_pos.mp hg, hq', ?_⟩
  have hQ := pos_of_mul_pos_left (hc.trans_le hq') hg.le
  apply (inv_le_iff_one_le_mul₀ hQ).mpr
  apply le_of_mul_le_mul_left _ hg
  calc
    _ = H - b := mul_one _
    _ ≤ c * H^2 := hgap ▸ hi''.le
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hq' (sq_nonneg H)]

theorem static (h : ℝ → RiemannianMetric N) (hf : IsFlow h (Iio 0))
    (hz : ∀ s < 0, ∀ x u v w z, rm (h s) x u v w z = 0)
    {s : ℝ} (hs : s < 0) : h s = h (-1) := by
  have he : (h s).g = (h (-1)).g := by
    funext x
    ext v w
    let b := fun r => (h r).g x v w
    have db (r : ℝ) (hr : r ∈ Iio (0:ℝ)) : HasDerivAt b 0 r := by
      simpa [b, ricci, traceMetric, hz r hr] using
        (hf.2 r hr x v w).hasDerivAt (isOpen_Iio.mem_nhds hr)
    apply (convex_Iio (0:ℝ)).is_const_of_fderivWithin_eq_zero
      (f := b) (𝕜 := ℝ) (fun r hr => (db r hr).differentiableAt.differentiableWithinAt)
      _ hs (show (-1:ℝ) < 0 by norm_num)
    intro r hr
    rw [fderivWithin_of_isOpen isOpen_Iio hr, (db r hr).hasFDerivAt.fderiv]
    simp
  generalize h s = g₁, h (-1) = g₂ at *
  cases g₁; cases g₂
  congr

theorem unitBound (o : N) (h : RiemannianMetric N) :
    ∃ R : ℝ, 0 < R ∧ ∀ y : Model N,
      h.g o ((basis o).equivFun.symm y) ((basis o).equivFun.symm y) ≤ 1 → ‖y‖ ≤ R := by
  let B := (basis o).equivFun.symm
  let Q := fun y : Model N => h.g o (B y) (B y)
  have hc : Continuous Q := by
    have eq (y : Model N) : Q y = ∑ i, ∑ j, y i * (y j * h.g o (basis o j) (basis o i)) := by
      simp only [Q, B, Module.Basis.equivFun_symm_apply, map_sum, LinearMap.sum_apply,
        map_smul, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [funext eq]
    fun_prop
  have hp (y : Model N) (hy : y ≠ 0) : 0 < Q y :=
    h.positive o _ ((map_ne_zero_iff B B.injective).mpr hy)
  by_cases hn : (Metric.sphere (0 : Model N) 1).Nonempty
  · obtain ⟨x,hx,hmin⟩ := (isCompact_sphere _ _).exists_isMinOn hn hc.continuousOn
    have hx' := hp x (by intro h0; simp [h0] at hx)
    refine ⟨1 + (Q x)⁻¹, by positivity, fun y hy => ?_⟩
    by_contra! hy'
    have h1 : 1 < ‖y‖ := by linarith [inv_pos.mpr hx']
    have h0 : 0 < ‖y‖ := by linarith
    have hle : Q x ≤ Q (‖y‖⁻¹ • y) := hmin (by
      simp [Metric.mem_sphere, norm_smul, abs_of_pos h0, h0.ne'])
    have eq : Q (‖y‖⁻¹ • y) = Q y / ‖y‖^2 := by
      simp only [Q,map_smul,LinearMap.smul_apply,smul_eq_mul]
      ring
    rw [eq, le_div_iff₀ (by positivity)] at hle
    have hi := (inv_lt_iff_one_lt_mul₀ hx').mp (show (Q x)⁻¹ < ‖y‖ by linarith)
    change Q y ≤ 1 at hy
    nlinarith [mul_le_mul_of_nonneg_left (show ‖y‖ ≤ ‖y‖^2 by nlinarith) hx'.le]
  · refine ⟨1,one_pos,fun y _ => ?_⟩
    by_contra! hy
    have h0 : 0 < ‖y‖ := by linarith
    exact hn ⟨‖y‖⁻¹ • y, by simp [Metric.mem_sphere, norm_smul, abs_of_pos h0, h0.ne']⟩

def Good {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Set E) (z₀ : E) (b : E → ℝ) (ε d : ℝ) (z : E) :=
  |b z - b z₀| < ε/2 ∧ ∀ m ∈ Icc (1:ℕ) 2,
    d^m * (‖iteratedFDerivWithin ℝ m b D z‖ + 1) < ε

theorem localGood {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {z₀ : E} {b : E → ℝ} {ε : ℝ} (he : 0 < ε)
    (hd : D ∈ 𝓝 z₀) (hu : UniqueDiffOn ℝ D) (hb : ContDiffOn ℝ ∞ b D) :
    ∀ᶠ w : ℝ × E in 𝓝 (0, z₀), Good D z₀ b ε w.1 w.2 := by
  apply Eventually.and
  · have hc : ContinuousAt (fun w : ℝ × E => |b w.2 - b z₀|) (0,z₀) :=
      (((hb.continuousOn.continuousAt hd).comp continuousAt_snd).sub_const _).abs
    exact hc.eventually (gt_mem_nhds (by simpa using half_pos he))
  · apply (eventually_all_finite (finite_Icc _ _)).mpr
    intro m hm
    have hc := (hb.continuousOn_iteratedFDerivWithin (m := m) (by simp) hu).continuousAt hd
    have ht : ContinuousAt (fun w : ℝ × E =>
        w.1^m * (‖iteratedFDerivWithin ℝ m b D w.2‖ + 1)) (0,z₀) :=
      (continuousAt_fst.pow m).mul ((hc.comp continuousAt_snd).norm.add_const 1)
    have hn : m ≠ 0 := Nat.ne_of_gt hm.1
    exact ht.eventually (gt_mem_nhds (by simpa [hn] using he))

theorem transfer {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D K : Set E} {z₀ : E} {b : E → ℝ} {u : ℕ → E → ℝ} {ε d : ℝ}
    (he : 0 < ε) (hd : 0 < d) (hk : IsCompact K) (hs : K ⊆ D)
    (hg : ∀ z ∈ K, Good D z₀ b ε d z) (hl : smoothLimitOn D u b) :
    ∀ᶠ n in atTop, ∀ z ∈ K, ContDiffWithinAt ℝ ∞ (u n) D z ∧
      |u n z - b z₀| < ε ∧ ∀ m : ℕ, 1 ≤ m → m ≤ 2 →
        d^m * ‖iteratedFDerivWithin ℝ m (u n) D z‖ < ε := by
  obtain ⟨hu,hdv⟩ := hl.2 K hk hs
  have h1 := (eventually_all_finite (finite_Icc (1:ℕ) 2)).mpr
    (fun m _ => Metric.tendstoUniformlyOn_iff.mp (hdv m) 1 one_pos)
  filter_upwards [hu, Metric.tendstoUniformlyOn_iff.mp (hdv 0) _ (half_pos he), h1]
    with n hn h0 h12
  intro z hz
  refine ⟨hn z hz, ?_, ?_⟩
  · have hv := h0 z hz
    simp only [dist_iteratedFDerivWithin_zero] at hv
    rw [← Real.dist_eq]
    exact lt_of_le_of_lt (dist_triangle _ (b z) _) (by
      rw [dist_comm (u n z), Real.dist_eq (b z) (b z₀)]
      linarith [(hg z hz).1])
  · intro m hm hm'
    have hv := h12 m ⟨hm,hm'⟩ z hz
    apply lt_of_le_of_lt _ ((hg z hz).2 m ⟨hm,hm'⟩)
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hd.le _)
    rw [← dist_zero_right, ← dist_zero_right (iteratedFDerivWithin ℝ m b D z)]
    rw [dist_comm _ 0, dist_comm (iteratedFDerivWithin ℝ m b D z) 0]
    exact (dist_triangle _ _ _).trans (add_le_add le_rfl hv.le)

theorem charts (o : N) (p : M) (ho : N.model.IsInteriorPoint o)
    (h : RiemannianMetric N) (A : ℕ → ℝ → RiemannianMetric M)
    (hc : ∀ s < 0, pointedConvergence (A := fun _ => M) (fun _ => p)
      (fun n => A n s) o h) (hH : 0 < H) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ᶠ n in atTop, ∃ F U,
      ChartEstimate o h p F U (A n (-H * d^2)) d H := by
  let e := extChartAt N.model o
  have ht : e o ∈ interior e.target := N.model.isInteriorPoint_iff.mp ho
  obtain ⟨C₀,h₀⟩ := hc (-1) (by norm_num)
  have hw : ∀ᶠ w : ℝ × Model N in 𝓝 (0, e o),
      ∀ i j, Good e.target (e o) (coefficient h o i j) H w.1 w.2 := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    exact localGood hH (mem_interior_iff_mem_nhds.mp ht)
      (uniqueDiffOn_extChartAt_target _) (h₀ o i j).1
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hw
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨δ,hδ,hK⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (isOpen_interior.mem_nhds ht) hV)
  obtain ⟨R,hR,hb⟩ := unitBound o h
  let d := min (r/2) (min 1 (δ/R))
  have hd : 0 < d := by unfold d; positivity
  have hdU : d ∈ U := hsub (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hd]
    exact (min_le_left _ _).trans_lt (half_lt_self hr))
  refine ⟨d,hd,(min_le_right _ _).trans (min_le_left _ _),?_⟩
  let K := Metric.closedBall (e o) δ
  have hk : IsCompact K := isCompact_closedBall _ _
  have hs : K ⊆ e.target := fun z hz => interior_subset (hK hz).1
  obtain ⟨D,hD⟩ := hc (-H * d^2) (mul_neg_of_neg_of_pos (neg_neg_of_pos hH) (by positivity))
  have hi : IsCompact (e.symm '' K) := hk.image_of_continuousOn
    ((contMDiffOn_extChartAt_symm (I := N.model) (n := ∞) o).continuousOn.mono hs)
  have hm := fun i j => transfer hH hd hk hs
    (fun z hz => hUV (show (d,z) ∈ U ×ˢ V from ⟨hdU,(hK hz).2⟩) i j) (hD o i j)
  have hall := eventually_all.mpr (fun i => eventually_all.mpr (hm i))
  filter_upwards [D.pointedEmbedding, D.openImage, D.exhausts _ hi, hall] with n hn hn' hn'' hall'
  obtain ⟨dim,ho',hp',smooth,inj,emb⟩ := hn
  refine ⟨D.map n,D.domain n,D.opened n,hn',ho',hp',dim,smooth,inj,emb,?_⟩
  intro y hy
  have hz : e o + d • y ∈ K := by
    rw [show K = Metric.closedBall (e o) δ from rfl,Metric.mem_closedBall,
      dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hd]
    exact (mul_le_mul_of_nonneg_left (hb y hy) hd.le).trans
      ((le_div_iff₀ hR).mp ((min_le_right _ _).trans (min_le_right _ _)))
  exact ⟨(hK hz).1,hn'' ⟨_,hz,rfl⟩,fun i j => hall' i j _ hz⟩

theorem selection : Statement := by
  intro M N g T C c p q t hM hT hf hb hc hq ht hs o h ho hflow hz L A hL hpos hA hconv H hH _ _ k
  have hp : M.model.IsInteriorPoint p := by
    refine (M.model.isInteriorPoint_or_isBoundaryPoint p).resolve_right ?_
    change p ∉ M.model.boundary M
    simp [hM.2]
  have hc' : ∀ s < 0, pointedConvergence (A := fun _ => M) (fun _ => p)
      (fun n => A n s) o (h (-1)) := by
    intro s hneg
    rw [← static h hflow hz hneg]
    exact hconv s hneg
  obtain ⟨d,hd,hd1,hev⟩ := charts o p ho (h (-1)) A hc' (hH k)
  obtain ⟨n,⟨F,U,hchart⟩,hn,hn'⟩ :=
    (hev.and ((eventually_ge_atTop k).and
      (hL.eventually (eventually_gt_atTop (H k / T * d^2))))).exists
  let a := L n / d^2
  have ha : 0 < a := div_pos (hpos n) (by positivity)
  have htime : H k < a * T := (div_lt_iff₀ hT).mp ((lt_div_iff₀ (sq_pos_of_pos hd)).mpr hn')
  have flow := shortFlow ha hf hb htime
  have atZero : Scaled (A n (-(H k) * d^2)) (short ha g T (H k) 0) (d^2)⁻¹ := by
    have hslice : -(H k) * d^2 ∈ Ico (-(L n) * T) 0 := by
      have hh : H k * d^2 < L n * T := by
        apply (lt_div_iff₀ (sq_pos_of_pos hd)).mp
        rw [mul_div_right_comm]
        exact htime
      exact ⟨by linarith, mul_neg_of_neg_of_pos (neg_neg_of_pos (hH k)) (by positivity)⟩
    have he : (0 - H k) / a = -(H k) * d^2 / L n := by
      unfold a
      rw [zero_sub, div_div_eq_mul_div]
    intro x v w
    unfold short
    rw [scale_apply, he, hA n _ hslice]
    unfold a
    ring
  exact ⟨n,d,F,U,short ha g T (H k),hn,hd,hd1,htime,hchart,atZero,
    fun _ _ _ _ _ => rfl,flow.1,flow.2,samples ha p hp hc (hH k) hq ht hs⟩

end IndexGeometry.GEO12.SingularChoice
