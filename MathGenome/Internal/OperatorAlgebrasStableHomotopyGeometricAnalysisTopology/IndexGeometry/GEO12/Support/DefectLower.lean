import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.DefectLower
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SingularChoice
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.PointedFlows
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD04_A05
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD04_A02
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SolitonFlow
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Maximum

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace IndexGeometry.GEO12.DefectLower
open _root_.IndexGeometry.GEO12.Geometry RicciFlow SingularChoice _root_.IndexGeometry.GEO12.Pointed
local instance (M : Manifold) : MeasurableSpace M := borel M
set_option maxHeartbeats 800000
variable {M : Manifold} {g h : RiemannianMetric M} {a τ : ℝ}

theorem scaled_eq (ha : 0 < a) (H : Scaled g h a) : h = scale ha g := by
  have e : h.g = (scale ha g).g := by ext x v w; exact H x v w
  cases h
  generalize scale ha g = k at e ⊢
  cases k
  congr

theorem scalar_scale (ha : 0 < a) (g : RiemannianMetric M) (x : M) :
    scalar (scale ha g) x = scalar g x / a := by
  simp only [scalar, ricciScale, traceMetric, invGram, Matrix.smul_apply,
    smul_eq_mul, mul_assoc, ← Finset.mul_sum, div_eq_inv_mul]

theorem gradient_scale (ha : 0 < a) (g : RiemannianMetric M) (f : M → ℝ) :
    gradient (scale ha g) f = fun x => a⁻¹ • gradient g f x := by
  funext x
  simp only [Geometry.gradient, sharp, invGram, Matrix.smul_apply, smul_eq_mul, mul_assoc,
    Finset.smul_sum, mul_smul]

theorem gradSq_scale (ha : 0 < a) (g : RiemannianMetric M) (f : M → ℝ) (x : M) :
    gradSq (scale ha g) f x = gradSq g f x / a := by
  simp only [gradSq, gradient_scale, scale_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  field_simp

theorem potential_scale (ha : 0 < a) (ht : 0 < τ) (u : M → ℝ) (hu : ∀ x, 0 < u x) :
    potential (a * τ) (fun x => u x / (Real.sqrt a)^M.dim) = potential τ u := by
  funext x
  unfold potential
  rw [Real.log_div (hu x).ne' (by positivity), Real.log_pow, Real.log_sqrt ha.le,
    show 4 * Real.pi * (a * τ) = a * (4 * Real.pi * τ) by ring,
    Real.log_mul ha.ne' (by positivity)]
  ring

theorem volume_scale (hm : Closed M) (V : Volume g) (U : Volume h)
    (ha : 0 < a) (H : Scaled g h a) :
    U.measure.μ = ENNReal.ofReal ((Real.sqrt a)^M.dim) • V.measure.μ := by
  apply VolumeLower.measure_scale hm V U (Real.sqrt_pos.mpr ha)
  simpa only [Real.sq_sqrt ha.le] using (show ∀ x v w, h.g x v w = a * g.g x v w from H)

theorem integral_scale (hm : Closed M) (V : Volume g) (U : Volume h)
    (ha : 0 < a) (H : Scaled g h a) (u : M → ℝ) :
    (∫ x, u x / (Real.sqrt a)^M.dim ∂U.measure.μ) = ∫ x, u x ∂V.measure.μ := by
  rw [volume_scale hm V U ha H, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    integral_div, smul_eq_mul, mul_div_cancel₀ _ (by positivity)]


theorem competitor (hm : Closed M) (V : Volume g) (U : Volume h)
    (ha : 0 < a) (H : Scaled g h a) (ht : 0 < τ) (u : M → ℝ) (hu : Normalized V u) :
    ∃ v : M → ℝ, Normalized U v ∧
      entropy g V τ (potential τ u) = entropy h U (a*τ) (potential (a*τ) v) := by
  let v := fun x => u x / (Real.sqrt a)^M.dim
  have hv (x : M) : 0 < v x := div_pos (hu.2.1 x) (by positivity)
  refine ⟨v,⟨?_,hv,(integral_scale hm V U ha H u).trans hu.2.2⟩,?_⟩
  · simp only [v,div_eq_mul_inv]
    exact hu.1.mul contMDiffOn_const
  · unfold entropy
    rw [← integral_scale hm V U ha H]
    apply integral_congr_ae
    filter_upwards with x
    rw [VolumeLower.density_potential ht u x (hu.2.1 x),
      VolumeLower.density_potential (mul_pos ha ht) v x (hv x),
      show potential (a*τ) v = _ from potential_scale ha ht u hu.2.1,
      scaled_eq ha H, scalar_scale, gradSq_scale]
    unfold v
    field_simp

theorem mu_scale (hm : Closed M) (V : Volume g) (U : Volume h)
    (ha : 0 < a) (H : Scaled g h a) (ht : 0 < τ) :
    mu g V τ = mu h U (a*τ) := by
  have H' : Scaled h g a⁻¹ := by
    intro x v w
    rw [H x v w, inv_mul_cancel_left₀ ha.ne']
  unfold mu
  congr 1
  ext w
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact competitor hm V U ha H ht u hu
  · rintro ⟨u,hu,rfl⟩
    simpa only [Set.mem_ofPred_eq, inv_mul_cancel_left₀ ha.ne'] using
      competitor hm U V (inv_pos.mpr ha) H' (mul_pos ha ht) u hu

theorem laplace_scale (ha : 0 < a) (g : RiemannianMetric M) (f : M → ℝ) (x : M) :
    laplacian (scale ha g) f x = laplacian g f x / a := by
  have e : Geometry.gradient (scale ha g) f = a⁻¹ • Geometry.gradient g f :=
    gradient_scale ha g f
  unfold laplacian divergence
  simp only [e, scale_apply, lcscale, MetricVariation.levi_scale, map_smul,
    LinearMap.smul_apply, smul_eq_mul, traceMetric, invGram, Matrix.smul_apply,
    mul_assoc, ← Finset.mul_sum, div_eq_inv_mul, inv_mul_cancel_left₀ ha.ne']

theorem defect_scale (ha : 0 < a) (ht : 0 < τ) (g : RiemannianMetric M)
    (u : M → ℝ) (hu : ∀ x, 0 < u x) (x : M) :
    defect (scale ha g) (a*τ) (potential (a*τ) (fun y => u y / (Real.sqrt a)^M.dim)) x =
      defect g τ (potential τ u) x / (Real.sqrt a)^M.dim := by
  unfold defect
  rw [VolumeLower.density_potential ht u x (hu x),
    VolumeLower.density_potential (mul_pos ha ht) _ x (div_pos (hu x) (by positivity)),
    potential_scale ha ht u hu, scalar_scale, gradSq_scale, laplace_scale]
  field_simp

def zoom (G : ℝ → RiemannianMetric M) (b : ℝ) (ha : 0 < a) (s : ℝ) :=
  scale ha (G (b + s/a))

theorem slab {G : ℝ → RiemannianMetric M} {H b C c : ℝ}
    (hf : IsFlow G (Ico 0 H)) (hb : TypeIBound G H C)
    (hc : 0 < c) (h₁ : H/2 < b) (h₂ : b < H) (hs : H ≤ 1/4)
    (ha : 0 < a) (h₃ : c ≤ a*(H-b)) (h₄ : a⁻¹ ≤ H^2) :
    MapsTo (fun s => b+s/a) (Icc (-2) 0) (Ico 0 H) ∧
    IsFlow (zoom G b ha) (Icc (-2) 0) ∧
    ∀ s ∈ Icc (-2 : ℝ) 0, ∀ y, rmNorm (zoom G b ha s) y ≤ C/c := by
  let u := fun s => b + s/a
  have hm : MapsTo u (Icc (-2) 0) (Ico 0 H) := by
    intro s h
    dsimp [u]
    have hH : 0 < H := by linarith
    have lo := div_le_div_of_nonneg_right h.1 ha.le
    rw [div_eq_mul_inv] at lo
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hs hH.le],
      by linarith [div_nonpos_of_nonpos_of_nonneg h.2 ha.le]⟩
  refine ⟨hm,⟨?_,?_⟩,?_⟩
  · intro U ho X Y hx hy
    have hu : ContDiff ℝ ∞ u := contDiff_const.add (contDiff_id.div_const _)
    have hu' : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ u (Icc (-2) 0) := hu.contMDiff.contMDiffOn
    have hid : ContMDiffOn M.model M.model ∞ id U := contMDiffOn_id
    have hh := (hf.1 U ho X Y hx hy).comp (hu'.prodMap hid)
      (fun _ hz => ⟨hm hz.1, hz.2⟩)
    exact ((contDiff_const (c := a)).mul (contDiff_id (E := ℝ) (𝕜 := ℝ))).contMDiff.comp_contMDiffOn hh
  · intro s h x v w
    have hu : HasDerivAt u (1 / a) s := ((hasDerivAt_id' s).div_const a).const_add b
    have hh := ((hf.2 _ (hm h) x v w).comp s hu.hasDerivWithinAt hm).const_mul a
    unfold zoom
    rw [ricciScale]
    convert hh using 1
    · rfl
    dsimp [u]
    field_simp
  · intro s h y
    unfold zoom
    rw [normScale]
    have hi := hb _ (hm h) y
    have hp : 0 < H - u s := sub_pos.mpr (hm h).2
    have hn : 0 ≤ C := (mul_nonneg (Real.sqrt_nonneg _) hp.le).trans ((le_div_iff₀ hp).mp hi)
    refine (div_le_div_of_nonneg_right hi ha.le).trans ?_
    rw [div_div]
    apply div_le_div_of_nonneg_left hn hc
    rw [show (H - u s)*a = a*(H-b)-s by unfold u; field_simp; ring]
    linarith [h.2]

structure Samples (g : ℝ → RiemannianMetric M) (T C c : ℝ)
    (G : ℕ → ℝ → RiemannianMetric M) (A H b Q : ℕ → ℝ) (x : ℕ → M) : Prop where
  closed : Closed M
  conn : ConnectedSpace M
  time : 0 < T
  pos : 0 < c
  large : Tendsto A atTop atTop
  small : Tendsto H atTop (𝓝 0)
  dilation : ∀ i, 0 < A i
  horizon : ∀ i, 0 < H i
  scaled : ∀ i, ∀ r ∈ Ico 0 (H i), Scaled (g (T + (r - H i) / A i)) (G i r) (A i)
  flow : ∀ i, IsFlow (G i) (Ico 0 (H i))
  bound : ∀ i, TypeIBound (G i) (H i) C
  lo : ∀ i, H i / 2 < b i
  hi : ∀ i, b i < H i
  norm : ∀ i, Q i = rmNorm (G i (b i)) (x i)
  lower : ∀ i, c ≤ Q i * (H i - b i)
  inv : ∀ i, (Q i)⁻¹ ≤ H i ^ 2

namespace Samples
variable {g₀ : ℝ → RiemannianMetric M} {T C c : ℝ}
    {G : ℕ → ℝ → RiemannianMetric M} {A H b Q : ℕ → ℝ} {x : ℕ → M}
    (S : Samples g₀ T C c G A H b Q x)
include S

theorem positive (i : ℕ) : 0 < Q i :=
  pos_of_mul_pos_left (S.pos.trans_le (S.lower i)) (sub_nonneg.mpr (S.hi i).le)

def F (i : ℕ) := zoom (G i) (b i) (S.positive i)

theorem unit (i : ℕ) : rmNorm (S.F i 0) (x i) = 1 := by
  simp only [F,zoom,zero_div,add_zero,normScale,← S.norm i,div_self (S.positive i).ne']

theorem slabs : ∀ᶠ i in atTop,
    MapsTo (fun s => b i+s/Q i) (Icc (-2) 0) (Ico 0 (H i)) ∧
    IsFlow (S.F i) (Icc (-2) 0) ∧
    ∀ s ∈ Icc (-2 : ℝ) 0, ∀ y, rmNorm (S.F i s) y ≤ C/c := by
  filter_upwards [S.small.eventually (ge_mem_nhds (show (0:ℝ) < 1/4 by norm_num))] with i hi
  exact slab (S.flow i) (S.bound i) S.pos (S.lo i) (S.hi i) hi (S.positive i)
    (S.lower i) (S.inv i)

theorem entropy_bound {L δ : ℝ} (hd : 0 < δ)
    (hμ : ∀ t ∈ Ico (T/2) T, ∀ W : Volume (g₀ t), ∀ r ∈ Ioo 0 δ, L ≤ mu (g₀ t) W (r^2))
    (r : ℝ) (hr : 0 < r) (V : ∀ i, Volume (S.F i (-1))) :
    ∀ᶠ i in atTop, L ≤ mu (S.F i (-1)) (V i) (r^2) := by
  obtain ⟨W⟩ := KernelCompact.volumes S.closed g₀
  filter_upwards [S.slabs, S.large.eventually (eventually_ge_atTop 1),
    S.small.eventually (gt_mem_nhds (half_pos S.time)),
    S.small.eventually (gt_mem_nhds (show 0 < δ/r by positivity))] with i hi hA hT hδ
  let t := b i + (-1)/Q i
  have ht : t ∈ Ico 0 (H i) := hi.1 (show (-1:ℝ) ∈ Icc (-2) 0 by constructor <;> norm_num)
  let s := T + (t-H i)/A i
  have ha := S.dilation i
  have hq := S.positive i
  have hs : s ∈ Ico (T/2) T := by
    constructor
    · have := (le_div_iff₀ ha).mpr (show -(T/2)*A i ≤ t-H i by
        nlinarith [ht.1,S.time])
      unfold s
      linarith
    · exact add_lt_of_neg_right _ (div_neg_of_neg_of_pos (sub_neg.mpr ht.2) ha)
  let d := Q i * A i
  have hp : 0 < d := mul_pos hq ha
  have he : Scaled (g₀ s) (S.F i (-1)) d := by
    intro y v w
    change Q i * (G i t).g y v w = (Q i * A i) * (g₀ s).g y v w
    rw [S.scaled i t ht y v w, mul_assoc]
  have hr' : r / Real.sqrt d ∈ Ioo 0 δ := by
    have hl : 1 ≤ d * (H i)^2 := by
      have h := (inv_le_iff_one_le_mul₀' hq).mp (S.inv i)
      exact h.trans (mul_le_mul_of_nonneg_right (show Q i ≤ d by
        exact le_mul_of_one_le_right hq.le hA) (sq_nonneg _))
    have hH := S.horizon i
    have h₁ : 1 ≤ Real.sqrt d * H i := by
      nlinarith [show (Real.sqrt d * H i)^2 = d * H i ^ 2 by
        rw [mul_pow,Real.sq_sqrt hp.le],mul_pos (Real.sqrt_pos.mpr hp) hH]
    refine ⟨by positivity, (div_lt_iff₀ (Real.sqrt_pos.mpr hp)).mpr ?_⟩
    have h₂ := (lt_div_iff₀ hr).mp hδ
    nlinarith [mul_le_mul_of_nonneg_left h₁ hr.le,
      mul_lt_mul_of_pos_right h₂ (Real.sqrt_pos.mpr hp)]
  have h := hμ s hs (W s) _ hr'
  rw [mu_scale S.closed (W s) (V i) hp he (pow_pos hr'.1 2),
      div_pow,Real.sq_sqrt hp.le,mul_div_cancel₀ _ hp.ne'] at h
  exact h

theorem compact {L δ : ℝ} (hd : 0 < δ)
    (hμ : ∀ t ∈ Ico (T/2) T, ∀ W : Volume (g₀ t), ∀ r ∈ Ioo 0 δ, L ≤ mu (g₀ t) W (r^2)) :
    ∃ (φ : ℕ → ℕ) (N : Manifold) (q : N) (h : ℝ → RiemannianMetric N),
      StrictMono φ ∧ N.dim = M.dim ∧ N.kind = .euclidean ∧ ConnectedSpace N ∧
      IsFlow h (Icc (-1) 0) ∧
      completePointedFlowConvergence (A := fun _ => M) (fun j => x (φ j))
        (fun _ => Icc (-1) 0) (fun j => S.F (φ j)) q (Icc (-1) 0) h := by
  obtain ⟨r,hr,compactness⟩ := PointedFlows.closedCompactness M.dim (C/c)
  obtain ⟨κ,ρ,_,_,extract⟩ := compactness r L hr le_rfl
  let V := fun i => (KernelCompact.volumes S.closed (S.F i)).some (-1)
  have h := extract (fun _ => M) x (fun _ => Icc (-2) 0) S.F (-1) (Icc (-1) 0)
    V (convex_Icc _ _) (left_mem_Icc.mpr (by norm_num)) (fun _ => ⟨rfl,S.closed,S.conn⟩)
  have e := S.entropy_bound hd hμ r hr V
  have u := h ((S.slabs.and e).mono fun i hi =>
    ⟨hi.1.2.2 _ (by constructor <;> norm_num),hi.2⟩)
  have v := u (by
    intro D _ _ _ hD
    refine ⟨-2,1,C/c,one_pos,fun t ht => by linarith [(hD ht).1],?_⟩
    filter_upwards [S.slabs] with i hi
    exact ⟨Icc (-2) 0,convex_Icc _ _,left_mem_Icc.mpr (by norm_num),
      hD.trans (Icc_subset_Icc_left (by norm_num)),Subset.rfl,hi.2⟩)
  obtain ⟨φ,N,q,h',hφ,hn,he,hc,hf,cm,D,along⟩ := v.2.2
  exact ⟨φ,N,q,h',hφ,hn,he,hc,hf,cm,D,fun _ _ hL => Eventually.of_forall fun _ => hL,along.2⟩

end Samples

variable {G : ℝ → RiemannianMetric M} {b : ℝ} {q : M} {u : ℝ → M → ℝ}

def zoomKernel (u : ℝ → M → ℝ) (b a : ℝ) (t : ℝ) (x : M) :=
  u (b+t/a) x / (Real.sqrt a)^M.dim

theorem kernel_zoom (hm : Closed M) (ha : 0 < a)
    (map : MapsTo (fun s => b+s/a) (Icc (-2) 0) (Ico 0 τ))
    (V : ∀ t, Volume (G t)) (U : ∀ s, Volume (zoom G b ha s))
    (hu : KernelCompact.Kernel V 0 b q u) :
    KernelCompact.Kernel U (-1) 0 q (zoomKernel u b a) := by
  let r := fun s => b+s/a
  have hr : MapsTo r (Ico (-1) 0) (Ico 0 b) := by
    intro s hs
    exact ⟨(map (show s ∈ Icc (-2 : ℝ) 0 from ⟨by linarith [hs.1],hs.2.le⟩)).1,
      add_lt_of_neg_right _ (div_neg_of_neg_of_pos hs.2 ha)⟩
  have H (s) : Scaled (G (r s)) (zoom G b ha s) a := fun _ _ _ => rfl
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · have h : ContDiff ℝ ∞ r := contDiff_const.add (contDiff_id.div_const _)
    have h' : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ r (Ico (-1) 0) := h.contMDiff.contMDiffOn
    have hid : ContMDiffOn M.model M.model ∞ id (univ : Set M) := contMDiffOn_id
    have hh := hu.1.1.comp (h'.prodMap hid) (fun _ hz => ⟨hr hz.1,hz.2⟩)
    exact ((contDiff_id (E := ℝ) (𝕜 := ℝ)).div_const ((Real.sqrt a)^M.dim)).contMDiff.comp_contMDiffOn hh
  · intro s hs x
    have d : HasDerivAt r (1/a) s := ((hasDerivAt_id' s).div_const a).const_add b
    have hh := ((hu.1.2 _ (hr hs) x).comp s d.hasDerivWithinAt hr).div_const ((Real.sqrt a)^M.dim)
    have e : zoomKernel u b a s = fun y => ((Real.sqrt a)^M.dim)⁻¹ * u (r s) y :=
      funext fun _ => div_eq_inv_mul _ _
    rw [e,zoom,scalar_scale,laplace_scale,MetricVariation.laplacian_scale]
    convert hh using 1
    · rfl
    dsimp [r]
    ring
  · intro s hs
    exact ⟨fun x => div_nonneg ((hu.2.1 _ (hr hs)).1 x) (by positivity),
      (integral_scale hm (V (r s)) (U s) ha (H s) (u (r s))).trans (hu.2.1 _ (hr hs)).2⟩
  · intro ψ hψ
    have tr : Tendsto r (𝓝[<] 0) (𝓝[<] b) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · have h : Continuous r := continuous_const.add (continuous_id.div_const _)
        simpa [r] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Iio (0:ℝ)))
      · filter_upwards [Ico_mem_nhdsLT (show (-1:ℝ) < 0 by norm_num)] with s hs
        exact (hr hs).2
    apply ((hu.2.2 ψ hψ).comp tr).congr'
    filter_upwards with s
    unfold KernelCompact.test
    simp only [Function.comp_apply,zoomKernel,← mul_div_assoc]
    exact (integral_scale hm (V (r s)) (U s) ha (H s) (fun x => ψ x * u (r s) x)).symm

theorem mass_zoom (hm : Closed M) (ha : 0 < a)
    (V : ∀ t, Volume (G t)) (U : ∀ s, Volume (zoom G b ha s))
    (hu : ∀ x, 0 < u (b - 1/(2*a)) x) (q : M) :
    mass V u q b a = mass U (zoomKernel u b a) q 0 1 := by
  let t := b - 1/(2*a)
  let s := (0:ℝ) - 1/(2*1)
  have ht : b + s/a = t := by unfold t s; ring
  have hp : 0 < b-t := by unfold t; simp only [sub_sub_cancel]; positivity
  have he : 0-s = a*(b-t) := by unfold s t; field_simp; ring
  have e : zoom G b ha s = scale ha (G t) := by unfold zoom; rw [ht]
  have H : Scaled (G t) (zoom G b ha s) a := by rw [e]; exact fun _ _ _ => rfl
  have hc := Real.sqrt_pos.mpr ha
  have hd := VolumeLower.distance_scale (g := G t) (h := zoom G b ha s) hc
    (by rw [Real.sq_sqrt ha.le]; exact H) q
  have sets : {y | distance (zoom G b ha s) q y < ENNReal.ofReal (Real.sqrt 1)⁻¹} =
      {y | distance (G t) q y < ENNReal.ofReal (Real.sqrt a)⁻¹} := by
    ext y
    rw [mem_ofPred_eq,mem_ofPred_eq,hd,Real.sqrt_one,inv_one,
      ← mul_inv_cancel₀ hc.ne', ENNReal.ofReal_mul hc.le,
      ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top]
  have eq : (fun y => -defect (zoom G b ha s) (0-s) (potential (0-s) (zoomKernel u b a s)) y) =
      fun y => -defect (G t) (b-t) (potential (b-t) (u t)) y / (Real.sqrt a)^M.dim := by
    funext y
    rw [e,he,show zoomKernel u b a s = (fun z => u t z / (Real.sqrt a)^M.dim) by
      unfold zoomKernel; rw [ht],defect_scale ha hp _ _ hu,neg_div]
  unfold mass
  dsimp only
  rw [sets,eq,volume_scale hm (V t) (U s) ha H,Measure.restrict_smul,
    integral_smul_measure,ENNReal.toReal_ofReal (by positivity),integral_div,
    smul_eq_mul,mul_div_cancel₀ _ (by positivity)]

namespace Samples

variable {g₀ : ℝ → RiemannianMetric M} {T C c : ℝ}
    {G : ℕ → ℝ → RiemannianMetric M} {A H b Q : ℕ → ℝ} {x : ℕ → M}
    (S : Samples g₀ T C c G A H b Q x)
include S

theorem kernel_limit {N : Manifold} {q : N} {h : ℝ → RiemannianMetric N}
    {φ : ℕ → ℕ} (D : Comparison (A := fun _ => M) q (fun j => x (φ j)))
    (hn : N.model.boundary N = ∅) (hf : IsFlow h (Icc (-1) 0))
    (hc : ∀ t ∈ Icc (-1 : ℝ) 0, completeMetric (h t))
    (hb : ∀ t ∈ Icc (-1 : ℝ) 0, ∀ y, rmNorm (h t) y ≤ C/c)
    (along : flowAlong D (fun _ => Icc (-1) 0) (fun j => S.F (φ j)) (Icc (-1) 0) h)
    (tail : ∀ j, H (φ j) ≤ 1/4)
    (V : ∀ i t, Volume (G i t)) (u : ℕ → ℝ → M → ℝ)
    (hu : ∀ i, KernelCompact.Kernel (V i) 0 (b i) (x i) (u i))
    (W : ∀ t, Volume (h t)) :
    ∃ k, PointedKernel.MinimalKernel W (-1) 0 q k ∧
      ∀ y : N, let e := extChartAt N.model y
        smoothLimitOn (e.target ×ˢ Ico (-1 : ℝ) 0)
          (fun j z => let i := φ j
                      u i (b i + z.2 / Q i) (D.map j (e.symm z.1)) / (Real.sqrt (Q i))^M.dim)
          (fun z => k z.2 (e.symm z.1)) := by
  let U := fun j => (KernelCompact.volumes S.closed (S.F (φ j))).some
  have hs (j) := slab (S.flow (φ j)) (S.bound (φ j)) S.pos (S.lo (φ j)) (S.hi (φ j))
    (tail j) (S.positive (φ j)) (S.lower (φ j)) (S.inv (φ j))
  refine pointedKernelConvergence D (-1) 0 (by norm_num) hn h (fun j => S.F (φ j))
    hf hc ⟨C/c,hb⟩ ?_ along W U (fun j => zoomKernel (u (φ j)) (b (φ j)) (Q (φ j))) ?_
  · intro j
    have sub : Icc (-1 : ℝ) 0 ⊆ Icc (-2) 0 := Icc_subset_Icc_left (by norm_num)
    have flow := (hs j).2.1
    exact ⟨S.closed,S.conn,fun B ho X Y hx hy =>
      (flow.1 B ho X Y hx hy).mono (prod_mono sub Subset.rfl),
      fun t ht z v w => (flow.2 t (sub ht) z v w).mono sub⟩
  · intro j
    exact kernel_zoom S.closed (S.positive (φ j)) (hs j).1 (V (φ j)) (U j) (hu (φ j))

end Samples

section
open P202.Geometry.RiemannianVolume
open private densityOf rho_chart weighted_map from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ParabolicVolume
open private cb E from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Integration
open private chartEmbedding chartWeight measure_chart_local chartEmbedding_measurableEmbedding from
  MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.RiemannianVolume
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩

/-- Transport the native Riemannian measure directly. The pointed limit need not be compact. -/
theorem hasVolume (g : RiemannianMetric M) : Nonempty (Volume g) := by
  let m := Transport.metric g
  obtain ⟨μ,hr,_,hint,_⟩ := measure_chart_exists m
  letI : μ.Regular := hr
  refine ⟨densityOf g,rfl,μ,?_⟩
  intro a
  let K := (P202.MetricData.tangentStructure M.presentation).fiberCoordinates
  let c := Atlas.chart M a
  let e := extChartAt M.model a
  have hc := M.compatible (chart_mem_atlas _ a)
  let j := chartEmbedding c
  have hj : MeasurableEmbedding j := chartEmbedding_measurableEmbedding c
  have ej : e ∘ (Subtype.val : c.source → M) = j := funext fun p =>
    Support.AtlasComparison.extValue M a p.val
  have hs : e.source = c.source := extChartAt_source ..
  have image : range j = e.target := by
    rw [← ej,Set.range_comp,Subtype.range_coe,← hs,e.image_source_eq_target]
  let w := fun y => ENNReal.ofReal (Sobolev.rho (densityOf g) a (e.symm y))
  have hw : (fun p => ENNReal.ofReal (chartWeight m K c hc p)) = w ∘ j := by
    funext p
    change ENNReal.ofReal (chartWeight m K c hc p) =
      ENNReal.ofReal (Sobolev.rho (densityOf g) a (e.symm (j p)))
    have hp : p.val ∈ e.source := hs.symm ▸ p.property
    rw [← congrFun ej p,Function.comp_apply,e.left_inv hp,rho_chart _ K a p.val p.property]
    unfold chartWeight
    rw [(density_coordinates m K c hc p).1]
    change ENNReal.ofReal (Real.sqrt _) = ENNReal.ofReal (volumeDensity g _ _)
    unfold volumeDensity
    congr 3
    ext i k
    have mem : p.val ∈ (Atlas.chart M a).source := p.property
    simp only [cb,dite_eq_left mem]
    rfl
  have he : AEMeasurable e (μ.restrict c.source) := by
    rw [← hs]
    exact (continuousOn_extChartAt a).aemeasurable (isOpen_extChartAt_source a).measurableSet
  rw [hs,← map_comap_subtype_coe c.open_source.measurableSet,
    AEMeasurable.map_map_of_aemeasurable _ measurable_subtype_coe.aemeasurable]
  · rw [ej,measure_chart_local m μ hint K c hc,hw,weighted_map hj,hj.map_comap,image]
  · rwa [map_comap_subtype_coe c.open_source.measurableSet]

end

theorem no_shrinker {g : ℝ → RiemannianMetric M} {f : ℝ → M → ℝ}
    {a C : ℝ} (ha : a ∈ Ico (-1 : ℝ) 0)
    (hf : IsFlow g (Icc (-1) 0)) (hb : ∀ t ∈ Icc (-1 : ℝ) 0, ∀ y, rmNorm (g t) y ≤ C)
    (hone : rmNorm (g 0) q = 1) :
    ¬ (∀ t ∈ Ioo a (0 : ℝ), SolitonFlow.Strip g f (fun s => 0 - s) a t) := by
  intro strips
  have sub : Icc a 0 ⊆ Icc (-1 : ℝ) 0 := Icc_subset_Icc_left ha.1
  have zero := right_mem_Icc.mpr ha.2.le
  have h := SolitonFlow.flatThroughZero ha.2 strips
    (fun x v w => ((hf.2 0 (sub zero) x v w).mono sub).continuousWithinAt)
    ⟨C,fun t ht => hb t (sub (Ico_subset_Icc_self ht))⟩ 0 zero
  unfold SolitonFlow.Flat at h
  simp [rmNorm,traceMetric,h] at hone

section
variable {N : Manifold} {p : ℕ → M} {o : N}
    (D : Comparison (A := fun _ => M) o p) {σ : ℕ → ℕ} (hs : StrictMono σ)

def select (D : Comparison (A := fun _ => M) o p) {σ : ℕ → ℕ} (hs : StrictMono σ) :
    Comparison (A := fun _ => M) o (fun i => p (σ i)) where
  domain i := D.domain (σ i)
  map i := D.map (σ i)
  opened i := D.opened (σ i)
  nested := D.nested.comp hs.monotone
  exhausts K hK := hs.tendsto_atTop.eventually (D.exhausts K hK)
  openImage := hs.tendsto_atTop.eventually D.openImage
  pointedEmbedding := hs.tendsto_atTop.eventually D.pointedEmbedding

include hs in
theorem selectSmooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {f : ℕ → E → ℝ} {l : E → ℝ} (h : smoothLimitOn U f l) :
    smoothLimitOn U (fun i => f (σ i)) l := by
  refine ⟨h.1,fun K hk hu => ?_⟩
  obtain ⟨he,hd⟩ := h.2 K hk hu
  exact ⟨hs.tendsto_atTop.eventually he,fun r V hV =>
    hs.tendsto_atTop.eventually (hd r V hV)⟩

theorem selectFlow {F : ℕ → ℝ → RiemannianMetric M} {h : ℝ → RiemannianMetric N}
    {I : Set ℝ} (along : flowAlong D (fun _ => I) F I h) :
    flowAlong (select D hs) (fun _ => I) (fun i => F (σ i)) I h :=
  ⟨along.1,fun t ht y i j => selectSmooth hs (along.2.1 t ht y i j),
    fun hI y i j => selectSmooth hs (along.2.2 hI y i j)⟩
end


section LimitDefect
open DefectSign KernelDuality MetricVariation Parabolic
variable {g : ℝ → RiemannianMetric M} {V : ∀ t, Volume (g t)}
  {k : ℝ → M → ℝ}

def errorTensor (g : ℝ → RiemannianMetric M) (k : ℝ → M → ℝ) (t : ℝ) : Two M :=
  fun x v w => ricci (g t) x v w + hess (g t) (pot 0 k t) x v w -
    (g t).g x v w / (2 * (0-t))

def production (g : ℝ → RiemannianMetric M) (k : ℝ → M → ℝ) (t : ℝ) (x : M) :=
  2 * (0-t) * pair (g t) (errorTensor g k t) (errorTensor g k t) x * k t x

theorem production_nonneg {t : ℝ} (ht : t < 0) {x : M} (hp : 0 < k t x) :
    0 ≤ production g k t x :=
  mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ht.le))
    (square_nonneg _ _ _)) hp.le

theorem limit_equation (hn : M.model.boundary M = ∅) [ConnectedSpace M]
    (hg : IsFlow g (Icc (-1) 0)) (hk : PointedKernel.MinimalKernel V (-1) 0 q k) :
    (∀ t ∈ Ico (-1 : ℝ) 0, ∀ x, 0 < k t x) ∧
    Joint (Ico (-1) 0) (pot 0 k) ∧ Joint (Ico (-1) 0) (D g 0 k) ∧
    ∀ t ∈ Ico (-1 : ℝ) 0, ∀ x, HasDerivWithinAt (fun s => D g 0 k s x)
      (-laplacian (g t) (D g 0 k t) x + scalar (g t) x * D g 0 k t x +
       production g k t x) (Ico (-1) 0) t := by
  let I := Ico (-1 : ℝ) 0
  have hp (t) (ht : t ∈ I) (x : M) : 0 < k t x :=
    DirichletKernels.strict_positive_open hn isOpen_univ (mem_univ q) hg hk.fundamental
      isPreconnected_univ ht (mem_univ x)
  have H : ConjugateHeat g I k :=
    ⟨hk.fundamental.1,fun t ht x => hk.fundamental.2.1 t ht x (mem_univ x)⟩
  have htau (s) (hs : s ∈ I) : 0 < 0-s := sub_pos.mpr hs.2
  have dτ (s) (_ : s ∈ I) : HasDerivWithinAt (fun t => 0-t) (-1) I s :=
    (hasDerivWithinAt_id s I).const_sub 0
  have de (s) (hs : s ∈ I) := denEq (htau s hs) (hp s hs)
  have hd : ConjugateHeat g I (fun s => density (0-s) (pot 0 k s)) := by
    refine ⟨H.1.congr (fun z hz => congrFun (de z.1 hz.1) z.2),?_⟩
    intro t ht x
    dsimp only
    rw [de t ht]
    exact (H.2 t ht x).congr (fun s hs => congrFun (de s hs) x) (congrFun (de t ht) x)
  have flow := restrictFlow hg Ico_subset_Icc_self
  have cv : Convex ℝ I := convex_Ico _ _
  have nt : I.Nontrivial := ⟨-1,by norm_num [I],-1/2,by norm_num [I],by norm_num⟩
  have hf : Joint I (pot 0 k) := HeatIdentity.jointF cv nt (show (-1:ℝ) ∈ I by norm_num [I]) htau dτ hd.1
  refine ⟨hp,hf,?_,?_⟩
  · have jr : Joint I (fun s => HeatIdentity.rate (g s) (0-s) (pot 0 k s)) :=
      jointTime cv nt hf fun s hs x =>
        HeatIdentity.fRate x hs htau (dτ s hs) hd (KernelDuality.slice hf hs)
    have jt : Joint I (fun s _ => 0-s : ℝ → M → ℝ) := contMDiffOn_const.sub contMDiffOn_fst
    have jl := lapJoint cv flow.1 hf
    apply ((((jt.mul (jl.sub jr)).add hf).sub
      (contMDiffOn_const (c := (M.dim:ℝ)/2))).mul H.1).congr
    rintro ⟨s,x⟩ ⟨hs,_⟩
    change D g 0 k s x = ((0-s)*(laplacian (g s) (pot 0 k s) x -
      HeatIdentity.rate (g s) (0-s) (pot 0 k s) x) + pot 0 k s x - M.dim / (2:ℝ))*k s x
    unfold D defect HeatIdentity.rate
    rw [de s hs]
    have := htau s hs
    field_simp
    ring
  · intro t ht x
    have h := localConjugateHeat M g I cv flow _ _ htau dτ hd t ht x
    dsimp only at h
    rw [de t ht] at h
    exact h

theorem propagate (hn : M.model.boundary M = ∅) [ConnectedSpace M]
    (hg : IsFlow g (Icc (-1) 0)) (hk : PointedKernel.MinimalKernel V (-1) 0 q k)
    (sign : ∀ t ∈ Ico (-1 : ℝ) 0, ∀ x, D g 0 k t x ≤ 0)
    {t : ℝ} (ht : t ∈ Ico (-1 : ℝ) 0) {x : M} (hz : D g 0 k t x = 0) :
    ∀ r ∈ Ioo t (0 : ℝ), ∀ y, D g 0 k r y = 0 := by
  obtain ⟨hp,_,jd,rate⟩ := limit_equation hn hg hk
  intro r hr y
  let w := fun s z => -D g 0 k (-s) z
  let c := fun s z => -scalar (g (-s)) z
  have rev : MapsTo (fun s => -s) (Icc (-r) 1) (Ico (-1) 0) := by
    intro s hs
    exact ⟨by linarith [hs.2],by linarith [hs.1,hr.2]⟩
  have hw : UniformSuper univ (-r) 1 c w := by
    intro o ho
    obtain ⟨e,l,B,he,hs,hl,h⟩ := DirichletKernels.local_operator hn isOpen_univ hg
      (by norm_num) ho
    refine ⟨M.dim,e,l,B,he,hs,hl,?_⟩
    intro z hz s hst
    have htime := rev (Ioc_subset_Icc_self hst)
    obtain ⟨hB,A,v,hA,h₁,h₂,h₃,hf⟩ := h z hz _ (Ico_subset_Icc_self htime)
    have sw : ScalarOn M univ (w s) := (KernelDuality.slice jd htime).neg
    obtain ⟨hd,heq⟩ := hf _ sw
    have dw := ((rate _ htime z).comp s (hasDerivAt_id' s).neg.hasDerivWithinAt rev).neg
    refine ⟨by simpa [c] using hB,A,v,hA,h₁,h₂,h₃,hd.of_le (by simp),_,
      dw.mono_of_mem_nhdsWithin (Icc_mem_nhdsLT_of_mem hst),?_⟩
    rw [heq,show w s = (fun y => (-1 : ℝ) * D g 0 k (-s) y) by funext; simp [w],
      MetricVariation.laplacian_scale]
    dsimp [c]
    linarith [production_nonneg (g := g) htime.2 (hp _ htime z)]
  have hc : ContinuousOn (Function.uncurry w) (Icc (-r) 1 ×ˢ univ) :=
    (jd.continuousOn.comp (f := fun z : ℝ × M => (-z.1,z.2))
      (continuous_fst.neg.prodMk continuous_snd).continuousOn
      (fun _ hz => ⟨rev hz.1,hz.2⟩)).neg
  have hm := matrixStrong univ (-r) 1 c w isPreconnected_univ hw hc
    (fun s hs z _ => neg_nonneg.mpr (sign _ (rev hs) z)) (-t)
    ⟨neg_lt_neg hr.1,by linarith [ht.1]⟩ x trivial (by simp [w,hz])
    (-r) (left_mem_Icc.mpr (neg_le_neg hr.1.le)) y trivial
  simpa [w] using hm


theorem soliton_equation (hn : M.model.boundary M = ∅) [ConnectedSpace M]
    (hg : IsFlow g (Icc (-1) 0)) (hk : PointedKernel.MinimalKernel V (-1) 0 q k)
    (sign : ∀ t ∈ Ico (-1 : ℝ) 0, ∀ x, D g 0 k t x ≤ 0)
    {t : ℝ} (ht : t ∈ Ico (-1 : ℝ) 0) {x : M} (hz : D g 0 k t x = 0)
    {r : ℝ} (hr : r ∈ Ioo t (0 : ℝ)) (y : M) (v w : Tangent M y) :
    ricci (g r) y v w + hess (g r) (pot 0 k r) y v w =
      (g r).g y v w / (2 * (0-r)) := by
  obtain ⟨hp,hf,_,rate⟩ := limit_equation hn hg hk
  have hr' : r ∈ Ico (-1 : ℝ) 0 := ⟨ht.1.trans hr.1.le,hr.2⟩
  have eq := propagate hn hg hk sign ht hz
  have zero : D g 0 k r = fun _ => 0 := funext (eq r hr)
  have d := (rate r hr' y).hasDerivAt (Ico_mem_nhds (ht.1.trans_lt hr.1) hr.2)
  have dc : HasDerivAt (fun s => D g 0 k s y) 0 r :=
    (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioo_mem_nhds hr.1 hr.2) fun s hs => eq s hs y)
  have e := d.unique dc
  rw [zero,HeatIdentity.lapConst] at e
  have he : production g k r y = 0 := by simpa using e
  have pp : 0 < 2 * (0-r) := mul_pos (by norm_num) (sub_pos.mpr hr.2)
  have pe : pair (g r) (errorTensor g k r) (errorTensor g k r) y = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (hp r hr' y).ne')).resolve_left pp.ne'
  let B := basis y
  let F := fun i : Fin M.dim × Fin M.dim => errorTensor g k r y (B i.1) (B i.2)
  have A := (Transport.Native.gramPositive (g r) y B).inv
  have hF : F = 0 := by
    apply SolitonFlow.zero_of_pair _ (A.kronecker A)
    rw [SolitonFlow.pair_kronecker]
    exact (congrArg Real.sqrt pe).trans Real.sqrt_zero
  let L := TensorCalculus.ricciForm (g r) y +
    Bochner.firstLinear (g r) (HeatIdentity.gradSm (g r) (KernelDuality.slice hf hr')) y -
    (2*(0-r))⁻¹ • (g r).g y
  have hl (u z : Tangent M y) : L u z = errorTensor g k r y u z := by
    change ricci (g r) y u z + hess (g r) (pot 0 k r) y u z - (2*(0-r))⁻¹ * (g r).g y u z = _
    rw [← div_eq_inv_mul]
    rfl
  have hL : L = 0 := B.ext fun i => B.ext fun j => by
    rw [hl]
    exact congrFun hF (i,j)
  apply sub_eq_zero.mp
  exact (hl v w).symm.trans (by rw [hL]; rfl)


/-- The strip conditions left after the maximum principle and the local identity. -/
theorem negative_of_drift (hn : M.model.boundary M = ∅) [ConnectedSpace M]
    (hg : IsFlow g (Icc (-1) 0)) (hk : PointedKernel.MinimalKernel V (-1) 0 q k)
    (sign : ∀ t ∈ Ico (-1 : ℝ) 0, ∀ x, D g 0 k t x ≤ 0)
    {C : ℝ} (hb : ∀ t ∈ Icc (-1 : ℝ) 0, ∀ y, rmNorm (g t) y ≤ C)
    (hone : rmNorm (g 0) q = 1)
    (regular : ∀ a b : ℝ, -1 < a → a < b → b < 0 →
      Pullback.SmoothFieldOnStrip (Icc a b) (SolitonFlow.drift g (pot 0 k)))
    (growth : ∀ a b : ℝ, -1 < a → a < b → b < 0 →
      (∀ t ∈ Icc a b, ∀ z, D g 0 k t z = 0) →
      (∀ t ∈ Icc a b, ∀ z, errorTensor g k t z = fun _ _ => 0) →
      ∃ h : RiemannianMetric M, Pullback.CompleteMetric h ∧
        Pullback.LinearGrowth h (Icc a b) (SolitonFlow.drift g (pot 0 k))) :
    ∀ t ∈ Ico (-1 : ℝ) 0, ∀ x, D g 0 k t x < 0 := by
  intro t ht x
  refine lt_of_le_of_ne (sign t ht x) fun hz => ?_
  obtain ⟨a,hta,ha⟩ := exists_between ht.2
  have h₁ := ht.1.trans_lt hta
  apply no_shrinker (f := pot 0 k) ⟨h₁.le,ha⟩ hg hb hone
  intro b h
  have sub : Icc a b ⊆ Ioo t 0 := fun _ hs => ⟨hta.trans_le hs.1,hs.2.trans_lt h.2⟩
  have he (s) (hs : s ∈ Icc a b) := soliton_equation hn hg hk sign ht hz (sub hs)
  refine ⟨hn,h.1,restrictFlow hg (Icc_subset_Icc h₁.le h.2.le),
    fun s hs => sub_pos.mpr (sub hs).2,
    fun s _ => (hasDerivWithinAt_id s (Icc a b)).const_sub 0,
    regular a b h₁ h.1 h.2,growth a b h₁ h.1 h.2
      (fun s hs => propagate hn hg hk sign ht hz s (sub hs)) ?_,he⟩
  intro s hs z
  funext v w
  exact sub_eq_zero.mpr (he s hs z v w)

end LimitDefect

namespace Curvature
open TensorCalculus Support.RicciLimitEquation
variable {N : Manifold} {x : M} {n : ℕ}

def Bilin (x : M) (B : Tangent M x → Tangent M x → ℝ) : Prop :=
  ∃ L : Tangent M x →ₗ[ℝ] Cotangent M x, ∀ u v, B u v = L u v

lemma rankOne (α β : Cotangent M x) : Bilin x (fun u v => α u * β v) :=
  ⟨α.smulRight β, fun _ _ => rfl⟩

lemma traceBilin (g : RiemannianMetric M)
    (B : Tangent M x → Tangent M x → Tangent M x → Tangent M x → ℝ)
    (h : ∀ w z, Bilin x (fun u v => B u v w z)) :
    Bilin x (fun u v => traceMetric g x (B u v)) := by
  unfold Bilin at h
  choose L hl using h
  refine ⟨∑ i, ∑ j, (gram g x (basis x))⁻¹ i j • L (basis x i) (basis x j),?_⟩
  intro u v
  simp only [traceMetric, hl, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

def tr {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Fin n → Fin n → ℝ) :=
  ∑ i, ∑ j, A i j * B i j

lemma changeFrame (g : RiemannianMetric M) (hn : n = M.dim)
    (b : Module.Basis (Fin n) ℝ (Tangent M x))
    (B : Tangent M x → Tangent M x → ℝ) (h : Bilin x B) :
    traceMetric g x B = tr (metricMatrix g x b)⁻¹ (fun i j => B (b i) (b j)) := by
  classical
  obtain ⟨L,hL⟩ := h
  let R : BilinearField M := Pi.single x L
  have e : R x = L := by simp [R]
  have h' := contractFrame g x hn b R
  unfold contraction at h'
  simp only [e] at h'
  rw [show B = (fun u v => L u v) by funext u v; exact hL u v]
  exact h'

def norm4 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin n → Fin n → Fin n → Fin n → ℝ) :=
  Real.sqrt (tr A fun i i' => tr A fun j j' => tr A fun k k' => tr A fun l l' =>
    R i j k l * R i' j' k' l')

lemma inFrame (g : RiemannianMetric M) (hn : n = M.dim)
    (b : Module.Basis (Fin n) ℝ (Tangent M x)) :
    rmNorm g x = norm4 (metricMatrix g x b)⁻¹
      (fun i j k l => rm g x (b i) (b j) (b k) (b l)) := by
  unfold rmNorm norm4
  congr 1
  rw [changeFrame g hn b _ ?_]
  rotate_left
  · apply traceBilin
    intro u v
    apply traceBilin
    intro w z
    apply traceBilin
    intro p q
    exact rankOne (rmFirst g u w p) (rmFirst g v z q)
  apply congrArg (tr _)
  funext i i'
  rw [changeFrame g hn b _ ?_]
  rotate_left
  · apply traceBilin
    intro w z
    apply traceBilin
    intro p q
    obtain ⟨α,hα⟩ := SolitonFlow.rm_slot₂ g (b i) w p
    obtain ⟨β,hβ⟩ := SolitonFlow.rm_slot₂ g (b i') z q
    simp only [hα,hβ]
    exact rankOne α β
  apply congrArg (tr _)
  funext j j'
  rw [changeFrame g hn b _ ?_]
  rotate_left
  · apply traceBilin
    intro p q
    obtain ⟨α,hα⟩ := SolitonFlow.rm_slot₃ g (b i) (b j) p
    obtain ⟨β,hβ⟩ := SolitonFlow.rm_slot₃ g (b i') (b j') q
    simp only [hα,hβ]
    exact rankOne α β
  apply congrArg (tr _)
  funext k k'
  apply changeFrame g hn b
  obtain ⟨α,hα⟩ := SolitonFlow.rm_slot₄ g (b i) (b j) (b k)
  obtain ⟨β,hβ⟩ := SolitonFlow.rm_slot₄ g (b i') (b j') (b k')
  simp only [hα,hβ]
  exact rankOne α β

def coordNorm (x : M) (c : Coefficients M) :=
  norm4 (valueMatrix x c)⁻¹ (coordinateRm x c)

lemma localNorm (hm : M.kind = .euclidean) (g : RiemannianMetric N)
    {f : M → N} (hd : M.dim = N.dim) {U : Set M} (hu : U ∈ 𝓝 x)
    (hf : ContMDiffOn M.model N.model ∞ f U)
    (hi : Function.Injective (mfderiv M.model N.model f x)) :
    rmNorm g (f x) = coordNorm x (pulledCoefficient f g x) := by
  obtain ⟨φ,hφ,he⟩ := globalExtension hm hu hf
  have hinj : Function.Injective (mfderiv M.model N.model φ x) := by
    rw [he.mfderiv_eq]
    exact (tangentSpaceCast N.model (f x) (φ x)).injective.comp hi
  obtain ⟨b,hb⟩ := pushedBasis x hd hinj
  have hval : valueMatrix x (pulledCoefficient φ g x) = valueMatrix x (pulledCoefficient f g x) :=
    Matrix.ext fun i j => (coeffGerm he g i j).self_of_nhdsWithin (mem_extChartAt_target x)
  have jet (r v i j) : partialJet x (pulledCoefficient φ g x) r v i j =
      partialJet x (pulledCoefficient f g x) r v i j := by
    have h := coeffGerm he g i j
    unfold partialJet
    rw [h.iteratedFDerivWithin_eq (h.self_of_nhdsWithin (mem_extChartAt_target x)) r]
  have germ : coordNorm x (pulledCoefficient φ g x) = coordNorm x (pulledCoefficient f g x) := by
    unfold coordNorm
    rw [hval]
    congr 1
    funext i j k l
    simp only [coordinateRm, gammaPair, lowerGammaD, lowerGamma, hval, jet]
  rw [← germ,← he.eq_of_nhds,inFrame g hd b,coordNorm,matrixEq x g b hb]
  congr 1
  funext i j k l
  exact (curvatureEntry x g hφ hd b hb i j k l).symm

lemma tr_limit {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {a : Matrix (Fin n) (Fin n) ℝ}
    {B : ℕ → Fin n → Fin n → ℝ} {b : Fin n → Fin n → ℝ}
    (ha : ∀ i j, Tendsto (fun m => A m i j) atTop (𝓝 (a i j)))
    (hb : ∀ i j, Tendsto (fun m => B m i j) atTop (𝓝 (b i j))) :
    Tendsto (fun m => tr (A m) (B m)) atTop (𝓝 (tr a b)) :=
  tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (ha i j).mul (hb i j)

lemma norm_limit {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {a : Matrix (Fin n) (Fin n) ℝ}
    {R : ℕ → Fin n → Fin n → Fin n → Fin n → ℝ} {r : Fin n → Fin n → Fin n → Fin n → ℝ}
    (ha : ∀ i j, Tendsto (fun m => A m i j) atTop (𝓝 (a i j)))
    (hr : ∀ i j k l, Tendsto (fun m => R m i j k l) atTop (𝓝 (r i j k l))) :
    Tendsto (fun m => norm4 (A m) (R m)) atTop (𝓝 (norm4 a r)) := by
  unfold norm4
  apply Tendsto.sqrt
  apply tr_limit ha
  intro i i'
  apply tr_limit ha
  intro j j'
  apply tr_limit ha
  intro k k'
  apply tr_limit ha
  intro l l'
  exact (hr i j k l).mul (hr i' j' k' l')

lemma matrix_limit {C : ℕ → Coefficients M} {c : Coefficients M}
    (hc : ∀ i j, smoothLimitOn (extChartAt M.model x).target (fun n => C n i j) (c i j))
    (hu : (valueMatrix x c).det ≠ 0) (i j : Fin M.dim) :
    Tendsto (fun m => (valueMatrix x (C m))⁻¹ i j) atTop (𝓝 ((valueMatrix x c)⁻¹ i j)) := by
  have hh : Tendsto (fun m => valueMatrix x (C m)) atTop (𝓝 (valueMatrix x c)) := by
    apply tendsto_pi_nhds.mpr
    intro u
    apply tendsto_pi_nhds.mpr
    intro v
    let z := extChartAt M.model x x
    have h := ((hc u v).2 {z} isCompact_singleton
      (singleton_subset_iff.mpr (mem_extChartAt_target x))).2 0
    exact ((continuousMultilinearCurryFin0 ℝ (Model M) ℝ).continuous.tendsto _).comp
      (h.tendsto_at (mem_singleton z))
  have hi : ContinuousAt Ring.inverse (valueMatrix x c).det := by
    simp only [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hu
  exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp
    ((continuousAt_matrix_inv _ hi).tendsto.comp hh) i) j

lemma coord_limit {C : ℕ → Coefficients M} {c : Coefficients M}
    (hc : ∀ i j, smoothLimitOn (extChartAt M.model x).target (fun n => C n i j) (c i j))
    (hu : (valueMatrix x c).det ≠ 0) :
    Tendsto (fun m => coordNorm x (C m)) atTop (𝓝 (coordNorm x c)) := by
  have hj (r : ℕ) (v : Fin r → Fin M.dim) (u w : Fin M.dim) :
      Tendsto (fun m => partialJet x (C m) r v u w) atTop (𝓝 (partialJet x c r v u w)) := by
    let z := extChartAt M.model x x
    have h := ((hc u w).2 {z} isCompact_singleton
      (singleton_subset_iff.mpr (mem_extChartAt_target x))).2 r
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => Model M) ℝ
      (fun j => Pi.basisFun ℝ (Fin M.dim) (v j))).continuous.tendsto _).comp
        (h.tendsto_at (mem_singleton z))
  have hΓ (i j k) : Tendsto (fun m => lowerGamma x (C m) i j k) atTop
      (𝓝 (lowerGamma x c i j k)) :=
    (((hj 1 ![i] j k).add (hj 1 ![j] i k)).sub (hj 1 ![k] i j)).div_const 2
  have hD (u i j k) : Tendsto (fun m => lowerGammaD x (C m) u i j k) atTop
      (𝓝 (lowerGammaD x c u i j k)) :=
    (((hj 2 ![u,i] j k).add (hj 2 ![u,j] i k)).sub (hj 2 ![u,k] i j)).div_const 2
  have hP (i j k l) : Tendsto (fun m => gammaPair x (C m) i j k l) atTop
      (𝓝 (gammaPair x c i j k l)) :=
    tendsto_finsetSum _ fun u _ => tendsto_finsetSum _ fun v _ =>
      ((matrix_limit hc hu u v).mul (hΓ i j u)).mul (hΓ k l v)
  apply norm_limit (matrix_limit hc hu)
  intro i j k l
  exact (((hD i j k l).sub (hD j i k l)).sub (hP j k i l)).add (hP i k j l)

lemma normAlong {p : M} {q : ℕ → N} {D : Comparison (A := fun _ => N) p q}
    {G : ℕ → RiemannianMetric N} (hm : M.kind = .euclidean)
    (hc : sliceAlong D G g) (x : M) :
    Tendsto (fun i => rmNorm (G i) (D.map i x)) atTop (𝓝 (rmNorm g x)) := by
  have ei : pulledCoefficient (M := M) (N := M) id g x = coefficient g x := by
    funext i j z
    simp only [pulledCoefficient,coefficient,mfderiv_id]
    rfl
  have e := localNorm (x := x) hm g (f := id) rfl univ_mem contMDiffOn_id
    (by simp; exact Function.injective_id)
  rw [ei,id_eq] at e
  have hv : valueMatrix x (coefficient g x) = gram g x (basis x) := by
    ext i j
    simp only [valueMatrix, Matrix.of_apply, coefficient]
    have h (k) : chartFrame x x k = basis x k :=
      (isInvertible_mfderiv_extChartAt (I := M.model)
        (mem_extChartAt_source x)).inverse_apply_eq.mpr rfl
    rw [extChartAt_to_inv (I := M.model) x,h,h]
    rfl
  rw [e]
  apply (coord_limit (C := fun i => pulledCoefficient (D.map i) (G i) x)
    (hc x) (by rw [hv]; exact (Transport.Native.gramPositive g x _).det_pos.ne')).congr'
  filter_upwards [D.pointedEmbedding,D.exhausts {x} isCompact_singleton] with i hi hx
  have h := hx (mem_singleton x)
  exact (localNorm hm (G i) hi.1 ((D.opened i).mem_nhds h)
    hi.2.2.2.1 (hi.2.2.2.2.1 x h)).symm

end Curvature

namespace Samples

variable {g₀ : ℝ → RiemannianMetric M} {T C c : ℝ}
    {G : ℕ → ℝ → RiemannianMetric M} {A H b Q : ℕ → ℝ} {x : ℕ → M}
    (S : Samples g₀ T C c G A H b Q x)
include S

theorem normalized_limit {L δ : ℝ} (hd : 0 < δ)
    (hμ : ∀ t ∈ Ico (T/2) T, ∀ W : Volume (g₀ t), ∀ r ∈ Ioo 0 δ, L ≤ mu (g₀ t) W (r^2)) :
    ∃ (φ : ℕ → ℕ) (N : Manifold) (q : N) (h : ℝ → RiemannianMetric N)
      (D : Comparison (A := fun _ => M) q (fun j => x (φ j))),
      StrictMono φ ∧ (∀ j, H (φ j) ≤ 1/4) ∧ N.kind = .euclidean ∧
      ConnectedSpace N ∧ N.model.boundary N = ∅ ∧ IsFlow h (Icc (-1) 0) ∧
      (∀ t ∈ Icc (-1 : ℝ) 0, completeMetric (h t)) ∧
      (∀ t ∈ Icc (-1 : ℝ) 0, ∀ y, rmNorm (h t) y ≤ C / c) ∧
      rmNorm (h 0) q = 1 ∧
      flowAlong D (fun _ => Icc (-1) 0) (fun j => S.F (φ j)) (Icc (-1) 0) h := by
  obtain ⟨φ,N,q,h,hφ,_,he,conn,hf,cm,D,along⟩ := S.compact hd hμ
  obtain ⟨m,hm⟩ := eventually_atTop.1 ((S.small.comp hφ.tendsto_atTop).eventually
    (ge_mem_nhds (show (0:ℝ) < 1/4 by norm_num)))
  have hs : StrictMono (fun i : ℕ => i+m) := fun _ _ h => Nat.add_lt_add_right h _
  letI := Support.SpacetimeExtraction.boundaryless he
  refine ⟨_,N,q,h,select D hs,hφ.comp hs,fun i => hm (i+m) (Nat.le_add_left _ _),he,
    conn,ModelWithCorners.Boundaryless.boundary_eq_empty,hf,cm,?_,?_,selectFlow D hs along⟩
  · intro t ht y
    apply le_of_tendsto (Curvature.normAlong he (along.2.1 t ht) y)
    filter_upwards [hφ.tendsto_atTop.eventually S.slabs] with j hj
    exact hj.2.2 t (Icc_subset_Icc_left (by norm_num) ht) _
  · have ht := Curvature.normAlong he (along.2.1 0 (by norm_num)) q
    apply tendsto_nhds_unique ht
    apply tendsto_const_nhds.congr'
    filter_upwards [D.pointedEmbedding] with j hj
    rw [hj.2.2.1,S.unit]

end Samples

namespace KernelJets
open Support.RicciLimitEquation TensorCalculus Curvature
variable {N : Manifold} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Set ℝ} {t : ℝ} {S : Set E} {z : E}

theorem first {F : ℕ → E → ℝ} {f : E → ℝ} (hl : smoothLimitOn S F f)
    (hd : UniqueDiffWithinAt ℝ S z) (hz : z ∈ S) (v : E) :
    Tendsto (fun i => fderivWithin ℝ (F i) S z v) atTop (𝓝 (fderivWithin ℝ f S z v)) := by
  have h := ((hl.2 {z} isCompact_singleton (singleton_subset_iff.mpr hz)).2 1).tendsto_at
    (mem_singleton z)
  have he := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => E) ℝ
    (fun _ => v)).continuous.tendsto _).comp h
  simpa only [Function.comp_def, ContinuousMultilinearMap.apply_apply,
    iteratedFDerivWithin_one_apply hd] using he

theorem timeLimit {F : ℕ → E × ℝ → ℝ} {f : E × ℝ → ℝ}
    {r : ℕ → ℝ} {s : ℝ} (hl : smoothLimitOn (S ×ˢ I) F f)
    (hs : UniqueDiffOn ℝ S) (hz : z ∈ S) (hi : UniqueDiffOn ℝ I) (ht : t ∈ I)
    (hF : ∀ i, HasDerivWithinAt (fun u => F i (z,u)) (r i) I t)
    (hf : HasDerivWithinAt (fun u => f (z,u)) s I t) : Tendsto r atTop (𝓝 s) := by
  have hp : (z,t) ∈ S ×ˢ I := ⟨hz,ht⟩
  have e (g : E × ℝ → ℝ) (hg : ContDiffWithinAt ℝ ∞ g (S ×ˢ I) (z,t))
      {a : ℝ} (ha : HasDerivWithinAt (fun u => g (z,u)) a I t) :
      fderivWithin ℝ g (S ×ˢ I) (z,t) (0,1) = a := by
    have h := (hg.differentiableWithinAt (by simp)).hasFDerivWithinAt.comp_hasDerivWithinAt t
      (((hasDerivAt_const t z).prodMk (hasDerivAt_id' t)).hasDerivWithinAt (s := I))
      (fun _ hu => ⟨hz,hu⟩)
    exact (h.derivWithin (hi _ ht)).symm.trans (ha.derivWithin (hi _ ht))
  rw [← e _ (hl.1 _ hp) hf]
  apply (first hl ((hs.prod hi) _ hp) hp (0,1)).congr'
  filter_upwards [(hl.2 _ isCompact_singleton (singleton_subset_iff.mpr hp)).1] with i h
  exact e _ (h _ (mem_singleton _)) (hF i)

def vec (f : M → N) (y : M) (i : Fin M.dim) :=
  mfderiv M.model N.model f y (basis y i)

lemma mat {f : M → N} (g : RiemannianMetric N) (y : M) (i j : Fin M.dim) :
    valueMatrix y (pulledCoefficient f g y) i j = g.g (f y) (vec f y i) (vec f y j) := by
  simp only [valueMatrix, Matrix.of_apply, pulledCoefficient]
  rw [extChartAt_to_inv (I := M.model) y]
  simp only [chartFrame,Transport.Native.extend_self,vec]

lemma baseMat (g : RiemannianMetric M) (y : M) :
    valueMatrix y (coefficient g y) = gram g y (basis y) := by
  ext i j
  simp only [valueMatrix,Matrix.of_apply,coefficient]
  rw [extChartAt_to_inv (I := M.model) y]
  simp only [chartFrame,Transport.Native.extend_self]
  rfl

lemma dcoord {f : M → N} {y : M} (hf : MDifferentiableAt M.model N.model f y)
    {u : N → ℝ} (hu : ScalarOn N univ u)
    {F : Model M × ℝ → ℝ} (hF : ContDiffWithinAt ℝ ∞ F
      ((extChartAt M.model y).target ×ˢ I) (extChartAt M.model y y,t))
    (ht : t ∈ I) (eq : ∀ z, F (z,t) = u (f ((extChartAt M.model y).symm z)))
    (i : Fin M.dim) :
    fderivWithin ℝ F ((extChartAt M.model y).target ×ˢ I) (extChartAt M.model y y,t)
      (Pi.basisFun ℝ (Fin M.dim) i,0) = d u (f y) (vec f y i) := by
  let e := extChartAt M.model y
  have hh := (hF.differentiableWithinAt (by simp)).hasFDerivWithinAt.comp (f := fun z => (z,t)) (t := e.target ×ˢ I) (e y)
    (((hasFDerivAt_id (𝕜 := ℝ) (e y)).prodMk (hasFDerivAt_const t (e y))).hasFDerivWithinAt
      (s := e.target)) (fun _ hz => ⟨hz,ht⟩)
  have h := hh.hasMFDerivWithinAt.comp y
    ((mdifferentiableAt_extChartAt (I := M.model) (x := y) (mem_chart_source _ y)).hasMFDerivAt.hasMFDerivWithinAt
      (s := e.source)) (fun _ hz => e.map_source hz)
  have he : u ∘ f =ᶠ[𝓝 y] (fun z => F (z,t)) ∘ e := by
    filter_upwards [extChartAt_source_mem_nhds (I := M.model) y] with p hp
    simp only [Function.comp_apply,eq]
    rw [show (extChartAt M.model y).symm (e p) = p from e.left_inv hp]
  have hm := ((h.hasMFDerivAt (extChartAt_source_mem_nhds y)).congr_of_eventuallyEq he).mfderiv
  rw [mfderiv_comp y ((hu.contMDiffAt (univ_mem (f := 𝓝 (f y)))).mdifferentiableAt (by simp)) hf] at hm
  have hb : mfderiv M.model 𝓘(ℝ, Model M) e y (basis y i) = Pi.basisFun ℝ _ i :=
    coord_basis (x := y) i
  have hme := DFunLike.congr_fun hm (basis y i)
  simp only [ContinuousLinearMap.comp_apply,hb] at hme
  rw [← hb]
  exact hme.symm

variable {p : M} {q : ℕ → N} {C : Comparison (A := fun _ => N) p q}
    {F : ℕ → ℝ → RiemannianMetric N} {h : ℝ → RiemannianMetric M}
    {u : ℕ → ℝ → N → ℝ} {k : ℝ → M → ℝ}

lemma trace_limit (hc : sliceAlong C (fun i => F i t) (h t)) (y : M)
    (B : ∀ i : ℕ, Tangent N (C.map i y) → Tangent N (C.map i y) → ℝ)
    (b : Tangent M y → Tangent M y → ℝ)
    (hb : ∀ i, Bilin (C.map i y) (B i))
    (hl : ∀ j l, Tendsto (fun i => B i (vec (C.map i) y j) (vec (C.map i) y l))
      atTop (𝓝 (b (basis y j) (basis y l)))) :
    Tendsto (fun i => traceMetric (F i t) (C.map i y) (B i)) atTop
      (𝓝 (traceMetric (h t) y b)) := by
  let c := fun i => pulledCoefficient (C.map i) (F i t) y
  have hu : (valueMatrix y (coefficient (h t) y)).det ≠ 0 := by
    rw [baseMat]
    exact (Transport.Native.gramPositive (h t) _ _).det_pos.ne'
  have hd := matrix_limit (C := c) (hc y) hu
  rw [baseMat] at hd
  apply (tr_limit (B := fun i j l => B i (vec (C.map i) y j) (vec (C.map i) y l))
    (b := fun j l => b (basis y j) (basis y l)) hd hl).congr'
  filter_upwards [C.pointedEmbedding,C.exhausts {y} isCompact_singleton] with i hi hy
  obtain ⟨e,he⟩ := pushedBasis y hi.1 (hi.2.2.2.2.1 _ (hy (mem_singleton y)))
  have ee : vec (C.map i) y = e := by
    funext j
    rw [he]
    unfold push Transport.pushed coordField
    rw [Transport.Native.extend_self]
    rfl
  rw [changeFrame _ hi.1 e _ (hb i),ee]
  exact congrArg (fun A => tr (A : Matrix (Fin M.dim) (Fin M.dim) ℝ)⁻¹
    (fun j l => B i (e j) (e l))) (matrixEq y (F i t) e he)

local notation "J" => Icc (-1 : ℝ) 0
local notation "P" => Ico (-1 : ℝ) 0

lemma scalar_limit (along : flowAlong C (fun _ => J) F J h)
    (hF : ∀ i, IsFlow (F i) J) (hh : IsFlow h J) (ht : t ∈ J) (y : M) :
    Tendsto (fun i => scalar (F i t) (C.map i y)) atTop (𝓝 (scalar (h t) y)) := by
  refine trace_limit (along.2.1 t ht) y (fun i => ricci (F i t) (C.map i y))
    (ricci (h t) y) (fun i => ⟨ricciForm (F i t) _,fun _ _ => rfl⟩) ?_
  intro j l
  have nt : (J).Nontrivial := ⟨-1,by norm_num,0,by norm_num,by norm_num⟩
  have e := timeLimit (along.2.2 nt y j l) (uniqueDiffOn_extChartAt_target y)
    (mem_extChartAt_target y) (uniqueDiffOn_Icc (by norm_num)) ht
    (r := fun i => -2 * ricci (F i t) (C.map i y) (vec (C.map i) y j) (vec (C.map i) y l))
    (s := -2 * ricci (h t) y (basis y j) (basis y l))
    (fun i => by
      simp only [pulledCoefficient]
      rw [extChartAt_to_inv (I := M.model) y]
      simp only [chartFrame,Transport.Native.extend_self]
      exact (hF i).2 t ht (C.map i y) (vec (C.map i) y j) (vec (C.map i) y l))
    (by
      simp only [coefficient]
      rw [extChartAt_to_inv (I := M.model) y]
      simp only [chartFrame,Transport.Native.extend_self]
      exact hh.2 t ht y (basis y j) (basis y l))
  simpa only [mul_div_cancel_left₀ _ (show (-2:ℝ) ≠ 0 by norm_num), Function.comp_def]
    using e.div_const (-2)

def follows (C : Comparison (A := fun _ => N) p q) (u : ℕ → ℝ → N → ℝ) (k : ℝ → M → ℝ) :=
  ∀ y : M, let e := extChartAt M.model y
    smoothLimitOn (e.target ×ˢ P)
      (fun i z => u i z.2 (C.map i (e.symm z.1))) (fun z => k z.2 (e.symm z.1))

lemma spatial_limit (hl : follows C u k)
    (hu : ∀ i, ScalarOn N univ (u i t)) (hk : ScalarOn M univ (k t))
    (ht : t ∈ P) (y : M) (j : Fin M.dim) :
    Tendsto (fun i => d (u i t) (C.map i y) (vec (C.map i) y j)) atTop
      (𝓝 (d (k t) y (basis y j))) := by
  let e := extChartAt M.model y
  have hp : (e y,t) ∈ e.target ×ˢ P := ⟨mem_extChartAt_target y,ht⟩
  have hd := ((uniqueDiffOn_extChartAt_target (I := M.model) y).prod (uniqueDiffOn_Ico _ _)) _ hp
  have h := first (hl y) hd hp (Pi.basisFun ℝ _ j,0)
  have h₀ := dcoord (y := y) (f := id) mdifferentiableAt_id hk
    ((hl y).1 _ hp) ht (fun _ => rfl) j
  have hv : vec (M := M) (N := M) id y j = basis y j := by
    unfold vec
    rw [mfderiv_id]
    rfl
  rw [hv,id_eq] at h₀
  rw [← h₀]
  apply h.congr'
  filter_upwards [C.pointedEmbedding,C.exhausts {y} isCompact_singleton,
    ((hl y).2 _ isCompact_singleton (singleton_subset_iff.mpr hp)).1] with i hi hy hdiff
  have hm := (hi.2.2.2.1.contMDiffAt ((C.opened i).mem_nhds (hy (mem_singleton y)))).mdifferentiableAt
    (by simp)
  exact dcoord hm (hu i) (hdiff _ (mem_singleton _)) ht (fun _ => rfl) j

def speed (g : RiemannianMetric M) (u : M → ℝ) (y : M) :=
  -laplacian g u y + scalar g y * u y

lemma speed_limit (hl : follows C u k)
    (hu : ∀ i, ConjugateHeat (F i) P (u i)) (hk : ConjugateHeat h P k)
    (ht : t ∈ P) (y : M) :
    Tendsto (fun i => speed (F i t) (u i t) (C.map i y)) atTop (𝓝 (speed (h t) (k t) y)) := by
  apply timeLimit (hl y) (uniqueDiffOn_extChartAt_target y)
    (mem_extChartAt_target y) (uniqueDiffOn_Ico _ _) ht
  · intro i
    dsimp only
    rw [extChartAt_to_inv (I := M.model) y]
    exact (hu i).2 t ht _
  · dsimp only
    rw [extChartAt_to_inv (I := M.model) y]
    exact hk.2 t ht _

lemma grad_limit (hc : sliceAlong C (fun i => F i t) (h t)) (hl : follows C u k)
    (hu : ∀ i, ScalarOn N univ (u i t)) (hk : ScalarOn M univ (k t))
    (ht : t ∈ P) (y : M) :
    Tendsto (fun i => gradSq (F i t) (u i t) (C.map i y)) atTop
      (𝓝 (gradSq (h t) (k t) y)) := by
  simp_rw [← HeatIdentity.trD]
  refine trace_limit hc y _ _ ?_ ?_
  · intro i
    let l := (mfderiv N.model 𝓘(ℝ,ℝ) (u i t) (C.map i y)).toLinearMap
    exact rankOne l l
  · intro i j
    exact (spatial_limit hl hu hk ht y i).mul (spatial_limit hl hu hk ht y j)

def expression (n : ℕ) (τ U R G S : ℝ) :=
  (τ * (2*S + G/U - R*U)) + (-Real.log U - (n:ℝ)/2 * Real.log (4*Real.pi*τ) - n)*U

lemma formula (g : RiemannianMetric M) (y : M) (u : M → ℝ) (ht : 0 < τ)
    (hu : ScalarOn M univ u) (hp : ∀ z, 0 < u z) :
    defect g τ (potential τ u) y =
      expression M.dim τ (u y) (scalar g y) (gradSq g u y) (speed g u y) := by
  let f := potential τ u
  have hf : ScalarOn M univ f := by
    have logu : ScalarOn M univ (fun z => Real.log (u z)) := fun z hz =>
      (contMDiffAt_iff_contDiffAt.mpr (Real.contDiffAt_log.mpr (hp z).ne')).comp_contMDiffWithinAt z (hu z hz)
    exact logu.neg.sub contMDiffOn_const
  have eq : density τ f = u := Support.RicciFlow.density_potential ht hp
  have hu' : ScalarOn M univ (density τ f) := eq.symm ▸ hu
  have lap := HeatIdentity.lapDen g y hf τ hu'
  rw [eq] at lap
  have grad : gradSq g u y = (u y)^2 * gradSq g f y := by
    have e : Geometry.gradient g u y = (-u y) • Geometry.gradient g f y := by
      apply Transport.Native.metric_ext g y
      intro i
      rw [map_smul,smul_eq_mul,HeatIdentity.dual,HeatIdentity.dual]
      simpa only [eq] using HeatIdentity.dDen y hf τ (basis y i)
    unfold gradSq
    simp only [e,map_smul,LinearMap.smul_apply,smul_eq_mul]
    ring
  change defect g τ f y = _
  unfold defect expression speed
  rw [eq,lap,grad]
  have e : -Real.log (u y) - (M.dim:ℝ)/2 * Real.log (4*Real.pi*τ) = f y := rfl
  rw [e]
  have := hp y
  field_simp
  ring

theorem defect_limit (along : flowAlong C (fun _ => J) F J h)
    (hF : ∀ i, IsFlow (F i) J) (hh : IsFlow h J)
    (hl : follows C u k) (hu : ∀ i, ConjugateHeat (F i) P (u i))
    (hk : ConjugateHeat h P k) (ht : t ∈ P) (hu' : ∀ i z, 0 < u i t z)
    (hk' : ∀ z, 0 < k t z) (y : M) :
    Tendsto (fun i => DefectSign.D (F i) 0 (u i) t (C.map i y)) atTop
      (𝓝 (DefectSign.D h 0 k t y)) := by
  have hv : Tendsto (fun i => u i t (C.map i y)) atTop (𝓝 (k t y)) := by
    have hv := PointedKernel.value_limit (hl y) (z := (extChartAt M.model y y,t))
      ⟨mem_extChartAt_target y,ht⟩
    dsimp only at hv
    rw [extChartAt_to_inv (I := M.model) y] at hv
    exact hv
  have hT := Ico_subset_Icc_self ht
  have su (i) := KernelDuality.slice (hu i).1 ht
  have sk := KernelDuality.slice hk.1 ht
  have hG := grad_limit (along.2.1 t hT) hl su sk ht y
  have hS := speed_limit hl hu hk ht y
  have hR := scalar_limit along hF hh hT y
  have hdim := C.pointedEmbedding.exists.choose_spec.1
  unfold DefectSign.D DefectSign.pot
  simp_rw [formula _ _ _ (sub_pos.mpr ht.2) sk hk']
  have hsub (i) := formula (F i t) (C.map i y) (u i t) (sub_pos.mpr ht.2) (su i) (hu' i)
  simp_rw [hsub,hdim]
  unfold expression
  exact (((((hS.const_mul 2).add (hG.div hv (hk' y).ne')).sub
    (hR.mul hv)).const_mul (0-t))).add
      ((((hv.log (hk' y).ne').neg.sub_const _).sub_const _).mul hv)

theorem sign_limit [ConnectedSpace M] (hn : M.model.boundary M = ∅)
    {V : ∀ t, Volume (h t)} (hk : PointedKernel.MinimalKernel V (-1) 0 p k)
    (along : flowAlong C (fun _ => J) F J h)
    (hm : Closed N) (hc : ConnectedSpace N)
    (hF : ∀ i, IsFlow (F i) J) (hh : IsFlow h J)
    (hl : follows C u k) {U : ∀ i t, Volume (F i t)}
    (hu : ∀ i, KernelCompact.Kernel (U i) (-1) 0 (q i) (u i)) :
    ∀ t ∈ P, ∀ y, DefectSign.D h 0 k t y ≤ 0 := by
  intro t ht y
  have hpos := (limit_equation hn hh hk).1 t ht
  have hf : ConjugateHeat h P k :=
    ⟨hk.fundamental.1,fun s hs z => hk.fundamental.2.1 s hs z trivial⟩
  have hu' (i) := (KernelComparison.normalized hm hc _ _ _ (by norm_num) (hF i) (U i)
    (u i) (hu i).1 (hu i).2.1 t ht).2.1
  apply le_of_tendsto (defect_limit along hF hh hl (fun i => (hu i).1) hf ht hu' hpos y)
  exact Eventually.of_forall fun i =>
    (kernelDefectSign hm hc _ _ _ (by norm_num) (hF i) (U i) (q i) (u i) (hu i) t ht).2 _
end KernelJets

namespace Drift
open TensorCalculus Support.SpatialTimeDerivative
open private solutionSmooth chartDet from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ConnectionTimeDerivative

variable {g : ℝ → RiemannianMetric M} {f : ℝ → M → ℝ}

lemma coord (hg : IsFlow g (Icc (-1) 0)) (hf : KernelDuality.Joint (Ico (-1) 0) f)
    (x : M) (i : Fin M.dim) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ,ℝ) ∞
      (fun p : ℝ × M => coframe x i p.2 (Geometry.gradient (g p.1) (f p.1) p.2))
      (Ico (-1 : ℝ) 0 ×ˢ (extChartAt M.model x).source) := by
  let X := coordField x
  let A := fun p : ℝ × M => Matrix.of fun i j => (g p.1).g p.2 (X i p.2) (X j p.2)
  let v := fun (p : ℝ × M) j => coframe x j p.2 (Geometry.gradient (g p.1) (f p.1) p.2)
  let b := fun (p : ℝ × M) j => d (f p.1) p.2 (X j p.2)
  have ho := isOpen_extChartAt_source (I := M.model) x
  have he (j) : VectorFieldOn M (extChartAt M.model x).source (X j) :=
    Transport.Native.extend_smooth x _
  refine solutionSmooth A b v (fun j k => (hg.1 _ ho _ _ (he j) (he k)).mono
    (prod_mono Ico_subset_Icc_self Subset.rfl)) ?_ (fun p hp => chartDet _ _ _ hp.2) ?_ i
  · exact fun j => spatialSmooth (F := f) ho (convex_Ico _ _)
      (hf.mono (prod_mono Subset.rfl (subset_univ _))) (he j)
  · intro p hp
    funext j
    unfold b
    rw [← HeatIdentity.dual (g p.1)]
    conv_rhs => rw [← coframe_span hp.2 (Geometry.gradient (g p.1) (f p.1) p.2)]
    simp [A,v,X,Matrix.mulVec,dotProduct,mul_comm]

lemma regular (hg : IsFlow g (Icc (-1) 0)) (hf : KernelDuality.Joint (Ico (-1) 0) f)
    (a b : ℝ) (ha : -1 < a) (_ : a < b) (hb : b < 0) :
    Pullback.SmoothFieldOnStrip (Icc a b) (SolitonFlow.drift g f) := by
  intro z hz
  refine ⟨fun p => ⟨p.2,SolitonFlow.drift g f p.1 p.2⟩,?_,Eventually.of_forall fun _ => rfl⟩
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
    (Ioo_mem_nhds (ha.trans_le hz.1.1) (hz.1.2.trans_lt hb))] with p hp
  have ht : p.1 ∈ Ioo (-1 : ℝ) 0 := hp
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨contMDiffAt_snd,?_⟩
  apply contMDiffAt_pi_module_iff.mpr
  intro i
  have H := (coord hg hf p.2 i).contMDiffAt
    (prod_mem_nhds (Ico_mem_nhds ht.1 ht.2) (extChartAt_source_mem_nhds p.2))
  apply H.neg.congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
    (extChartAt_source_mem_nhds (I := M.model) p.2)] with w hw
  change w.2 ∈ (extChartAt M.model p.2).source at hw
  rw [extChartAt_source] at hw
  let e := trivializationAt (Model M) (TangentSpace M.model) p.2
  have he : w.2 ∈ e.baseSet := by
    unfold e
    rw [TangentBundle.trivializationAt_baseSet]
    exact hw
  change (e ⟨w.2,-Geometry.gradient (g w.1) (f w.1) w.2⟩).2 i = _
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ he,
    TangentBundle.continuousLinearMapAt_trivializationAt (show w.2 ∈ (chartAt _ p.2).source from hw)]
  exact map_neg (coframe p.2 i w.2) _


lemma positive (m : RiemannianMetric M) (x : M) (v : Tangent M x) : 0 ≤ m.g x v v := by
  by_cases hv : v = 0
  · simp [hv]
  exact (m.positive x v hv).le

lemma schwarz (m : RiemannianMetric M) (x : M) (v w : Tangent M x) :
    |m.g x v w| ≤ Real.sqrt (m.g x v v) * Real.sqrt (m.g x w w) := by
  by_cases hv : v = 0
  · simp [hv]
  have h := positive m x (m.g x v v • w - m.g x v w • v)
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    m.symm x w v] at h
  rw [← Real.sqrt_mul (positive m x v),← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_of_mul_le_mul_left (by nlinarith only [h]) (m.positive x v hv))

lemma comparison {C : ℝ} (hg : IsFlow g (Icc (-1) 0))
    (hb : ∀ t ∈ Icc (-1 : ℝ) 0, ∀ x, rmNorm (g t) x ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ t ∈ Icc (-1 : ℝ) 0, ∀ s ∈ Icc (-1 : ℝ) 0, ∀ x v,
      Real.sqrt ((g t).g x v v) ≤ B * Real.sqrt ((g s).g x v v) := by
  have h : DistanceCutoff.StripBound g (Icc (-1) 0) := fun _ hs _ =>
    ⟨C, fun t ht => hb t (hs ht)⟩
  obtain ⟨A,ha,rate⟩ := DistanceCutoff.rate_of_strip h _ Subset.rfl isCompact_Icc
  refine ⟨Real.sqrt (Real.exp A),by positivity,?_⟩
  intro t ht s hs x v
  by_cases hv : v = 0
  · simp [hv]
  let w := fun r => (g r).g x v v
  have wp (r) : 0 < w r := (g r).positive x v hv
  have hd (r) (hr : r ∈ Icc (-1 : ℝ) 0) := (hg.2 r hr x v v).log (wp r).ne'
  have hlim (r) (hr : r ∈ Icc (-1 : ℝ) 0) : ‖-2 * ricci (g r) x v v / w r‖ ≤ A := by
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (wp r),div_le_iff₀ (wp r)]
    exact rate r hr x v
  have hst : ‖t-s‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [ht.1,ht.2,hs.1,hs.2]
  have hr := ((convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hd hlim hs ht).trans
    (mul_le_of_le_one_right ha hst)
  change ‖Real.log (w t) - Real.log (w s)‖ ≤ A at hr
  rw [Real.norm_eq_abs] at hr
  have H := Real.exp_le_exp.mpr (sub_le_iff_le_add.mp (le_trans (le_abs_self _) hr))
  rw [Real.exp_add,Real.exp_log (wp t),Real.exp_log (wp s)] at H
  rw [← Real.sqrt_mul (Real.exp_pos A).le]
  exact Real.sqrt_le_sqrt H

lemma sqrt_lip (m : RiemannianMetric M) (u : M → ℝ) (hu : ScalarOn M univ u)
    (hp : ∀ x, 0 < u x) {L : ℝ} (hl : 0 < L)
    (bound : ∀ x v, |d u x v| ≤ L * Real.sqrt (m.g x v v) * Real.sqrt (u x))
    (o x : M) (hx : distance m o x ≠ ⊤) :
    Real.sqrt (u x) ≤ Real.sqrt (u o) + L * (distance m o x).toReal := by
  have h : ENNReal.ofReal (Real.sqrt (u x) - Real.sqrt (u o)) ≤
      ENNReal.ofReal L * distance m o x := by
    unfold distance
    simp only [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr hl).ne' ENNReal.ofReal_ne_top]
    refine le_iInf fun c => le_iInf fun hc => le_iInf fun ho => le_iInf fun he => ?_
    let r := fun s => Real.sqrt (u (c s))
    have hr : ContDiffOn ℝ 1 r (Icc 0 1) :=
      ((hu.of_le (by simp)).comp hc (fun _ _ => trivial)).contDiffOn.sqrt
        (fun s _ => (hp (c s)).ne')
    have hle := enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hr zero_le_one
    have hstart : ENNReal.ofReal (Real.sqrt (u x) - Real.sqrt (u o)) ≤ ‖r 1 - r 0‖ₑ := by
      rw [← ofReal_norm,Real.norm_eq_abs]
      unfold r
      rw [he,ho]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    refine hstart.trans (hle.trans ?_)
    unfold Geometry.length
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [self_mem_ae_restrict measurableSet_Icc] with s hs
    have hd := uniqueDiffOn_Icc zero_lt_one s hs
    have H := SolitonFlow.scalar_path hd ((hc s hs).mdifferentiableWithinAt one_ne_zero)
      (HeatIdentity.diff (c s) hu)
    change ‖derivWithin r (Icc 0 1) s‖ₑ ≤ ENNReal.ofReal L *
      ENNReal.ofReal (Real.sqrt (m.g (c s) (velocity c (Icc 0 1) s) (velocity c (Icc 0 1) s)))
    rw [← ofReal_norm,Real.norm_eq_abs,
      show derivWithin r (Icc 0 1) s = _ from (H.sqrt (hp (c s)).ne').derivWithin hd,
      ← ENNReal.ofReal_mul hl.le]
    apply ENNReal.ofReal_le_ofReal
    have hp' := Real.sqrt_pos.mpr (hp (c s))
    rw [abs_div,abs_of_pos (show 0 < 2 * Real.sqrt (u (c s)) by positivity),div_le_iff₀ (by positivity)]
    exact (bound _ _).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx) h
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hl.le] at hr
  rw [ENNReal.toReal_ofReal'] at hr
  linarith [le_max_left (Real.sqrt (u x) - Real.sqrt (u o)) 0]


open DefectSign MetricVariation

lemma identity {g : ℝ → RiemannianMetric M} {k : ℝ → M → ℝ}
    {t : ℝ} (ht : t < 0) (x : M)
    (hz : D g 0 k t x = 0) (hs : errorTensor g k t x = fun _ _ => 0) :
    (0-t) * (gradSq (g t) (pot 0 k t) x + scalar (g t) x) = pot 0 k t x := by
  let f := pot 0 k t
  have hp := sub_pos.mpr ht
  have e : (fun u v => ricci (g t) x u v + hess (g t) f x u v) =
      (fun u v => (2 * (0-t))⁻¹ * (g t).g x u v) := by
    funext u v
    rw [← div_eq_inv_mul]
    exact sub_eq_zero.mp (congrFun (congrFun hs u) v)
  have trace := congrArg (traceMetric (g t) x) e
  rw [HeatIdentity.trAdd,MetricVariation.trace_scale,HeatIdentity.trDim] at trace
  change scalar (g t) x + laplacian (g t) f x = _ at trace
  have ez := (mul_eq_zero.mp hz).resolve_right (HeatIdentity.pos x f hp).ne'
  change (0-t)*(2*laplacian (g t) f x - gradSq (g t) f x + scalar (g t) x) +
    f x - M.dim = 0 at ez
  field_simp at trace
  change (0-t) * (gradSq (g t) f x + scalar (g t) x) = f x
  linarith

lemma drift_bound (m : RiemannianMetric M) (u : M → ℝ)
    {τ K L : ℝ} (ht : 0 < τ) (h₁ : τ ≤ 1) (hK : 0 ≤ K) (hl : 1 ≤ τ * L^2)
    (hr : ∀ x, -K ≤ scalar m x) (he : ∀ x, τ * (gradSq m u x + scalar m x) = u x)
    (x : M) :
    0 < u x + (K+1) ∧ Real.sqrt (gradSq m u x) ≤ Real.sqrt (L^2) * Real.sqrt (u x + (K+1)) := by
  have h : τ * gradSq m u x < u x + (K+1) := by
    nlinarith only [he x,mul_le_mul_of_nonneg_left (hr x) ht.le,mul_le_mul_of_nonneg_right h₁ hK]
  have hp : 0 < u x + (K+1) := (mul_nonneg ht.le (positive m x _)).trans_lt h
  refine ⟨hp,?_⟩
  rw [← Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  apply le_of_mul_le_mul_left _ ht
  rw [← mul_assoc]
  exact h.le.trans (le_mul_of_one_le_left hp.le hl)


lemma growth {k : ℝ → M → ℝ} {C : ℝ} (hg : IsFlow g (Icc (-1) 0))
    (hf : KernelDuality.Joint (Ico (-1) 0) (pot 0 k))
    (hb : ∀ t ∈ Icc (-1 : ℝ) 0, ∀ y, rmNorm (g t) y ≤ C)
    (hc : completeMetric (g 0))
    (a b : ℝ) (ha : -1 < a) (_ : a < b) (hbt : b < 0)
    (hz : ∀ t ∈ Icc a b, ∀ z, D g 0 k t z = 0)
    (hs : ∀ t ∈ Icc a b, ∀ z, errorTensor g k t z = fun _ _ => 0) :
    ∃ m : RiemannianMetric M, Pullback.CompleteMetric m ∧
      Pullback.LinearGrowth m (Icc a b) (SolitonFlow.drift g (pot 0 k)) := by
  refine ⟨g 0,?_,?_⟩
  · intro c h
    obtain ⟨x,hx⟩ := hc c h
    letI := PointedKernel.LengthBridge.emetric (g 0)
    exact ⟨x,EMetric.tendsto_nhds.mpr hx⟩
  intro o
  let f := pot 0 k
  let K := |C| * M.dim
  let L := Real.sqrt (0-b)⁻¹
  have hK : 0 ≤ K := by unfold K; positivity
  have hpos := sub_pos.mpr hbt
  have hL : 0 < L := Real.sqrt_pos.mpr (inv_pos.mpr hpos)
  have sub : Icc a b ⊆ Ico (-1 : ℝ) 0 :=
    fun _ ht => ⟨ha.le.trans ht.1,ht.2.trans_lt hbt⟩
  have sub' := sub.trans Ico_subset_Icc_self
  obtain ⟨B,hB,comp⟩ := comparison hg hb
  have hcont : ContinuousOn (fun t => Real.sqrt (f t o + (K+1))) (Icc a b) :=
    ((hf.continuousOn.comp (f := fun s => (s,o)) (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => ⟨sub ht,trivial⟩)).add continuousOn_const).sqrt
  obtain ⟨R,hR⟩ := (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  refine ⟨B*L*(|R|+B*L),by positivity,?_⟩
  intro t ht x hx
  have tr := sub' ht
  have hτ := sub_pos.mpr (sub ht).2
  have hscale : 1 ≤ (0-t)*L^2 := by
    unfold L
    rw [Real.sq_sqrt (by positivity), ← div_eq_mul_inv, le_div_iff₀ hpos,one_mul]
    exact sub_le_sub_left ht.2 _
  have hcurv (z : M) : -K ≤ scalar (g t) z := by
    have hh : |scalar (g t) z| ≤ K := (VolumeLower.scalar_abs_le (g t) z).trans
      (mul_le_mul_of_nonneg_right ((hb t tr z).trans (le_abs_self C)) (by positivity))
    exact (abs_le.mp hh).1
  have db := drift_bound (g t) (f t) hτ (by linarith [tr.1]) hK hscale hcurv
    (fun y => identity (sub ht).2 y (hz t ht y) (hs t ht y))
  simp only [Real.sqrt_sq hL.le] at db
  let u := fun y => f t y + (K+1)
  have sf : ScalarOn M univ (f t) := KernelDuality.slice hf (sub ht)
  have lip (y : M) (v : Tangent M y) :
      |d u y v| ≤ B*L * Real.sqrt ((g 0).g y v v) * Real.sqrt (u y) := by
    unfold u
    rw [d_add (HeatIdentity.diff y sf) mdifferentiableAt_const,HeatIdentity.dc,add_zero,
      ← HeatIdentity.dual (g t)]
    refine (schwarz _ _ _ _).trans ?_
    have h₁ := comp t tr 0 (by norm_num) y v
    have h₂ := (db y).2
    refine (mul_le_mul h₁ h₂ (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
    ring
  have hl := sqrt_lip (g 0) u (sf.add contMDiffOn_const) (fun z => (db z).1) (mul_pos hB hL) lip o x hx
  have ho : Real.sqrt (u o) ≤ |R| := (hR (mem_image_of_mem _ ht)).trans (le_abs_self R)
  have hgx := comp 0 (by norm_num) t tr x (Geometry.gradient (g t) (f t) x)
  simp only [SolitonFlow.drift,map_neg,LinearMap.neg_apply,neg_neg]
  refine hgx.trans ((mul_le_mul_of_nonneg_left (db x).2 hB.le).trans ?_)
  change B * (L * Real.sqrt (u x)) ≤ _
  rw [← mul_assoc, mul_assoc (B*L) (|R| + B*L)]
  apply mul_le_mul_of_nonneg_left _ (mul_pos hB hL).le
  exact hl.trans (by nlinarith only [ho, mul_nonneg (abs_nonneg R) (show 0 ≤ (distance (g 0) o x).toReal from ENNReal.toReal_nonneg),mul_pos hB hL])

theorem strict [ConnectedSpace M] {V : ∀ t, Volume (g t)} {k : ℝ → M → ℝ}
    {C : ℝ} (hn : M.model.boundary M = ∅) (hg : IsFlow g (Icc (-1) 0))
    (hk : PointedKernel.MinimalKernel V (-1) 0 q k)
    (sign : ∀ t ∈ Ico (-1 : ℝ) 0, ∀ y, D g 0 k t y ≤ 0)
    (hb : ∀ t ∈ Icc (-1 : ℝ) 0, ∀ y, rmNorm (g t) y ≤ C)
    (hc : completeMetric (g 0)) (hone : rmNorm (g 0) q = 1) :
    ∀ t ∈ Ico (-1 : ℝ) 0, ∀ y, D g 0 k t y < 0 := by
  have hf := (limit_equation hn hg hk).2.1
  exact negative_of_drift hn hg hk sign hb hone (regular hg hf) (growth hg hf hb hc)
end Drift

namespace Transfer
open TensorCalculus
variable {N : Manifold} {p : M} {q : ℕ → N} {C : Comparison (A := fun _ => N) p q}
  {G : ℕ → RiemannianMetric N}

lemma uniformSpeed (he : M.kind = .euclidean) (hc : sliceAlong C G g) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall (extChartAt M.model p p) r ⊆
      (extChartAt M.model p).target ∧
    ∀ᶠ i in atTop, ∀ z ∈ Metric.closedBall (extChartAt M.model p p) r,
      ∀ v : Model M, ‖v‖ < r →
        Real.sqrt (∑ j, ∑ l, v j * (v l * pulledCoefficient (C.map i) (G i) p j l z)) < 1/2 := by
  let e := extChartAt M.model p
  let a := e p
  obtain ⟨R,hR,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (Support.RicciLimitEquation.targetNhds he p)
  let K := Metric.closedBall a R
  let L := (atTop : Filter ℕ) ×ˢ 𝓝 (a,(0 : Model M))
  have tz : Tendsto (fun w : ℕ × Model M × Model M => w.2.1) L (𝓝 a) :=
    (continuous_fst.tendsto _).comp tendsto_snd
  have tv (j : Fin M.dim) : Tendsto (fun w : ℕ × Model M × Model M => w.2.2 j) L (𝓝 0) :=
    ((continuous_apply j).comp continuous_snd).continuousAt.tendsto.comp tendsto_snd
  have te (j l) : Tendsto (fun w : ℕ × Model M × Model M =>
      pulledCoefficient (C.map w.1) (G w.1) p j l w.2.1) L (𝓝 (coefficient g p j l a)) := by
    have h := hc p j l
    have ht := (h.1.continuousOn.continuousAt
      (Support.RicciLimitEquation.targetNhds he p)).tendsto.comp tz
    have un := KernelInterior.smoothLimit_values h (isCompact_closedBall a R) hsub
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [tz.eventually (Metric.closedBall_mem_nhds a hR),
      (show Tendsto Prod.fst L atTop from tendsto_fst).eventually
        (Metric.tendstoUniformlyOn_iff.mp un (ε/2) (half_pos hε)),
      (Metric.tendsto_nhds.mp ht (ε/2) (half_pos hε))] with w hw hi hj
    have h₁ := hi _ hw
    have h₂ : dist (coefficient g p j l w.2.1) (coefficient g p j l a) < ε/2 := hj
    refine (dist_triangle _ (coefficient g p j l w.2.1) _).trans_lt ?_
    exact (add_lt_add (by simpa only [dist_comm] using h₁ : dist (pulledCoefficient (C.map w.1) (G w.1) p j l w.2.1) (coefficient g p j l w.2.1) < ε/2) h₂).trans_eq (add_halves _)
  let S := fun w : ℕ × Model M × Model M =>
    ∑ j, ∑ l, w.2.2 j * (w.2.2 l * pulledCoefficient (C.map w.1) (G w.1) p j l w.2.1)
  have hs : Tendsto S L (𝓝 0) := by
    simpa only [zero_mul,Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ fun j _ => tendsto_finsetSum Finset.univ fun l _ =>
        (tv j).mul ((tv l).mul (te j l)))
  obtain ⟨I,hI,U,hU,hIU⟩ := mem_prod_iff.mp (hs.sqrt.eventually
    (gt_mem_nhds (show Real.sqrt 0 < 1/2 by norm_num)))
  obtain ⟨δ,hδ,hδU⟩ := Metric.mem_nhds_iff.mp hU
  let r := min R (δ/2)
  have hr : 0 < r := lt_min hR (half_pos hδ)
  refine ⟨r,hr,(Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hsub,?_⟩
  filter_upwards [hI] with i hi z hz v hv
  have hlt : r < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  apply hIU (show (i,z,v) ∈ I ×ˢ U from ⟨hi,hδU ?_⟩)
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,dist_zero_right]
  exact ⟨(Metric.mem_closedBall.mp hz).trans_lt hlt,hv.trans hlt⟩


lemma smallImage (he : M.kind = .euclidean) (hc : sliceAlong C G g) :
    ∃ U ∈ 𝓝 p, ∀ᶠ i in atTop, ∀ y ∈ U,
      distance (G i) (q i) (C.map i y) < ENNReal.ofReal 1 := by
  let e := extChartAt M.model p
  obtain ⟨r,hr,hs,hspeed⟩ := uniformSpeed he hc
  let K := Metric.closedBall (e p) r
  have hk := (isCompact_closedBall (e p) r).image_of_continuousOn
    ((continuousOn_extChartAt_symm p).mono hs)
  refine ⟨e.source ∩ e ⁻¹' Metric.ball (e p) r, inter_mem (extChartAt_source_mem_nhds p)
    ((continuousAt_extChartAt p).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)),?_⟩
  filter_upwards [hspeed,C.pointedEmbedding,C.exhausts _ hk] with i hi hmap hdom y hy
  let v := e y - e p
  have hv : ‖v‖ < r := by simpa only [v,← dist_eq_norm] using Metric.mem_ball.mp hy.2
  let l : ℝ → Model M := fun s => e p + s • v
  have hl : MapsTo l Geometry.unitInterval K := by
    intro t ht
    rw [Metric.mem_closedBall,dist_eq_norm,show l t - e p = t • v by simp [l],norm_smul,
      Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hv.le
  let c := e.symm ∘ l
  have hd : ContDiff ℝ 1 l := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hc' : ContMDiffOn 𝓘(ℝ,ℝ) M.model 1 c Geometry.unitInterval :=
    (contMDiffOn_extChartAt_symm p).comp hd.contMDiff.contMDiffOn (fun _ ht => hs (hl ht))
  have hm : MapsTo c Geometry.unitInterval (C.domain i) := fun t ht =>
    hdom (mem_image_of_mem _ (hl ht))
  have hγ : ContMDiffOn 𝓘(ℝ,ℝ) N.model 1 (C.map i ∘ c) Geometry.unitInterval := (hmap.2.2.2.1.of_le (by simp)).comp hc' hm
  have h0 : (C.map i ∘ c) 0 = q i := by
    simp [c,l,e.left_inv (show p ∈ e.source from mem_extChartAt_source p),hmap.2.2.1]
  have h1 : (C.map i ∘ c) 1 = C.map i y := by simp [c,l,v,e.left_inv hy.1]
  refine lt_of_le_of_lt (iInf_le_of_le (C.map i ∘ c) (iInf_le_of_le hγ (iInf_le_of_le h0
    (iInf_le_of_le h1 le_rfl)))) ?_
  refine lt_of_le_of_lt (b := ∫⁻ _ in Geometry.unitInterval, ENNReal.ofReal (1/2)) ?_ ?_
  · apply setLIntegral_mono' measurableSet_Icc
    intro t ht
    have hu := (uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn t ht
    have hct := (hc' t ht).mdifferentiableWithinAt one_ne_zero
    have hf := (hmap.2.2.2.1.contMDiffAt ((C.opened i).mem_nhds (hm ht))).mdifferentiableAt (by simp)
    have src : c t ∈ e.source := e.map_target (hs (hl ht))
    have hcomp : components p (c t) (velocity c Geometry.unitInterval t) = v := by
      have heq : EqOn (e ∘ c) l Geometry.unitInterval := fun s h => e.right_inv (hs (hl h))
      have hh := mfderiv_comp_mfderivWithin t
        (mdifferentiableAt_extChartAt (I := M.model) (x := p) (by simpa [e] using src)) hct hu
      erw [Filter.EventuallyEq.mfderivWithin_eq (Filter.eventuallyEq_of_mem self_mem_nhdsWithin (fun _ h => heq h))
        (heq ht),mfderivWithin_eq_mfderiv hu ((hd.contMDiff t).mdifferentiableAt one_ne_zero),
        mfderiv_eq_fderiv] at hh
      have dl : HasDerivAt l v t := by
        simpa [l] using (((hasDerivAt_id' t).smul_const v).const_add (e p))
      have hvv : fderiv ℝ l t 1 = v := by rw [dl.hasFDerivAt.fderiv]; simp
      exact (DFunLike.congr_fun hh (1:ℝ)).symm.trans hvv
    have vel : velocity c Geometry.unitInterval t =
        ∑ j, v j • chartFrame p (c t) j := by
      rw [← hcomp]
      exact (coframe_span src _).symm
    have sc := hi (l t) (hl ht) v hv
    apply ENNReal.ofReal_le_ofReal
    unfold velocity
    rw [mfderiv_comp_mfderivWithin t hf hct hu]
    change Real.sqrt ((G i).g (C.map i (c t))
      (mfderiv M.model N.model (C.map i) (c t) (velocity c Geometry.unitInterval t))
      (mfderiv M.model N.model (C.map i) (c t) (velocity c Geometry.unitInterval t))) ≤ _
    rw [vel]
    simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
      Finset.mul_sum]
    refine le_trans (le_of_eq ?_) sc.le
    apply congrArg Real.sqrt
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    exact congrArg (fun z => v j * (v k * z)) ((G i).symm _ _ _)
  · rw [setLIntegral_const]
    norm_num [Geometry.unitInterval,Real.volume_Icc,ENNReal.ofReal_lt_ofReal_iff]

open DirichletKernels DirichletKernels.AdjointLimit
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩

lemma integral_lower (hc : sliceAlong C G g) (he : M.kind = .euclidean)
    (hm : Closed N) (V : Volume g) (W : ∀ i, Volume (G i))
    {D : Set M} (hd : Domain D p) (u : ℕ → N → ℝ) (v : M → ℝ)
    (hcont : ∀ i, Continuous (u i)) (hn : ∀ i x, 0 ≤ u i x)
    (hl : ∀ y, Tendsto (fun i => u i (C.map i y)) atTop (𝓝 (v y)))
    (hv : Continuous v) (hp : 0 < v p) :
    ∃ β : ℝ, 0 < β ∧ ∀ᶠ i in atTop,
      β ≤ ∫ y in {y | distance (G i) (q i) y < ENNReal.ofReal 1}, u i y ∂(W i).measure.μ := by
  obtain ⟨U,hU,hsmall⟩ := smallImage he hc
  let B := fun i => {y | distance (G i) (q i) y < ENNReal.ofReal 1}
  let ε := v p / 2
  have hε : 0 < ε := half_pos hp
  let S := fun i => B i ∩ {y | ε ≤ u i y}
  have meas (i) : MeasurableSet (S i) :=
    (isOpen_lt (PointedKernel.LengthBridge.continuous (G i) (q i)) continuous_const).measurableSet.inter
      (isClosed_le continuous_const (hcont i)).measurableSet
  let E := fun n : ℕ => {y : M | y ∈ D ∧ ∀ i ≥ n, C.map i y ∈ S i}
  have cover : (⋃ n, E n) ∈ 𝓝 p := by
    filter_upwards [hU,hd.opened.mem_nhds hd.pole,
      hv.continuousAt.eventually (lt_mem_nhds (half_lt_self hp))] with y hy hd' hv'
    obtain ⟨n,h⟩ := eventually_atTop.mp (hsmall.and ((hl y).eventually (lt_mem_nhds hv')))
    exact mem_iUnion.mpr ⟨n,hd',fun i hi => ⟨(h i hi).1 y hy,(h i hi).2.le⟩⟩
  let μ := V.measure.μ
  letI : μ.IsOpenPosMeasure := Dirichlet.volume_positive V.measure
  obtain ⟨m,hpos⟩ : ∃ n, μ (E n) ≠ 0 := by
    by_contra! h
    exact (Measure.measure_pos_of_mem_nhds μ cover).ne' (measure_iUnion_null h)
  let c := ENNReal.ofReal (1-1/2) * μ (E m)
  have hbound : ∀ᶠ i in atTop, c ≤ (W i).measure.μ (S i) := by
    filter_upwards [eventually_ge_atTop m,eventual_maps C hd,
      measure_comparison C hd hc V W (show (0:ℝ) < 1/2 by norm_num) (by norm_num)] with i hi hmap h
    have am := (hmap.1.smooth.continuousOn.mono (subset_closure.trans hmap.2.1)).aemeasurable
      (μ := μ) hd.opened.measurableSet
    apply le_trans _ ((h.1 (S i)).trans (Measure.restrict_le_self _))
    rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply_of_aemeasurable am (meas i),
      Measure.restrict_apply' hd.opened.measurableSet]
    apply mul_le_mul_right
    apply measure_mono
    intro y hy
    exact ⟨hy.2 i hi,hy.1⟩
  have fin (i) := VolumeLower.finite_measure hm (W i)
  have hfin : c ≠ ⊤ := by
    obtain ⟨i,hi⟩ := hbound.exists
    letI := fin i
    exact (hi.trans_lt (measure_lt_top _ _)).ne
  refine ⟨c.toReal * ε,mul_pos (ENNReal.toReal_pos (mul_ne_zero
    (ENNReal.ofReal_pos.mpr (by norm_num : (0:ℝ) < 1-1/2)).ne' hpos) hfin) hε,?_⟩
  filter_upwards [hbound] with i hi
  letI := fin i
  have hint := KernelDuality.cint hm (W i) (hcont i)
  refine (mul_le_mul_of_nonneg_right (ENNReal.toReal_mono (measure_ne_top _ _) hi) hε.le).trans ?_
  exact (setIntegral_ge_of_const_le (meas i) (measure_ne_top _ _) (fun _ hy => hy.2)
    (hint.integrableOn (s := S i))).trans (setIntegral_mono_set hint.integrableOn
      (Eventually.of_forall (hn i)) (Eventually.of_forall fun y hy => hy.1))

theorem mass_lower [ConnectedSpace M] {h : ℝ → RiemannianMetric M}
    {F : ℕ → ℝ → RiemannianMetric N} {k : ℝ → M → ℝ} {u : ℕ → ℝ → N → ℝ}
    {V : ∀ t, Volume (h t)} {U : ∀ i t, Volume (F i t)} {B : ℝ}
    (he : M.kind = .euclidean) (hn : M.model.boundary M = ∅)
    (hh : IsFlow h (Icc (-1) 0)) (hk : PointedKernel.MinimalKernel V (-1) 0 p k)
    (hb : ∀ t ∈ Icc (-1:ℝ) 0, ∀ y, rmNorm (h t) y ≤ B)
    (hc : completeMetric (h 0)) (hone : rmNorm (h 0) p = 1)
    (along : flowAlong C (fun _ => Icc (-1) 0) F (Icc (-1) 0) h)
    (hm : Closed N) (conn : ConnectedSpace N) (hF : ∀ i, IsFlow (F i) (Icc (-1) 0))
    (hl : KernelJets.follows C u k) (hu : ∀ i, KernelCompact.Kernel (U i) (-1) 0 (q i) (u i)) :
    ∃ β : ℝ, 0 < β ∧ ∀ᶠ i in atTop, β ≤ mass (U i) (u i) (q i) 0 1 := by
  let t := (0:ℝ) - 1/(2*1)
  have ht : t ∈ Ico (-1:ℝ) 0 := by norm_num [t]
  have sign := KernelJets.sign_limit hn hk along hm conn hF hh hl hu
  have neg := Drift.strict hn hh hk sign hb hc hone t ht p
  obtain ⟨hpos,_,jd,_⟩ := limit_equation hn hh hk
  have hf : ConjugateHeat h (Ico (-1) 0) k :=
    ⟨hk.fundamental.1,fun s hs z => hk.fundamental.2.1 s hs z trivial⟩
  have hu' (i) := (KernelComparison.normalized hm conn _ _ _ (by norm_num) (hF i) (U i)
    (u i) (hu i).1 (hu i).2.1 t ht).2.1
  have hd := KernelJets.defect_limit along hF hh hl (fun i => (hu i).1) hf ht hu' (hpos t ht)
  obtain ⟨A,_,ha,_⟩ := hk.exhaustion
  have cont (i) : Continuous (fun z => -DefectSign.D (F i) 0 (u i) t z) := by
    have su := KernelDuality.slice (hu i).1.1 ht
    have sf : ScalarOn N univ (DefectSign.pot 0 (u i) t) := by
      have logu : ScalarOn N univ (fun z => Real.log (u i t z)) := fun z hz =>
        (contMDiffAt_iff_contDiffAt.mpr (Real.contDiffAt_log.mpr (hu' i z).ne')).comp_contMDiffWithinAt z (su z hz)
      exact logu.neg.sub contMDiffOn_const
    have se : ScalarOn N univ (density (0-t) (DefectSign.pot 0 (u i) t)) := by
      rw [DefectSign.denEq (sub_pos.mpr ht.2) (hu' i)]
      exact su
    exact (KernelDuality.cont ((HeatIdentity.smB (F i t) sf (0-t)).mul se)).neg
  have res := integral_lower (along.2.1 t (Ico_subset_Icc_self ht)) he hm (V t)
    (fun i => U i t) (ha.domain 0) (fun i y => -DefectSign.D (F i) 0 (u i) t y)
    (fun y => -DefectSign.D h 0 k t y) cont
    (fun i z => neg_nonneg.mpr ((kernelDefectSign hm conn _ _ _ (by norm_num)
      (hF i) (U i) (q i) (u i) (hu i) t ht).2 z))
    (fun y => (hd y).neg) (KernelDuality.cont (KernelDuality.slice jd ht)).neg (neg_pos.mpr neg)
  unfold mass
  simp only [Real.sqrt_one,inv_one]
  exact res
end Transfer

theorem lower : Statement := by
  intro M g T C c hm conn hT _ _ hp entropy G A H b x Q hA hH input V u hu
  obtain ⟨L,δ,hδ,hμ⟩ := entropy
  have S : Samples g T C c G A H b Q x := by
    refine ⟨hm,conn,hT,hp,hA,hH,?_,?_,?_,?_,?_,?_,?_,fun i => rfl,?_,?_⟩
    all_goals
      intro i
      obtain ⟨ha,hh,_,hsc,hf,hb,hlo,hhi,hq,hinv⟩ := input i
      assumption
  obtain ⟨φ,N,q,h,D,hφ,tail,he,hconn,hn,hf,cm,bd,one,along⟩ := S.normalized_limit hδ hμ
  letI : ConnectedSpace N := hconn
  let W := fun t => (hasVolume (h t)).some
  obtain ⟨k,hk,hl⟩ := S.kernel_limit D hn hf cm bd along tail V u hu W
  let U := fun j => (KernelCompact.volumes hm (S.F (φ j))).some
  have hs (j) := slab (S.flow (φ j)) (S.bound (φ j)) S.pos (S.lo (φ j)) (S.hi (φ j))
    (tail j) (S.positive (φ j)) (S.lower (φ j)) (S.inv (φ j))
  have hF (j) : IsFlow (S.F (φ j)) (Icc (-1) 0) :=
    DefectSign.restrictFlow (hs j).2.1 (Icc_subset_Icc_left (by norm_num))
  let v := fun j => zoomKernel (u (φ j)) (b (φ j)) (Q (φ j))
  have hv (j) : KernelCompact.Kernel (U j) (-1) 0 (x (φ j)) (v j) :=
    kernel_zoom hm (S.positive (φ j)) (hs j).1 (V (φ j)) (U j) (hu (φ j))
  obtain ⟨β,hβ,hbound⟩ := Transfer.mass_lower (u := v) (U := U) he hn hf hk bd
    (cm 0 (by norm_num)) one along hm conn hF hl hv
  obtain ⟨m,hmb⟩ := eventually_atTop.mp hbound
  let σ := fun i : ℕ => i+m
  have hσ : StrictMono σ := fun _ _ h => Nat.add_lt_add_right h _
  refine ⟨φ ∘ σ,fun j => S.F (φ (σ j)),N,q,h,select D hσ,W,k,β,hφ.comp hσ,?_,hconn,hn,hf,
    fun t ht => ⟨cm t ht,bd t ht⟩,one,selectFlow D hσ along,hk,?_,hβ,?_⟩
  · intro j s hst
    exact ⟨fun _ _ _ => rfl,(hs (σ j)).2.2 s hst⟩
  · intro y
    exact selectSmooth hσ (hl y)
  · intro j
    let i := φ (σ j)
    have hqi := S.positive i
    have ht : b i - 1/(2*Q i) ∈ Ico 0 (b i) := by
      refine ⟨?_,sub_lt_self _ (by positivity)⟩
      rw [show b i - 1/(2*Q i) = b i + (-1/2)/Q i by ring]
      exact ((hs (σ j)).1 (show (-1/2:ℝ) ∈ Icc (-2) 0 by norm_num)).1
    have flow : IsFlow (G i) (Icc 0 (b i)) :=
      DefectSign.restrictFlow (S.flow i) (fun _ hy => ⟨hy.1,hy.2.trans_lt (S.hi i)⟩)
    have hpos := (KernelComparison.normalized hm conn _ _ _
      ((half_pos (S.horizon i)).trans (S.lo i)) flow (V i) (u i) (hu i).1 (hu i).2.1 _ ht).2.1
    change β ≤ mass (V i) (u i) (x i) (b i) (Q i)
    rw [mass_zoom hm hqi (V i) (U (σ j)) hpos (x i)]
    exact hmb (σ j) (Nat.le_add_left _ _)

end IndexGeometry.GEO12.DefectLower
