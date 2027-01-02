import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DirichletDataComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.DirichletDataBarriers
open MeasureTheory Filter Set Topology
noncomputable section
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.DirichletKernels.SmoothData
open RicciFlow Geometry Galerkin KernelDuality
local instance barrierMeasure (M : Manifold) : MeasurableSpace M := borel M
local instance barrierBorel (M : Manifold) : BorelSpace M := ⟨rfl⟩
variable {M : Manifold} {D : Set M} {q : M} {I J : Set ℝ} {c : ℝ}
set_option maxHeartbeats 800000

namespace Boundary
open TensorCalculus Transport.Native KernelInterior.Coordinates
lemma lap_local (G : RiemannianMetric M) {f k : M → ℝ} {x : M}
    (e : f =ᶠ[𝓝 x] k) : laplacian G f x = laplacian G k x := by
  have h : gradient G f =ᶠ[𝓝 x] gradient G k := by
    filter_upwards [eventually_eventually_nhds.mpr e] with y hy
    change f =ᶠ[𝓝 y] k at hy
    exact congrArg (sharp G y) (funext (d_congr hy))
  have eq : leviCivita G (gradient G f) x = leviCivita G (gradient G k) x := by
    funext v
    simpa only [nabla,extend_self] using nabla_congr G (extend x v) h
  unfold laplacian divergence
  rw [eq]

lemma core_zero (d : Domain D q) (f : core D) {x : M} (hx : x ∈ frontier D) :
    f.val x = 0 := by
  rw [frontier,d.opened.interior_eq] at hx
  exact Classical.byContradiction fun hn => hx.2 (f.property.2.2 (subset_tsupport _ hn))

lemma pointwise {G : RiemannianMetric M} (V : Volume G) (d : Domain D q)
    {h : ℝ → M → ℝ} (hs : SmoothOnCylinder J D h) {t : ℝ} (ht : t ∈ J)
    {σ : ℝ} {p : M → ℝ} (hp : Continuous p)
    (ha : ∀ᵐ x ∂(V.measure.μ.restrict D), σ * h t x ≤ p x) :
    ∀ x ∈ D, σ * h t x ≤ p x := by
  let := Dirichlet.volume_positive V.measure
  have hc : ContinuousOn (fun x => σ * h t x) D :=
    continuousOn_const.mul (hs.continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨ht,hx⟩)
  have e : (fun x => max (p x) (σ * h t x)) =ᵐ[V.measure.μ.restrict D] p :=
    ha.mono fun _ hx => max_eq_left hx
  intro x hx
  exact max_eq_left_iff.mp (Measure.eqOn_open_of_ae_eq e d.opened
    (hp.continuousOn.sup hc) hp.continuousOn hx)

/-- At each missing point, require a touching upper bound for each sign. The bounds also control the prescribed data and the zero lateral trace. -/
def Contact (I J : Set ℝ) (D : Set M) (c : ℝ) (f : core D) (h : ℝ → M → ℝ) :=
  ∀ t ∈ I, ∀ x ∈ closure D, t = c ∨ x ∈ frontier D →
    ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∃ p : ℝ → M → ℝ,
      Joint I p ∧ (∀ r ∈ I, ∀ y ∈ frontier D, 0 ≤ p r y) ∧
      (∀ y ∈ D, σ * f.val y ≤ p c y) ∧
      (∀ r ∈ J, ∀ y ∈ D, σ * h r y ≤ p r y) ∧ p t x = σ * f.val x

lemma extend_solution (d : Domain D q) (f : core D) {h : ℝ → M → ℝ}
    (hs : SmoothOnCylinder J D h) (hj : J = I \ {c})
    (hb : Contact I J D c f h) :
    ∃ H, ZeroBoundary I D H ∧ EqOn (H c) f.val D ∧
      (∀ t ∈ J, EqOn (H t) (h t) D) ∧ SmoothOnCylinder J D H := by
  classical
  let H := fun t x => if t = c then f.val x else if x ∈ D then h t x else 0
  have he : ∀ t ∈ J, EqOn (H t) (h t) D := by
    intro t ht x hx
    rw [hj] at ht
    simp [H,show t ≠ c from ht.2,hx]
  have hz : ∀ t ∈ I, ∀ x ∈ frontier D, H t x = 0 := by
    intro t ht x hx
    have hn : x ∉ D := by rw [frontier,d.opened.interior_eq] at hx; exact hx.2
    simp [H,hn,core_zero d f hx]
  have sm : SmoothOnCylinder J D H := hs.congr fun p hp => he _ hp.1 hp.2
  refine ⟨H,⟨?_,hz⟩,fun x _ => by simp [H],he,sm⟩
  rintro ⟨t,x⟩ ⟨ht,hx⟩
  by_cases bd : t = c ∨ x ∈ frontier D
  · have bound (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
        ∃ p : ℝ × M → ℝ, ContinuousOn p (I ×ˢ closure D) ∧
          (∀ z ∈ I ×ˢ closure D, σ * H z.1 z.2 ≤ p z) ∧ p (t,x) = σ * H t x := by
      obtain ⟨p,sp,hp,hi,hu,hv⟩ := hb t ht x hx bd σ hσ
      refine ⟨Function.uncurry p,sp.continuousOn.mono (prod_mono (Subset.refl _) (subset_univ _)),?_,?_⟩
      · rintro ⟨r,y⟩ ⟨hr,hy⟩
        by_cases hy' : y ∈ D
        · by_cases hr' : r = c
          · subst r; simpa [H] using hi y hy'
          have hj' : r ∈ J := by rw [hj]; exact ⟨hr,hr'⟩
          exact le_trans (le_of_eq (congrArg (σ * ·) (he r hj' hy'))) (hu r hj' y hy')
        · have hyf : y ∈ frontier D := ⟨hy,fun h' => hy' (interior_subset h')⟩
          change σ * H r y ≤ p r y
          rw [hz r hr y hyf,mul_zero]
          exact hp r hr y hyf
      · change p t x = _
        rw [hv]
        rcases bd with rfl|hx'
        · simp [H]
        rw [hz t ht x hx',core_zero d f hx']
    obtain ⟨p,cp,up,ep⟩ := bound 1 (.inl rfl)
    obtain ⟨k,ck,lo,ek⟩ := bound (-1) (.inr rfl)
    simp only [one_mul,neg_one_mul] at ep ek up lo
    have l := (ck (t,x) ⟨ht,hx⟩).tendsto.neg
    have u := (cp (t,x) ⟨ht,hx⟩).tendsto
    rw [ek,neg_neg] at l
    rw [ep] at u
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' l u
      (Filter.mem_of_superset self_mem_nhdsWithin fun z hz' => neg_le.mp (lo z hz'))
      (Filter.mem_of_superset self_mem_nhdsWithin fun z hz' => up z hz')
  · push Not at bd
    have hd : x ∈ D := interior_subset (by
      by_contra hn
      exact bd.2 ⟨hx,hn⟩)
    have jt : t ∈ J := by rw [hj]; exact ⟨ht,bd.1⟩
    apply (sm.continuousOn (t,x) ⟨jt,hd⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      ((isClosed_singleton.isOpen_compl.prod d.opened).mem_nhds
        (show (t,x) ∈ ({c}ᶜ : Set ℝ) ×ˢ D from ⟨bd.1,hd⟩))] with z h1 h2
    rw [hj]
    exact ⟨⟨h1.1,h2.1⟩,h2.2⟩

lemma scalar_continuous {g : ℝ → RiemannianMetric M} {a b : ℝ}
    (V : ∀ t, Volume (g t)) (hab : a < b) (hg : IsFlow g (Icc a b)) :
    ContinuousOn (fun z : ℝ × M => scalar (g z.1) z.2) (Icc a b ×ˢ univ) := by
  let w := fun t => ratio (g t) (g b)
  have hw : Joint (Icc a b) w := ratioJoint V hg.1 b
  have hn (t) (x) : w t x ≠ 0 := (ratio_positive (V t) (V b) x).ne'
  have hd : ContinuousOn (fun z : ℝ × M => -scalar (g z.1) z.2 * w z.1 z.2)
      (Icc a b ×ˢ univ) := by
    apply timeContinuous (ht := fun t x => -scalar (g t) x * w t x)
      (convex_Icc ..) (show (Icc a b).Nontrivial from ⟨a,left_mem_Icc.mpr hab.le,b,right_mem_Icc.mpr hab.le,hab.ne⟩) hw
    intro t ht x
    have dr := (MetricVariation.volumeFlow (x := x) hg ht (Pi.basisFun ℝ (Fin M.dim))).div_const
      (volumeDensity (g b) x (Pi.basisFun ℝ (Fin M.dim)))
    exact dr.congr_deriv (by unfold w ratio; ring)
  apply (hd.div hw.continuousOn (fun z _ => hn z.1 z.2)).neg.congr
  intro z _
  simp only [Pi.neg_apply,Pi.div_apply,mul_div_cancel_right₀ _ (hn z.1 z.2),neg_neg]

lemma lap_chain (G : RiemannianMetric M) {f k m : M → ℝ}
    (hf : ScalarOn M univ f) (hk : ScalarOn M univ k) (hm : ScalarOn M univ m)
    (e : ∀ y (v : Tangent M y), d k y v = m y * d f y v) (x : M) :
    laplacian G k x = d m x (gradient G f x) + m x * laplacian G f x := by
  have hg : gradient G k = m • gradient G f := by
    funext y
    apply metric_ext G
    intro i
    rw [Pi.smul_apply',map_smul,smul_eq_mul,G.symm y (basis y i),G.symm y (basis y i),gradPair,gradPair,e]
  have dg := diff_of_smooth isOpen_univ (mem_univ x) (gradient_smooth G hf)
  have dk := diff_of_smooth isOpen_univ (mem_univ x) (gradient_smooth G hk)
  have eq (i) : nabla G (coordField x i) (gradient G k) x =
      d m x (coordField x i x) • gradient G f x +
        m x • nabla G (coordField x i) (gradient G f) x := by
    rw [hg]
    exact nabla_leibniz G (diff_scalar_on isOpen_univ (mem_univ x) hm) (diff_extend _) dg
  have tr := trace_chart G (mem_extChartAt_source (I := M.model) x)
  have H : d m x (gradient G f x) =
      ∑ i, d m x (coordField x i x) * coframe x i x (gradient G f x) := by
    conv_lhs => rw [← coframe_span (mem_extChartAt_source x) (gradient G f x)]
    simp only [d,map_sum,map_smul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ (d m x (coordField x i x))
  rw [show laplacian G k x = ∑ i, coframe x i x (nabla G (coordField x i) (gradient G k) x)
      from tr (leviLinear G dk),
    show laplacian G f x = ∑ i, coframe x i x (nabla G (coordField x i) (gradient G f) x)
      from tr (leviLinear G dg), H,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [eq,map_add,map_smul,smul_eq_mul]

lemma lap_comp (G : RiemannianMetric M) {f : M → ℝ} (hf : ScalarOn M univ f)
    {p m : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hm : ContDiff ℝ ∞ m)
    (he : ∀ y, HasDerivAt p (m y) y) (x : M) :
    laplacian G (p ∘ f) x = deriv m (f x) * d f x (gradient G f x) +
      m (f x) * laplacian G f x := by
  have chain (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) (y : M) (v : Tangent M y) :
      d (k ∘ f) y v = deriv k (f y) * d f y v := by
    unfold d
    rw [mfderiv_comp_apply y (hk.contMDiff.mdifferentiable (by simp) _)
      ((hf.contMDiffAt univ_mem).mdifferentiableAt (by simp)),mfderiv_eq_fderiv]
    exact fderiv_eq_deriv_mul (𝕜 := ℝ) (f := k) (x := f y) (y := d f y v)
  rw [lap_chain G hf (hp.contMDiff.comp_contMDiffOn hf)
    (hm.contMDiff.comp_contMDiffOn hf) (fun y v => by rw [chain p hp,(he _).deriv]; rfl),
    chain m hm]
  rfl

lemma lap_affine (G : RiemannianMetric M) {f : M → ℝ} (hf : ScalarOn M univ f)
    (u v : ℝ) (x : M) :
    laplacian G (fun y => u * f y + v) x = u * laplacian G f x := by
  have H := lap_comp G hf (p := fun r => u*r+v) (m := fun _ => u)
    (by fun_prop) contDiff_const (fun y => by
      simpa using ((hasDerivAt_id' y).const_mul u).add_const v) x
  simpa [Function.comp_def] using H

/-- Bound the quotient using max P (-F) as a strictly positive denominator, including at the zeros of P. -/
lemma dominate {X : Type*} [TopologicalSpace X] {S : Set X} {F P : X → ℝ}
    (hc : IsCompact S) (hf : ContinuousOn F S) (hp : ContinuousOn P S)
    (hn : ∀ z ∈ S, 0 ≤ P z) (hz : ∀ z ∈ S, P z = 0 → F z < 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ z ∈ S, F z < K * P z := by
  have h (z) (hs : z ∈ S) : 0 < max (P z) (-F z) := by
    rcases (hn z hs).eq_or_lt with he|he
    · exact lt_max_of_lt_right (neg_pos.mpr (hz z hs he.symm))
    exact lt_max_of_lt_left he
  obtain ⟨C,hC⟩ := hc.bddAbove_image (hf.div (hp.sup hf.neg) (fun z hs => (h z hs).ne'))
  refine ⟨|C|+1,by positivity,fun z hs => ?_⟩
  by_cases hh : F z < 0
  · exact hh.trans_le (mul_nonneg (by positivity) (hn z hs))
  have e : max (P z) (-F z) = P z := max_eq_left ((neg_nonpos.mpr (not_lt.mp hh)).trans (hn z hs))
  have hh' := h z hs
  rw [e] at hh'
  have hl : F z / max (P z) (-F z) ≤ C := hC ⟨z,hs,rfl⟩
  rw [e] at hl
  exact (div_lt_iff₀ hh').mp (hl.trans_lt (by linarith [le_abs_self C]))

/-- Multiply a local defining function by a cutoff and add the square of a smooth function vanishing only at x. This isolates the zero while preserving a nonzero differential. -/
lemma defining (dom : Domain D q) {x : M} (hx : x ∈ frontier D) :
    ∃ r : M → ℝ, ScalarOn M univ r ∧ r x = 0 ∧
      (∃ v : Tangent M x, d r x v ≠ 0) ∧ ∀ y ∈ closure D, y ≠ x → 0 < r y := by
  let := M.model.locallyCompactSpace
  let := ChartedSpace.locallyCompactSpace (SmoothManifolds.ModelData.ModelSpace M.dim M.kind) M
  obtain ⟨U,ho,hu,f,hf,h0,hn,hD⟩ := dom.regular x hx
  obtain ⟨K,hk,hs,hc⟩ := local_compact_nhds (ho.mem_nhds hu)
  obtain ⟨χ,hχ,sχ,pχ⟩ := isOpen_interior.exists_contMDiff_support_eq (n := ⊤)
    (s := interior K) M.model
  obtain ⟨ψ,hψ,sψ,_⟩ := (isClosed_singleton (x := x)).isOpen_compl.exists_contMDiff_support_eq
    (n := ⊤) M.model
  have hxχ : χ x ≠ 0 := by
    change x ∈ Function.support χ
    rw [hχ]
    exact mem_interior_iff_mem_nhds.mpr hk
  have hxψ : ψ x = 0 := by
    apply Function.notMem_support.mp
    simp [hψ]
  let b := fun y => χ y * f y
  have sb : ScalarOn M univ b := by
    intro y _
    by_cases hy : y ∈ U
    · exact ((sχ y).mul (hf.contMDiffAt (ho.mem_nhds hy))).contMDiffWithinAt
    have e : b =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hc.isClosed.isOpen_compl.mem_nhds
        (show y ∈ Kᶜ from fun h => hy (hs h))] with z hz
      have h : χ z = 0 := Function.notMem_support.mp (by rw [hχ]; exact fun he => hz (interior_subset he))
      simp [b,h]
    exact (contMDiffAt_const.congr_of_eventuallyEq e).contMDiffWithinAt
  let r := fun y => b y + ψ y * ψ y
  refine ⟨r,sb.add (sψ.mul sψ).contMDiffOn,by simp [r,b,h0,hxψ],?_,?_⟩
  · by_contra! H
    apply hn
    ext v
    have h := H v
    unfold r b at h
    have a := (sχ x).mdifferentiableAt (by simp)
    have l := (sψ x).mdifferentiableAt (by simp)
    have j := (hf.contMDiffAt (ho.mem_nhds hu)).mdifferentiableAt (by simp)
    erw [d_add (diff_scalar_on isOpen_univ (mem_univ x) sb)
      (diff_scalar_on isOpen_univ (mem_univ x) (sψ.mul sψ).contMDiffOn),
      d_mul a j,d_mul l l] at h
    change d f x v = 0
    simpa [h0,hxψ,hxχ] using h
  · intro y hy he
    have hp : ψ y ≠ 0 := by change y ∈ Function.support ψ; rw [hψ]; exact he
    have hb : 0 ≤ b y := by
      by_cases h : χ y = 0
      · simp [b,h]
      have hU := hs (interior_subset (show y ∈ interior K by rw [← hχ]; exact h))
      apply mul_nonneg (pχ y)
      by_contra! hneg
      obtain ⟨z,⟨hz,hz'⟩,hd⟩ := mem_closure_iff_nhds.mp hy _
        (inter_mem (ho.mem_nhds hU) ((hf.continuousOn.continuousAt (ho.mem_nhds hU))
          (gt_mem_nhds hneg)))
      exact (not_lt_of_ge ((hD z hz).mp hd).le) hz'
    exact add_pos_of_nonneg_of_pos hb (mul_self_pos.mpr hp)

variable {a b : ℝ} {g : ℝ → RiemannianMetric M}

lemma grad_strict (G : RiemannianMetric M) {x : M} {r : M → ℝ}
    (v : Tangent M x) (hv : d r x v ≠ 0) : 0 < d r x (gradient G r x) := by
  rw [← gradPair G]
  apply G.positive
  intro H
  apply hv
  rw [← gradPair G,H,map_zero,LinearMap.zero_apply]

/-- The Laplacian of the square gives continuity in time of the gradient norm squared at a zero. -/
lemma square_at_zero (G : RiemannianMetric M) {x : M} {r : M → ℝ}
    (hr : ScalarOn M univ r) (he : r x = 0) :
    d r x (gradient G r x) = laplacian G (r * r) x / 2 := by
  have h := lap_comp G hr (p := fun y => y*y) (m := fun y => y+y)
    (by fun_prop) (by fun_prop) (fun y => ((hasDerivAt_id' y).mul (hasDerivAt_id' y)).congr_deriv (by simp)) x
  have h' : deriv (fun y : ℝ => y+y) (r x) = 1+1 :=
    ((hasDerivAt_id' (r x)).add (hasDerivAt_id' (r x))).deriv
  rw [h',he] at h
  change _ = laplacian G ((fun y => y*y) ∘ r) x / 2
  rw [h]
  ring

lemma exp_at_zero (G : RiemannianMetric M) {x : M} {r : M → ℝ}
    (hr : ScalarOn M univ r) (he : r x = 0) {K : ℝ} (hK : 0 < K)
    (hl : laplacian G r x < K * d r x (gradient G r x)) :
    laplacian G ((fun y => 1 - Real.exp (-K*y)) ∘ r) x < 0 := by
  let p := fun y => 1 - Real.exp (-K*y)
  let m := fun y => K * Real.exp (-K*y)
  have sp : ContDiff ℝ ∞ p := by unfold p; fun_prop
  have sm : ContDiff ℝ ∞ m := by unfold m; fun_prop
  have hd (y : ℝ) := ((hasDerivAt_id' y).const_mul (-K)).exp
  have dp (y : ℝ) : HasDerivAt p (m y) y := by
    exact ((hd y).const_sub 1).congr_deriv (by unfold m; ring)
  change laplacian G (p ∘ r) x < 0
  rw [lap_comp G hr sp sm dp,show deriv m (r x) =
    K * (Real.exp (-K*r x) * (-K*1)) from ((hd (r x)).const_mul K).deriv]
  simp only [m,he,mul_zero,Real.exp_zero,mul_one]
  linarith only [mul_lt_mul_of_pos_left hl hK]

lemma time_section {F : ℝ → M → ℝ} (h : Joint I F) (x : M) :
    ContinuousOn (fun t => F t x) I := by
  have e : ContinuousOn (fun t : ℝ => (t,x)) I :=
    continuousOn_id.prodMk continuousOn_const
  exact h.continuousOn.comp e (fun _ ht => ⟨ht,mem_univ x⟩)

lemma lap_time (hg : IsFlow g (Icc a b)) (x : M) {k : M → ℝ}
    (hk : ScalarOn M univ k) :
    ContinuousOn (fun t => laplacian (g t) k x) (Icc a b) :=
  time_section (F := fun t => laplacian (g t) k)
    (lapJoint (g := g) (h := fun _ => k) (convex_Icc a b) hg.1 (fixed hk)) x

lemma choose_slope (hg : IsFlow g (Icc a b)) {x : M} {r : M → ℝ}
    (hr : ScalarOn M univ r) (he : r x = 0) (v : Tangent M x) (hv : d r x v ≠ 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ t ∈ Icc a b, laplacian (g t) r x < K * d r x (gradient (g t) r x) := by
  let Q := fun t => d r x (gradient (g t) r x)
  have pos (t) : 0 < Q t := grad_strict (g t) v hv
  have cq : ContinuousOn Q (Icc a b) :=
    ((lap_time hg x (k := r * r) (hr.mul hr)).div_const 2).congr
      (fun t _ => square_at_zero (g t) hr he)
  exact dominate isCompact_Icc (lap_time hg x hr) cq (fun t _ => (pos t).le)
    (fun t _ h => ((pos t).ne' h).elim)

/-- Choose K uniformly in time so that 1 - exp (-K r) has strictly negative Laplacian at the contact point. -/
lemma profile (dom : Domain D q) (hg : IsFlow g (Icc a b)) {x : M} (hx : x ∈ frontier D) :
    ∃ P : M → ℝ, ScalarOn M univ P ∧ P x = 0 ∧
    (∀ y ∈ closure D, y ≠ x → 0 < P y) ∧ ∀ t ∈ Icc a b, laplacian (g t) P x < 0 := by
  obtain ⟨r,hr,he,⟨v,hv⟩,hp⟩ := defining dom hx
  obtain ⟨K,hK,hl⟩ := choose_slope hg hr he v hv
  let p := fun y => 1 - Real.exp (-K*y)
  have sp : ContDiff ℝ ∞ p := by unfold p; fun_prop
  refine ⟨p ∘ r,sp.contMDiff.comp_contMDiffOn hr,by simp [p,he],?_,
    fun t ht => exp_at_zero (g t) hr he hK (hl t ht)⟩
  intro y hy hn
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hK) (hp y hy hn)))

/-- At the data face choose the signed datum and a constant correction rate C. At a lateral point scale the spatial profile to dominate the datum on its compact support and set C to zero. -/
lemma spatial (dom : Domain D q) (hg : IsFlow g (Icc a b)) (f : core D) (σ : ℝ)
    {R : ℝ → M → ℝ} (hr : ContinuousOn (Function.uncurry R) (Icc a b ×ˢ univ))
    {x : M} {t : ℝ} (bd : t = c ∨ x ∈ frontier D) :
    ∃ (F : M → ℝ) (L C : ℝ), ScalarOn M univ F ∧ 0 ≤ C ∧
      (∀ y ∈ frontier D, 0 ≤ F y) ∧ (∀ y ∈ D, σ * f.val y ≤ F y) ∧
      (∀ s ∈ Icc a b, ∀ y ∈ D, 0 ≤ L + R s y ∧
        laplacian (g s) F y ≤ (L + R s y) * F y + C) ∧
      (t = c ∧ F x = σ * f.val x ∨ F x = 0 ∧ C = 0 ∧ f.val x = 0) := by
  let S := Icc a b ×ˢ closure D
  have hc : IsCompact S := isCompact_Icc.prod dom.compact
  have sub : S ⊆ Icc a b ×ˢ univ := prod_mono (Subset.refl _) (subset_univ _)
  have hR := hr.mono sub
  obtain ⟨B,hB⟩ := hc.bddAbove_image hR.neg
  have h (s) (hs : s ∈ Icc a b) (y) (hy : y ∈ D) : 0 ≤ B + R s y :=
    by linarith [show -R s y ≤ B from hB ⟨(s,y),⟨hs,subset_closure hy⟩,rfl⟩]
  have contL {F : M → ℝ} (hf : ScalarOn M univ F) :
      ContinuousOn (fun z : ℝ × M => laplacian (g z.1) F z.2) S :=
    (lapJoint (convex_Icc ..) hg.1 (fixed hf)).continuousOn.mono sub
  rcases bd with ht|hx
  · let F := fun y => σ * f.val y
    have hf : ScalarOn M univ F := contMDiffOn_const.mul f.property.1
    obtain ⟨C,hC⟩ := hc.bddAbove_image ((contL hf).sub
      (((continuousOn_const (c := B)).add hR).mul ((fixed hf).continuousOn.mono sub)))
    refine ⟨F,B,|C|,hf,abs_nonneg _,fun y hy => by simp [F,core_zero dom f hy],
      fun _ _ => le_rfl,?_,.inl ⟨ht,rfl⟩⟩
    intro s hs y hy
    refine ⟨h s hs y hy,?_⟩
    have H : laplacian (g s) F y - (B + R s y) * F y ≤ C :=
      hC ⟨(s,y),⟨hs,subset_closure hy⟩,rfl⟩
    linarith [le_abs_self C]
  obtain ⟨P,hp,he,pp,hn⟩ := profile dom hg hx
  have nn (y) (hy : y ∈ closure D) : 0 ≤ P y := by
    by_cases e : y = x
    · rw [e,he]
    exact (pp y hy e).le
  obtain ⟨K,hK,hk⟩ := dominate hc (contL hp) ((fixed hp).continuousOn.mono sub)
    (fun z hz => nn z.2 hz.2) (fun z hz h0 => by
      have ez : z.2 = x := by
        by_contra hne
        exact (pp z.2 hz.2 hne).ne' h0
      change laplacian (g z.1) P z.2 < 0
      rw [ez]
      exact hn _ hz.1)
  have hd (y) (hy : y ∈ D) : 0 < P y := pp y (subset_closure hy) (by
    rintro rfl
    exact hx.2 (by rwa [dom.opened.interior_eq]))
  have ht : IsCompact (tsupport f.val) := f.property.2.1
  obtain ⟨A,hA,ha⟩ := dominate ht ((continuousOn_const (c := σ)).mul (core_cont f).continuousOn)
    (cont hp).continuousOn (fun y hy => (hd y (f.property.2.2 hy)).le)
    (fun y hy h0 => ((hd y (f.property.2.2 hy)).ne' h0).elim)
  let F := fun y => A * P y + 0
  refine ⟨F,K+B,0,(contMDiffOn_const.mul hp).add contMDiffOn_const,le_rfl,
    fun y hy => by simpa [F] using mul_nonneg hA.le (nn y hy.1),?_,?_,
    .inr ⟨by simp [F,he],rfl,core_zero dom f hx⟩⟩
  · intro y hy
    simp only [F,add_zero]
    by_cases hf : f.val y = 0
    · rw [hf,mul_zero]; exact mul_nonneg hA.le (hd y hy).le
    exact (ha y (subset_tsupport _ hf)).le
  · intro s hs y hy
    have H := h s hs y hy
    refine ⟨by linarith,?_⟩
    unfold F
    rw [lap_affine _ hp,add_zero,add_zero]
    have e : laplacian (g s) P y < K * P y := hk (s,y) ⟨hs,subset_closure hy⟩
    linarith [mul_lt_mul_of_pos_left e hA,mul_nonneg H (mul_pos hA (hd y hy)).le]

/-- Use exp (L τ) (F + C τ), where τ is elapsed time and δ is its derivative in the original time coordinate. -/
lemma contact_of_comparison (dom : Domain D q) (hg : IsFlow g (Icc a b))
    (f : core D) {h R : ℝ → M → ℝ} {l δ : ℝ}
    (hr : ContinuousOn (Function.uncurry R) (Icc a b ×ˢ univ))
    (sub : Icc l b ⊆ Icc a b) (hδ : δ * δ = 1)
    (htau : ∀ t ∈ Icc l b, 0 ≤ δ * (t - c))
    (cmp : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ p, Joint (Icc l b) (M := M) p →
      (∀ r ∈ Icc l b, ∀ y ∈ frontier D, 0 ≤ p r y) →
      (∀ y ∈ D, σ * f.val y ≤ p c y) →
      (∀ t ∈ Ioo l b, ∀ x ∈ D, laplacian (g t) (p t) x - R t x * p t x ≤
        δ * derivWithin (fun r => p r x) (Icc l b) t) →
      ∀ t ∈ J, ∀ x ∈ D, σ * h t x ≤ p t x) : Contact (Icc l b) J D c f h := by
  intro t ht x hx bd σ hσ
  obtain ⟨F,L,C,hf,hC,hz,hi,he,hv⟩ := spatial dom hg f σ hr bd
  let τ := fun r => δ * (r - c)
  let E := fun r => Real.exp (L * τ r)
  let p := fun r y => E r * F y + E r * (C * τ r)
  have st : ContDiff ℝ ∞ τ := by unfold τ; fun_prop
  have se : ContDiff ℝ ∞ E := by unfold E; fun_prop
  have jt : Joint (Icc l b) (M := M) (fun r _ => τ r) := st.contMDiff.comp_contMDiffOn contMDiffOn_fst
  have je : Joint (Icc l b) (M := M) (fun r _ => E r) := se.contMDiff.comp_contMDiffOn contMDiffOn_fst
  have sp : Joint (Icc l b) p := (je.mul (fixed hf)).add (je.mul (contMDiffOn_const.mul jt))
  have ep (r) : 0 < E r := Real.exp_pos _
  have hp (r) (hr : r ∈ Icc l b) (y) (hy : y ∈ frontier D) : 0 ≤ p r y :=
    add_nonneg (mul_nonneg (ep r).le (hz y hy))
      (mul_nonneg (ep r).le (mul_nonneg hC (htau r hr)))
  have ip (y) (hy : y ∈ D) : σ * f.val y ≤ p c y := by simpa [p,E,τ] using hi y hy
  refine ⟨p,sp,hp,ip,cmp σ hσ p sp hp ip ?_,?_⟩
  · intro r hr y hy
    have hri := Ioo_subset_Icc_self hr
    have dt : HasDerivAt τ δ r := by
      simpa using ((hasDerivAt_id' r).sub_const c).const_mul δ
    have de : HasDerivAt E (E r * (L * δ)) r := (dt.const_mul L).exp
    have dp := (de.mul_const (F y)).add (de.mul (dt.const_mul C))
    have du : UniqueDiffWithinAt ℝ (Icc l b) r := uniqueDiffWithinAt_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)
    have eq : derivWithin (fun s => p s y) (Icc l b) r =
        E r * (L * δ) * F y + (E r * (L * δ) * (C * τ r) + E r * (C * δ)) :=
      dp.hasDerivWithinAt.derivWithin du
    rw [eq]
    unfold p
    rw [lap_affine _ hf]
    obtain ⟨hh,hl⟩ := he r (sub hri) y hy
    have H := mul_le_mul_of_nonneg_left
      (hl.trans (le_add_of_nonneg_right (mul_nonneg hh (mul_nonneg hC (htau r hri))))) (ep r).le
    change E r * laplacian (g r) F y ≤ E r * ((L + R r y) * F y + C +
      (L + R r y) * (C * τ r)) at H
    linear_combination H - E r * (L * F y + L * C * τ r + C) * hδ
  · rcases hv with ⟨rfl,hx⟩|⟨h1,h2,h3⟩
    · simp [p,E,τ,hx]
    simp [p,h1,h2,h3]

end Boundary
open Boundary

theorem forward_boundary : forwardBoundaryType := by
  intro M g a b hab hg V D q dom A hA B hB s hs w W hw f hi h sm rep
  have hc : Contact (Icc s b) (Ioc s b) D s f h := by
    apply contact_of_comparison dom hg f (δ := 1) (R := fun _ _ => 0)
      continuousOn_const (Icc_subset_Icc hs.1 le_rfl) (one_mul _)
      (fun t ht => by simpa using sub_nonneg.mpr ht.1)
    intro σ hσ p sp hz hp he t ht
    have ht' := Ioc_subset_Icc_self ht
    apply pointwise (V b) dom sm ht (cont (slice (h := p) sp ht'))
    have cmp := forward_barrier g a b hab hg V D q dom A hA B hB s hs w W hw σ hσ p sp hz
      (by
        rw [hi]
        filter_upwards [A.incl_ae f,ae_restrict_mem dom.opened.measurableSet] with x hx hd
        rw [hx]
        exact hp x hd)
      (by simpa only [zero_mul,sub_zero,one_mul] using he) t ht'
    filter_upwards [cmp,rep t ht] with x hx hrep
    rwa [← hrep]
  obtain ⟨H,hz,hi',e,sh⟩ := extend_solution dom f sm Icc_sdiff_left.symm hc
  refine ⟨H,hz,hi',e,sh,?_⟩
  intro eq t ht x hx
  rw [lap_local (g t) (show H t =ᶠ[𝓝 x] h t from
    Filter.mem_of_superset (dom.opened.mem_nhds hx) fun _ hy => e t ht hy)]
  exact (eq t ht x hx).congr (fun r hr => e r hr hx) (e t ht hx)

theorem backward_boundary : backwardBoundaryType := by
  intro M g a b hab hg V D q dom A hA B hB z U hu f hi u sm rep
  have hc : Contact (Icc a b) (Ico a b) D b f u := by
    apply contact_of_comparison dom hg f (δ := -1) (R := fun r => scalar (g r))
      (scalar_continuous V hab hg) (Subset.refl _) (by norm_num)
      (fun t ht => by simpa using sub_nonneg.mpr ht.2)
    intro σ hσ p sp hz hp he t ht
    have ht' := Ico_subset_Icc_self ht
    apply pointwise (V b) dom sm ht (cont (slice (h := p) sp ht'))
    have cmp := backward_barrier g a b hab hg V D q dom A hA B hB z U hu σ hσ p sp hz
      (by
        rw [hi]
        filter_upwards [A.incl_ae f,ae_restrict_mem dom.opened.measurableSet] with x hx hd
        rw [hx,weight,div_self (metric_density_pos (V b) x).ne',div_one]
        exact hp x hd)
      (by simpa only [neg_one_mul] using he) t ht'
    filter_upwards [cmp,rep t ht] with x hx hrep
    have hn : weight (g t) (g b) x ≠ 0 := (ratio_positive (V t) (V b) x).ne'
    rwa [hrep,mul_div_cancel_left₀ _ hn] at hx
  obtain ⟨H,hz,hi',e,sh⟩ := extend_solution dom f sm Icc_sdiff_right.symm hc
  refine ⟨H,hz,hi',e,sh,?_⟩
  intro eq t ht x hx
  rw [lap_local (g t) (show H t =ᶠ[𝓝 x] u t from
    Filter.mem_of_superset (dom.opened.mem_nhds hx) fun _ hy => e t ht hy),e t ht hx]
  exact (eq t ht x hx).congr (fun r hr => e r hr hx) (e t ht hx)

end IndexGeometry.GEO12.DirichletKernels.SmoothData
