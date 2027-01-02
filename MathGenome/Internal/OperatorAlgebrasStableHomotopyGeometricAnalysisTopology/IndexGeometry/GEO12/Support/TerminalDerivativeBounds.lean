import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.TerminalDerivativeBounds
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.KernelCompact
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.KernelInterior

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.TerminalEntropy.Rescaling
open Geometry RicciFlow KernelCompact KernelInterior Sobolev Parabolic.Systems IndexGeometry.GEO12.Localization Flat KernelLimit
variable {M : Manifold} {g : ℝ → RiemannianMetric M} {a b : ℝ}

set_option maxHeartbeats 900000
lemma regUnique (M : Manifold) : UniqueDiffOn ℝ (region M) :=
  Metric.isOpen_ball.uniqueDiffOn.prod (uniqueDiffOn_Icc (by norm_num))

section
variable (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Bound the joint derivative by the spatial derivatives of a tower of time
derivatives. The induction applies to the spatial differential as a map into a
space of linear maps, using the commutation rule from KernelLimit. -/
lemma joint_bound (M : Manifold) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : ℕ → Fn M Y), (∀ i, Spatial M (F i)) →
      (∀ i, Vertical M (F i) (F (i+1))) → ∀ z ∈ region M, ∀ B : ℝ, 0 ≤ B →
      (∀ r s : ℕ, r+s ≤ k →
        ‖iteratedFDeriv ℝ r (fun x => F s (x,z.2)) z.1‖ ≤ B) →
      ‖iteratedFDerivWithin ℝ k (F 0) (region M) z‖ ≤ C*B := by
  induction k generalizing Y with
  | zero =>
    refine ⟨1,one_pos.le,fun F _ _ z _ B _ h => ?_⟩
    simpa using h 0 0 le_rfl
  | succ k ih =>
    obtain ⟨A,hA,ha⟩ := ih (X M →L[ℝ] Y)
    obtain ⟨D,hD,hd⟩ := ih Y
    let L := (ContinuousLinearMap.compL ℝ (X M × ℝ) (X M) Y).flip
      (ContinuousLinearMap.fst ℝ _ _)
    let T := ContinuousLinearMap.smulRightL ℝ (X M × ℝ) Y (ContinuousLinearMap.snd ℝ _ _)
    refine ⟨‖L‖*A + ‖T‖*D, by positivity, fun F hs hv z hz B hB h => ?_⟩
    let G := fun j => KernelLimit.dx M (F j)
    have gs := fun j => (hs j).spatialDx
    have gv := fun j => Vertical.dx_rule (hs j) (hs (j+1)) (hv j)
    have hx := ha G gs gv z hz B hB (by
      intro r s hrs
      change ‖iteratedFDeriv ℝ r (fderiv ℝ (fun x => F s (x,z.2))) z.1‖ ≤ B
      rw [norm_iteratedFDeriv_fderiv]
      exact h (r+1) s (by omega))
    have ht := hd (fun j => F (j+1)) (fun j => hs _) (fun j => hv _) z hz B hB
      (fun r s hrs => h r (s+1) (by omega))
    have hu := regUnique M
    have he : EqOn (fderivWithin ℝ (F 0) (region M)) (L ∘ G 0 + T ∘ F 1) (region M) :=
      fun _ hy => (Vertical.total_rule (hs 0) (hv 0) hy).fderivWithin (hu _ hy)
    have hg := joint k G gs gv 0 z hz
    have hf := joint k F hs hv 1 z hz
    rw [← norm_iteratedFDerivWithin_fderivWithin hu hz, iteratedFDerivWithin_congr he hz,
      iteratedFDerivWithin_add_apply (L.contDiff.contDiffAt.comp_contDiffWithinAt z hg)
        (T.contDiff.contDiffAt.comp_contDiffWithinAt z hf) hu hz, add_mul,mul_assoc,mul_assoc]
    exact (norm_add_le _ _).trans (add_le_add
      ((L.norm_iteratedFDerivWithin_comp_left hg hu hz le_rfl).trans
        (mul_le_mul_of_nonneg_left hx (norm_nonneg _)))
      ((T.norm_iteratedFDerivWithin_comp_left hf hu hz le_rfl).trans
        (mul_le_mul_of_nonneg_left ht (norm_nonneg _))))
end

lemma mixed_joint (M : Manifold) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Fn M ℝ), JetBounds (region M) (fun _ => v) →
      ∀ B : ℝ, 0 ≤ B → controlled (M := M) (disk M) slab (2*k+2) (1/2) B v →
      ∀ z ∈ region M, ‖iteratedFDerivWithin ℝ k v (region M) z‖ ≤ C*B := by
  obtain ⟨C,hC,H⟩ := joint_bound ℝ M k
  refine ⟨C,hC,fun v hv B hB hb z hz => ?_⟩
  let F := fun n (p : X M × ℝ) => iteratedDerivWithin n (fun t => v (p.1,t)) slab p.2
  have ht : UniqueDiffOn ℝ slab := uniqueDiffOn_Icc (by norm_num)
  have hj (s : ℕ) : JetBounds (region M) (fun _ => F s) :=
    (hv.times ht s).post (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin s) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hs (s : ℕ) : Spatial M (F s) := by
    constructor
    · intro t h
      exact (hj s).smooth.exists.choose_spec.comp (contDiffOn_id.prodMk contDiffOn_const)
        (fun _ hx => ⟨hx,h⟩)
    · intro n
      apply ((hj s).spaces Metric.isOpen_ball.uniqueDiffOn n).smooth.exists.choose_spec.continuousOn.congr
      exact fun p hp => (iteratedFDerivWithin_of_isOpen n Metric.isOpen_ball hp.1).symm
  have hd (s : ℕ) : Vertical M (F s) (F (s+1)) := by
    intro x hx t h
    have hu : ContDiffOn ℝ ∞ (fun r => v (x,r)) slab :=
      hv.smooth.exists.choose_spec.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hy => ⟨hx,hy⟩)
    unfold F
    rw [iteratedDerivWithin_succ]
    exact ((hu.of_le (by simp : ((s+1 : ℕ) : ℕ∞ω) ≤ ∞)).differentiableOn_iteratedDerivWithin (m := s) (by exact_mod_cast Nat.lt_succ_self s) ht t h).hasDerivWithinAt
  have hh := H F hs hd z hz B hB (by
    intro r s hrs
    let e := (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin s) ℝ).symm
    change ‖iteratedFDeriv ℝ r (e ∘ fun x => iteratedFDerivWithin ℝ s
      (fun t => v (x,t)) slab z.2) z.1‖ ≤ B
    rw [e.norm_iteratedFDeriv_comp_left, ← iteratedFDerivWithin_of_isOpen r Metric.isOpen_ball hz.1]
    exact jet_sup (i := r) (j := s) (by omega) hB hb.2 hz)
  simpa [F] using hh

lemma fixed_region {v : Fn M ℝ}
    (hv : ContDiffOn ℝ ∞ v (unitSpace M ×ˢ unitTime)) :
    JetBounds (region M) (fun _ => v) := by
  have hu : UniqueDiffOn ℝ (Metric.closedBall (0 : X M) (1/2)) :=
    uniqueDiffOn_convex (convex_closedBall _ _)
      ⟨_, mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ (by norm_num))⟩
  have ht : UniqueDiffOn ℝ slab := uniqueDiffOn_Icc (by norm_num)
  exact (JetBounds.fixed (hu.prod ht) ((isCompact_closedBall _ _).prod isCompact_Icc)
    (hv.mono (Set.prod_mono (Metric.closedBall_subset_ball (by norm_num))
      (Icc_subset_Icc_left (by norm_num))))).mono (regUnique M)
        (Set.prod_mono Metric.ball_subset_closedBall (Subset.refl _))

/-- At order k we use parabolic order 2k+2. The unscaled supremum S may
diverge, provided the amplitude c compensates for it. -/
lemma scaled_classical (M : Manifold) {l L : ℝ} (hl : 0 < l) (hL : l ≤ L)
    (v : ℕ → Fn M ℝ) (c S : ℕ → ℝ) {B : ℝ}
    (hc : ∀ᶠ i in atTop, 0 ≤ c i ∧ 0 ≤ S i ∧ c i * S i ≤ B)
    (hs : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (v i) (unitSpace M ×ˢ unitTime))
    (ha : ∀ k, ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ i in atTop, classical M k l L H (1/2) (S i) (v i)) :
    JetBounds (region M) (fun i => c i • v i) := by
  have hj := hs.mono fun i h => fixed_region h
  refine ⟨regUnique M, hj.mono fun i h =>
    h.smooth.exists.choose_spec.const_smul (c i), fun k => ?_⟩
  obtain ⟨H,hH,hh⟩ := ha (2*k)
  obtain ⟨C,hC,h⟩ := higher_theorem M (2*k) l L H (1/2) (1/2) hl hL hH
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨D,hD,hd⟩ := mixed_joint M k
  refine ⟨D*(C*|B|),by positivity,?_⟩
  filter_upwards [hc,hj,hh] with i hi hj' hh' z hz
  have hw := h _ hi.2.1 _ hh'
  rw [show -((1/2:ℝ)^2) = -1/4 by norm_num] at hw
  have hv := hj'.smooth.exists.choose_spec
  rw [iteratedFDerivWithin_const_smul_apply ((hv z hz).of_le (by simp)) (regUnique M) hz,
    norm_smul,Real.norm_of_nonneg hi.1]
  refine (mul_le_mul_of_nonneg_left (hd _ hj' _ (mul_nonneg hC.le hi.2.1) hw z hz) hi.1).trans ?_
  rw [mul_left_comm, mul_left_comm (c i)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hi.2.2.trans (le_abs_self _)) hC.le) hD

lemma const_seq {U Y : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {S : Set U} (hs : UniqueDiffOn ℝ S)
    {v : ℕ → Y} {y : Y} (h : Tendsto v atTop (𝓝 y)) :
    JetBounds S (fun i _ => v i) := by
  refine ⟨hs,Eventually.of_forall fun _ => contDiffOn_const,?_⟩
  rintro (_|n)
  · refine ⟨‖y‖+1,by positivity,?_⟩
    filter_upwards [h.norm.eventually (gt_mem_nhds (lt_add_one ‖y‖))] with i hi x hx
    simpa using hi.le
  · exact ⟨0,le_rfl,Eventually.of_forall fun _ _ _ => by simp [iteratedFDerivWithin_succ_const]⟩

lemma id_jets {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] {S : Set U}
    (hs : UniqueDiffOn ℝ S) (hk : IsCompact (closure S)) :
    JetBounds S (fun _ => (id : U → U)) := by
  refine ⟨hs,Eventually.of_forall fun _ => contDiffOn_id, fun k => ?_⟩
  have h : ContDiff ℝ ∞ (id : U → U) := contDiff_id
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn
    (h.continuous_iteratedFDeriv (m := k) (by simp)).continuousOn
  refine ⟨|C|,abs_nonneg _,Eventually.of_forall fun i z hz => ?_⟩
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hs (h.contDiffAt.of_le (by simp)) hz]
  exact (hC _ (subset_closure hz)).trans (le_abs_self _)

open KernelComparison in
/-- All cylinders have the same radius in rescaled coordinates. Compose the
fixed chart metric with their affine space-time maps before bounding the operator. -/
lemma uniform_operator (hg : IsFlow g (Icc a b)) (hab : a < b) (q : M)
    {r : ℝ} (hr : 0 < r) (hs : Metric.closedBall (chart q q) r ⊆ (chart q).target)
    (W : ℕ → Patch M a b) (ho : ∀ i, (W i).origin = q)
    (hR : ∀ i, (W i).radius = (W 0).radius)
    (hy : Tendsto (fun i => (W i).center) atTop (𝓝 (chart q q)))
    (ht : Tendsto (fun i => (W i).t) atTop (𝓝 b))
    (he : Tendsto (fun i => (W i).scale) atTop (𝓝 0)) :
    ∃ l : ℝ, 0 < l ∧ l ≤ l⁻¹ ∧ ∀ k, ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ i in atTop,
      IndexGeometry.GEO12.Localization.bounds (unitSpace M) unitTime k (1/2) l l⁻¹ H
        (heatOperator M (boxTimes (W i)) (sampleMetric (W i) id g)) := by
  let S := patchSlab (W 0)
  have hu := slab_unique (W 0)
  have hk : IsCompact (closure S) := by
    rw [show S = boxSet (W 0) ×ˢ boxTimes (W 0) from rfl,closure_prod_eq]
    exact (boxCompact _).prod isCompact_Icc.closure
  have hj : JetBounds S (fun i => patchLoc (W i)) := by
    let f := fun p : (X M × ℝ) × ℝ × X M × ℝ =>
      (p.1.1 + p.2.1 • p.2.2.1, p.1.2 - p.2.1^2 * p.2.2.2)
    exact ((const_seq hu (hy.prodMk_nhds ht)).pair
      ((const_seq hu he).pair (id_jets hu hk))).transform (g := f) (by unfold f; fun_prop)
  have hm : ∀ᶠ i in atTop, MapsTo (patchLoc (W i)) S
      (Metric.ball (chart q q) r ×ˢ Icc a b) := by
    have hh : ∀ᶠ i in atTop, ∀ z ∈ closure S, inPatch (W i) z.1 ∈ Metric.ball (chart q q) r := by
      have h : ∀ᶠ p in 𝓝 (chart q q,(0:ℝ)), ∀ z ∈ closure S, p.1 + p.2 • z.1 ∈ Metric.ball (chart q q) r := by
        apply hk.eventually_forall_of_forall_eventually
        intro z _
        have hc : ContinuousAt (fun w : (X M × ℝ) × X M × ℝ => w.1.1 + w.1.2 • w.2.1) ((chart q q,0),z) := by fun_prop
        apply hc.eventually
        simp only [zero_smul,add_zero]
        exact Metric.ball_mem_nhds _ hr
      exact (hy.prodMk_nhds he).eventually h
    filter_upwards [hh] with i hi z hz
    have hS : S = patchSlab (W i) := by simp only [S,patchSlab,boxSet,boxTimes,hR i]
    exact ⟨hi z (subset_closure hz),(patchLoc_maps (W i) (hS ▸ hz)).2⟩
  let P := fun i => sampleMetric (W i) id g
  have eq (i : ℕ) (z : X M × ℝ) : P i z = mat g q (patchLoc (W i) z) := by
    ext j k
    simp only [P,sampleMetric,pullMatrix,mat,Matrix.of_apply,ho]
    simp only [Pointed.pulledCoefficient, Pointed.coefficient,mfderiv_id]
    rfl
  have h := KernelComparison.bounds hg hab hr hs
  have hp : MetricBounds M S P := by
    refine ⟨hu,fun j k => (hj.comp (h.entries j k) hm).congr
      (Eventually.of_forall fun i z _ => by simp only [Function.comp_apply,eq]),?_⟩
    obtain ⟨m,hm',h'⟩ := h.lower
    refine ⟨m,hm',?_⟩
    filter_upwards [hm,h'] with i hi hi' z hz
    rw [eq]
    exact hi' _ (hi hz)
  obtain ⟨l,hl,hl',hell⟩ := uniform_inverse_elliptic (M := M)
    ((isCompact_closedBall (chart q q) r).prod (isCompact_Icc (a := a) (b := b)))
    (fun _ => mat g q) (mat g q)
    (fun z hz => chartPositive (g z.2) (hs hz.1))
    (fun _ z hz => (chartPositive (g z.2) (hs hz.1)).isHermitian)
    (fun j k => (entries hg q j k).continuousOn.mono (Set.prod_mono hs (Subset.refl _)))
    (fun _ _ => Metric.tendstoUniformlyOn_iff.mpr fun ε hε => Eventually.of_forall fun _ _ _ => by simpa using hε)
  refine ⟨l,hl,hl'.trans ((one_le_inv₀ hl).mpr hl'),fun k => ?_⟩
  obtain ⟨H,hH,hb⟩ := operator_bounds (W 0) hp (l := l) (L := l⁻¹) (by
    filter_upwards [hm,hell] with i hi hi' z hz
    rw [eq]
    exact hi' _ ⟨Metric.ball_subset_closedBall (hi hz).1,(hi hz).2⟩) k
  refine ⟨H,hH,?_⟩
  filter_upwards [hb] with i hi
  rw [show boxTimes (W i) = boxTimes (W 0) by unfold boxTimes; rw [hR i]]
  exact hi

variable {u : ℝ → M → ℝ} {V : ∀ t, Volume (g t)} {q : M}
lemma sequence_kernel (hg : IsFlow g (Icc a b)) (hu : Kernel V a b q u) :
    kernels (A := fun _ => M) (fun _ => g) (fun _ => Icc a b) b (fun _ => u) := by
  have h : Icc a b ∩ Iio b = Ico a b := by ext; simp; grind
  intro i
  refine ⟨hg,by rw [h]; exact hu.1,?_⟩
  rw [h]
  intro t ht
  obtain ⟨hn,hm⟩ := hu.2.1 t ht
  refine ⟨hn,V t,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.of_integral_ne_zero
    (hm.trans_ne one_ne_zero)) (Eventually.of_forall hn),hm,ENNReal.ofReal_one]

def reading (W : Patch M a b) (u : ℝ → M → ℝ) : Fn M ℝ :=
  fun z => u (W.t - W.scale^2*z.2) ((chart W.origin).symm (W.center + W.scale • z.1))

lemma patch_solutions (hg : IsFlow g (Icc a b)) (hu : Kernel V a b q u)
    (W : Patch M a b) :
    SlabEquation W (sampleMetric W id g) (reading W u) ∧
    Regular (M := M) (unitSpace M) unitTime 2 (reading W u) ∧
    localNorm (M := M) (unitSpace M) unitTime 2 (1/2) (reading W u) < ⊤ := by
  obtain ⟨i,hi,hs⟩ := ((sample_equation _ (stationary q hg) (sequence_kernel hg hu) W).and
    (sample_smooth _ (stationary q hg) (sequence_kernel hg hu) W)).exists
  have hf := finite_sample W _ hs
  exact ⟨hi,hf.1,hf.2.1⟩

lemma cylinder_jets (hc : Closed M) (hg : IsFlow g (Icc a b)) (hab : a < b)
    (hu : Kernel V a b q u) (W : ℕ → Patch M a b) (ho : ∀ i, (W i).origin = q)
    (hR : ∀ i, (W i).radius = (W 0).radius)
    (hy : Tendsto (fun i => (W i).center) atTop (𝓝 (chart q q)))
    (ht : Tendsto (fun i => (W i).t) atTop (𝓝 b))
    (he : Tendsto (fun i => (W i).scale) atTop (𝓝 0))
    (c S : ℕ → ℝ) {B : ℝ}
    (hb : ∀ᶠ i in atTop, 0 ≤ c i ∧ 0 ≤ S i ∧ c i * S i ≤ B)
    (hs : ∀ᶠ i in atTop, ∀ z ∈ unitSpace M ×ˢ unitTime, ‖reading (W i) u z‖ ≤ S i) :
    JetBounds (region M) (fun i => c i • reading (W i) u) := by
  obtain ⟨r,hr,hr'⟩ := KernelComparison.chart_radius hc q
  obtain ⟨l,hl,hL,h⟩ := uniform_operator hg hab q hr hr' W ho hR hy ht he
  refine scaled_classical M hl hL _ _ _ hb (Eventually.of_forall fun i =>
    (patch_solutions hg hu (W i)).1.smooth.mono (unit_subset _)) ?_
  intro k
  obtain ⟨H,hH,h'⟩ := h k
  refine ⟨H,hH,?_⟩
  filter_upwards [h',hs] with i hi hi'
  obtain ⟨heq,hreg,hn⟩ := patch_solutions hg hu (W i)
  exact ⟨⟨_,hi,heq.solves_unit⟩,hreg,hn,iSup_le fun z => iSup_le fun hz =>
    ENNReal.ofReal_le_ofReal (hi' _ hz)⟩

section
variable {U Y : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma shrink {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) {K : Set U} (hk : IsCompact K)
    {P : U → Prop} (h : ∀ᶠ x in 𝓝 (0:U), P x) :
    ∀ᶠ i in atTop, ∀ x ∈ K, P (e i • x) := by
  refine he.eventually (p := fun a => ∀ x ∈ K, P (a • x)) ?_
  apply hk.eventually_forall_of_forall_eventually
  intro x _
  have hc : ContinuousAt (fun p : ℝ × U => p.1 • p.2) (0,x) := by fun_prop
  exact hc.eventually (by simpa using h)

/-- Subtract the value at p before dividing by the scale. The scale cancels
in the first derivative, and the mean value inequality then controls order zero. -/
lemma zoom_jets {f : U → Y} (hf : ∀ᶠ x in 𝓝 (0 : U), ContDiffAt ℝ ∞ f x)
    (p : U) {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) (hp : ∀ᶠ i in atTop, 0 < e i) :
    JetBounds (Metric.ball p 1) (fun i x => (e i)⁻¹ • (f (e i • x) - f (e i • p))) := by
  let S := Metric.ball p 1
  let v := fun i (x : U) => (e i)⁻¹ • (f (e i • x) - f (e i • p))
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hf
  let K := Metric.closedBall (0 : U) r
  have h : ∀ {x}, x ∈ K → ContDiffAt ℝ ∞ f x := fun {_} hx => h hx
  have hu : UniqueDiffOn ℝ K := uniqueDiffOn_convex (convex_closedBall _ _)
    ⟨_,mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ hr)⟩
  have hm : ∀ᶠ i in atTop, MapsTo (fun x => e i • x) S K :=
    (shrink he (isCompact_closedBall p 1) (P := fun y => y ∈ K)
      (Metric.closedBall_mem_nhds _ hr)).mono fun i hi x hx => hi x (Metric.ball_subset_closedBall hx)
  have hs : UniqueDiffOn ℝ S := Metric.isOpen_ball.uniqueDiffOn
  have hj : JetBounds S (fun i x => e i • x) :=
    ((const_seq hs he).pair (id_jets hs (by unfold S; rw [closure_ball _ one_ne_zero]; exact isCompact_closedBall _ _)
      )).transform (g := fun z : ℝ × U => z.1 • z.2) (by fun_prop)
  have hd : JetBounds S (fun i x => fderiv ℝ f (e i • x)) :=
    hj.comp (JetBounds.fixed hu (isCompact_closedBall _ _)
      (fun x hx => ((h hx).fderiv_right (m := ∞) (by simp)).contDiffWithinAt)) hm
  have hv : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (v i) S := by
    filter_upwards [hm,hj.smooth] with i hi hi'
    have hc : ContDiffOn ℝ ∞ f K := fun x hx => (h hx).contDiffWithinAt
    exact ((hc.comp hi' hi).sub contDiffOn_const).const_smul (e i)⁻¹
  have hdv : JetBounds S (fun i => fderivWithin ℝ (v i) S) := by
    apply hd.congr
    filter_upwards [hm,hp] with i hi hi' x hx
    have hd' := ((h (hi hx)).differentiableAt (by simp)).hasFDerivAt
    have hl : HasFDerivAt (fun y => e i • y) (e i • ContinuousLinearMap.id ℝ U) x :=
      (hasFDerivAt_id x).const_smul (e i)
    have hv' := (((hd'.comp x hl).sub_const (f (e i • p))).const_smul (e i)⁻¹)
    refine (hv'.hasFDerivWithinAt.fderivWithin (hs x hx)).trans ?_
    ext y
    simp [inv_smul_smul₀ hi'.ne']
  refine ⟨hs,hv,?_⟩
  rintro (_|k)
  · obtain ⟨C,hC,hb⟩ := hdv.values
    refine ⟨C,hC,?_⟩
    filter_upwards [hv,hb] with i hi hb' x hx
    have hw := (convex_ball p (1:ℝ)).norm_image_sub_le_of_norm_fderivWithin_le
      (hi.differentiableOn (by simp)) hb' (Metric.mem_ball_self one_pos) hx
    rw [show v i p = 0 by simp [v],sub_zero,← dist_eq_norm] at hw
    rw [norm_iteratedFDerivWithin_zero]
    exact hw.trans (mul_le_of_le_one_right hC (Metric.mem_ball.mp hx).le)
  · obtain ⟨C,hC,hb⟩ := hdv.bound k
    exact ⟨C,hC,hb.mono fun i hi x hx => by
      simpa only [norm_iteratedFDerivWithin_fderivWithin hs hx] using hi x hx⟩
end

lemma make_patches (hc : Closed M) (hab : a < b) (q : M)
    (y : ℕ → X M) (hy : Tendsto y atTop (𝓝 (chart q q)))
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) (hpos : ∀ᶠ i in atTop, 0 < e i)
    {R d r : ℝ} (hR : 2 < R) (hfit : ∀ x : X M, ‖x‖ < 1 →
      ‖(WithLp.toLp 2 x : E M.dim)‖ < R/2)
    (hr : 0 < r) (hd : r^2*R^2 < d) :
    ∃ W : ℕ → Patch M a b, (∀ i, (W i).origin = q) ∧ (∀ i, (W i).radius = R) ∧
    ∀ᶠ i in atTop, (W i).center = y i ∧ (W i).t = b-e i^2*d ∧ (W i).scale = e i*r := by
  obtain ⟨ρ,hρ,hsub⟩ := KernelComparison.chart_radius hc q
  have ht : Tendsto (fun i => b-e i^2*d) atTop (𝓝 b) := by
    simpa using (tendsto_const_nhds (x := b)).sub ((he.pow 2).mul_const d)
  have hs : Tendsto (fun i => e i*r*R + dist (y i) (chart q q)) atTop (𝓝 0) := by
    simpa using ((he.mul_const r).mul_const R).add (hy.dist (tendsto_const_nhds (x := chart q q)))
  have hw : ∀ᶠ i in atTop, ∃ W : Patch M a b, W.origin = q ∧ W.radius = R ∧
      W.center = y i ∧ W.t = b-e i^2*d ∧ W.scale = e i*r := by
    filter_upwards [ht.eventually (lt_mem_nhds hab),hs.eventually (gt_mem_nhds hρ),hpos]
      with i hi hi' hp
    have ha : b-e i^2*d + (e i*r)^2*R^2 < b := by
      nlinarith [mul_lt_mul_of_pos_left hd (sq_pos_of_pos hp)]
    refine ⟨⟨q,y i,b-e i^2*d,e i*r,R,mul_pos hp hr,hR,hfit,hi.le,ha,?_⟩,rfl,rfl,rfl,rfl,rfl⟩
    intro v hv
    rw [(Scale.openTarget hc q).interior_eq]
    apply hsub
    apply Metric.ball_subset_closedBall
    rw [Metric.mem_ball]
    refine (dist_triangle _ (y i) _).trans_lt (lt_of_le_of_lt (add_le_add_left ?_ _) hi')
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (mul_pos hp hr).le]
    exact mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ R)).mpr
      fun j => (PiLp.norm_apply_le v j).trans hv) (mul_pos hp hr).le
  obtain ⟨N,hN⟩ := eventually_atTop.1 hw
  choose W ho hR' h using fun i => hN (max i N) (le_max_right _ _)
  refine ⟨W,ho,hR',?_⟩
  filter_upwards [eventually_ge_atTop N] with i hi
  simpa only [max_eq_left hi] using h i


lemma patch_values (hc : Closed M) (hm : ConnectedSpace M)
    (hg : IsFlow g (Icc a b)) (hab : a < b) (hu : Kernel V a b q u)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) (hpos : ∀ᶠ i in atTop, 0 < e i)
    {r d : ℝ} (hd : r^2 < d) (W : ℕ → Patch M a b)
    (hw : ∀ᶠ i in atTop, (W i).t = b-e i^2*d ∧ (W i).scale = e i*r) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ i in atTop, ∀ z ∈ unitSpace M ×ˢ unitTime,
      ‖reading (W i) u z‖ ≤ B / e i ^ M.dim := by
  obtain ⟨v,_,_,huniq,_,C,δ,hC,hδ,h⟩ := (existsUnique hc hm g a b hab hg).2 V q
  have hd' := sub_pos.mpr hd
  refine ⟨C*(d-r^2)^(-(M.dim:ℝ)/2),by positivity,?_⟩
  have ht : Tendsto (fun i => e i^2*d) atTop (𝓝 0) := by simpa using (he.pow 2).mul_const d
  filter_upwards [hw,hpos,ht.eventually (gt_mem_nhds hδ)] with i hi hp hδ' z hz
  let t := (W i).t - (W i).scale^2*z.2
  let s := d+r^2*z.2
  have hs : d-r^2 ≤ s := by
    have h₁ : -1 ≤ z.2 := hz.2.1
    unfold s
    nlinarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg r)]
  have hsd : s ≤ d := add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
    (sq_nonneg r) hz.2.2)
  have hsp := hd'.trans_le hs
  have heq : b-t = e i^2*s := by unfold t s; rw [hi.1,hi.2]; ring
  have htime := patch_time (W i) (unit_subset (W i) hz).2
  have ht' : t ∈ Ico a b := ⟨htime.1.1,htime.2⟩
  have hb := (h t ht' (by rw [heq]; exact
    (mul_le_mul_of_nonneg_left hsd (sq_nonneg _)).trans hδ'.le)).1
  rw [heq,← huniq u hu ht'] at hb
  let x := (chart (W i).origin).symm ((W i).center + (W i).scale • z.1)
  change ‖u t x‖ ≤ _
  rw [Real.norm_of_nonneg ((hu.2.1 t ht').1 x), le_div_iff₀ (by positivity),mul_comm]
  refine (mul_le_mul_of_nonneg_left (hb x) (pow_nonneg hp.le _)).trans ?_
  rw [mul_left_comm, Real.mul_rpow (sq_nonneg _) hsp.le, ← mul_assoc (e i ^ M.dim),
    ← Real.rpow_natCast_mul hp.le, Nat.cast_ofNat,
    show (2:ℝ) * (-(M.dim : ℝ)/2) = -(M.dim:ℝ) by ring,
    Real.rpow_neg hp.le, Real.rpow_natCast, mul_inv_cancel₀ (by positivity), one_mul]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hd' hs
    (by exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num))) hC.le

lemma choose_scale (s R : ℝ) (hs : 0 < s) (hR : 2 < R) :
    ∃ r d : ℝ, 0 < r ∧ r^2*R^2 < d ∧ r^2 < d ∧ (s-d)/r^2 = -1/8 := by
  have ht : ContinuousAt (fun r : ℝ => r^2*R^2) 0 := by fun_prop
  have hh : ∀ᶠ r in 𝓝[>] (0:ℝ), r^2*R^2 < s :=
    ht.continuousWithinAt.eventually (gt_mem_nhds (by simpa using hs))
  obtain ⟨r,hr,h⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and hh).exists
  change 0 < r at hr
  refine ⟨r,s+r^2/8,hr,by nlinarith,?_,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ R^2 by nlinarith) (sq_nonneg r)]
  · field_simp
    <;> ring

lemma chart_germ {Z : E M.dim → M} (hZ : Z 0 = q)
    (hs : ∀ᶠ y in 𝓝 0, ContMDiffAt 𝓘(ℝ, E M.dim) M.model ∞ Z y) :
    (∀ᶠ z : ℝ × E M.dim in 𝓝 0, Z z.2 ∈ (chart q).source) ∧
    ∀ᶠ z : ℝ × E M.dim in 𝓝 0, ContDiffAt ℝ ∞ (fun w : ℝ × E M.dim => chart q (Z w.2)) z := by
  have ht : Tendsto (fun z : ℝ × E M.dim => Z z.2) (𝓝 0) (𝓝 q) := by
    rw [← hZ]
    exact hs.self_of_nhds.continuousAt.tendsto.comp continuous_snd.continuousAt
  have hm := ht.eventually (isOpen_extChartAt_source (I := M.model) q |>.mem_nhds
    (mem_extChartAt_source (I := M.model) q))
  refine ⟨hm,?_⟩
  have hh : ∀ᶠ z : ℝ × E M.dim in 𝓝 0, ContMDiffAt 𝓘(ℝ, E M.dim) M.model ∞ Z z.2 :=
    (continuous_snd.tendsto (0 : ℝ × E M.dim)).eventually hs
  filter_upwards [hh,hm] with z hz h
  have hc := (contMDiffOn_extChartAt (I := M.model) (x := q) (n := ∞)).contMDiffAt
    ((chartAt _ q).open_source.mem_nhds (show Z z.2 ∈ (chartAt _ q).source from by rw [← extChartAt_source (I := M.model)]; exact h))
  exact (hc.comp z (hz.comp z contDiffAt_snd.contMDiffAt)).contDiffAt

abbrev Domain (M : Manifold) := ℝ × E M.dim
def rescaleMap (f : Domain M → X M) (p : Domain M) (r d ε : ℝ) (z : Domain M) :
    X M × ℝ := (r⁻¹ • (ε⁻¹ • (f (ε • z) - f (ε • p))), (z.1-d)/r^2)

lemma into_region {f : Domain M → X M} (hf : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ f z)
    (p : Domain M) {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hpos : ∀ᶠ i in atTop, 0 < e i) {r d : ℝ} (hd : (p.1-d)/r^2 = -1/8) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      JetBounds (Metric.ball p δ) (fun i => rescaleMap f p r d (e i)) ∧
      ∀ᶠ i in atTop, MapsTo (rescaleMap f p r d (e i)) (Metric.ball p δ) (region M) := by
  have h : JetBounds (Metric.ball p 1) (fun i => rescaleMap f p r d (e i)) := by
    have hi := id_jets (Metric.isOpen_ball (x := p) (ε := 1)).uniqueDiffOn
      (by rw [closure_ball _ one_ne_zero]; exact isCompact_closedBall _ _)
    exact ((zoom_jets hf p he hpos).pair hi).transform
      (g := fun w : X M × Domain M => (r⁻¹ • w.1, (w.2.1-d)/r^2)) (by fun_prop)
  obtain ⟨C,hC,hb⟩ := h.lipschitz (convex_ball _ _)
  let δ := min 1 ((1/8)/(C+1))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 := min_le_left _ _
  refine ⟨δ,hδ,hδ',h.mono Metric.isOpen_ball.uniqueDiffOn (Metric.ball_subset_ball hδ'),?_⟩
  filter_upwards [hb] with i hi z hz
  have hh := hi z (Metric.ball_subset_ball hδ' hz) p (Metric.mem_ball_self one_pos)
  have ha : C * dist z p < 1/8 := by
    have hl := (lt_div_iff₀ (by positivity : 0 < C+1)).mp
      ((Metric.mem_ball.mp hz).trans_le (min_le_right _ _))
    nlinarith [dist_nonneg (x := z) (y := p)]
  rw [show rescaleMap f p r d (e i) p = (0,-1/8) by simp [rescaleMap,hd],
    Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_zero] at hh
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp (hh.trans_lt ha)
  rw [Real.norm_eq_abs,abs_lt] at h₂
  exact ⟨by rw [disk,Metric.mem_ball,dist_zero_right]; exact h₁.trans (by norm_num),
    by exact ⟨by linarith,by linarith⟩⟩

lemma scale_identity (Z : E M.dim → M) (p z : Domain M) (W : Patch M a b)
    {ε r d : ℝ} (hp : 0 < ε) (hr : 0 < r) (ho : W.origin = q)
    (hy : W.center = chart q (Z (ε • p.2))) (ht : W.t = b-ε^2*d)
    (he : W.scale = ε*r) (hz : Z (ε • z.2) ∈ (chart q).source) :
    scaled b u Z ε z = (ε^M.dim • reading W u)
      (rescaleMap (M := M) (fun w => chart q (Z w.2)) p r d ε z) := by
  simp only [scaled,Pi.smul_apply,reading,rescaleMap,Prod.smul_snd,smul_eq_mul,ho,hy,ht,he]
  rw [show b-ε^2*d-(ε*r)^2*((z.1-d)/r^2) = b-ε^2*z.1 by field_simp; ring,
    mul_smul,smul_inv_smul₀ hr.ne',smul_inv_smul₀ hp.ne',add_sub_cancel,
    (chart q).left_inv hz]

/-- Center a shrinking chart cylinder at the spatial image of p and place p
at time -1/8 inside the smaller cylinder. The chart need only be smooth near zero. -/
lemma local_jets (hc : Closed M) (hm : ConnectedSpace M)
    (hg : IsFlow g (Icc a b)) (hab : a < b) (hu : Kernel V a b q u)
    {Z : E M.dim → M} (hZ : Z 0 = q)
    (hs : ∀ᶠ y in 𝓝 0, ContMDiffAt 𝓘(ℝ, E M.dim) M.model ∞ Z y)
    (p : Domain M) (hp : 0 < p.1) {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (hpos : ∀ᶠ i in atTop, 0 < e i) :
    ∃ δ : ℝ, 0 < δ ∧ JetBounds (Metric.ball p δ) (fun i => scaled b u Z (e i)) := by
  let f := fun z : Domain M => chart q (Z z.2)
  obtain ⟨hmem,hf⟩ := chart_germ hZ hs
  have hy : Tendsto (fun i => f (e i • p)) atTop (𝓝 (chart q q)) := by
    have h₀ : f 0 = chart q q := by simp [f,hZ]
    rw [← h₀]
    exact hf.self_of_nhds.continuousAt.tendsto.comp (by simpa using he.smul_const p)
  obtain ⟨R,hR,hfit⟩ := radius_exists M
  obtain ⟨r,d,hr,hd,hd',hdiv⟩ := choose_scale p.1 R hp hR
  obtain ⟨W,ho,hw,hW⟩ := make_patches hc hab q _ hy he hpos hR hfit hr hd
  obtain ⟨B,hB,hval⟩ := patch_values hc hm hg hab hu he hpos hd' W (hW.mono fun _ h => h.2)
  have hj : JetBounds (region M) (fun i => e i ^ M.dim • reading (W i) u) := by
    refine cylinder_jets hc hg hab hu W ho (fun i => (hw i).trans (hw 0).symm)
      (hy.congr' (hW.mono fun _ h => h.1.symm)) ?_ ?_
      (fun i => e i ^ M.dim) (fun i => B/e i ^ M.dim) (B := B) ?_ hval
    · have ht : Tendsto (fun i => b-e i^2*d) atTop (𝓝 b) := by
        simpa using (tendsto_const_nhds (x := b)).sub ((he.pow 2).mul_const d)
      exact ht.congr' (hW.mono fun _ h => h.2.1.symm)
    · have ht : Tendsto (fun i => e i*r) atTop (𝓝 0) := by simpa using he.mul_const r
      exact ht.congr' (hW.mono fun _ h => h.2.2.symm)
    · filter_upwards [hpos] with i hi
      exact ⟨by positivity,by positivity,(mul_div_cancel₀ B (by positivity : e i ^ M.dim ≠ 0)).le⟩
  obtain ⟨δ,hδ,_,hmap,hin⟩ := into_region (M := M) (f := f) hf p he hpos hdiv
  refine ⟨δ,hδ,(hmap.comp hj hin).congr ?_⟩
  filter_upwards [hpos,hW,shrink he (isCompact_closedBall p δ) hmem] with i hi hwi hmi z hz
  exact scale_identity Z p z (W i) hi hr (ho i) hwi.1 hwi.2.1 hwi.2.2
    (hmi z (Metric.ball_subset_closedBall hz))

/-- Failure of a uniform bound would produce unbounded derivatives along a
sequence of scales tending to zero and points converging in K after extraction. -/
lemma compact_bound {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {K : Set U} (hk : IsCompact K) (v : ℝ → U → ℝ)
    (h : ∀ p ∈ K, ∀ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) → (∀ᶠ i in atTop, 0 < e i) →
      ∃ δ : ℝ, 0 < δ ∧ JetBounds (Metric.ball p δ) (fun i => v (e i))) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p ∈ K, ‖iteratedFDeriv ℝ k (v ε) p‖ ≤ C := by
  by_contra hn
  have bad (n : ℕ) : ∃ ε : ℝ, 0 < ε ∧ ε < 1/((n:ℝ)+1) ∧
      ∃ p ∈ K, (n:ℝ)+1 < ‖iteratedFDeriv ℝ k (v ε) p‖ := by
    by_contra! h'
    refine hn ⟨n+1,by positivity,?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by positivity : (0:ℝ) < 1/((n:ℝ)+1)))] with ε he he'
    exact h' ε he he'
  choose e he he' x hx hbad using bad
  have ht : Tendsto e atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun i => (he i).le) (fun i => (he' i).le)
  obtain ⟨p,hp,σ,hσ,hs⟩ := hk.tendsto_subseq hx
  obtain ⟨δ,hδ,hj⟩ := h p hp (e ∘ σ) (ht.comp hσ.tendsto_atTop)
    (Eventually.of_forall fun i => he _)
  obtain ⟨C,_,hc⟩ := hj.bound k
  obtain ⟨i,hi,hm,hl⟩ := (hc.and ((hs.eventually (Metric.ball_mem_nhds _ hδ)).and
    ((tendsto_natCast_atTop_atTop.comp hσ.tendsto_atTop).eventually (eventually_gt_atTop C)))).exists
  have hb := hi _ hm
  rw [iteratedFDerivWithin_of_isOpen k Metric.isOpen_ball hm] at hb
  exact (not_lt_of_ge hb) ((lt_trans hl (lt_add_one _)).trans (hbad (σ i)))

end IndexGeometry.GEO12.TerminalEntropy.Rescaling

namespace IndexGeometry.GEO12.TerminalEntropy

theorem derivativeBounds : derivativeBoundsType := by
  intro M hc hm g a b hab hg V q u hu Z hZ hs _ K hk hK k
  exact Rescaling.compact_bound hk (scaled b u Z)
    (fun p hp _ he he' => Rescaling.local_jets hc hm hg hab hu hZ hs p (hK hp).1 he he') k

end IndexGeometry.GEO12.TerminalEntropy
