import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DRays
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.TubularLocalGeometry
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.BundleTubularGlobalization
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.MetricSpace.HausdorffDistance
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DRayTubes
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Compactness.LocallyFinite
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTransport

namespace JointTopology.RayTubes
open SmoothManifolds Set Filter Topology MorseData
open scoped ContDiff
noncomputable section
universe u
variable {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold m a M} {P Q : Set M} {h : M → ℝ}

theorem escape_of_oscillation (hc : ∀ b, IsCompact (sublevel h b))
    {r : ℝ → M} (hp : ∀ K, IsCompact K → IsCompact (Ici (-1 : ℝ) ∩ r ⁻¹' K))
    {e : OpenPartialHomeomorph (Cylinder m) M}
    (ho : ∀ x ∈ e.source, |h (e x) - h (r x.2)| < 1)
    (b : ℝ) : ∃ T : ℝ, ∀ x ∈ e.source, T ≤ x.2 → b < h (e x) := by
  obtain ⟨t, ht⟩ := (hp _ (hc (b + 1))).bddAbove
  refine ⟨max t (-1) + 1, fun x hx hs => ?_⟩
  have hh := (abs_lt.mp (ho x hx)).1
  by_contra! hb
  have h1 := le_max_left t (-1)
  have h2 := le_max_right t (-1)
  have h3 := ht (show x.2 ∈ Ici (-1 : ℝ) ∩ r ⁻¹' sublevel h (b+1) from
    ⟨show -1 ≤ x.2 by linarith, show h (r x.2) ≤ b+1 by linarith⟩)
  linarith

theorem finite_of_oscillation (hh : Continuous h) (hc : ∀ b, IsCompact (sublevel h b))
    {r : P → ℝ → M} (hf : LocallyFinite (fun p => r p '' Ici (-1 : ℝ)))
    {e : P → OpenPartialHomeomorph (Cylinder m) M}
    (hs : ∀ p x, x ∈ (e p).source → -1 < x.2)
    (ho : ∀ p x, x ∈ (e p).source → |h (e p x) - h (r p x.2)| < 1) :
    LocallyFinite (fun p => (e p).target) := by
  intro y
  refine ⟨h ⁻¹' Iio (h y + 1), hh.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by linarith)),
    (hf.finite_nonempty_inter_compact (hc (h y + 2))).subset ?_⟩
  rintro p ⟨z,hz,hzy⟩
  have hx := (e p).map_target hz
  have h1 := (abs_lt.mp (ho p _ hx)).1
  rw [(e p).right_inv hz] at h1
  change h z < h y + 1 at hzy
  exact ⟨_, ⟨_, (hs p _ hx).le, rfl⟩, show h (r p ((e p).symm z).2) ≤ h y + 2 by linarith⟩

theorem closedStrip_of_escape [T2Space M] (hh : Continuous h)
    {e : OpenPartialHomeomorph (Cylinder m) M}
    (hd : Metric.closedBall 0 2 ×ˢ Ioi (-1 : ℝ) ⊆ e.source)
    (he : ∀ b, ∃ T : ℝ, ∀ x ∈ e.source, T ≤ x.2 → b < h (e x))
    (t : ℝ) (ht : -1 < t) : IsClosed (e '' (Metric.closedBall 0 2 ×ˢ Ici t)) := by
  apply isClosed_of_closure_subset
  intro y hy
  obtain ⟨T,hT⟩ := he (h y + 1)
  have hs : Metric.closedBall 0 2 ×ˢ Icc t T ⊆ e.source :=
    fun _ hx => hd ⟨hx.1, ht.trans_le hx.2.1⟩
  have hk := ((isCompact_closedBall (0 : Transverse m) 2).prod
    (isCompact_Icc (a := t) (b := T))).image_of_continuousOn (e.continuousOn.mono hs)
  have hsub : (h ⁻¹' Iio (h y + 1)) ∩ e '' (Metric.closedBall 0 2 ×ˢ Ici t) ⊆
      e '' (Metric.closedBall 0 2 ×ˢ Icc t T) := by
    rintro _ ⟨hl,x,hx,rfl⟩
    exact ⟨x, ⟨hx.1,hx.2, le_of_not_gt fun hgt =>
      (hT x (hd ⟨hx.1,ht.trans_le hx.2⟩) hgt.le).not_ge (le_of_lt hl)⟩, rfl⟩
  obtain ⟨x,hx,rfl⟩ := (closure_minimal hsub hk.isClosed)
    ((isOpen_Iio.preimage hh).inter_closure ⟨show h y < h y + 1 by linarith,hy⟩)
  exact ⟨x,⟨hx.1,hx.2.1⟩,rfl⟩

/-- Smooth minorant for a tube on the open parameter interval.
The logarithmic coordinate lets the partition of unity live on all of ℝ. -/
theorem smoothRadius {U : Set (Cylinder m)} (hu : IsOpen U)
    (ha : ∀ s : ℝ, -1 < s → (0,s) ∈ U) :
    ∃ R : ℝ → ℝ, ContDiffOn ℝ ∞ R (Ioi (-1 : ℝ)) ∧
      ∀ s : ℝ, -1 < s → 0 < R s ∧ ∀ z, ‖z‖ ≤ 2 * R s → (z,s) ∈ U := by
  let f := fun t : ℝ => Real.exp t - 1
  let A := fun t : ℝ => {r : ℝ | 0 < r ∧ ∀ z : Transverse m, ‖z‖ ≤ 2*r → (z,f t) ∈ U}
  have cv : ∀ t, Convex ℝ (A t) := by
    intro t
    rw [convex_iff_ordConnected, ordConnected_iff]
    intro x hx y hy _ r hr
    exact ⟨hx.1.trans_le hr.1, fun z hz => hy.2 z (hz.trans (by gcongr; exact hr.2))⟩
  have loc : ∀ t : ℝ, ∃ r, ∀ᶠ u in 𝓝 t, r ∈ A u := by
    intro t
    obtain ⟨ε,hε,hb⟩ := Metric.isOpen_iff.mp hu (0,f t) (ha _ (by
      dsimp [f]; linarith [Real.exp_pos t]))
    refine ⟨ε/4, ?_⟩
    have hf : Continuous f := Real.continuous_exp.sub continuous_const
    filter_upwards [hf.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (f t) hε)] with u h
    refine ⟨by positivity, fun z hz => hb ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right]
    exact ⟨by linarith,h⟩
  obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const
    (modelWithCornersSelf ℝ ℝ) (n := ⊤) cv loc
  have hd : ContDiff ℝ ∞ (fun t => g t) := contMDiff_iff_contDiff.mp g.contMDiff
  refine ⟨fun s => g (Real.log (s+1)), fun s hs => ?_, fun s hs => ?_⟩
  · change -1 < s at hs
    exact (hd.contDiffAt.comp s ((contDiffAt_id.add contDiffAt_const).log
      (show s + 1 ≠ 0 by linarith))).contDiffWithinAt
  · have he : f (Real.log (s+1)) = s := by
      simp [f,Real.exp_log (show 0 < s+1 by linarith)]
    simpa only [A,he,mem_ofPred_eq] using hg (Real.log (s+1))

/-- Smooth frames along the whole open arc from local normal bases.
Radial transport from zero gives one frame without exhaustion choices. -/
theorem intervalFrame {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (K : ℝ → Submodule ℝ E) (k : ℕ)
    (hl : ∀ x ∈ Ioi (-1 : ℝ), ∃ V : Set ℝ, IsOpen V ∧ x ∈ V ∧
      ∃ b : Fin k → ℝ → E, (∀ i, ContDiffOn ℝ ∞ (b i) V) ∧
      ∀ y ∈ V ∩ Ioi (-1 : ℝ), ∃ B : Module.Basis (Fin k) ℝ (K y), ∀ i, (B i).val = b i y) :
    ∃ b : ℝ → Fin k → E, (∀ i, ContDiffOn ℝ ∞ (fun t => b t i) (Ioi (-1 : ℝ))) ∧
      ∀ t ∈ Ioi (-1 : ℝ), Transport.Frame (K t) (b t) := by
  obtain ⟨⟨U,hu,hs,P,hp,hk⟩,hb⟩ := Transport.projectionOfBasis _ K k hl
  have hz : (0 : ℝ) ∈ Ioi (-1 : ℝ) := by norm_num
  obtain ⟨b, hbase⟩ := (hb 0 hz).2
  obtain ⟨e,he,hf⟩ := Transport.radial _ U (convex_Ioi _) hu hs K P hp hk k
    (fun t ht => (hb t ht).1) 0 hz b hbase
  refine ⟨e 1, fun i => ?_, fun t ht => ?_⟩
  · obtain ⟨V,_,hv,hd⟩ := he i
    exact hd.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun t ht => hv ⟨⟨zero_le_one,le_rfl⟩,ht⟩)
  · simpa using (hf t ht).2.2 1 ⟨zero_le_one,le_rfl⟩


def scale (R : ℝ → ℝ) (x : Cylinder m) : Cylinder m := (R x.2 • x.1, x.2)

theorem scale_smooth {R : ℝ → ℝ} {x : Cylinder m}
    (hr : ContDiffAt ℝ ∞ R x.2) : ContDiffAt ℝ ∞ (scale R) x :=
  ((hr.comp x contDiffAt_snd).smul contDiffAt_fst).prodMk contDiffAt_snd

theorem rescale {e : OpenPartialHomeomorph (Cylinder m) M}
    (he : SmoothChart S e) {U : Set (Cylinder m)} (hu : IsOpen U)
    (hs : U ⊆ e.source) (ht : ∀ x ∈ U, -1 < x.2)
    (ha : ∀ s : ℝ, -1 < s → (0,s) ∈ U) :
    ∃ d : OpenPartialHomeomorph (Cylinder m) M, SmoothChart S d ∧
      Metric.closedBall 0 2 ×ˢ Ioi (-1 : ℝ) ⊆ d.source ∧
      (∀ s : ℝ, d (0,s) = e (0,s)) ∧ d.target ⊆ e.target ∧
      ∀ x ∈ d.source, ∃ y ∈ U, y.2 = x.2 ∧ d x = e y := by
  obtain ⟨R,hR,hfit⟩ := smoothRadius hu ha
  let V : Set (Cylinder m) := Prod.snd ⁻¹' Ioi (-1 : ℝ)
  have hv : IsOpen V := isOpen_Ioi.preimage continuous_snd
  have hd : ∀ x ∈ V, ContDiffAt ℝ ∞ R x.2 :=
    fun x hx => hR.contDiffAt (isOpen_Ioi.mem_nhds hx)
  have hi : ∀ x ∈ V, ContDiffAt ℝ ∞ (scale R⁻¹) x :=
    fun x hx => scale_smooth ((hd x hx).inv (hfit _ hx).1.ne')
  have hf : ContinuousOn (scale R) V :=
    fun x hx => (scale_smooth (hd x hx)).continuousAt.continuousWithinAt
  have ri : ∀ x ∈ U, scale R (scale R⁻¹ x) = x := by
    intro x hx
    simp [scale, smul_smul, (hfit _ (ht x hx)).1.ne']
  let f : OpenPartialHomeomorph (Cylinder m) (Cylinder m) :=
    { toFun := scale R
      invFun := scale R⁻¹
      source := V ∩ scale R ⁻¹' U
      target := U
      map_source' := fun _ hx => hx.2
      map_target' := fun x hx => ⟨ht x hx, show scale R (scale R⁻¹ x) ∈ U by rwa [ri x hx]⟩
      left_inv' := by
        intro x hx
        simp [scale, smul_smul, (hfit _ hx.1).1.ne']
      right_inv' := ri
      continuousOn_toFun := hf.mono inter_subset_left
      continuousOn_invFun := fun x hx => (hi x (ht x hx)).continuousAt.continuousWithinAt
      open_source := hf.isOpen_inter_preimage hv hu
      open_target := hu }
  refine ⟨f.trans e, ?_, ?_, ?_, fun _ hx => hx.1, fun x hx => ⟨f x,hx.1.2,rfl,rfl⟩⟩
  · intro x hx c hc hy
    obtain ⟨hfwd,g,hg,hge⟩ := he (f x) hx.2 c hc hy
    refine ⟨hfwd.comp x (scale_smooth (hd x hx.1.1)), scale R⁻¹ ∘ g, ?_, ?_⟩
    · have hval : g (c (e (f x))).val = f x := hge.eq_of_nhds.trans (e.left_inv hx.2)
      apply ContDiffAt.comp _ _ hg
      rw [hval]
      exact hi _ hx.1.1
    · exact hge.fun_comp (scale R⁻¹)
  · intro x hx
    have hfitx := hfit _ hx.2
    have hnorm : ‖x.1‖ ≤ 2 := by simpa [Metric.mem_closedBall] using hx.1
    have hmem : scale R x ∈ U := by
      apply hfitx.2
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hfitx.1,mul_comm]
      exact mul_le_mul_of_nonneg_right hnorm hfitx.1.le
    exact ⟨⟨hx.2,hmem⟩,hs hmem⟩
  · intro s
    change e (scale R (0,s)) = _
    simp [scale]

theorem shrinkChart {e : OpenPartialHomeomorph (Cylinder m) M}
    (he : SmoothChart S e) {r : ℝ → M} (hr : Continuous r)
    (ha : ∀ s : ℝ, -1 < s → (0,s) ∈ e.source ∧ e (0,s) = r s)
    (hh : Continuous h) (hq : IsClosed Q) (hm : Disjoint (range r) Q) :
    ∃ d : OpenPartialHomeomorph (Cylinder m) M, SmoothChart S d ∧
      Metric.closedBall 0 2 ×ˢ Ioi (-1 : ℝ) ⊆ d.source ∧
      (∀ s : ℝ, -1 < s → d (0,s) = r s) ∧ d.target ⊆ e.target ∧
      Disjoint d.target Q ∧ (∀ x ∈ d.source, -1 < x.2) ∧
      ∀ x ∈ d.source, |h (d x) - h (r x.2)| < 1 := by
  let U := e.source ∩ {x | -1 < x.2 ∧ e x ∉ Q ∧ |h (e x) - h (r x.2)| < 1}
  have hu : IsOpen U := by
    have h1 := e.isOpen_inter_preimage hq.isOpen_compl
    have h2 := ((hh.comp_continuousOn e.continuousOn).sub
      ((hh.comp (hr.comp continuous_snd)).continuousOn)).abs.isOpen_inter_preimage
        e.open_source (isOpen_Iio (a := (1 : ℝ)))
    have h3 : IsOpen {x : Cylinder m | -1 < x.2} := isOpen_Ioi.preimage continuous_snd
    convert h3.inter (h1.inter h2) using 1
    ext x
    simp only [U,mem_inter_iff,mem_ofPred,mem_preimage,mem_compl_iff,mem_Iio]
    tauto
  have hz : ∀ s : ℝ, -1 < s → (0,s) ∈ U := by
    intro s hs
    refine ⟨(ha s hs).1,hs,?_,?_⟩
    · rw [(ha s hs).2]
      exact disjoint_left.mp hm (mem_range_self _)
    · simp [(ha s hs).2]
  obtain ⟨d,hd,hb,hdz,hsub,hrep⟩ := rescale he hu inter_subset_left (fun _ hx => hx.2.1) hz
  refine ⟨d,hd,hb,fun s hs => (hdz s).trans (ha s hs).2,hsub,?_,?_,?_⟩
  · refine disjoint_left.mpr fun y hy => ?_
    obtain ⟨x,hx,_,heq⟩ := hrep _ (d.map_target hy)
    rw [d.right_inv hy] at heq
    rw [heq]
    exact hx.2.2.1
  · intro x hx
    obtain ⟨y,hy,hyx,_⟩ := hrep x hx
    rw [← hyx]
    exact hy.2.1
  · intro x hx
    obtain ⟨y,hy,hyx,hxy⟩ := hrep x hx
    rw [← hyx,hxy]
    exact hy.2.2.2

theorem assemble {r : P → ℝ → M} (reg : Rays.RegularFamily S r)
    (start : ∀ p, r p 0 = p.val) (avoid : ∀ p, Disjoint (range (r p)) Q)
    (proper : ∀ p K, IsCompact K → IsCompact (Ici (-1 : ℝ) ∩ r p ⁻¹' K))
    (lf : LocallyFinite (fun p => r p '' Ici (-1 : ℝ)))
    (hh : Continuous h) (hc : ∀ b, IsCompact (sublevel h b)) (hq : IsClosed Q)
    (e : P → OpenPartialHomeomorph (Cylinder m) M) (he : ∀ p, SmoothChart S (e p))
    (ha : ∀ p s, -1 < s → (0,s) ∈ (e p).source ∧ e p (0,s) = r p s)
    (sep : Pairwise (fun p q => Disjoint (e p).target (e q).target)) :
    Nonempty (Family S P Q h) := by
  let := S.topologicalManifold.hausdorff
  have hr : ∀ p, Continuous (r p) := by
    obtain ⟨E,f,hf,g,eqn,hg⟩ := reg
    intro p
    rw [eqn p]
    exact (continuous_iff_continuousAt.mpr fun x => (hf.1 x).1).comp (hg p).1
  choose d hd hb hz hsub hmiss ht ho using
    fun p => shrinkChart (he p) (hr p) (ha p) hh hq (avoid p)
  have esc := fun p => escape_of_oscillation hc (proper p) (ho p)
  exact ⟨⟨r,reg,start,proper,d,hd,hb,hz,fun p q hpq =>
    (sep hpq).mono (hsub p) (hsub q),hmiss,ho,finite_of_oscillation hh hc lf ht ho,
    esc,fun p => closedStrip_of_escape hh (hb p) (esc p)⟩⟩

open Metric

theorem separateClosed {X ι : Type*} [MetricSpace X] (A : ι → Set X)
    (hc : ∀ i, IsClosed (A i)) (hf : LocallyFinite A)
    (hd : Pairwise (fun i j => Disjoint (A i) (A j))) :
    ∃ W : ι → Set X, (∀ i, IsOpen (W i)) ∧ (∀ i, A i ⊆ W i) ∧
      Pairwise (fun i j => Disjoint (W i) (W j)) := by
  let B := fun i => ⋃ j : {j // j ≠ i}, A j.val
  have hb : ∀ i, IsClosed (B i) := fun i =>
    (hf.comp_injective Subtype.val_injective).isClosed_iUnion (fun j => hc _)
  have sub : ∀ i j, i ≠ j → A i ⊆ B j :=
    fun i j hij => subset_iUnion (fun k : {k // k ≠ j} => A k.val) ⟨i,hij⟩
  refine ⟨fun i => {x | infEDist x (A i) < infEDist x (B i)},
    fun i => isOpen_lt continuous_infEDist continuous_infEDist, ?_, ?_⟩
  · intro i x hx
    change infEDist x (A i) < infEDist x (B i)
    rw [infEDist_zero_of_mem hx, infEDist_pos_iff_notMem_closure, (hb i).closure_eq]
    intro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    exact disjoint_left.mp (hd j.property) hj hx
  · intro i j hij
    exact disjoint_left.mpr fun x hi hj =>
      (lt_of_lt_of_le hi (infEDist_anti (sub j i hij.symm))).not_ge
        (lt_of_lt_of_le hj (infEDist_anti (sub i j hij))).le

theorem closedRay [T2Space M] {r : ℝ → M} (hr : Continuous r)
    (hp : ∀ K, IsCompact K → IsCompact (Ici (-1 : ℝ) ∩ r ⁻¹' K))
    (hh : Continuous h) (hc : ∀ b, IsCompact (sublevel h b)) :
    IsClosed (r '' Ici (-1 : ℝ)) := by
  apply isClosed_of_closure_subset
  intro y hy
  have hk := (hp _ (hc (h y + 1))).image hr
  have hs : h ⁻¹' Iio (h y + 1) ∩ r '' Ici (-1 : ℝ) ⊆
      r '' (Ici (-1 : ℝ) ∩ r ⁻¹' sublevel h (h y + 1)) := by
    rintro _ ⟨hl,x,hx,rfl⟩
    exact ⟨x,⟨hx,show h (r x) ≤ h y + 1 from le_of_lt hl⟩,rfl⟩
  exact image_mono inter_subset_left ((closure_minimal hs hk.isClosed)
    ((isOpen_Iio.preimage hh).inter_closure ⟨show h y < h y + 1 by linarith,hy⟩))

theorem assembleSingleCharts {r : P → ℝ → M} (reg : Rays.RegularFamily S r)
    (start : ∀ p, r p 0 = p.val) (avoid : ∀ p, Disjoint (range (r p)) Q)
    (disj : Pairwise (fun p q => Disjoint (range (r p)) (range (r q))))
    (proper : ∀ p K, IsCompact K → IsCompact (Ici (-1 : ℝ) ∩ r p ⁻¹' K))
    (lf : LocallyFinite (fun p => r p '' Ici (-1 : ℝ)))
    (hh : Continuous h) (hc : ∀ b, IsCompact (sublevel h b)) (hq : IsClosed Q)
    (charts : ∀ p, ∃ e : OpenPartialHomeomorph (Cylinder m) M,
      SmoothChart S e ∧ ∀ s : ℝ, -1 < s → (0,s) ∈ e.source ∧ e (0,s) = r p s) :
    Nonempty (Family S P Q h) := by
  let := S.topologicalManifold.hausdorff
  let := S.topologicalManifold.secondCountable
  let : WeaklyLocallyCompactSpace M := ⟨fun x => ⟨_, hc (h x + 1),
    mem_of_superset (hh.continuousAt.preimage_mem_nhds (Iio_mem_nhds
      (show h x < h x + 1 by linarith))) (fun y hy => show h y ≤ h x + 1 from le_of_lt hy)⟩⟩
  have hr : ∀ p, Continuous (r p) := by
    obtain ⟨E,f,hf,g,eqn,hg⟩ := reg
    intro p
    rw [eqn p]
    exact (continuous_iff_continuousAt.mpr fun x => (hf.1 x).1).comp (hg p).1
  have sep : ∃ W : P → Set M, (∀ p, IsOpen (W p)) ∧
      (∀ p, r p '' Ici (-1 : ℝ) ⊆ W p) ∧ Pairwise (fun p q => Disjoint (W p) (W q)) := by
    let := TopologicalSpace.metrizableSpaceMetric M
    exact separateClosed _ (fun p => closedRay (hr p) (proper p) hh hc) lf
      (fun _ _ hne => (disj hne).mono (image_subset_range _ _) (image_subset_range _ _))
  obtain ⟨W,hw,hs,hsep⟩ := sep
  choose e he ha using charts
  let d := fun p => (e p).restrOpen _ ((e p).isOpen_inter_preimage (hw p))
  have hd : ∀ p, (d p).target ⊆ W p := by
    intro p y hy
    have hm := (d p).map_target hy
    have hmem : d p ((d p).symm y) ∈ W p := hm.2.2
    rwa [(d p).right_inv hy] at hmem
  refine assemble reg start avoid proper lf hh hc hq d
    (fun p x hx => he p x hx.1) ?_ (fun p q hpq => (hsep hpq).mono (hd p) (hd q))
  intro p s h
  obtain ⟨hx,heq⟩ := ha p s h
  exact ⟨⟨hx,hx,hs p ⟨s,h.le,heq.symm⟩⟩,heq⟩


theorem transportChart {E : Manifold m .euclidean M} {f : M → M}
    (hf : IsDiffeomorphism E S f) {e : OpenPartialHomeomorph (Cylinder m) M}
    (he : SmoothChart E e) :
    ∃ d : OpenPartialHomeomorph (Cylinder m) M, SmoothChart S d ∧
      d.source = e.source ∧ ∀ x, d x = f (e x) := by
  obtain ⟨hf,g,hg,hgf,hfg⟩ := hf
  let F : M ≃ₜ M := {
    toFun := f
    invFun := g
    left_inv := hgf
    right_inv := hfg
    continuous_toFun := continuous_iff_continuousAt.mpr fun x => (hf x).1
    continuous_invFun := continuous_iff_continuousAt.mpr fun x => (hg x).1 }
  refine ⟨e.trans F.toOpenPartialHomeomorph, ?_, ?_,fun _ => rfl⟩
  · intro x hx c hc hy
    have hx' : x ∈ e.source := hx.1
    obtain ⟨b,hb,hz⟩ := E.smoothStructure.property.1.1 (e x)
    obtain ⟨hbe,k,hk,hke⟩ := he x hx' b hb hz
    obtain ⟨U,hu,hm,H,hH,eqH⟩ := (hf (e x)).2 b hb c hc hz hy
    have hz' : g (f (e x)) ∈ b.source := by rwa [hgf]
    obtain ⟨V,hv,hn,G,hG,eqG⟩ := (hg (f (e x))).2 c hc b hb hy hz'
    refine ⟨?_,k ∘ G,?_,?_⟩
    · exact ((hH.contDiffAt (hu.mem_nhds hm)).comp x hbe).congr_of_eventuallyEq
        (eqH.symm.comp_tendsto (e.continuousAt hx'))
    · apply ContDiffAt.comp _ _ (hG.contDiffAt (hv.mem_nhds hn))
      have heq : G (c (f (e x))).val = (b (e x)).val := by
        simpa only [hgf (e x)] using eqG.eq_of_nhds
      rw [heq]
      exact hk
    · have ht : Tendsto g (𝓝 (f (e x))) (𝓝 (e x)) := by
        simpa only [hgf (e x)] using (hg (f (e x))).1.tendsto
      exact (eqG.fun_comp k).trans (hke.comp_tendsto ht)
  · change e.source ∩ e ⁻¹' (univ : Set M) = _
    simp

theorem rayEmbedding [T2Space M] [CompactlyCoherentSpace M] {r : ℝ → M}
    (hr : Continuous r) (hinj : Function.Injective r)
    (hp : ∀ K, IsCompact K → IsCompact (Ici (-1 : ℝ) ∩ r ⁻¹' K)) :
    IsEmbedding (fun s : Ioi (-1 : ℝ) => r s.val) := by
  let f := fun s : Ici (-1 : ℝ) => r s.val
  have hf : Continuous f := hr.comp continuous_subtype_val
  have hproper : IsProperMap f := by
    apply isProperMap_iff_isCompact_preimage.mpr
    refine ⟨hf,fun {K} hK => ?_⟩
    rw [IsEmbedding.subtypeVal.isCompact_iff]
    convert hp K hK using 1
    ext s
    exact ⟨by rintro ⟨x,hx,rfl⟩; exact ⟨x.property,hx⟩,
      fun hs => ⟨⟨s,hs.1⟩,hs.2,rfl⟩⟩
  have he : IsClosedEmbedding f :=
    IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
      ⟨hf,fun _ _ heq => Subtype.ext (hinj heq),hproper.isClosedMap⟩
  exact he.isEmbedding.comp (IsEmbedding.inclusion Ioi_subset_Ici_self)


def LocalChartAt (S : Manifold m a M) (F : Cylinder m → M) (x : Cylinder m) : Prop :=
  ∃ e : OpenPartialHomeomorph (Cylinder m) M,
    SmoothChart S e ∧ x ∈ e.source ∧ EqOn e F e.source

theorem chartOfInjOn {F : Cylinder m → M} {V : Set (Cylinder m)}
    (hv : IsOpen V) (hi : InjOn F V) (hl : ∀ x ∈ V, LocalChartAt S F x) :
    ∃ d : OpenPartialHomeomorph (Cylinder m) M, SmoothChart S d ∧
      d.source = V ∧ ∀ x, d x = F x := by
  let D := hi.toPartialEquiv F V
  have hi' : ∀ x ∈ V, ∀ e : OpenPartialHomeomorph (Cylinder m) M,
      x ∈ e.source → EqOn e F e.source →
      e.symm =ᶠ[𝓝 (F x)] D.symm ∧ F '' V ∈ 𝓝 (F x) := by
    intro x hx e he heq
    have hm := e.image_mem_nhds he (inter_mem (e.open_source.mem_nhds he) (hv.mem_nhds hx))
    rw [heq he] at hm
    constructor
    · filter_upwards [hm] with y hy
      obtain ⟨z,hz,rfl⟩ := hy
      rw [e.left_inv hz.1,heq hz.1]
      exact (D.left_inv hz.2).symm
    · exact mem_of_superset hm (by
        rintro _ ⟨z,hz,rfl⟩
        exact ⟨z,hz.2,(heq hz.1).symm⟩)
  let d : OpenPartialHomeomorph (Cylinder m) M := {
    toPartialEquiv := D
    open_source := hv
    open_target := by
      apply isOpen_iff_mem_nhds.mpr
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨e,_,he,heq⟩ := hl x hx
      exact (hi' x hx e he heq).2
    continuousOn_toFun := by
      intro x hx
      obtain ⟨e,_,he,heq⟩ := hl x hx
      exact ((e.continuousAt he).congr (heq.eventuallyEq_of_mem (e.open_source.mem_nhds he))).continuousWithinAt
    continuousOn_invFun := by
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨e,_,he,heq⟩ := hl x hx
      have hc := e.symm.continuousAt (e.map_source he)
      rw [heq he] at hc
      exact (hc.congr (hi' x hx e he heq).1).continuousWithinAt }
  refine ⟨d,?_,rfl,fun x => rfl⟩
  intro x hx c hc hy
  obtain ⟨e,hs,he,heq⟩ := hl x hx
  have hm : e x = d x := heq he
  obtain ⟨hf,g,hg,heg⟩ := hs x he c hc (hm.symm ▸ hy)
  rw [hm] at hg heg
  refine ⟨hf.congr_of_eventuallyEq ?_,g,hg,heg.trans (hi' x hx e he heq).1⟩
  filter_upwards [e.open_source.mem_nhds he] with y hy
  exact congrArg (fun z => (c z).val) (heq hy).symm

theorem globalChart {r : ℝ → M} (hr : IsEmbedding (fun t : Ioi (-1 : ℝ) => r t.val))
    {F : Cylinder m → M} (ha : ∀ t : ℝ, -1 < t → F (0,t) = r t)
    (hl : ∀ t : ℝ, -1 < t → LocalChartAt S F (0,t)) :
    ∃ e : OpenPartialHomeomorph (Cylinder m) M,
      SmoothChart S e ∧ ∀ s : ℝ, -1 < s → (0,s) ∈ e.source ∧ e (0,s) = r s := by
  let := S.topologicalManifold.hausdorff
  let U := {x | LocalChartAt S F x}
  have hu : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨e,hs,hx,heq⟩
    exact mem_of_superset (e.open_source.mem_nhds hx) (fun y hy => ⟨e,hs,hy,heq⟩)
  let z : Ioi (-1 : ℝ) → U := fun t => ⟨(0,t.val),hl _ t.property⟩
  let f : U → M := fun x => F x.val
  have hf : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨e,_,hx,heq⟩ := x.property
    exact ((e.continuousAt hx).congr
      (heq.eventuallyEq_of_mem (e.open_source.mem_nhds hx))).comp continuous_subtype_val.continuousAt
  have hz : IsEmbedding z := by
    have hc : Continuous z := (continuous_const.prodMk continuous_subtype_val).subtype_mk _
    exact IsEmbedding.of_comp hc (continuous_snd.comp continuous_subtype_val) IsEmbedding.subtypeVal
  have he : IsEmbedding (fun x : range z => f x.val) := by
    have eq : (fun x : range z => f x.val) = (fun t : Ioi (-1 : ℝ) => r t.val) ∘
        hz.toHomeomorph.symm := by
      funext x
      obtain ⟨x,t,rfl⟩ := x
      simpa [f,z] using ha t.val t.property
    rw [eq]
    exact hr.comp hz.toHomeomorph.symm.isEmbedding
  have hc : IsLocallyClosed (f '' range z) := by
    have h : f '' range z = range (fun t : Ioi (-1 : ℝ) => r t.val) := by
      rw [← range_comp]
      exact congrArg range (funext fun t => ha t.val t.property)
    rw [h]
    let : LocallyCompactSpace (Ioi (-1 : ℝ)) := isOpen_Ioi.locallyCompactSpace
    exact BundleTubularGlobalization.embedding_range_locallyClosed hr
  have hloc : ∀ x ∈ range z, ∃ W : Set U, IsOpen W ∧ x ∈ W ∧ InjOn f W := by
    intro x _
    obtain ⟨e,_,hx,heq⟩ := x.property
    refine ⟨Subtype.val ⁻¹' e.source,e.open_source.preimage continuous_subtype_val,hx,?_⟩
    intro y hy w hw he
    exact Subtype.ext (e.injOn hy hw ((heq hy).trans (he.trans (heq hw).symm)))
  obtain ⟨V,hv,hzv,hi⟩ := injective_shrinking S.topologicalManifold f (range z) hf he hc hloc
  have hinj : InjOn F (Subtype.val '' V) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
    exact congrArg Subtype.val (hi hx hy he)
  obtain ⟨e,hs,he,heq⟩ := chartOfInjOn (S := S) (hu.isOpenMap_subtype_val V hv) hinj
    (by rintro _ ⟨x,_,rfl⟩; exact x.property)
  refine ⟨e,hs,fun t ht => ⟨?_,(heq _).trans (ha t ht)⟩⟩
  rw [he]
  exact ⟨z ⟨t,ht⟩,hzv (mem_range_self _),rfl⟩

/-- One target chart suffices to test the inverse function condition. -/
def RegularAt (E : Manifold m .euclidean M) (F : Cylinder m → M) (x : Cylinder m) : Prop :=
  ∃ c ∈ E.smoothStructure.val, (∀ᶠ y in 𝓝 x, F y ∈ c.source) ∧
    (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (fun w => (c (F w)).val) y) ∧
    (fderiv ℝ (fun w => (c (F w)).val) x).IsInvertible

theorem localChart_of_regular {E : Manifold m .euclidean M} {F : Cylinder m → M}
    {x : Cylinder m} (h : RegularAt E F x) : LocalChartAt E F x := by
  obtain ⟨c,hc,hs,hd,hi⟩ := h
  let G := fun w => (c (F w)).val
  have hx : ContDiffAt ℝ ∞ G x := hd.self_of_nhds
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hn' := (hx.continuousAt_fderiv hn).eventually hi.eventually_nhds
  obtain ⟨V,hv,ho,hxv⟩ := _root_.mem_nhds_iff.mp (hs.and (hd.and hn'))
  obtain ⟨L,hL⟩ := hi
  have hder : HasFDerivAt G L.toContinuousLinearMap x := by
    rw [hL]
    exact (hx.differentiableAt hn).hasFDerivAt
  let b := hx.toOpenPartialHomeomorph G hder hn
  let C := c.trans (Homeomorph.Set.univ (ModelData.Euclidean m)).toOpenPartialHomeomorph
  let e := (b.trans C.symm).restrOpen V ho
  have he : EqOn e F e.source := by
    intro y hy
    exact C.left_inv ⟨(hv hy.2).1,mem_univ _⟩
  have hcx : F x ∈ C.source := ⟨hs.self_of_nhds,mem_univ _⟩
  refine ⟨e,?_,⟨⟨hx.mem_toOpenPartialHomeomorph_source hder hn,C.map_source hcx⟩,hxv⟩,he⟩
  intro y hy d hd' hz
  have hcy : e y ∈ c.source := (he hy).symm ▸ (hv hy.2).1
  have hid := manifoldContDiff_id _ _ E.smoothStructure.property.1 (e y)
  obtain ⟨U,hu,hm,H,hH,eqH⟩ := hid.2 c hc d hd' hcy hz
  obtain ⟨W,hw,hnw,K,hK,eqK⟩ := hid.2 d hd' c hc hz hcy
  have hgy : ContDiffAt ℝ ∞ G y := (hv hy.2).2.1
  have hec : (fun z => (c (e z)).val) =ᶠ[𝓝 y] G := by
    filter_upwards [e.open_source.mem_nhds hy] with z hz'
    exact congrArg (fun p => (c p).val) (he hz')
  constructor
  · exact ((hH.contDiffAt (hu.mem_nhds hm)).comp y
      (hgy.congr_of_eventuallyEq hec)).congr_of_eventuallyEq
        (eqH.symm.comp_tendsto (e.continuousAt hy))
  · refine ⟨b.symm ∘ K, ?_,eqK.fun_comp b.symm⟩
    apply ContDiffAt.comp _ _ (hK.contDiffAt (hw.mem_nhds hnw))
    have hval : K (d (e y)).val = b y := eqK.eq_of_nhds.trans hec.eq_of_nhds
    rw [hval]
    obtain ⟨A,hA⟩ := (hv hy.2).2.2
    apply b.contDiffAt_symm (f₀' := A) (b.map_source hy.1.1)
    · rw [b.left_inv hy.1.1,hA]
      exact (hgy.differentiableAt hn).hasFDerivAt
    · rw [b.left_inv hy.1.1]
      exact hgy

/-- Reduction to a first-order extension problem. No injectivity, radius
or separation hypothesis is needed on the extensions. -/
theorem reduction (extend : ∀ {n : ℕ} {X : Type u} [TopologicalSpace X]
    (E : Manifold n .euclidean X), 2 ≤ n → ∀ g : ℝ → X, Continuous g →
      (∀ t : ℝ, ∀ c ∈ E.smoothStructure.val, g t ∈ c.source →
        ContDiffAt ℝ ∞ (fun s => (c (g s)).val) t ∧
        ∃ v, v ≠ 0 ∧ HasDerivAt (fun s => (c (g s)).val) v t) →
      ∃ F : Cylinder n → X, ∀ s : ℝ, -1 < s →
        F (0,s) = g s ∧ RegularAt E F (0,s)) :
    Rays.raysType.{u} → tubesType.{u} := by
  intro rays n a X inst conn S hb hn hnc P Q hd hcl hdis h hh hc
  obtain ⟨r,reg,start,inj,avoid,sep,proper,lf⟩ :=
    rays S hb hn hnc P Q hd hcl hdis
  refine assembleSingleCharts reg start avoid sep proper lf hh hc
    (isClosed_of_subset_discrete_closed subset_union_right hdis hcl) ?_
  obtain ⟨E,f,hf,g,eqn,hg⟩ := reg
  let := S.topologicalManifold.hausdorff
  let := S.topologicalManifold.secondCountable
  intro p
  obtain ⟨F,hF⟩ := extend E hn (g p) (hg p).1 (hg p).2
  have hr : Continuous (r p) := by
    rw [eqn p]
    exact (continuous_iff_continuousAt.mpr fun x => (hf.1 x).1).comp (hg p).1
  have emb : IsEmbedding (fun t : Ioi (-1 : ℝ) => g p t.val) := by
    apply IsEmbedding.of_comp ((hg p).1.comp continuous_subtype_val)
      (show Continuous f from continuous_iff_continuousAt.mpr fun x => (hf.1 x).1)
    have h1 := rayEmbedding hr (inj p) (proper p)
    rw [eqn p] at h1
    exact h1
  obtain ⟨e,he,haxis⟩ := globalChart emb (fun t ht => (hF t ht).1)
    (fun t ht => localChart_of_regular (hF t ht).2)
  obtain ⟨d,hs,hd,heq⟩ := transportChart hf he
  refine ⟨d,hs,fun t ht => ?_⟩
  rw [hd, heq, (haxis t ht).2, eqn p]
  exact ⟨(haxis t ht).1,rfl⟩

section Frame
open Submodule
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

theorem complement_projection {L T : Submodule ℝ Y} (hle : L ≤ T) :
    (Lᗮ ⊓ T).starProjection = T.starProjection - L.starProjection := by
  ext x
  have h := Submodule.orthogonal_le hle
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · constructor
    · convert (Lᗮ).sub_mem (L.sub_starProjection_mem_orthogonal x)
        (h (T.sub_starProjection_mem_orthogonal x)) using 1
      simp [sub_sub_sub_cancel_left]
    · exact T.sub_mem (T.starProjection_apply_mem x) (hle (L.starProjection_apply_mem x))
  · have h1 : Tᗮ ≤ (Lᗮ ⊓ T)ᗮ := Submodule.orthogonal_le inf_le_right
    have h2 : L ≤ (Lᗮ ⊓ T)ᗮ := by
      simpa using (Submodule.orthogonal_le (show Lᗮ ⊓ T ≤ Lᗮ from inf_le_left))
    rw [sub_apply,← sub_add]
    exact add_mem (h1 (T.sub_starProjection_mem_orthogonal x)) (h2 (L.starProjection_apply_mem x))

def LocalBases (T : ℝ → Submodule ℝ Y) (n : ℕ) : Prop :=
  ∀ x ∈ Ioi (-1 : ℝ), ∃ V : Set ℝ, IsOpen V ∧ x ∈ V ∧
    ∃ b : Fin n → ℝ → Y, (∀ i, ContDiffOn ℝ ∞ (b i) V) ∧
    ∀ y ∈ V ∩ Ioi (-1 : ℝ), ∃ B : Module.Basis (Fin n) ℝ (T y), ∀ i, (B i).val = b i y

theorem normalFrame {T : ℝ → Submodule ℝ Y} (ht : LocalBases T m)
    {v : ℝ → Y} (hd : ContDiff ℝ ∞ v) (hn : ∀ t, v t ≠ 0) (hv : ∀ t, v t ∈ T t) :
    ∃ b : ℝ → Fin (m-1) → Y, (∀ i, ContDiffOn ℝ ∞ (fun t => b t i) (Ioi (-1 : ℝ))) ∧
      ∀ t ∈ Ioi (-1 : ℝ), Transport.Frame ((ℝ ∙ v t)ᗮ ⊓ T t) (b t) := by
  let L := fun t => ℝ ∙ v t
  let K := fun t => (L t)ᗮ ⊓ T t
  have hle : ∀ t, L t ≤ T t := fun t => span_le.mpr (singleton_subset_iff.mpr (hv t))
  have hl : LocalBases L 1 := by
    intro x _
    refine ⟨univ,isOpen_univ,mem_univ _,fun _ => v,fun _ => hd.contDiffOn,?_⟩
    intro t _
    let w : L t := ⟨v t,mem_span_singleton_self _⟩
    have hw : w ≠ 0 := fun h => hn t (congrArg Subtype.val h)
    refine ⟨FiniteDimensional.basisSingleton (Fin 1) (finrank_span_singleton (hn t)) w hw,fun i => ?_⟩
    rw [FiniteDimensional.basisSingleton_apply]
  obtain ⟨⟨U,hu,hs,P,hp,hP⟩,dt⟩ := Transport.projectionOfBasis _ T m ht
  obtain ⟨⟨V,hV,hv',Q,hq,hQ⟩,dl⟩ := Transport.projectionOfBasis _ L 1 hl
  have dim : ∀ t ∈ Ioi (-1 : ℝ), Module.finrank ℝ (K t) = m-1 := by
    intro t h
    have he : Module.finrank ℝ (L t) + Module.finrank ℝ (K t) = Module.finrank ℝ (T t) :=
      finrank_add_inf_finrank_orthogonal (hle t)
    rw [(dl t h).1,(dt t h).1] at he
    omega
  have hz : (0:ℝ) ∈ Ioi (-1 : ℝ) := by norm_num
  let B := stdOrthonormalBasis ℝ (K 0)
  let B' := B.reindex (finCongr (dim 0 hz))
  have hB : Transport.Frame (K 0) (fun i => (B' i).val) := by
    have onb : Orthonormal ℝ (fun i => (B' i).val) :=
      orthonormal_iff_ite.mpr (orthonormal_iff_ite.mp B'.orthonormal)
    refine ⟨onb, Submodule.eq_of_le_of_finrank_eq (span_le.mpr ?_) ?_⟩
    · rintro _ ⟨i,rfl⟩
      exact (B' i).property
    · rw [finrank_span_eq_card onb.linearIndependent,Fintype.card_fin,dim 0 hz]
  have hproj : ∀ x ∈ Ioi (-1 : ℝ), (P - Q) x = (K x).starProjection := by
    intro x hx
    rw [Pi.sub_apply,hP _ hx,hQ _ hx,← complement_projection (hle x)]
  obtain ⟨e,he,hf⟩ := Transport.radial _ (U ∩ V) (convex_Ioi _) (hu.inter hV)
    (subset_inter hs hv') K (P-Q) ((hp.mono inter_subset_left).sub (hq.mono inter_subset_right))
    hproj _ dim 0 hz _ hB
  refine ⟨e 1, fun i => ?_, fun t ht' => ?_⟩
  · obtain ⟨W,_,hw,hw'⟩ := he i
    exact hw'.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun t h => hw ⟨⟨zero_le_one,le_rfl⟩,h⟩)
  · simpa [K,L] using (hf t ht').2.2 1 ⟨zero_le_one,le_rfl⟩
end Frame

section Ambient
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {E : Manifold m .euclidean M} {g : ℝ → M}

abbrev flat (c : ModelData.ModelChart m .euclidean M) :=
  c.trans (Homeomorph.Set.univ (ModelData.Euclidean m)).toOpenPartialHomeomorph

structure Ambient (E : Manifold m .euclidean M) (Y : Type*) [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] where
  j : M → Y
  R : Y → M
  ret : Function.LeftInverse R j
  cont : ∀ x, ContinuousAt j x
  back : ∀ x, ContinuousAt R (j x)
  embed : ∀ x, ∀ c ∈ E.smoothStructure.val, x ∈ c.source →
    ContDiffAt ℝ ∞ (j ∘ (flat c).symm) (flat c x)
  retract : ∀ x, ∀ c ∈ E.smoothStructure.val, x ∈ c.source →
    ∀ᶠ y in 𝓝 (j x), ContDiffAt ℝ ∞ (flat c ∘ R) y

theorem ambient_exists (E : Manifold m .euclidean M) (p : M) :
    Nonempty (Ambient E (EuclideanSpace ℝ (Fin (2*m+1)))) := by
  obtain ⟨j,T,W,hw,r,hj,hT,hs,hr,hz⟩ := TubularLocalGeometry.exists_euclidean_retraction E
  obtain ⟨R,hR,hsm⟩ := TubularLocalGeometry.totalize_smooth_on _ _ W hw r (fun _ => p) hr
  let L := (EuclideanSpace.equiv (Fin (2*m+1)) ℝ).toContinuousLinearEquiv
  have hret : Function.LeftInverse R j := fun x =>
    (hR ⟨j x,hs (mem_range_self x)⟩).trans (hz x _)
  refine ⟨⟨L.symm ∘ j,R ∘ L,fun x => ?_,fun x => ?_,fun x => ?_,?_,?_⟩⟩
  · simp [hret x]
  · exact L.symm.continuous.continuousAt.comp (hj.1 x).1
  · simp only [Function.comp_apply]
    apply ContinuousAt.comp _ L.continuous.continuousAt
    rw [L.apply_symm_apply]
    exact (hsm _ (hs (mem_range_self x))).1
  · intro x c hc hx
    obtain ⟨U,hu,hm,J,hJ,he⟩ := (hj.1 x).2 c hc hx
    have hx' : x ∈ (flat c).source := ⟨hx,mem_univ _⟩
    have heq : j ∘ (flat c).symm =ᶠ[𝓝 (flat c x)] J := by
      have ht := (flat c).symm_map_nhds_eq hx'
      filter_upwards [((show Tendsto (flat c).symm _ (𝓝 x) from ht.le).eventually he),
        (flat c).open_target.mem_nhds ((flat c).map_source hx')] with y hy hyt
      exact hy.symm.trans (congrArg J ((flat c).right_inv hyt))
    exact L.symm.contDiff.contDiffAt.comp _ ((hJ.contDiffAt (hu.mem_nhds hm)).congr_of_eventuallyEq heq)
  · intro x c hc hx
    have hcx : R (j x) ∈ c.source := by rwa [hret x]
    obtain ⟨U,hu,hm,H,hH,he⟩ := (hsm _ (hs (mem_range_self x))).2 _ hT c hc (mem_univ _) hcx
    have heq : flat c ∘ R =ᶠ[𝓝 (j x)] H := he.symm
    have ht : Tendsto L (𝓝 ((L.symm ∘ j) x)) (𝓝 (j x)) := by
      simpa using L.continuous.continuousAt (x := L.symm (j x)) |>.tendsto
    filter_upwards [ht.eventually heq.eventuallyEq_nhds,
      ht.eventually (hu.eventually_mem (show j x ∈ U from hm))] with y hy hyu
    exact ((hH.contDiffAt (hu.mem_nhds hyu)).congr_of_eventuallyEq hy).comp y L.contDiff.contDiffAt




variable (A : Ambient E Y)

def Ambient.tan (x : M) : Submodule ℝ Y :=
  LinearMap.range (fderiv ℝ (A.j ∘ A.R) (A.j x)).toLinearMap

def Ambient.J (c : ModelData.ModelChart m .euclidean M) (x : M) :=
  fderiv ℝ (A.j ∘ (flat c).symm) (flat c x)

def Ambient.H (c : ModelData.ModelChart m .euclidean M) (x : M) :=
  fderiv ℝ (flat c ∘ A.R) (A.j x)

omit [FiniteDimensional ℝ Y] in
theorem Ambient.identities (x : M) (c) (hc : c ∈ E.smoothStructure.val) (hx : x ∈ c.source) :
    Function.LeftInverse (A.H c x) (A.J c x) ∧
    A.tan x = LinearMap.range (A.J c x).toLinearMap := by
  let C := flat c
  have hx' : x ∈ C.source := ⟨hx,mem_univ _⟩
  have hj : HasFDerivAt (A.j ∘ C.symm) (A.J c x) (C x) :=
    ((A.embed x c hc hx).differentiableAt (by simp)).hasFDerivAt
  have hh : HasFDerivAt (C ∘ A.R) (A.H c x) (A.j x) :=
    ((A.retract x c hc hx).self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hleft : Function.LeftInverse (A.H c x) (A.J c x) := by
    have hc' : HasFDerivAt (C ∘ A.R) (A.H c x) ((A.j ∘ C.symm) (C x)) := by
      rwa [Function.comp_apply,C.left_inv hx']
    have hi : HasFDerivAt id ((A.H c x).comp (A.J c x)) (C x) := by
      apply (hc'.comp _ hj).congr_of_eventuallyEq
      filter_upwards [C.open_target.mem_nhds (C.map_source hx')] with y hy
      simp only [Function.comp_apply,A.ret _,C.right_inv hy,id_eq]
    exact fun v => DFunLike.congr_fun (hi.unique (hasFDerivAt_id _)) v
  have hc' : HasFDerivAt (A.j ∘ C.symm) (A.J c x) ((C ∘ A.R) (A.j x)) := by
    rwa [Function.comp_apply,A.ret x]
  have hp : HasFDerivAt (A.j ∘ A.R) ((A.J c x).comp (A.H c x)) (A.j x) := by
    apply (hc'.comp _ hh).congr_of_eventuallyEq
    have ht : Tendsto A.R (𝓝 (A.j x)) (𝓝 x) := by simpa only [A.ret x] using (A.back x).tendsto
    filter_upwards [ht.eventually (C.open_source.eventually_mem hx')] with y hy
    simp only [Function.comp_apply,C.left_inv hy]
  refine ⟨hleft,?_⟩
  unfold tan
  rw [hp.fderiv]
  ext v
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨A.H c x w,rfl⟩
  · rintro ⟨w,rfl⟩
    exact ⟨A.J c x w,congrArg (A.J c x) (hleft w)⟩

def Curve (E : Manifold m .euclidean M) (g : ℝ → M) : Prop :=
  ∀ t : ℝ, ∀ c ∈ E.smoothStructure.val, g t ∈ c.source →
    ContDiffAt ℝ ∞ (fun s => (c (g s)).val) t ∧
    ∃ v, v ≠ 0 ∧ HasDerivAt (fun s => (c (g s)).val) v t

omit [FiniteDimensional ℝ Y] in
theorem Ambient.velocity (hg : Continuous g) (hd : Curve E g) :
    ContDiff ℝ ∞ (A.j ∘ g) ∧ ∀ t, deriv (A.j ∘ g) t ≠ 0 ∧
      deriv (A.j ∘ g) t ∈ A.tan (g t) := by
  rw [contDiff_iff_contDiffAt,← forall_and]
  intro t
  obtain ⟨c,hc,hx⟩ := E.smoothStructure.property.1.1 (g t)
  obtain ⟨hsm,v,hv,hder⟩ := hd t c hc hx
  have hx' : g t ∈ (flat c).source := ⟨hx,mem_univ _⟩
  have heq : A.j ∘ g =ᶠ[𝓝 t] (A.j ∘ (flat c).symm) ∘ (flat c ∘ g) := by
    filter_upwards [hg.continuousAt.preimage_mem_nhds ((flat c).open_source.mem_nhds hx')] with s hs
    simp only [Function.comp_apply,(flat c).left_inv hs]
  have hj := A.embed (g t) c hc hx
  have hdj : HasFDerivAt (A.j ∘ (flat c).symm) (A.J c (g t)) (flat c (g t)) :=
    (hj.differentiableAt (by simp)).hasFDerivAt
  have hdg : HasDerivAt (flat c ∘ g) v t := hder
  have hv' : HasDerivAt (A.j ∘ g) (A.J c (g t) v) t :=
    (hdj.comp_hasDerivAt t hdg).congr_of_eventuallyEq heq
  obtain ⟨hl,ht⟩ := A.identities _ c hc hx
  rw [hv'.deriv,ht]
  exact ⟨(hj.comp t (show ContDiffAt ℝ ∞ (flat c ∘ g) t from hsm)).congr_of_eventuallyEq heq,
    fun h => hv (hl.injective (h.trans (map_zero _).symm)),⟨v,rfl⟩⟩

omit [FiniteDimensional ℝ Y] in
theorem Ambient.bases (hg : Continuous g) (hd : Curve E g) :
    LocalBases (fun t => A.tan (g t)) m := by
  intro x _
  obtain ⟨c,hc,hx⟩ := E.smoothStructure.property.1.1 (g x)
  let V := g ⁻¹' c.source
  let b := Pi.basisFun ℝ (Fin m)
  refine ⟨V,c.open_source.preimage hg,hx,fun i t => A.J c (g t) (b i),?_,?_⟩
  · intro i t ht
    have h1 : ContDiffAt ℝ ∞ (flat c ∘ g) t := (hd t c hc ht).1
    have h2 := (A.embed (g t) c hc ht).fderiv_right (m := ∞) (by simp)
    exact ((h2.comp t h1).clm_apply contDiffAt_const).contDiffWithinAt
  · intro y hy
    obtain ⟨hl,hT⟩ := A.identities (g y) c hc hy.1
    change ∃ B : Module.Basis (Fin m) ℝ (A.tan (g y)), ∀ i, (B i).val = A.J c (g y) (b i)
    rw [hT]
    exact ⟨b.map (LinearEquiv.ofInjective (A.J c (g y)).toLinearMap hl.injective),fun _ => rfl⟩


def variation (u : ℝ → Y) (b : ℝ → Fin (m-1) → Y) (x : Cylinder m) :=
  u x.2 + ∑ i, x.1 i • b x.2 i

omit [FiniteDimensional ℝ Y] in
@[simp] theorem variation_zero (u : ℝ → Y) (b : ℝ → Fin (m-1) → Y) (t : ℝ) :
    variation (m := m) u b (0,t) = u t := by simp [variation]

omit [FiniteDimensional ℝ Y] in
theorem variation_smooth {u : ℝ → Y} {b : ℝ → Fin (m-1) → Y} (hu : ContDiff ℝ ∞ u)
    (hb : ∀ i, ContDiffOn ℝ ∞ (fun t => b t i) (Ioi (-1 : ℝ))) (x : Cylinder m)
    (hx : -1 < x.2) : ContDiffAt ℝ ∞ (variation u b) x := by
  apply (hu.contDiffAt.comp x contDiffAt_snd).add
  apply ContDiffAt.sum
  intro i _
  exact ((contDiffAt_piLp_apply 2 (i := i) (y := x.1)).comp x contDiffAt_fst).smul
    (((hb i).contDiffAt (isOpen_Ioi.mem_nhds hx)).comp x contDiffAt_snd)

omit [FiniteDimensional ℝ Y] in
theorem variation_range {u : ℝ → Y} {b : ℝ → Fin (m-1) → Y} (hu : ContDiff ℝ ∞ u)
    (hb : ∀ i, ContDiffOn ℝ ∞ (fun t => b t i) (Ioi (-1 : ℝ))) (t : ℝ)
    (ht : -1 < t) {T : Submodule ℝ Y} (hv : deriv u t ∈ T)
    (hf : Transport.Frame ((ℝ ∙ deriv u t)ᗮ ⊓ T) (b t)) :
    T ≤ LinearMap.range (fderiv ℝ (variation (m := m) u b) (0,t)).toLinearMap := by
  let F := variation (m := m) u b
  let D := fderiv ℝ F (0,t)
  have hD : HasFDerivAt F D (0,t) :=
    ((variation_smooth hu hb (0,t) ht).differentiableAt (by simp)).hasFDerivAt
  have mem : ∀ (p : ℝ → Cylinder m) (s : ℝ), p s = (0,t) → DifferentiableAt ℝ p s →
      ∀ y, HasDerivAt (F ∘ p) y s → y ∈ LinearMap.range D.toLinearMap := by
    intro p s he hp y hy
    have hh : HasFDerivAt F D (p s) := he.symm ▸ hD
    exact ⟨deriv p s,(hh.comp_hasDerivAt s hp.hasDerivAt).unique hy⟩
  have hline : ℝ ∙ deriv u t ≤ T := Submodule.span_le.mpr (singleton_subset_iff.mpr hv)
  conv_lhs => rw [← Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hline]
  apply sup_le
  · apply Submodule.span_le.mpr
    apply singleton_subset_iff.mpr
    apply mem (fun s => (0,s)) t rfl (by fun_prop)
    simpa [F,Function.comp_def] using (hu.differentiable (by simp) t).hasDerivAt
  · rw [← hf.2]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    let v : Transverse m := PiLp.single 2 i (1:ℝ)
    let p : ℝ → Cylinder m := fun s => (s • v,t)
    apply mem p 0 (by simp [p]) (by unfold p; fun_prop)
    have heq : F ∘ p = fun s : ℝ => u t + s • b t i := by
      ext s
      simp [F,variation,p,v,PiLp.single_apply,ite_smul]
    rw [heq]
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (b t i)).const_add (u t)

omit [FiniteDimensional ℝ Y] in
theorem Ambient.invertible (hm : 2 ≤ m) (x : M) (c) (hc : c ∈ E.smoothStructure.val)
    (hx : x ∈ c.source) (D : Cylinder m →L[ℝ] Y)
    (hr : A.tan x ≤ LinearMap.range D.toLinearMap) :
    ((A.H c x).comp D).IsInvertible := by
  obtain ⟨hl,hT⟩ := A.identities _ c hc hx
  let L := ((A.H c x).comp D).toLinearMap
  have hs : Function.Surjective L := by
    intro w
    rw [hT] at hr
    obtain ⟨z,hz⟩ := hr (show A.J c x w ∈ LinearMap.range (A.J c x).toLinearMap from ⟨w,rfl⟩)
    exact ⟨z,(congrArg (A.H c x) hz).trans (hl w)⟩
  have he : Module.finrank ℝ (Cylinder m) = Module.finrank ℝ (ModelData.Euclidean m) := by
    simp [Cylinder,Transverse,ModelData.Euclidean,Module.finrank_prod]
    omega
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr hs
  exact ⟨(LinearEquiv.ofBijective L ⟨hi,hs⟩).toContinuousLinearEquiv,rfl⟩


include A in
theorem Ambient.extend (hm : 2 ≤ m) (hg : Continuous g) (hd : Curve E g) :
    ∃ F : Cylinder m → M, ∀ s : ℝ, -1 < s → F (0,s) = g s ∧ RegularAt E F (0,s) := by
  obtain ⟨hu,hv⟩ := A.velocity hg hd
  have hdv : ContDiff ℝ ∞ (deriv (A.j ∘ g)) :=
    contDiff_iff_contDiffAt.mpr fun _ => hu.contDiffAt.derivWithin (by simp)
  obtain ⟨b,hb,hframe⟩ := normalFrame (A.bases hg hd) hdv
    (fun t => (hv t).1) (fun t => (hv t).2)
  let G := variation (m := m) (A.j ∘ g) b
  refine ⟨A.R ∘ G, fun t ht => ?_⟩
  have hz : G (0,t) = A.j (g t) := variation_zero _ _ _
  have hG : ContDiffAt ℝ ∞ G (0,t) := variation_smooth hu hb _ ht
  have hGt : Tendsto G (𝓝 (0,t)) (𝓝 (A.j (g t))) := hz ▸ hG.continuousAt.tendsto
  have hR : Tendsto A.R (𝓝 (A.j (g t))) (𝓝 (g t)) := by
    simpa only [A.ret _] using (A.back (g t)).tendsto
  obtain ⟨c,hc,hx⟩ := E.smoothStructure.property.1.1 (g t)
  have hh := A.retract (g t) c hc hx
  refine ⟨(congrArg A.R hz).trans (A.ret _),c,hc,
    (hR.comp hGt).eventually (c.open_source.eventually_mem hx),?_,?_⟩
  · filter_upwards [hGt.eventually hh, continuous_snd.continuousAt.preimage_mem_nhds
      (isOpen_Ioi.mem_nhds (show ((0,t) : Cylinder m).2 ∈ Ioi (-1 : ℝ) from ht))] with y hy hy'
    exact hy.comp y (variation_smooth hu hb y hy')
  · have h1 : HasFDerivAt (flat c ∘ A.R) (A.H c (g t)) (G (0,t)) := by
      rw [hz]
      exact (hh.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have h2 := (h1.comp (0,t) (hG.differentiableAt (by simp)).hasFDerivAt).fderiv
    change (fderiv ℝ ((flat c ∘ A.R) ∘ G) (0,t)).IsInvertible
    rw [h2]
    exact A.invertible hm _ c hc hx _ (variation_range hu hb t ht (hv t).2 (hframe t ht))

theorem tubes_conditional : Rays.raysType.{u} → tubesType.{u} := by
  apply reduction
  intro n X inst S hn r hr hd
  obtain ⟨B⟩ := ambient_exists S (r 0)
  exact B.extend hn hr hd

end Ambient
end
end JointTopology.RayTubes

section
universe manual_level0
theorem _root_.«JointTopology».«RayTubes».«tubes» : _root_.«JointTopology».«RayTubes».«tubesType».{manual_level0} :=
  @_root_.«JointTopology».«RayTubes».«tubes_conditional».{manual_level0} (@_root_.«JointTopology».«Rays».«rays».{manual_level0})
end
