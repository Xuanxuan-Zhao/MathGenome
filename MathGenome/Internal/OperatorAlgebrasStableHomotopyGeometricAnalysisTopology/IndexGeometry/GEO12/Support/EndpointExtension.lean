import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.HigherHolder
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.EndpointExtension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace IndexGeometry.GEO12.Parabolic.C06_05
namespace Extension
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

variable {U : Set (X × ℝ)} {f : ℕ → X × ℝ → Y}

def dir (g : X × ℝ → Y) (e : X × ℝ) (p : X × ℝ) := fderiv ℝ g p e

structure Controlled (U : Set (X × ℝ)) (f : ℕ → X × ℝ → Y) : Prop where
  smooth : ∀ j, ContDiffOn ℝ ∞ (f j) U
  time : ∀ j, EqOn (f (j+1)) (dir (f j) (0,1)) U
  bound : ∀ j k, ∃ C : ℝ, ∀ p ∈ U,
    ‖iteratedFDeriv ℝ k (fun x => f j (x,p.2)) p.1‖ ≤ C

lemma space_eq {g : X × ℝ → Y} {p : X × ℝ} (h : DifferentiableAt ℝ g p) (e : X) :
    fderiv ℝ (fun x => g (x,p.2)) p.1 e = dir g (e,0) p := by
  have hd := h.hasFDerivAt.comp p.1 ((hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk
    (hasFDerivAt_const p.2 p.1))
  rw [show (fun x => g (x,p.2)) = g ∘ (fun x => (id x,p.2)) from rfl, hd.fderiv]
  simp [dir]

lemma split_dir (h : Controlled U f) {p : X × ℝ} (hp : p ∈ U)
    (e : X × ℝ) :
    dir (f 0) e p = dir (f 0) (e.1,0) p + e.2 • f 1 p := by
  rw [h.time 0 hp]
  unfold dir
  rw [← map_smul, ← map_add]
  simp

lemma commute {g : X × ℝ → Y} {p : X × ℝ} (h : ContDiffAt ℝ ∞ g p) (e d : X × ℝ) :
    dir (dir g e) d p = dir (dir g d) e p := by
  have hd := (h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  unfold dir
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using h.isSymmSndFDerivAt (by simp) d e

lemma Controlled.space (h : Controlled U f) (ho : IsOpen U) (e : X) :
    Controlled U (fun j => dir (f j) (e,0)) := by
  constructor
  · exact fun j => ((h.smooth j).fderiv_of_isOpen ho (m := ∞) (by simp)).clm_apply
      contDiffOn_const
  · intro j p hp
    rw [commute ((h.smooth j).contDiffAt (ho.mem_nhds hp))]
    exact congrArg (fun L : X × ℝ →L[ℝ] Y => L (e,0))
      ((h.time j).eventuallyEq_of_mem (ho.mem_nhds hp)).fderiv_eq
  · intro j k
    obtain ⟨C,hC⟩ := h.bound j (k+1)
    refine ⟨‖e‖ * C, fun p hp => ?_⟩
    let g := fun x => f j (x,p.2)
    have he : (fun x => dir (f j) (e,0) (x,p.2)) =ᶠ[𝓝 p.1] fun x => fderiv ℝ g x e := by
      have ht : ContinuousAt (fun x : X => (x,p.2)) p.1 := continuousAt_id.prodMk_nhds continuousAt_const
      filter_upwards [ht (ho.mem_nhds hp)] with x hx
      exact (space_eq (((h.smooth j).contDiffAt (ho.mem_nhds hx)).differentiableAt
        (by simp)) e).symm
    have hg : ContDiffAt ℝ ∞ g p.1 := ((h.smooth j).contDiffAt (ho.mem_nhds hp)).comp _
      (contDiffAt_id.prodMk contDiffAt_const)
    change ‖iteratedFDeriv ℝ k (fun x => dir (f j) (e,0) (x,p.2)) p.1‖ ≤ _
    rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]
    refine (norm_iteratedFDeriv_clm_apply_const
      (hg.fderiv_right (m := ∞) (by simp)) (by simp)).trans ?_
    rw [norm_iteratedFDeriv_fderiv]
    exact mul_le_mul_of_nonneg_left (hC p hp) (norm_nonneg _)

variable [FiniteDimensional ℝ Y]

lemma Controlled.extend (h : Controlled U f) (ho : IsOpen U) (hc : Convex ℝ U) :
    ∃ g, Continuous g ∧ EqOn (f 0) g U := by
  obtain ⟨A,hA⟩ := h.bound 0 1
  obtain ⟨B,hB⟩ := h.bound 1 0
  simp only [norm_iteratedFDeriv_one] at hA
  simp only [norm_iteratedFDeriv_zero, Prod.mk.eta] at hB
  let C : NNReal := ⟨|A| + |B|, by positivity⟩
  have hd (p) (hp : p ∈ U) := ((h.smooth 0).contDiffAt (ho.mem_nhds hp)).differentiableAt
    (by simp)
  have hl : LipschitzOnWith C (f 0) U := by
    refine hc.lipschitzOnWith_of_nnnorm_fderiv_le hd (fun p hp => ?_)
    change ‖fderiv ℝ (f 0) p‖ ≤ |A| + |B|
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun e => ?_)
    change ‖dir (f 0) e p‖ ≤ _
    rw [split_dir h hp, ← space_eq (hd p hp), add_mul]
    refine (norm_add_le _ _).trans (add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul ((hA p hp).trans (le_abs_self _)) (le_max_left _ _) (norm_nonneg _)
        (abs_nonneg _))) ?_)
    rw [norm_smul, mul_comm]
    exact mul_le_mul ((hB p hp).trans (le_abs_self _)) (le_max_right _ _) (norm_nonneg _)
      (abs_nonneg _)
  obtain ⟨g,hg,he⟩ := hl.extend_finite_dimension
  exact ⟨g,hg.continuous,he⟩

open Module in
omit [FiniteDimensional ℝ Y] in
lemma assemble [FiniteDimensional ℝ X] (n : ℕ) {F : X × ℝ → X × ℝ →L[ℝ] Y}
    (h : ∀ e, ∃ g, ContDiffOn ℝ n g (closure U) ∧ EqOn (fun p => F p e) g U) :
    ∃ G, ContDiffOn ℝ n G (closure U) ∧ EqOn F G U := by
  let d := finrank ℝ (X × ℝ)
  let A := ContinuousLinearEquiv.ofFinrankEq
    (show finrank ℝ (X × ℝ) = finrank ℝ (Fin d → ℝ) from (finrank_fin_fun ℝ).symm)
  let B := (A.arrowCongr (1 : Y ≃L[ℝ] Y)).trans (ContinuousLinearEquiv.piRing (Fin d))
  have hi (i : Fin d) : ∃ g, ContDiffOn ℝ n g (closure U) ∧ EqOn (fun p => B (F p) i) g U :=
    h (A.symm (Pi.single i 1))
  choose g hg he using hi
  refine ⟨fun p => B.symm (fun i => g i p), B.symm.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr hg), fun p hp => ?_⟩
  apply B.injective
  rw [B.apply_symm_apply]
  exact funext fun i => he i hp

lemma Controlled.smooth_extend [FiniteDimensional ℝ X] (h : Controlled U f)
    (ho : IsOpen U) (hc : Convex ℝ U) :
    ∃ g, ContDiffOn ℝ ∞ g (closure U) ∧ EqOn (f 0) g U := by
  obtain ⟨g,hg,he⟩ := h.extend ho hc
  refine ⟨g,contDiffOn_infty.mpr ?_,he⟩
  intro n
  induction n generalizing f g with
  | zero => simpa using hg.continuousOn (s := closure U)
  | succ n ih =>
    have hdir (e : X × ℝ) : ∃ w, ContDiffOn ℝ n w (closure U) ∧ EqOn (dir (f 0) e) w U := by
      have hx := h.space ho e.1
      have ht : Controlled U (fun j => f (j+1)) :=
        ⟨fun j => h.smooth _, fun j => h.time _, fun j => h.bound _⟩
      obtain ⟨u,hu,eu⟩ := hx.extend ho hc
      obtain ⟨v,hv,ev⟩ := ht.extend ho hc
      refine ⟨fun p => u p + e.2 • v p,
        (ih hx u hu eu).add (contDiffOn_const.smul (ih ht v hv ev)), fun p hp => ?_⟩
      rw [split_dir h hp, eu hp, ev hp]
    obtain ⟨G,hG,eG⟩ := assemble (F := fderiv ℝ (f 0)) n hdir
    have hd : DifferentiableOn ℝ g U := ((h.smooth 0).differentiableOn
      (by simp)).congr he.symm
    rw [Nat.cast_succ, contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
    intro x hx
    refine ⟨closure U, by rw [insert_eq_of_mem hx]; exact self_mem_nhdsWithin,
      by simp, G, fun p hp => ?_, hG⟩
    refine hasFDerivWithinAt_closure_of_tendsto_fderiv hd hc ho
      (fun _ _ => hg.continuousWithinAt) ?_
    apply ((hG.continuousOn p hp).mono subset_closure).tendsto.congr'
    filter_upwards [eventually_mem_nhdsWithin] with q hq
    exact (eG hq).symm.trans (he.eventuallyEq_of_mem (ho.mem_nhds hq)).fderiv_eq

omit [FiniteDimensional ℝ Y] in
lemma continuous_spatial [FiniteDimensional ℝ X] {D : Set X} {I : Set ℝ}
    (ho : IsOpen D) (hi : UniqueDiffOn ℝ I) (k : ℕ) {g : X × ℝ → Y}
    (hg : ContDiffOn ℝ ∞ g (D ×ˢ I)) :
    ContinuousOn (fun p : X × ℝ => iteratedFDeriv ℝ k (fun x => g (x,p.2)) p.1) (D ×ˢ I) := by
  induction k generalizing Y with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, Prod.mk.eta]
    exact (continuousMultilinearCurryFin0 ℝ X Y).symm.continuous.comp_continuousOn hg.continuousOn
  | succ k ih =>
    let d := fun p : X × ℝ => fderiv ℝ (fun x => g (x,p.2)) p.1
    have hd : ContDiffOn ℝ ∞ d (D ×ˢ I) := by
      apply contDiffOn_clm_apply.mpr
      intro e
      apply ((hg.fderivWithin (ho.uniqueDiffOn.prod hi) (m := ∞) (by simp)).clm_apply
        (contDiffOn_const (c := (e,(0 : ℝ))))).congr
      intro p hp
      have h := (hg.differentiableOn (by simp) p hp).hasFDerivWithinAt
      have hh : HasFDerivAt (fun x => (x,p.2)) (ContinuousLinearMap.inl ℝ X ℝ) p.1 :=
        (hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk (hasFDerivAt_const p.2 p.1)
      have he := h.comp_hasFDerivAt p.1 hh (by
        filter_upwards [ho.mem_nhds hp.1] with x hx
        exact ⟨hx,hp.2⟩)
      exact congrArg (fun L : X →L[ℝ] Y => L e) he.fderiv
    simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
    exact (continuousMultilinearCurryRightEquiv' ℝ k X Y).symm.continuous.comp_continuousOn (ih hd)

end Extension

open Systems Sobolev IndexGeometry.GEO12.Localization Localization.Charts
namespace Extension
variable {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
  {s a T : ℝ} {v : Path E}

def localPath (b : M) (v : Path E) (p : X M × ℝ) : Vec E :=
  E.coord b ((chart b).symm p.1) (v p.2 _)

lemma local_control (ha : a ∈ Ico s T) (hv : SmoothPath (Ico s T) v)
    (hb : ∀ j : ℕ, SpatialBounds (Ico a T) ((timeDerivative (Ico s T))^[j] v))
    {b : M} {y : X M} {r : ℝ} (hr : Metric.closedBall y r ⊆ domain E b univ) :
    Controlled (Metric.ball y r ×ˢ Ioo a T)
      (fun j => localPath b ((timeDerivative (Ico s T))^[j] v)) := by
  let U := Metric.ball y r ×ˢ Ioo a T
  let D := timeDerivative (E := E) (Ico s T)
  let f := fun j : ℕ => localPath b (D^[j] v)
  have ho : IsOpen U := Metric.isOpen_ball.prod isOpen_Ioo
  have step (j : ℕ) (hj : ContDiffOn ℝ ∞ (f j) U) : EqOn (f (j+1)) (dir (f j) (0,1)) U := by
    intro p hp
    have hd := (hj.contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp)
    have ht : Ico s T ∈ 𝓝 p.2 := Ico_mem_nhds (ha.1.trans_lt hp.2.1) hp.2.2
    have h1 : HasDerivAt (fun t : ℝ => (p.1,t)) (0,1) p.2 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
    have h2 : HasDerivAt (fun t => f j (p.1,t)) (dir (f j) (0,1) p) p.2 :=
      hd.hasFDerivAt.comp_hasDerivAt_of_eq p.2 h1 rfl
    let x := (chart b).symm p.1
    have hi := hasDerivWithinAt_pi.mp (h2.hasDerivWithinAt (s := Ico s T))
    have hu := uniqueDiffWithinAt_of_mem_nhds (𝕜 := ℝ) ht
    unfold f at *
    rw [Function.iterate_succ_apply']
    funext i
    exact (Bundle.time_chart b x (D^[j] v) hu
      (fun l => (hi l).differentiableWithinAt) i).symm.trans ((hi i).derivWithin hu)
  have hs (j : ℕ) : ContDiffOn ℝ ∞ (f j) U := by
    induction j with
    | zero =>
      exact (hv b).mono (fun p hp =>
        ⟨hr (Metric.ball_subset_closedBall hp.1),ha.1.trans hp.2.1.le,hp.2.2⟩)
    | succ j ih =>
      exact ((ih.fderiv_of_isOpen ho (m := ∞) (by simp)).clm_apply
        contDiffOn_const).congr (step j ih)
  refine ⟨hs,fun j => step j (hs j),?_⟩
  intro j k
  have hc := (isCompact_closedBall y r).image_of_continuousOn
    ((continuousOn_extChartAt_symm (I := M.model) b).mono (fun _ hz => (domain_target (hr hz)).1))
  obtain ⟨C,hC⟩ := hb j k b _ hc (by
    rintro _ ⟨z,hz,rfl⟩
    exact (domain_target (hr hz)).2)
  refine ⟨C, fun p hp => ?_⟩
  have h := hC p.2 ⟨hp.2.1.le,hp.2.2⟩ _ ⟨p.1,Metric.ball_subset_closedBall hp.1,rfl⟩
  unfold spatialJet at h
  rw [(chart b).right_inv (domain_target (hr (Metric.ball_subset_closedBall hp.1))).1] at h
  exact h

def LocalExtensions (a T : ℝ) (v : Path E) : Prop :=
  ∀ b : M, ∀ y ∈ domain E b univ, ∃ r : ℝ, 0 < r ∧
    ∃ g : X M × ℝ → Vec E,
      ContDiffOn ℝ ∞ g (Metric.closedBall y r ×ˢ Icc a T) ∧
      EqOn (localPath b v) g (Metric.ball y r ×ˢ Ioo a T)

lemma local_extensions (G : Background E) (ha : a ∈ Ico s T) (hv : SmoothPath (Ico s T) v)
    (hb : ∀ j : ℕ, SpatialBounds (Ico a T) ((timeDerivative (Ico s T))^[j] v)) :
    LocalExtensions a T v := by
  intro b y hy
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp ((domain_open G.closed b).mem_nhds hy)
  have hh := half_pos hr
  obtain ⟨g,hg,he⟩ := (local_control ha hv hb
    ((Metric.closedBall_subset_ball (half_lt_self hr)).trans hs)).smooth_extend
      (Metric.isOpen_ball.prod isOpen_Ioo) ((convex_ball _ _).prod (convex_Ioo _ _))
  rw [closure_prod_eq, closure_ball _ hh.ne', closure_Ioo ha.2.ne] at hg
  exact ⟨_,hh,g,hg,he⟩

lemma local_limit {b : M} {y z : X M} {r : ℝ} {g : X M × ℝ → Vec E}
    (ht : a < T) (hg : ContDiffOn ℝ ∞ g (Metric.closedBall y r ×ˢ Icc a T))
    (he : EqOn (localPath b v) g (Metric.ball y r ×ˢ Ioo a T)) (hz : z ∈ Metric.ball y r) :
    Tendsto (fun t => localPath b v (z,t)) (𝓝[<] T) (𝓝 (g (z,T))) := by
  have h := hg.continuousOn (z,T) ⟨Metric.ball_subset_closedBall hz,ht.le,le_rfl⟩
  have hh : Tendsto (fun t : ℝ => (z,t)) (𝓝[<] T)
      (𝓝[Metric.closedBall y r ×ˢ Icc a T] (z,T)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds
      nhdsWithin_le_nhds,?_⟩
    filter_upwards [Ioo_mem_nhdsLT ht] with t h'
    exact ⟨Metric.ball_subset_closedBall hz,h'.1.le,h'.2.le⟩
  apply (h.tendsto.comp hh).congr'
  filter_upwards [Ioo_mem_nhdsLT ht] with t h'
  exact (he (show (z,t) ∈ _ from ⟨hz,h'⟩)).symm

lemma limiting_field (ht : a < T) (h : LocalExtensions a T v) :
    ∃ w : Field E, ∀ b x : M, Tendsto (fun t => E.coord b x (v t x)) (𝓝[<] T)
      (𝓝 (E.coord b x (w x))) := by
  have hl (x : M) : ∃ z, Tendsto (fun t => E.coord x x (v t x)) (𝓝[<] T) (𝓝 z) := by
    have hx : x ∈ patch E x := ⟨mem_extChartAt_source x,E.covers x⟩
    obtain ⟨r,hr,g,hg,he⟩ := h x (chart x x) ⟨x,⟨hx,trivial⟩,rfl⟩
    have hh := local_limit ht hg he (Metric.mem_ball_self hr)
    unfold localPath at hh
    have hinv : (chart x).symm (chart x x) = x := (chart x).left_inv hx.1
    refine ⟨g (chart x x,T),hh.congr' ?_⟩
    filter_upwards with t
    exact congrArg (fun y => E.coord x y (v t y)) hinv
  choose z hz using hl
  refine ⟨fun x => (E.coord x x).symm (z x),fun b x => ?_⟩
  let L := ((E.coord x x).symm.trans (E.coord b x)).toContinuousLinearEquiv
  apply (L.continuous.continuousAt.tendsto.comp (hz x)).congr'
  filter_upwards with t
  change E.coord b x ((E.coord x x).symm (E.coord x x (v t x))) = _
  rw [LinearEquiv.symm_apply_apply]

lemma glue (ha : a ∈ Ico s T) (hv : SmoothPath (Ico s T) v)
    (h : LocalExtensions a T v) :
    ∃ u : Path E, EqOn u v (Ico s T) ∧ SmoothPath (Icc s T) u := by
  obtain ⟨w,hw⟩ := limiting_field ha.2 h
  let u : Path E := fun t => if t = T then w else v t
  have hu : EqOn u v (Ico s T) := fun _ ht => ite_eq_right ht.2.ne
  refine ⟨u,hu,fun b p hp => ?_⟩
  change ContDiffWithinAt ℝ ∞ (localPath b u) (domain E b univ ×ˢ Icc s T) p
  rcases hp.2.2.eq_or_lt with hT | hT
  · obtain ⟨r,hr,g,hg,he⟩ := h b p.1 hp.1
    have hq : ∀ᶠ q in 𝓝[domain E b univ ×ˢ Icc s T] p,
        q.1 ∈ Metric.ball p.1 r ∧ q.2 ∈ Ioc a T := by
      have hm : Metric.ball p.1 r ×ˢ Ioi a ∈ 𝓝 p :=
        prod_mem_nhds (Metric.ball_mem_nhds _ hr) (lt_mem_nhds (hT.symm ▸ ha.2))
      filter_upwards [mem_nhdsWithin_of_mem_nhds hm,eventually_mem_nhdsWithin] with q h1 h2
      exact ⟨h1.1,h1.2,h2.2.2⟩
    have hgp := hg p ⟨Metric.mem_closedBall_self hr.le,hT.symm ▸ ha.2.le,hp.2.2⟩
    refine (hgp.mono_of_mem_nhdsWithin (t := domain E b univ ×ˢ Icc s T)
      (hq.mono fun q hq' => ⟨Metric.ball_subset_closedBall hq'.1,hq'.2.1.le,hq'.2.2⟩)
      ).congr_of_eventuallyEq_of_mem ?_ hp
    filter_upwards [hq] with q hq'
    rcases hq'.2.2.eq_or_lt with heq | hlt
    · have hl := tendsto_nhds_unique (hw b ((chart b).symm q.1)) (local_limit ha.2 hg he hq'.1)
      rw [← (show (q.1,q.2) = q from rfl),heq]
      simpa only [localPath,u,ite_true] using hl
    · unfold localPath
      rw [hu (show q.2 ∈ Ico s T from ⟨ha.1.trans hq'.2.1.le,hlt⟩)]
      exact he (show q ∈ _ from ⟨hq'.1,hq'.2.1,hlt⟩)
  · have hm : domain E b univ ×ˢ Ico s T ∈ 𝓝[domain E b univ ×ˢ Icc s T] p := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (continuousAt_snd.preimage_mem_nhds
        (gt_mem_nhds hT)),eventually_mem_nhdsWithin] with q hq hq'
      exact ⟨hq'.1,hq'.2.1,hq⟩
    have hd : ContDiffOn ℝ ∞ (localPath b u) (domain E b univ ×ˢ Ico s T) := by
      apply (hv b).congr
      intro q hq
      unfold localPath
      rw [hu hq.2]
    exact (hd p ⟨hp.1,hp.2.1,hT⟩).mono_of_mem_nhdsWithin hm

lemma spatial_limit (G : Background E) (hst : s < T) {u : Path E}
    (he : EqOn u v (Ico s T)) (hu : SmoothPath (Icc s T) u) : SpatialLimit T v (u T) := by
  intro k b S hS hs ε hε
  have hc := hS.image_of_continuousOn ((continuousOn_extChartAt (I := M.model) b).mono
    (fun _ hx => (hs hx).1))
  have hsub : (chart b '' S) ⊆ domain E b univ := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,⟨hs hx,trivial⟩,rfl⟩
  have hd := continuous_spatial (domain_open G.closed b) (uniqueDiffOn_Icc hst) k (hu b)
  have huc := (hc.prod (isCompact_Icc (a := s) (b := T))).uniformContinuousOn_of_continuous
    (hd.mono (Set.prod_mono hsub (Subset.refl _)))
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  refine ⟨max s (T - δ), max_lt hst (sub_lt_self _ hδ),fun t ht x hx => ?_⟩
  obtain ⟨h1,h2⟩ := max_lt_iff.mp ht.1
  have hd' : dist (chart b x,t) (chart b x,T) < δ := by
    rw [Prod.dist_eq, dist_self, max_lt_iff, Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]
    exact ⟨hδ,by linarith⟩
  have H := h _ ⟨mem_image_of_mem _ hx,h1.le,ht.2.le⟩ _
    ⟨mem_image_of_mem _ hx,hst.le,le_rfl⟩ hd'
  rw [← he (show t ∈ Ico s T from ⟨h1.le,ht.2⟩), ← dist_eq_norm]
  exact H

end Extension

theorem extend_mixed_bounds {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
    (G : Background E) {s a T : ℝ} (hst : s < T) (ha : a ∈ Ico s T)
    (v : Path E) (hv : SmoothPath (Ico s T) v)
    (hb : ∀ j : ℕ, SpatialBounds (Ico a T) ((timeDerivative (Ico s T))^[j] v)) :
    ∃ u : Path E, EqOn u v (Ico s T) ∧ SmoothPath (Icc s T) u ∧ SpatialLimit T v (u T) := by
  obtain ⟨u,he,hu⟩ := Extension.glue ha hv (Extension.local_extensions G ha hv hb)
  exact ⟨u,he,hu,Extension.spatial_limit G hst he hu⟩

end IndexGeometry.GEO12.Parabolic.C06_05
