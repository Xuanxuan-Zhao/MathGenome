import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.EndpointTower
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SliceRegularity

noncomputable section
open Set Filter Topology
open scoped ContDiff ENNReal
namespace IndexGeometry.GEO12.Parabolic.C06_05
open Systems Sobolev
variable {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
  {G : Background E} {Q : QuasilinearData E} {J : Tower E}
  {α s a b T : ℝ} {v : Path E}

namespace Frozen

def freeze (t : ℝ) (v : Path E) : Path E := fun _ => v t

lemma smooth {t : ℝ} {I L : Set ℝ} (hv : SmoothPath I v) (ht : t ∈ I) :
    SmoothPath L (freeze t v) := by
  intro x
  exact (hv x).comp (f := fun p : X M × ℝ => (p.1,t))
    (contDiffOn_fst.prodMk contDiffOn_const) (fun _ hp => ⟨hp.1,ht⟩)

lemma zero_arg (hm : Multilinear G J Q) {t : ℝ} {u : Field E}
    (hu : admissible G Q t u) (m : ℕ) {l : List (Field E)} (hl : 0 ∈ l) :
    J m t u l = 0 := by
  obtain ⟨p,q,rfl⟩ := List.append_of_mem hl
  have e := hm m t u hu p q 0 0 1
  simp only [RCLike.ofReal_one, one_smul, add_zero] at e
  exact add_left_cancel (e.symm.trans (add_zero _).symm)

lemma step (hm : Multilinear G J Q) (hc : TimeCompatible G Q J)
    (hab : a < b) {t : ℝ} {I : Set ℝ} (ht : t ∈ I)
    (hv : SmoothPath I v) (had : ∀ r ∈ Icc a b, admissible G Q r (v t))
    (h : List (Path E)) (hh : ∀ w ∈ h, SmoothPath I w) (m : ℕ) :
    SmoothPath (Icc a b) (liftTower J m (freeze t v) (h.map (freeze t))) ∧
    EqOn (timeDerivative (Icc a b) (liftTower J m (freeze t v) (h.map (freeze t))))
      (liftTower J (m+1) (freeze t v) (h.map (freeze t))) (Icc a b) := by
  have hs : ∀ w ∈ h.map (freeze t), SmoothPath (Icc a b) w := by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
    exact smooth (hh z hz) ht
  obtain ⟨hs',he⟩ := hc a b hab _ (smooth hv ht) had m _ hs
  refine ⟨hs', fun r hr => ?_⟩
  have hz (w : Path E) : timeDerivative (Icc a b) (freeze t w) r = 0 := by
    funext x
    simp [freeze,timeDerivative]
  have hz' (l : List (Path E)) (hl : ∃ w ∈ l, w r = 0) :
      liftTower J m (freeze t v) l r = 0 := by
    obtain ⟨w,hw,heq⟩ := hl
    exact zero_arg hm (had r hr) m (List.mem_map.mpr ⟨w,hw,heq⟩)
  rw [he r hr, hz' _ ⟨_,List.mem_cons_self,hz v⟩, Finset.sum_eq_zero, add_zero, add_zero]
  intro i _
  apply hz'
  refine ⟨_,List.mem_set i.isLt _,?_⟩
  have hi := List.get_mem (h.map (freeze t)) i
  obtain ⟨z,_,heq⟩ := List.mem_map.mp hi
  rw [← heq]
  exact hz z

lemma evaluate (t : ℝ) (h : List (Path E)) (m : ℕ) :
    liftTower J m (freeze t v) (h.map (freeze t)) t = liftTower J m v h t := by
  simp [liftTower, List.map_map, Function.comp_def, freeze]

open IndexGeometry.GEO12.Localization IndexGeometry.GEO12.Localization.Higher Support.SliceRegularity

lemma iterate_chart {P : SchauderCover G} {I : Set ℝ} (hi : UniqueDiffOn ℝ I)
    {B : ℝ} (w : ℕ → Path E) (hw : ∀ n, EqOn (timeDerivative I (w n)) (w (n+1)) I)
    (m k : ℕ) (h : chartJets P I (k+2*m) α B (w 0)) :
    chartJets P I k α B (w m) := by
  induction m generalizing k with
  | zero => simpa using h
  | succ m ih =>
    rw [show k+2*(m+1) = k+2+2*m by omega] at h
    have hj := ih (k+2) h
    intro j i
    have hd := ((hj j i).time (by omega)).2
    rw [Nat.add_sub_cancel] at hd
    apply hd.restrict Metric.isOpen_ball hi Subset.rfl Subset.rfl
    intro p hp
    simp only [rawComponents,dt,← hw m hp.2]
    exact (Bundle.time_chart (G.atlas.center (P.index j)) ((chart (G.atlas.center (P.index j))).symm p.1) (w m) (hi _ hp.2)
      (fun l => ((hj j l).time (by omega)).1 p hp) i).symm

lemma scale_chart (P : SchauderCover G) (hm : Multilinear G J Q)
    (hc : TimeCompatible G Q J) (hs : ScaleSmooth G Q J α)
    (ha : 0 < α) (ha' : α < 1) (hab : a < b) (m k : ℕ) (h : List (Path E))
    {I : Set ℝ} (hv : SmoothPath I v) (hh : ∀ w ∈ h, SmoothPath I w)
    (z : Path E) (hz : z ∈ Holder G.atlas (Icc a b) (k+2*m+2) α)
    (had : ∀ r ∈ Icc a b, admissible G Q r (z r)) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ t ∈ I,
      let N := scaleNorm G.atlas (Icc a b) (k+2*m+2) α
      freeze t v ∈ Holder G.atlas (Icc a b) (k+2*m+2) α →
      N (freeze t v - z) < δ →
      (∀ w ∈ h, freeze t w ∈ Holder G.atlas (Icc a b) (k+2*m+2) α) →
      SmoothPath (Icc a b) (liftTower J m (freeze t v) (h.map (freeze t))) ∧
      chartJets P (Icc a b) k α (C * ((h.map (freeze t)).map N).prod)
        (liftTower J m (freeze t v) (h.map (freeze t))) := by
  obtain ⟨δ,C,hδ,hC,hs'⟩ := hs (k+2*m) h.length a b hab z hz had
  obtain ⟨A,hA,hj⟩ := chart_bound P (k+2*m) ha ha' (sub_pos.mpr hab)
  refine ⟨δ,A*C,hδ,by positivity,?_⟩
  intro t ht N hu hn hh'
  obtain ⟨had',_,hl⟩ := hs' a b le_rfl hab le_rfl _ hu hn
  obtain ⟨hy,hb,_⟩ := hl (h.map (freeze t)) (List.length_map _) (by
    intro w hw
    obtain ⟨u,hu',rfl⟩ := List.mem_map.mp hw
    exact hh' u hu')
  refine ⟨(step hm hc hab ht hv had' h hh m).1,?_⟩
  apply iterate_chart (uniqueDiffOn_Icc hab)
    (fun n => liftTower J n (freeze t v) (h.map (freeze t)))
    (fun n => (step hm hc hab ht hv had' h hh n).2) m k
  intro j i
  exact (hj a b hab le_rfl _ hy j i).lower le_rfl
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hb hA.le)

open Charts
open scoped _root_.Manifold

def rep (c : M) (u : Field E) (y : X M) :=
  E.coord c ((chart c).symm y) (u ((chart c).symm y))

lemma rep_smooth {I : Set ℝ} (hv : SmoothPath I v) {t : ℝ} (ht : t ∈ I) (c : M) :
    ContDiffOn ℝ ∞ (rep c (v t)) (domain E c univ) :=
  (hv c).comp (f := fun y => (y,t)) (contDiffOn_id.prodMk contDiffOn_const)
    (fun _ hy => ⟨hy,ht⟩)

lemma transfer (P : SchauderCover G) {c x : M} (hx : x ∈ patch E c)
    (ha : 0 < α) (ha' : α < 1) (k : ℕ) :
    ∃ U ∈ 𝓝 x, ∃ C : ℝ, 0 < C ∧ ∀ y ∈ U, ∀ I : Set ℝ, UniqueDiffOn ℝ I →
      ∀ t ∈ I, ∀ u : Path E, SmoothPath I u → ∀ B : ℝ, 0 ≤ B →
      chartJets P I k α B u → ‖spatialJet c k (u t) y‖ ≤ C*B := by
  obtain ⟨j,hj,hb⟩ := P.covers x
  let d := G.atlas.center (P.index j)
  let φ := fun y => chart d ((chart c).symm y)
  let D := Metric.ball (P.center j) (P.R j)
  let S := domain E c univ ∩ ((chart c).symm ⁻¹' patch E d ∩ φ ⁻¹' D)
  have hd := chart_domain_nhds G.closed hx
  have hs : S ∈ 𝓝 (chart c x) := by
    have hi := ((continuousOn_extChartAt_symm (I := M.model) c).mono
      (fun y (h : y ∈ domain E c univ) => (domain_target h).1)).continuousAt hd
    apply inter_mem hd
    change (chart c).symm ⁻¹' (patch E d ∩ (chart d) ⁻¹' D) ∈ _
    apply hi.preimage_mem_nhds
    change _ ∈ 𝓝 ((chart c).symm (chart c x))
    rw [(chart c).left_inv hx.1]
    exact inter_mem (inter_mem (extChartAt_source_mem_nhds' hj.1) ((E.opened _).mem_nhds hj.2))
      ((continuousAt_extChartAt' hj.1).preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (P.margin j).le hb)))
  obtain ⟨R,hR,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  have hsym := (contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) c).mono
    (fun y (hy : y ∈ S) => (domain_target hy.1).1)
  have hφ : Change M D (chart c x) R φ := by
    have hcd : ContMDiffOn M.model (modelWithCornersSelf ℝ (X M)) ∞ (chart d)
        (chart d).source := by
      rw [show (chart d).source = _ from extChartAt_source (I := M.model) d]
      exact contMDiffOn_extChartAt
    exact ⟨hR,Metric.isOpen_ball,fun _ hy => (hsub hy).2.2,
      (hcd.comp hsym (fun _ hy => hy.2.1.1)).contDiffOn.mono hsub⟩
  let W := fun (i l : Fin E.rank) (y : X M) =>
    let p := (chart c).symm y
    E.coord c p ((E.coord d p).symm (Pi.single l 1)) i
  have hw (i l) : ContDiffOn ℝ ∞ (W i l) (Metric.closedBall (chart c x) R) :=
    ((E.transition c d (Pi.single l 1) i).comp hsym
      (fun _ hy => ⟨(domain_target hy.1).2.2,hy.2.1.2⟩)).contDiffOn.mono hsub
  obtain ⟨A,hA,hf⟩ := jets_change hφ K ha ha' k
  obtain ⟨H,hH,hm⟩ := uniform_finite (fun i => jet_matrix (M := M) hR ha ha' k (hw i))
  refine ⟨chart c ⁻¹' Metric.ball (chart c x) R,
    (continuousAt_extChartAt' hx.1).preimage_mem_nhds (Metric.ball_mem_nhds _ hR),
    H*A,by positivity,?_⟩
  intro y hy I hi t ht u hu B hB hjets
  change chart c y ∈ Metric.ball (chart c x) R at hy
  have hc : ContDiffAt ℝ ∞ (rep c (u t)) (chart c y) :=
    (rep_smooth hu ht c).contDiffAt ((domain_open G.closed _).mem_nhds
      (hsub (Metric.ball_subset_closedBall hy)).1)
  have bound (i : Fin E.rank) :
      Jets M (Metric.ball (chart c x) R) I k α (H*A*B) (fun p => rep c (u p.2) p.1 i) := by
    obtain ⟨L,hL,hl⟩ := hm i
    have hj' := hl I hi (A*B) (by positivity) _ (fun l => hf I hi B _ (hjets j l))
    rw [mul_assoc]
    apply (hj'.lower le_rfl (mul_le_mul_of_nonneg_right hL (by positivity))).restrict
      Metric.isOpen_ball hi Subset.rfl Subset.rfl
    intro p hp
    have he : (chart d).symm (φ p.1) = (chart c).symm p.1 :=
      (chart d).left_inv (hsub (Metric.ball_subset_closedBall hp.1)).2.1.1
    refine (frame_expansion (E := E) c d _ (u p.2 ((chart c).symm p.1)) i).trans ?_
    apply Finset.sum_congr rfl
    intro l _
    exact congrArg (fun z => W i l p.1 * E.coord d z (u p.2 z) l) he.symm
  change ‖iteratedFDeriv ℝ k (rep c (u t)) (chart c y)‖ ≤ _
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro m
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  let π : Vec E →L[ℝ] K := ContinuousLinearMap.proj i
  have h := (Comparison.mixed_bound Metric.isOpen_ball ha (bound i)
    (r := k) (s := 0) (by omega)).1.norm (chart c y,t) ⟨hy,ht⟩
  let e := (continuousMultilinearCurryFin0 ℝ ℝ K).symm
  change ‖iteratedFDerivWithin ℝ k (e ∘ π ∘ rep c (u t))
    (Metric.ball (chart c x) R) (chart c y)‖ ≤ _ at h
  rw [iteratedFDerivWithin_of_isOpen _ Metric.isOpen_ball hy,
    e.norm_iteratedFDeriv_comp_left] at h
  have hh := (iteratedFDeriv ℝ k (π ∘ rep c (u t)) (chart c y)).le_of_opNorm_le h m
  rw [π.iteratedFDeriv_comp_left hc (by simp)] at hh
  exact hh

section Compactness
variable {ι : Type} {L : Ultrafilter ι}
  {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {D : Set V} {f : ι → V → W} {g : V → W}

def BoundedFamily (D : Set V) (f : ι → V → W) : Prop :=
  (∀ i, ContDiffOn ℝ ∞ (f i) D) ∧
  ∀ k : ℕ, ∀ S : Set V, IsCompact S → S ⊆ D →
    ∃ C : ℝ, ∀ i, ∀ y ∈ S, ‖iteratedFDeriv ℝ k (f i) y‖ ≤ C

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
lemma deriv_family (ho : IsOpen D) (hf : BoundedFamily D f) :
    BoundedFamily D (fun i => fderiv ℝ (f i)) := by
  refine ⟨fun i => ((contDiffOn_infty_iff_fderiv_of_isOpen ho).mp (hf.1 i)).2,?_⟩
  intro k S hS hs
  simpa only [norm_iteratedFDeriv_fderiv] using hf.2 (k+1) S hS hs

omit [FiniteDimensional ℝ W] in
lemma uniform_family (ho : IsOpen D) (hf : BoundedFamily D f)
    (hg : ∀ x ∈ D, Tendsto (fun i => f i x) (L : Filter ι) (𝓝 (g x))) :
    TendstoLocallyUniformlyOn f g (L : Filter ι) D := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε he x hx
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  obtain ⟨C,hC⟩ := hf.2 1 _ (isCompact_closedBall x r) hs
  have hb (i : ι) (y) (hy : y ∈ Metric.closedBall x r) :
      dist (f i y) (f i x) ≤ C * dist y x := by
    rw [dist_eq_norm,dist_eq_norm]
    exact (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => ((hf.1 i).contDiffAt (ho.mem_nhds (hs hz))).differentiableAt (by simp))
      (fun z hz => by simpa using hC i z hz) (Metric.mem_closedBall_self hr.le) hy
  have hsmall : ∀ᶠ y in 𝓝 x, C * dist y x < ε/3 :=
    (continuousAt_const.mul (continuousAt_id.dist continuousAt_const)).eventually
      (gt_mem_nhds (by simpa using (show 0 < ε/3 by positivity) : C * dist x x < ε/3))
  refine ⟨Metric.closedBall x r ∩ {y | C * dist y x < ε/3},
    mem_nhdsWithin_of_mem_nhds (inter_mem (Metric.closedBall_mem_nhds x hr) hsmall),?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (hg x hx) (ε/3) (by positivity)] with i hi
  intro y hy
  have hl := le_of_tendsto ((hg y (hs hy.1)).dist (hg x hx))
    (Eventually.of_forall fun j => hb j y hy.1)
  have ht : C * dist y x < ε/3 := hy.2
  have h1 := dist_triangle (g y) (g x) (f i y)
  have h2 := dist_triangle (g x) (f i x) (f i y)
  rw [dist_comm (g x) (f i x),dist_comm (f i x) (f i y)] at h2
  linarith [hb i y hy.1]

lemma limit_deriv (ho : IsOpen D) (hf : BoundedFamily D f)
    (hg : ∀ x ∈ D, Tendsto (fun i => f i x) (L : Filter ι) (𝓝 (g x))) :
    DifferentiableOn ℝ g D ∧ ∀ x ∈ D,
      Tendsto (fun i => fderiv ℝ (f i) x) (L : Filter ι) (𝓝 (fderiv ℝ g x)) := by
  have hd := deriv_family ho hf
  have lim (x) (hx : x ∈ D) : ∃ z, Tendsto (fun i => fderiv ℝ (f i) x)
      (L : Filter ι) (𝓝 z) := by
    obtain ⟨C,hC⟩ := hd.2 0 _ isCompact_singleton (singleton_subset_iff.mpr hx)
    apply compact_limit (B := C)
    exact Eventually.of_forall fun i => by simpa using hC i x rfl
  choose! d h using lim
  have he (x) (hx : x ∈ D) : HasFDerivAt g (d x) x :=
    hasFDerivAt_of_tendstoLocallyUniformlyOn ho (uniform_family ho hd h)
      (fun i y hy => (((hf.1 i).contDiffAt (ho.mem_nhds hy)).differentiableAt
        (by simp)).hasFDerivAt) hg hx
  exact ⟨fun x hx => (he x hx).differentiableAt.differentiableWithinAt,
    fun x hx => by rw [(he x hx).fderiv]; exact h x hx⟩

lemma family_limit (ho : IsOpen D) (hf : BoundedFamily D f)
    (hg : ∀ x ∈ D, Tendsto (fun i => f i x) (L : Filter ι) (𝓝 (g x))) (k : ℕ) :
    ContDiffOn ℝ k g D ∧ ∀ S : Set V, IsCompact S → S ⊆ D → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in (L : Filter ι), ∀ x ∈ S, ‖iteratedFDeriv ℝ k (f i - g) x‖ < ε := by
  induction k generalizing W with
  | zero =>
    refine ⟨contDiffOn_zero.mpr (limit_deriv ho hf hg).1.continuousOn,?_⟩
    intro S hS hs ε he
    have h := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hS).mp
      ((uniform_family ho hf hg).mono hs)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp h ε he] with i hi x hx
    simpa [dist_comm (g x),dist_eq_norm] using hi x hx
  | succ n ih =>
    obtain ⟨hd,hl⟩ := limit_deriv ho hf hg
    obtain ⟨h1,h2⟩ := ih (deriv_family ho hf) hl
    refine ⟨?_,?_⟩
    · rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen ho]
      exact ⟨hd,by simp,h1⟩
    intro S hS hs ε he
    filter_upwards [h2 S hS hs ε he] with i hi x hx
    have eq : fderiv ℝ (f i - g) =ᶠ[𝓝 x] fderiv ℝ (f i) - fderiv ℝ g := by
      filter_upwards [ho.mem_nhds (hs hx)] with y hy
      exact fderiv_sub (((hf.1 i).contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp))
        (hd.differentiableAt (ho.mem_nhds hy))
    rw [← norm_iteratedFDeriv_fderiv,(eq.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds]
    exact hi x hx
end Compactness

lemma stationary {z : X M} {r B : ℝ} (ha : 0 < α) (ha' : α < 1)
    {I : Set ℝ} (hi : UniqueDiffOn ℝ I) (hB : 0 ≤ B) (k : ℕ) {w : X M → K}
    (hw : ContDiffOn ℝ ∞ w (Metric.ball z r))
    (hb : ∀ n ≤ k+1, ∀ y ∈ Metric.ball z r, ‖iteratedFDeriv ℝ n w y‖ ≤ B) :
    Jets M (Metric.ball z r) I k α (B+B) (fun p => w p.1) := by
  induction k generalizing w with
  | zero =>
    have h (x) (hx : x ∈ Metric.ball z r) : ‖w x‖ ≤ B := by simpa using hb 0 (by decide) x hx
    rw [Jets]
    refine ⟨⟨by positivity,fun p hp => (h _ hp.1).trans (le_add_of_nonneg_right hB),?_⟩,
      by omega, by omega⟩
    intro p hp q hq
    by_cases he : p = q
    · subst q
      rw [sub_self,norm_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (Flat.distance_nonneg _ _) _)
    by_cases hd : distance (M := M) p q ≤ 1
    · refine ((convex_ball z r).norm_image_sub_le_of_norm_fderiv_le
        (fun y hy => (hw.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).differentiableAt (by simp))
        (C := B) (fun y hy => by simpa using hb 1 le_rfl y hy) hq.1 hp.1).trans ?_
      rw [← dist_eq_norm]
      apply mul_le_mul (le_add_of_nonneg_right hB) _ dist_nonneg (by positivity)
      exact le_trans (le_add_of_nonneg_right (Real.sqrt_nonneg |p.2-q.2|))
        ((Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_ge (par_pos he) hd ha'.le))
    exact (norm_sub_le _ _).trans ((add_le_add (h _ hp.1) (h _ hq.1)).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (le_of_not_ge hd) ha.le)))
  | succ k ih =>
    have h := ih hw fun n hn => hb n (by omega)
    rw [Jets]
    refine ⟨h.val,fun _ => ⟨?_,?_,?_⟩,fun _ => ⟨?_,?_⟩⟩
    · intro x hx t ht u hu
      rw [sub_self,norm_zero]
      positivity
    · exact fun p hp => (hw.contDiffAt (Metric.isOpen_ball.mem_nhds hp.1)).differentiableAt (by simp)
    · intro e he
      have hd := ((contDiffOn_infty_iff_fderiv_of_isOpen Metric.isOpen_ball).mp hw).2
      apply ih (w := fun y => fderiv ℝ w y e) (hd.clm_apply contDiffOn_const)
      intro n hn y hy
      apply (norm_iteratedFDeriv_clm_apply_const
        (hd.contDiffAt (Metric.isOpen_ball.mem_nhds hy)) (by simp)).trans
      rw [norm_iteratedFDeriv_fderiv]
      exact (mul_le_of_le_one_left (norm_nonneg _) he).trans (hb _ (by omega) y hy)
    · exact fun p _ => differentiableWithinAt_const (w p.1)
    · apply ((h.smul (0:ℝ) Metric.isOpen_ball hi).lower
        (show k+1-2 ≤ k by omega) (by simp; positivity : ‖(0:ℝ)‖*(B+B) ≤ B+B)).restrict
        Metric.isOpen_ball hi Subset.rfl Subset.rfl
      intro p hp
      simp [Higher.dt]

open Bundle
variable {ι : Type} {L : Ultrafilter ι} {τ : ι → ℝ} {I A : Set ℝ}

lemma local_family (G : Background E) (hv : SmoothPath I v) (hb : SpatialBounds A v)
    (ht : ∀ i, τ i ∈ I) (ht' : ∀ i, τ i ∈ A) (c : M) (l : Fin E.rank) :
    BoundedFamily (domain E c univ) (fun i => localField c (v (τ i)) l) := by
  let prj : Vec E →L[ℝ] K := ContinuousLinearMap.proj l
  refine ⟨fun i => prj.contDiff.comp_contDiffOn (rep_smooth hv (ht i) c),?_⟩
  intro k S hS hs
  have hc := hS.image_of_continuousOn ((continuousOn_extChartAt_symm (I := M.model) c).mono
    (fun _ hy => (domain_target (hs hy)).1))
  obtain ⟨C,hC⟩ := hb k c _ hc (image_subset_iff.mpr fun _ hy => (domain_target (hs hy)).2)
  refine ⟨‖prj‖ * C,?_⟩
  intro i y hy
  apply (prj.norm_iteratedFDeriv_comp_left ((rep_smooth hv (ht i) c).contDiffAt
    ((domain_open G.closed _).mem_nhds (hs hy))) (by simp)).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have h := hC _ (ht' i) _ (mem_image_of_mem _ hy)
  change ‖iteratedFDeriv ℝ k (rep c (v (τ i))) (chart c ((chart c).symm y))‖ ≤ C at h
  rwa [(chart c).right_inv (domain_target (hs hy)).1] at h

def Converges (L : Ultrafilter ι) (τ : ι → ℝ) (v : Path E) (z : Field E) : Prop :=
  ∀ c l, ∀ y ∈ domain E c univ, Tendsto (fun i => localField c (v (τ i)) l y)
    (L : Filter ι) (𝓝 (localField c z l y))

lemma extract (L : Ultrafilter ι) (hb : SpatialBounds A v) (ht : ∀ i, τ i ∈ A) :
    ∃ z, Converges L τ v z := by
  have h (x : M) : ∃ u, Tendsto (fun i => E.coord x x (v (τ i) x)) (L : Filter ι) (𝓝 u) := by
    have hx : x ∈ patch E x := ⟨mem_extChartAt_source x,E.covers x⟩
    obtain ⟨C,hC⟩ := hb 0 x _ isCompact_singleton (singleton_subset_iff.mpr hx)
    apply compact_limit (B := C)
    refine Eventually.of_forall fun i => ?_
    have h := hC _ (ht i) x rfl
    rw [spatialJet,norm_iteratedFDeriv_zero] at h
    exact le_trans (le_of_eq (congrArg (fun p => ‖E.coord x p (v (τ i) p)‖)
      ((chart x).left_inv hx.1).symm)) h
  choose u hu using h
  refine ⟨fun x => (E.coord x x).symm (u x),?_⟩
  intro c l y _
  let x := (chart c).symm y
  let e := ((E.coord x x).symm.trans (E.coord c x)).toContinuousLinearEquiv
  have hl := (e.continuous.tendsto _).comp (hu x)
  have he (i) : e (E.coord x x (v (τ i) x)) = E.coord c x (v (τ i) x) := by
    change E.coord c x ((E.coord x x).symm _) = _
    rw [LinearEquiv.symm_apply_apply]
  simp only [Function.comp_def,he] at hl
  exact (tendsto_pi_nhds.mp hl l)

lemma near_chart (P : SchauderCover G) (hv : SmoothPath I v) (hb : SpatialBounds A v)
    (ht : ∀ i, τ i ∈ I) (ht' : ∀ i, τ i ∈ A) {z : Field E} (hz : Converges L τ v z)
    (ha : 0 < α) (ha' : α < 1) (hab : a < b) (k : ℕ) {B : ℝ} (hB : 0 < B) :
    ∀ᶠ i in (L : Filter ι), chartJets P (Icc a b) k α (B+B) (freeze (τ i) v - fun _ => z) := by
  unfold chartJets
  apply eventually_all.mpr
  intro j
  apply eventually_all.mpr
  intro l
  let c := G.atlas.center (P.index j)
  have ho := domain_open G.closed (E := E) c
  have hf := local_family G hv hb ht ht' c l
  have h := family_limit ho hf (hz c l)
  have hs := contDiffOn_infty.mpr (fun n => (h n).1)
  have he := eventually_all_finite (finite_Iic (k+1)) |>.mpr
    (fun n _ => (h n).2 _ (isCompact_closedBall _ _) (P.inside j) B hB)
  filter_upwards [he] with i hi
  let w := localField c (v (τ i)) l - localField c z l
  have hw : ContDiffOn ℝ ∞ w (Metric.ball (P.center j) (P.R j)) :=
    ((hf.1 i).sub hs).mono (Metric.ball_subset_closedBall.trans (P.inside j))
  apply (stationary (M := M) ha ha' (uniqueDiffOn_Icc hab) hB.le k hw
    (fun n hn y hy => (hi n hn _ (Metric.ball_subset_closedBall hy)).le)).restrict
    Metric.isOpen_ball (uniqueDiffOn_Icc hab) Subset.rfl Subset.rfl
  intro p _
  simp [rawComponents,w,localField,c,freeze]

lemma smooth_limit (G : Background E) (hv : SmoothPath I v) (hb : SpatialBounds A v)
    (ht : ∀ i, τ i ∈ I) (ht' : ∀ i, τ i ∈ A) {z : Field E} (hz : Converges L τ v z)
    (U : Set ℝ) : SmoothPath U (fun _ => z) := by
  intro c
  apply contDiffOn_pi.mpr
  intro l
  have h := family_limit (domain_open G.closed _) (local_family G hv hb ht ht' c l) (hz c l)
  exact (contDiffOn_infty.mpr (fun n => (h n).1)).comp contDiffOn_fst (fun _ hp => hp.1)

lemma scale_control (P : SchauderCover G) (ha : 0 < α) (ha' : α < 1)
    (hab : a < b) (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ u : Path E, ∀ B : ℝ, 0 ≤ B →
      chartJets P (Icc a b) k α B u → scaleNorm G.atlas (Icc a b) k α u ≤ C*B := by
  obtain ⟨C,hC,inn⟩ := inner P k α (b-a) ha ha' (sub_pos.mpr hab)
  obtain ⟨R,hR,ofJ⟩ := jets_to_controlled M K k α (b-a) ha ha' (sub_pos.mpr hab)
  refine ⟨C*R,by positivity,?_⟩
  intro u B hB h
  have he := (inn a b hab le_rfl u (R*B) (by positivity) (fun j i =>
    ofJ _ _ a b _ hab le_rfl hB _ ((h j i).restrict Metric.isOpen_ball (uniqueDiffOn_Icc hab)
      (Metric.ball_subset_ball (P.margin j).le) Subset.rfl (fun _ _ => rfl)))).2
  rw [mul_assoc]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

lemma directions (P : SchauderCover G) (L : Ultrafilter ι) (ht : ∀ i, τ i ∈ I)
    (ht' : ∀ i, τ i ∈ A) (ha : 0 < α) (ha' : α < 1) (hab : a < b)
    (k : ℕ) (h : List (Path E)) (hh : ∀ w ∈ h, SmoothPath I w ∧ SpatialBounds A w) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i in (L : Filter ι),
      ((h.map (freeze (τ i))).map (scaleNorm G.atlas (Icc a b) k α)).prod ≤ B := by
  induction h with
  | nil => exact ⟨1,zero_le_one,Eventually.of_forall fun _ => le_rfl⟩
  | cons w h ih =>
    obtain ⟨B,hB,hb⟩ := ih (fun u hu => hh u (List.mem_cons_of_mem _ hu))
    obtain ⟨hw,hs⟩ := hh w List.mem_cons_self
    obtain ⟨z,hz⟩ := extract L hs ht'
    obtain ⟨C,hC,hc⟩ := scale_control P ha ha' hab k
    obtain ⟨R,hR,hr⟩ := chart_bound P k ha ha' (sub_pos.mpr hab)
    have hj := hr a b hab le_rfl _ ((smooth_iff G α a b ha ha' hab _).mp
      (smooth_limit G hw hs ht ht' hz _) k)
    let D := R * scaleNorm G.atlas (Icc a b) k α (fun _ => z)
    have hD : 0 ≤ D := mul_nonneg hR.le ENNReal.toReal_nonneg
    refine ⟨C*(1+1+D)*B,by positivity,?_⟩
    filter_upwards [hb,near_chart P hw hs ht ht' hz ha ha' hab k zero_lt_one] with i hi he
    have hsum := chart_add he hj (uniqueDiffOn_Icc hab)
    rw [sub_add_cancel] at hsum
    simp only [List.map_cons,List.prod_cons]
    exact (mul_le_mul_of_nonneg_left hi ENNReal.toReal_nonneg).trans
      (mul_le_mul_of_nonneg_right (hc _ _ (by positivity) hsum) hB)

lemma jet_limit (G : Background E) (hv : SmoothPath I v) (hb : SpatialBounds A v)
    (ht : ∀ i, τ i ∈ I) (ht' : ∀ i, τ i ∈ A) {z : Field E} (hz : Converges L τ v z)
    {t : ℝ} (hl : Tendsto τ (L : Filter ι) (𝓝 t)) {c x : M} (hx : x ∈ patch E c) :
    Tendsto (fun i => jet G.conn c (τ i) (v (τ i)) x) (L : Filter ι)
      (𝓝 (jet G.conn c t z x)) := by
  have hd := chart_domain_nhds G.closed hx
  have hy := mem_of_mem_nhds hd
  have ho := domain_open G.closed (E := E) c
  have hf := local_family G hv hb ht ht' c
  have hh (l) := limit_deriv ho (hf l) (hz c l)
  have hp (l) := hz c l _ hy
  unfold jet
  refine tendsto_const_nhds.prodMk_nhds (hl.prodMk_nhds (Tendsto.prodMk_nhds ?_ ?_))
  · apply tendsto_pi_nhds.mpr
    intro l
    have he (u : Field E) : localField c u l (chart c x) = E.coord c x (u x) l :=
      congrArg (fun p => E.coord c p (u p) l) ((chart c).left_inv hx.1)
    simpa only [he] using hp l
  apply tendsto_pi_nhds.mpr
  intro r
  have he (u : Field E) (hu : ∀ l, DifferentiableAt ℝ (localField c u l) (chart c x)) :
      E.coord c x (first G.conn u x (axis c x r)) =
        (∑ l, spatialPartial c u (chart c x) r l • E.coord c x (unitSection E c l x)) +
        ∑ l, localField c u l (chart c x) •
          E.coord c x (Geometry.covD G.conn (unitSection E c l) x (axis c x r)) := by
    rw [first_in_frame G hx u hu]
    simp only [map_add,map_sum,map_smul]
  simp only [he z (fun l => (hh l).1.differentiableAt hd),
    fun i => he (v (τ i)) (fun l => (((hf l).1 i).contDiffAt hd).differentiableAt (by simp))]
  have hpart (l) : Tendsto (fun i => spatialPartial c (v (τ i)) (chart c x) r l)
      (L : Filter ι) (𝓝 (spatialPartial c z (chart c x) r l)) :=
    ((ContinuousLinearMap.apply ℝ K (Pi.single r (1:ℝ) : X M)).continuous.tendsto _).comp
      ((hh l).2 _ hy)
  exact (tendsto_finsetSum _ fun l _ => (hpart l).smul tendsto_const_nhds).add
    (tendsto_finsetSum _ fun l _ => (hp l).smul tendsto_const_nhds)

lemma slab (hQ : QuasilinearSystem G Q) (hv : SmoothPath I v) (hb : SpatialBounds A v)
    (ht : ∀ i, τ i ∈ I) (ht' : ∀ i, τ i ∈ A) {z : Field E} (hz : Converges L τ v z)
    {t : ℝ} (hl : Tendsto τ (L : Filter ι) (𝓝 t)) (hj : CompactJets G Q A v) :
    ∃ a b : ℝ, a < b ∧ (∀ᶠ i in (L : Filter ι), τ i ∈ Icc a b) ∧
      ∀ r ∈ Icc a b, admissible G Q r z := by
  let : CompactSpace M := G.closed.1
  have hlocal (j : Fin G.atlas.count) :
      ∀ᶠ r in 𝓝 t, ∀ x ∈ tsupport (G.atlas.cut j),
        jet G.conn (G.atlas.center j) r z x ∈ Q.allowed (G.atlas.center j) := by
    let c := G.atlas.center j
    obtain ⟨S,hS,hs,hm⟩ := hj c _ (isClosed_tsupport _).isCompact (G.atlas.subordinate j)
    obtain ⟨ε,hε,he⟩ := hS.exists_thickening_subset_open (hQ.1 c).1 hs
    filter_upwards [Metric.ball_mem_nhds t hε] with r hr x hx
    have hx' := G.atlas.subordinate j hx
    have hmem := hS.isClosed.mem_of_tendsto (jet_limit G hv hb ht ht' hz hl hx')
      (Eventually.of_forall fun i => hm _ (ht' i) x hx)
    apply he
    refine Metric.mem_thickening_iff.mpr ⟨_,hmem,?_⟩
    simpa only [jet,Prod.dist_eq,dist_self,max_eq_left (dist_nonneg : 0 ≤ dist r t),
      max_eq_right (dist_nonneg : 0 ≤ dist r t)] using (Metric.mem_ball.mp hr)
  have had : ∀ᶠ r in 𝓝 t, admissible G Q r z := by
    filter_upwards [eventually_all.mpr hlocal] with r hr x
    obtain ⟨j,hj⟩ : ∃ j, 0 < G.atlas.cut j x := by
      by_contra! hn
      have h := Finset.sum_nonpos (s := Finset.univ) (fun i _ => hn i)
      rw [G.atlas.unity x trivial] at h
      exact one_pos.not_ge h
    have hx : x ∈ tsupport (G.atlas.cut j) := subset_tsupport _ hj.ne'
    have hp := G.atlas.subordinate j hx
    apply (jet_descent hQ hp r z _).mp (hr j x hx)
    intro l
    exact ((family_limit (domain_open G.closed _) (local_family G hv hb ht ht' _ l)
      (hz _ l) 2).1.contDiffAt (chart_domain_nhds G.closed hp))
  obtain ⟨ε,hε,he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp had
  rw [Real.closedBall_eq_Icc] at he
  exact ⟨t-ε,t+ε,by linarith,
    hl.eventually (Icc_mem_nhds (by linarith) (by linarith)),fun _ h => he h⟩

lemma bounded_along (P : SchauderCover G) (hQ : QuasilinearSystem G Q)
    (ha : 0 < α) (ha' : α < 1) (hm : Multilinear G J Q) (hs : ScaleSmooth G Q J α)
    (hc : TimeCompatible G Q J) (hv : SmoothPath I v) (hj : CompactJets G Q A v)
    (hb : SpatialBounds A v) (m k : ℕ) (h : List (Path E))
    (hh : ∀ w ∈ h, SmoothPath I w ∧ SpatialBounds A w)
    (ht : ∀ i, τ i ∈ I) (ht' : ∀ i, τ i ∈ A) {t : ℝ} (hl : Tendsto τ (L : Filter ι) (𝓝 t))
    {c x : M} (hx : x ∈ patch E c) {y : ι → M} (hy : Tendsto y (L : Filter ι) (𝓝 x)) :
    ∃ D : ℝ, ∀ᶠ i in (L : Filter ι), ‖spatialJet c k (liftTower J m v h (τ i)) (y i)‖ ≤ D := by
  obtain ⟨z,hz⟩ := extract L hb ht'
  obtain ⟨a,b,hab,hτ,had⟩ := slab hQ hv hb ht ht' hz hl hj
  let n := k+2*m+2
  have hmem := (smooth_iff G α a b ha ha' hab _).mp (smooth_limit G hv hb ht ht' hz _) n
  have hsm := fun w hw => (hh w hw).1
  obtain ⟨δ,C,hδ,hC,hout⟩ := scale_chart P hm hc hs ha ha' hab m k h hv hsm _ hmem had
  obtain ⟨B,hB,hdir⟩ := directions P L ht ht' ha ha' hab n h hh
  obtain ⟨R,hR,hr⟩ := scale_control P ha ha' hab n
  obtain ⟨U,hU,F,hF,htr⟩ := transfer P hx ha ha' k
  let ε := δ / (4*R)
  have he : 0 < ε := by unfold ε; positivity
  have he' : R * (ε+ε) < δ := by
    have : ε*(4*R) = δ := div_mul_cancel₀ _ (by positivity)
    nlinarith
  refine ⟨F*(C*B),?_⟩
  filter_upwards [hy.eventually hU,hτ,hdir,near_chart P hv hb ht ht' hz ha ha' hab n he]
    with i hi hti hdi hni
  have hfree (w : Path E) (hw : SmoothPath I w) :
      freeze (τ i) w ∈ Holder G.atlas (Icc a b) n α :=
    (smooth_iff G α a b ha ha' hab _).mp (smooth hw (ht i)) n
  have hn := (hr _ _ (add_nonneg he.le he.le) hni).trans_lt he'
  have hchart := hout _ (ht i) (hfree v hv) hn (fun w hw => hfree w (hsm w hw))
  rw [← evaluate (J := J) (v := v)]
  exact htr _ hi _ (uniqueDiffOn_Icc hab) _ hti _
    hchart.1 _ (mul_nonneg hC.le hB)
    (fun j l => (hchart.2 j l).lower le_rfl (mul_le_mul_of_nonneg_left hdi hC.le))

end Frozen

theorem tower_spatial_bounds : Specs.IndexGeometry.GEO12.Parabolic.EndpointTower.expected := by
  intro M K inst E G Q J α s a T v _ ha hQ hα hα' hm hs hc hv _ hj hb m h hh k c S hS hsub
  by_contra! hn
  choose τ hτ y hy hbad using hn
  let L := Ultrafilter.of (atTop : Filter ℝ)
  obtain ⟨x,hx,hx'⟩ := hS.ultrafilter_le_nhds (L.map y) (by
    rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
    exact mem_of_superset univ_mem (fun i _ => hy i))
  obtain ⟨t,_,ht⟩ := (isCompact_Icc (a := a) (b := T)).ultrafilter_le_nhds (L.map τ) (by
    rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
    exact mem_of_superset univ_mem (fun i _ => Ico_subset_Icc_self (hτ i)))
  obtain ⟨P⟩ := Localization.exists_schauderCover G
  obtain ⟨D,hD⟩ := Frozen.bounded_along (L := L) (t := t) (y := y) P hQ hα hα' hm hs hc hv hj hb
    m k h hh (fun i => ⟨ha.1.trans (hτ i).1,(hτ i).2⟩) hτ ht (hsub hx) hx'
  obtain ⟨i,hi,hdi⟩ := (hD.and ((eventually_ge_atTop D).filter_mono (Ultrafilter.of_le _))).exists
  exact (hbad i).not_ge (hi.trans hdi)

end IndexGeometry.GEO12.Parabolic.C06_05
