import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD04_04
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EntropyLower
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.PointedFlows
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ReducedRigidity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD04_A07

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.D0404
open _root_.IndexGeometry.GEO12.Geometry RicciFlow _root_.IndexGeometry.GEO12.Pointed
open SingularChoice DefectLower
set_option maxHeartbeats 800000
variable {M N : Manifold} {g : ℝ → RiemannianMetric M} {T C : ℝ}

lemma entropyBound (hg : ClosedTypeI g T) :
    ∃ B : ℝ, ∀ t ∈ Ico (T/2) T, ∀ W : Volume (g t),
      ∀ r ∈ Ioo (0:ℝ) 1, B ≤ mu (g t) W (r^2) := by
  haveI := hg.2.1
  have hT := hg.2.2.1
  obtain ⟨V⟩ := KernelCompact.volumes hg.1 g
  obtain ⟨B,hB⟩ := EntropyLower.uniformLower M hg.1 (g 0) (V 0) (T/2) (T+1)
    (half_pos hT) (by linarith)
  refine ⟨B,?_⟩
  intro t ht W r hr
  have h := EntropyLower.comparison M g T hg V t ⟨by linarith [ht.1],ht.2⟩ r hr.1
  have eq := mu_scale hg.1 (V t) W one_pos (by intro x v w; simp) (pow_pos hr.1 2)
  rw [one_mul] at eq
  rw [← eq]
  exact (hB _ ⟨by nlinarith [ht.1], by nlinarith [ht.2,hr.1,hr.2]⟩).trans h

lemma restrictSmooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S D : Set E} {u : ℕ → E → ℝ} {v : E → ℝ}
    (hs : UniqueDiffOn ℝ S) (hd : UniqueDiffOn ℝ D) (sub : S ⊆ D)
    (h : smoothLimitOn D u v) : smoothLimitOn S u v := by
  refine ⟨h.1.mono sub,?_⟩
  intro K hk hK
  obtain ⟨he,hl⟩ := h.2 K hk (hK.trans sub)
  refine ⟨he.mono (fun _ hi z hz => (hi z hz).mono sub),?_⟩
  intro k
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [he,Metric.tendstoUniformlyOn_iff.mp (hl k) ε hε] with i hi hu z hz
  rw [KernelInterior.JetBounds.restrict_jets hs hd sub (hK hz) (hi z hz),
    KernelInterior.JetBounds.restrict_jets hs hd sub (hK hz) (h.1 z (sub (hK hz)))]
  exact hu z hz

lemma intervals {p : M} {q : N} {J : ℕ → Set ℝ} {A : ℕ → ℝ → RiemannianMetric M}
    {h : ℝ → RiemannianMetric N} {E : Comparison (A := fun _ => M) q (fun _ => p)}
    (hc : flowAlong E J A (Iio 0) h) (a b : ℝ) (hab : a < b) (hb : b < 0) :
    pointedFlowConvergence (A := fun _ => M) (fun _ => p) J A q (Icc a b) h := by
  have sub : Icc a b ⊆ Iio 0 := fun _ ht => lt_of_le_of_lt ht.2 hb
  refine ⟨E,fun K hk hK => hc.1 K hk (hK.trans sub),
    fun t ht => hc.2.1 t (sub ht),?_⟩
  intro nt x i j
  have hu := uniqueDiffOn_extChartAt_target (I := N.model) x
  exact restrictSmooth (hu.prod (uniqueDiffOn_Icc hab)) (hu.prod (uniqueDiffOn_Iio 0))
    (prod_mono Subset.rfl sub) (hc.2.2 (nt.mono sub) x i j)

lemma zoomFlow {a : ℝ} (ha : 0 < a) (hf : IsFlow g (Ico 0 T)) (hb : TypeIBound g T C)
    {D : Set ℝ} (sub : D ⊆ Ico (-a*T) 0) :
    IsFlow (zoom g T ha) D ∧ ∀ s ∈ D, ∀ y, rmNorm (zoom g T ha s) y ≤ C / (-s) := by
  let u := fun s => T + s/a
  have hm : MapsTo u D (Ico 0 T) := by
    intro s hs
    have h := sub hs
    exact ⟨by dsimp [u]; linarith [(le_div_iff₀ ha).mpr (show -T*a ≤ s by linarith [h.1])],
      add_lt_of_neg_right _ (div_neg_of_neg_of_pos h.2 ha)⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro U ho X Y hx hy
    have hu : ContDiff ℝ ∞ u := contDiff_const.add (contDiff_id.div_const _)
    have htime : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ u D := hu.contMDiff.contMDiffOn
    have hid : ContMDiffOn M.model M.model ∞ id U := contMDiffOn_id
    exact ((contDiff_const (c := a)).mul (contDiff_id (E := ℝ) (𝕜 := ℝ))).contMDiff.comp_contMDiffOn
      ((hf.1 U ho X Y hx hy).comp (htime.prodMap hid) (fun _ hz => ⟨hm hz.1,hz.2⟩))
  · intro s hs x v w
    have du : HasDerivAt u (1/a) s := ((hasDerivAt_id' s).div_const a).const_add T
    have dh := ((hf.2 _ (hm hs) x v w).comp s du.hasDerivWithinAt hm).const_mul a
    unfold zoom
    rw [ricciScale]
    convert dh using 1
    · rfl
    dsimp [u]
    field_simp
  · intro s hs x
    unfold zoom
    rw [normScale]
    refine (div_le_div_of_nonneg_right (hb _ (hm hs) x) ha.le).trans ?_
    rw [div_div, show (T-u s)*a = -s by dsimp [u]; field_simp; ring]

lemma eventualDomain (ht : 0 < T) {L : ℕ → ℝ} (hl : Tendsto L atTop atTop) (s : ℝ) :
    ∀ᶠ i in atTop, -L i*T ≤ s := by
  filter_upwards [hl.eventually (eventually_ge_atTop (-s/T))] with i hi
  linarith [(div_le_iff₀ ht).mp hi]

theorem shrinkingLimit : Statement := by
  intro M g T p hg hp L hpos hl
  obtain ⟨B,hB⟩ := entropyBound hg
  obtain ⟨hm,hconn,ht,hflow,C,hC⟩ := hg
  have hg : ClosedTypeI g T := ⟨hm,hconn,ht,hflow,C,hC⟩
  let A := fun i => zoom g T (hpos i)
  let J := fun i => Ico (-L i*T) 0
  have sc : ∀ i s, Scaled (g (T+s/L i)) (A i s) (L i) := fun _ _ _ _ _ => rfl
  have bounds (i : ℕ) : ∀ s ∈ J i, ∀ x, rmNorm (A i s) x ≤ C / (-s) :=
    (zoomFlow (hpos i) hflow hC (D := J i) Subset.rfl).2
  obtain ⟨r,hr,chooseR⟩ := PointedFlows.closedCompactness M.dim C
  obtain ⟨κ,ρ,_,_,compact⟩ := chooseR r B hr le_rfl
  let V := fun i => (KernelCompact.volumes hm (A i)).some (-1)
  obtain ⟨W⟩ := KernelCompact.volumes hm g
  have ref : ∀ᶠ i in atTop, (∀ x, rmNorm (A i (-1)) x ≤ C) ∧
      B ≤ mu (A i (-1)) (V i) (r^2) := by
    have tm := ReducedLimit.time_limit hpos hl T (s := -1) (by norm_num)
    filter_upwards [eventualDomain ht hl (-1), hl.eventually (eventually_gt_atTop (r^2)),
      (tendsto_nhdsWithin_iff.mp tm).1.eventually (Ioi_mem_nhds (show T/2 < T by linarith))]
      with i hd hi hti
    refine ⟨fun x => ?_,?_⟩
    · simpa using bounds i (-1) ⟨hd,by norm_num⟩ x
    let t := T + (-1)/L i
    have hit : t ∈ Ico (T/2) T :=
      ⟨le_of_lt hti,add_lt_of_neg_right _ (div_neg_of_neg_of_pos (by norm_num) (hpos i))⟩
    have hi' := hpos i
    have hr' : r / Real.sqrt (L i) ∈ Ioo 0 1 :=
      ⟨by positivity, (div_lt_one (by positivity)).mpr (by
        nlinarith [Real.sq_sqrt hi'.le, Real.sqrt_nonneg (L i)])⟩
    have h := hB t hit (W t) _ hr'
    rw [mu_scale hm (W t) (V i) hi' (sc i (-1)) (pow_pos hr'.1 2),
      div_pow,Real.sq_sqrt hi'.le,mul_div_cancel₀ _ hi'.ne'] at h
    exact h
  have data := compact (fun _ => M) (fun _ => p) J A (-1) (Iio 0) V
    (convex_Iio _) (by norm_num) (fun _ => ⟨rfl,hm,hconn⟩) ref
  obtain ⟨φ,N,q,h,hφ,dim,kind,conn,hf,cm,E,along⟩ := (data (by
    intro D hd _ hmem sub
    obtain ⟨a,ha,hmin⟩ := hd.exists_isMinOn ⟨_,hmem⟩ continuous_id.continuousOn
    obtain ⟨b,hb,hmax⟩ := hd.exists_isMaxOn ⟨_,hmem⟩ continuous_id.continuousOn
    have neg : b < 0 := sub hb
    refine ⟨a-1,1,|C|/(-b),one_pos,fun t ht' => by
      simpa using (show a ≤ t from hmin ht'),?_⟩
    filter_upwards [eventualDomain ht hl (a-1)] with i hi
    have inc : Icc (a-1) b ⊆ J i :=
      fun _ hs => ⟨hi.trans hs.1,lt_of_le_of_lt hs.2 neg⟩
    refine ⟨Icc (a-1) b,convex_Icc _ _,left_mem_Icc.mpr (by
      linarith [show a ≤ b from hmin hb]),fun t ht' =>
        ⟨by linarith [show a ≤ t from hmin ht'],hmax ht'⟩,inc,
      (zoomFlow (hpos i) hflow hC inc).1,?_⟩
    intro s hs x
    exact (bounds i s (inc hs) x).trans (div_le_div₀ (abs_nonneg _) (le_abs_self _)
      (neg_pos.mpr neg) (neg_le_neg hs.2)))).2.2
  letI := Support.SpacetimeExtraction.boundaryless kind
  have bd : N.model.boundary N = ∅ := ModelWithCorners.Boundaryless.boundary_eq_empty
  have htend := hl.comp hφ.tendsto_atTop
  have nf := D04A07.nonflat M N g T p hg hp (L ∘ φ) (A ∘ φ) htend
    (fun i => hpos (φ i)) (fun i s _ => sc (φ i) s) q h bd hf cm (intervals along)
    ⟨B,1,one_pos,hB⟩
  obtain ⟨l,hl'⟩ := Terminal.exists_singular hm ht hflow hC p
  obtain ⟨_,u,f,_,_,ident,V₀,W₀,U,est,m,hmass,_,mass⟩ :=
    ReducedLimit.extraction M g T hg p l hl' (L ∘ φ) (fun i => hpos (φ i)) htend
      (A ∘ φ) (fun i s _ => sc (φ i) s) N q h conn bd hf cm E along
  have strip : ∀ a b : ℝ, a < b → b < 0 →
      ∃ K : ℝ, ∀ t ∈ Icc a b, ∀ x, rmNorm (h t) x ≤ K := by
    intro a b _ hb
    refine ⟨|C| / (-b),?_⟩
    intro t ht' x
    have neg := lt_of_le_of_lt ht'.2 hb
    apply le_of_tendsto (Curvature.normAlong kind (along.2.1 t neg) x)
    filter_upwards [eventualDomain ht htend t] with i hi
    exact (bounds (φ i) t ⟨hi,neg⟩ _).trans (div_le_div₀ (abs_nonneg _) (le_abs_self _)
      (neg_pos.mpr hb) (neg_le_neg ht'.2))
  obtain ⟨_,_,smooth,_,eqn,canon⟩ := ReducedRigidity.rigidity N q h f conn bd hf cm strip ident U
    (by
      intro I hk hi
      obtain ⟨d,c,hd,hc,gauss,_⟩ := est I hk hi
      exact ⟨d,c,hd,hc,gauss⟩)
    ⟨m,hmass,fun s hs => (mass s hs).1⟩
  exact ⟨A,φ,N,q,h,f,fun i s _ => sc i s,hφ,dim,bd,conn,hf,⟨cm,E,along⟩,nf,smooth,eqn,canon⟩

end IndexGeometry.GEO12.D0404
