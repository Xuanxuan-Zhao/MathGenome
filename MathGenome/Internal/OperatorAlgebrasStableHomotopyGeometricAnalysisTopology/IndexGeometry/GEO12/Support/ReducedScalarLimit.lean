import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ReducedScalarLimit
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.OrdinaryChartCalculus
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.RicciBounds

noncomputable section
open scoped Manifold Topology ENNReal
open MeasureTheory Filter Set
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
open IndexGeometry.GEO12.ReducedLength IndexGeometry.GEO12.Pointed
namespace IndexGeometry.GEO12.ReducedScalarLimit
open scoped ContDiff
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {α : Type} {L : Filter α} {u : α → ℕ}

lemma jets {D : Set X} {F : ℕ → X → ℝ} {f : X → ℝ}
    (ho : IsOpen D) (hs : smoothLimitOn D F f)
    {x : X} (hx : x ∈ D) {y : α → X} (hu : Tendsto u L atTop)
    (hy : Tendsto y L (𝓝 x)) (m : ℕ) (v : Fin m → X) :
    Tendsto (fun z => iteratedFDerivWithin ℝ m (F (u z)) D (y z) v) L
      (𝓝 (iteratedFDerivWithin ℝ m f D x v)) ∧
    ∀ᶠ z in L, DifferentiableAt ℝ (F (u z)) (y z) := by
  obtain ⟨K,hK,hi,hsub⟩ := exists_compact_subset ho hx
  have hk := mem_interior_iff_mem_nhds.mp hi
  obtain ⟨hd,ht⟩ := hs.2 K hK hsub
  constructor
  · have H : TendstoUniformlyOn (fun z => iteratedFDerivWithin ℝ m (F (u z)) D)
        (iteratedFDerivWithin ℝ m f D) L K :=
      fun s h => hu.eventually (ht m s h)
    have hc := (hs.1.continuousOn_iteratedFDerivWithin (m := m) (by simp)
      ho.uniqueDiffOn).mono hsub x (interior_subset hi)
    have H' := H.tendsto_comp hc (g := y) (by rwa [nhdsWithin_eq_nhds.mpr hk])
    exact H'.eval tendsto_const_nhds
  · filter_upwards [hu.eventually hd,hy.eventually hk] with z hz h
    exact ((hz _ h).contDiffAt (ho.mem_nhds (hsub h))).differentiableAt (by simp)

omit [FiniteDimensional ℝ X] in
lemma timeJet {D : Set (X × ℝ)} (ho : IsOpen D) {x : X × ℝ} (hx : x ∈ D)
    {f : X × ℝ → ℝ} (hd : DifferentiableAt ℝ f x)
    {r : ℝ} (hr : HasDerivAt (fun t => f (x.1,t)) r x.2) :
    iteratedFDerivWithin ℝ 1 f D x (fun _ => (0,1)) = r := by
  rw [iteratedFDerivWithin_one_apply (ho.uniqueDiffOn x hx),
    fderivWithin_of_mem_nhds (ho.mem_nhds hx)]
  exact (hd.hasFDerivAt.comp_hasDerivAt x.2
    ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2))).unique hr

variable {M N : Manifold}
lemma scaledTrace {n : ℕ} (hn : n = M.dim) (g : RiemannianMetric M) (x : M)
    (V : Fin n → Tangent M x) {r : ℝ} (hr : 0 < r)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (ha : ∀ i j, A i j = r * g.g x (V i) (V j)) (hu : A.det ≠ 0) :
    scalar g x / r = ∑ i, ∑ j, A⁻¹ i j * ricci g x (V i) (V j) := by
  subst n
  let B := RicciBounds.matAt (g.g x) V
  have e : A = r • B := Matrix.ext ha
  rw [e, Matrix.det_smul] at hu
  have hb := right_ne_zero_of_mul hu
  have hi : A⁻¹ = r⁻¹ • B⁻¹ := by
    rw [e]
    exact B.inv_smul' (Units.mk0 r hr.ne') (isUnit_iff_ne_zero.mpr hb)
  have ht : scalar g x = ∑ i, ∑ j, B⁻¹ i j * ricci g x (V i) (V j) :=
    RicciBounds.trace_matAt g x (TensorCalculus.ricciForm g x) V hb
  rw [hi,ht]
  simp only [Finset.sum_div, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring


lemma rescaleDerivative {g : ℝ → RiemannianMetric M} {T r s : ℝ}
    (hg : IsFlow g (Ico 0 T)) (hr : 0 < r) (hs : s ∈ Ioo (-r*T) 0)
    {k : ℝ → RiemannianMetric M}
    (hk : ∀ t ∈ Ico (-r*T) 0, ∀ x v w, (k t).g x v w = r * (g (T+t/r)).g x v w)
    (x : M) (v w : Tangent M x) :
    HasDerivAt (fun t => (k t).g x v w) (-2 * ricci (g (T+s/r)) x v w) s := by
  have ht : T+s/r ∈ Ioo 0 T := by
    have h₁ := (lt_div_iff₀ hr).mpr (show -T*r < s by linarith [hs.1])
    exact ⟨by linarith,add_lt_of_neg_right _ (div_neg_of_neg_of_pos hs.2 hr)⟩
  have hd := (hg.2 _ (Ioo_subset_Ico_self ht) x v w).hasDerivAt (Ico_mem_nhds ht.1 ht.2)
  have htime := ((hasDerivAt_id' s).div_const r).const_add T
  have H := (hd.comp s htime).const_mul r
  rw [show r * (-2 * ricci (g (T+s/r)) x v w * (1/r)) =
      -2 * ricci (g (T+s/r)) x v w by field_simp] at H
  exact H.congr_of_eventuallyEq (eventually_of_mem (Ico_mem_nhds hs.1 hs.2)
    fun t h => hk t h x v w)

lemma targetOpen (hb : N.model.boundary N = ∅) (a : N) :
    IsOpen (extChartAt N.model a).target := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  let e := extChartAt N.model a
  have hi : N.model.IsInteriorPoint (e.symm y) := by
    apply (N.model.isInteriorPoint_or_isBoundaryPoint _).resolve_right
    change e.symm y ∉ N.model.boundary N
    simp [hb]
  have ht : e (e.symm y) ∈ interior e.target :=
    (N.model.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas _ a) (by simpa only [e, extChartAt_source] using e.map_target hy)).mp hi
  rw [e.right_inv hy] at ht
  exact mem_interior_iff_mem_nhds.mp ht

lemma contraction {n : ℕ} {A R : α → Matrix (Fin n) (Fin n) ℝ}
    {B S : Matrix (Fin n) (Fin n) ℝ}
    (ha : ∀ i j, Tendsto (fun z => A z i j) L (𝓝 (B i j)))
    (hr : ∀ i j, Tendsto (fun z => R z i j) L (𝓝 (S i j))) (hb : B.det ≠ 0) :
    (∀ᶠ z in L, (A z).det ≠ 0) ∧
    Tendsto (fun z => ∑ i, ∑ j, (A z)⁻¹ i j * R z i j) L
      (𝓝 (∑ i, ∑ j, B⁻¹ i j * S i j)) := by
  have h : Tendsto A L (𝓝 B) := tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (ha i)
  have hd : Continuous (fun m : Matrix (Fin n) (Fin n) ℝ => m.det) := continuous_id.matrix_det
  have hi : Tendsto (fun z => (A z)⁻¹) L (𝓝 B⁻¹) := by
    apply (continuousAt_matrix_inv B ?_).tendsto.comp h
    simpa only [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
      using continuousAt_inv₀ hb
  refine ⟨((hd.tendsto B).comp h).eventually (eventually_ne_nhds hb),?_⟩
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hi i) j).mul (hr i j)

variable {g : ℝ → RiemannianMetric M} {T : ℝ} {r : ℕ → ℝ}
  {k : ℕ → ℝ → RiemannianMetric M} {h : ℝ → RiemannianMetric N}
  {p : M} {q : N} {E : Comparison (A := fun _ => M) q (fun _ => p)}

lemma chartLimit (hg : IsFlow g (Ico 0 T)) (hr : ∀ j, 0 < r j)
    (hk : ∀ j, ∀ s ∈ Ico (-r j * T) 0, ∀ x v w,
      (k j s).g x v w = r j * (g (T+s/r j)).g x v w)
    (hb : N.model.boundary N = ∅) (hh : IsFlow h (Iio 0))
    (hf : flowAlong E (fun j => Ico (-r j * T) 0) k (Iio 0) h)
    (a : N) {w : Model N × ℝ}
    (hw : w ∈ (extChartAt N.model a).target ×ˢ Iio (0 : ℝ))
    {y : α → Model N × ℝ} (hu : Tendsto u L atTop) (hy : Tendsto y L (𝓝 w)) :
    Tendsto (fun z => scalar (g (T+(y z).2/r (u z)))
      (E.map (u z) ((extChartAt N.model a).symm (y z).1)) / r (u z)) L
      (𝓝 (scalar (h w.2) ((extChartAt N.model a).symm w.1))) := by
  let e := extChartAt N.model a
  let D := e.target ×ˢ Iio (0 : ℝ)
  have ho : IsOpen D := (targetOpen hb a).prod isOpen_Iio
  have hs : w.2 < 0 := hw.2
  have hI : (Iio (0:ℝ)).Nontrivial := ⟨-1,by norm_num,-2,by norm_num,by norm_num⟩
  have ht : ∀ᶠ z in L, (y z).2 ∈ Ioo (-r (u z)*T) 0 := by
    have hd := hf.1 {w.2-1} isCompact_singleton (singleton_subset_iff.mpr
      (show w.2-1 ∈ Iio (0:ℝ) from by change w.2-1 < 0; linarith))
    filter_upwards [hu.eventually hd,hy.snd_nhds.eventually (Ioo_mem_nhds
      (show w.2-1 < w.2 by linarith) hs)] with z hz hz'
    exact ⟨lt_of_le_of_lt (hz (mem_singleton _)).1 hz'.1,hz'.2⟩
  let x := e.symm w.1
  let V := chartFrame a x
  let m := fun z => E.map (u z) (e.symm (y z).1)
  let W := fun z i => mfderiv N.model M.model (E.map (u z)) (e.symm (y z).1)
    (chartFrame a (e.symm (y z).1) i)
  let F := fun i j n (v : Model N × ℝ) => pulledCoefficient (E.map n) (k n v.2) a i j v.1
  let f := fun i j (v : Model N × ℝ) => coefficient (h v.2) a i j v.1
  let A := fun z => Matrix.of fun i j => F i j (u z) (y z)
  let B := Matrix.of fun i j => f i j w
  let R := fun z => Matrix.of fun i j =>
    ricci (g (T+(y z).2/r (u z))) (m z) (W z i) (W z j)
  let S := Matrix.of fun i j => ricci (h w.2) x (V i) (V j)
  have sm : ∀ i j, smoothLimitOn D (F i j) (f i j) := hf.2.2 hI a
  have hA (i j) : Tendsto (fun z => A z i j) L (𝓝 (B i j)) := by
    simpa only [A,B,Matrix.of_apply,iteratedFDerivWithin_zero_apply] using
      (jets ho (sm i j) hw hu hy 0 0).1
  have hR (i j) : Tendsto (fun z => R z i j) L (𝓝 (S i j)) := by
    obtain ⟨H,hd⟩ := jets ho (sm i j) hw hu hy 1 (fun _ => (0,1))
    have Hf : DifferentiableAt ℝ (f i j) w :=
      ((sm i j).1.contDiffAt (ho.mem_nhds hw)).differentiableAt (by simp)
    have Hl : HasDerivAt (fun t => f i j (w.1,t)) (-2*S i j) w.2 :=
      (hh.2 _ hw.2 x (V i) (V j)).hasDerivAt (gt_mem_nhds hs)
    rw [timeJet ho hw Hf Hl] at H
    have H' := H.div_const (-2)
    rw [mul_comm (-2 : ℝ),mul_div_cancel_right₀ _ (by norm_num : (-2:ℝ) ≠ 0)] at H'
    apply H'.congr'
    filter_upwards [hd,ht,hy.eventually (ho.mem_nhds hw)] with z hz hz' hyz
    have Hl' : HasDerivAt (fun t => F i j (u z) ((y z).1,t)) (-2*R z i j) (y z).2 :=
      rescaleDerivative hg (hr _) hz' (hk _) (m z) (W z i) (W z j)
    rw [timeJet ho hyz hz Hl']
    ring
  have hB : B.det ≠ 0 := (OrdinaryChartCalculus.positive (h w.2) (e.map_target hw.1)).det_pos.ne'
  obtain ⟨hn,H⟩ := contraction (A := A) (R := R) (B := B) (S := S) hA hR hB
  have eq := scaledTrace rfl (h w.2) x V zero_lt_one B (fun i j => (one_mul _).symm) hB
  rw [div_one] at eq
  rw [eq]
  apply H.congr'
  filter_upwards [hn,ht,hu.eventually E.pointedEmbedding] with z hz hz' he
  exact (scaledTrace he.1 _ (m z) (W z) (hr _) (A z)
    (fun i j => hk _ _ (Ioo_subset_Ico_self hz') _ _ _) hz).symm

lemma localOfJoint {Y : Type} [TopologicalSpace Y] {U : Set Y}
    {F : ℕ → Y → ℝ} {f : Y → ℝ}
    (joint : ∀ a ∈ U, Tendsto (fun z : ℕ × Y => F z.1 z.2)
      (atTop ×ˢ 𝓝 a) (𝓝 (f a))) :
    TendstoLocallyUniformlyOn F f atTop U ∧ ContinuousOn f U := by
  have pt (a) (ha : a ∈ U) : Tendsto (fun n => F n a) atTop (𝓝 (f a)) :=
    (joint a ha).comp (tendsto_id.prodMk tendsto_const_nhds)
  have hc : ContinuousOn f U := by
    intro a ha
    apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨A,hA,B,hB,h⟩ := eventually_prod_iff.mp
      (Metric.tendsto_nhds.mp (joint a ha) (ε/2) (by positivity))
    filter_upwards [mem_nhdsWithin_of_mem_nhds hB,self_mem_nhdsWithin] with y hy hy'
    refine lt_of_le_of_lt (b := ε/2) ?_ (half_lt_self he)
    apply le_of_tendsto ((pt y hy').dist (tendsto_const_nhds (x := f a)))
    exact hA.mono fun i hi => (h hi hy).le
  refine ⟨tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr ?_,hc⟩
  intro a ha
  exact (((hc a ha).tendsto.comp tendsto_snd).prodMk_nhds
    ((joint a ha).mono_left (prod_mono le_rfl nhdsWithin_le_nhds))).mono_right
      (nhds_le_uniformity _)

theorem convergence : Specs.IndexGeometry.GEO12.ReducedScalarLimit.convergence := by
  intro M g T hg p l _ r hr _ k hk N q h _ hb hh _ E hf
  apply localOfJoint
  rintro ⟨s,a⟩ ⟨hs,_⟩
  let e := extChartAt N.model a
  let L := (atTop : Filter ℕ) ×ˢ 𝓝 (s,a)
  let y := fun z : ℕ × ℝ × N => (e z.2.2,z.2.1)
  have ha : a ∈ e.source := mem_extChartAt_source a
  have hc : ContinuousAt e a :=
    (continuousOn_extChartAt a).continuousAt ((isOpen_extChartAt_source a).mem_nhds ha)
  have hy : Tendsto y L (𝓝 (e a,s)) :=
    (hc.tendsto.comp tendsto_snd.snd_nhds).prodMk_nhds tendsto_snd.fst_nhds
  have hw : (e a,s) ∈ e.target ×ˢ Iio (0 : ℝ) := ⟨e.map_source ha,hs⟩
  have H := chartLimit hg.2.2.2.1 hr hk hb hh hf a hw tendsto_fst hy
  simp only [y,show (extChartAt N.model a).symm (e a) = a from e.left_inv ha] at H
  apply H.congr'
  have hp : Tendsto (fun z : ℕ × ℝ × N => z.2.2) L (𝓝 a) := tendsto_snd.snd_nhds
  filter_upwards [hp.eventually ((isOpen_extChartAt_source a).mem_nhds ha)] with z hz
  rw [show (extChartAt N.model a).symm (e z.2.2) = z.2.2 from e.left_inv hz]

end IndexGeometry.GEO12.ReducedScalarLimit
