import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.GraphBoundaryApprox
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.GraphStripTransfer
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.GraphLocalReduction
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.NormalSymbol
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.GraphSmoothing
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.GraphTrace

noncomputable section
open MeasureTheory TopologicalSpace Set
open scoped ContDiff Topology ComplexConjugate
namespace FourVolumes.AN05.D01_GRAPH.BoundaryChart
open NormalSymbol Tangential GraphSmoothing GraphStripTransfer

variable {n m l q : ℕ} {a : ℝ} {O V K : Set (FaceSpace n)}
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

def classical (L : System n E F) (u : Flat n → E) (p : Flat n) : F :=
  L.A p (fderiv ℝ u p (0,1)) +
    (∑ i, L.B i p (fderiv ℝ u p (axis i,0))) + L.C p (u p)

lemma classical_post (L : System n E F) (u : Flat n → E) (p : Flat n)
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (D : Flat n → F →L[ℂ] H) (M : E →L[ℂ] H) (h : M = (D p).comp (L.A p)) :
    classical (L.post D M) u p = D p (classical L u p) := by
  simp only [classical, System.post, h, map_add, map_sum, ContinuousLinearMap.comp_apply]

lemma pack_id (e : E ≃L[ℂ] Fiber m) :
    pack e e (ContinuousLinearMap.id ℂ E) = ContinuousLinearMap.id ℝ _ := by
  apply ContinuousLinearMap.ext
  intro x
  exact e.apply_symm_apply x

lemma pack_zero (e : E ≃L[ℂ] Fiber m) (f : F ≃L[ℂ] Fiber l) :
    pack e f 0 = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  exact map_zero f

lemma post_regular {S T : Set (Flat n)} (ho : IsOpen T) (hs : S ⊆ T)
    {L : System n E F} (hb : ∀ i, ContDiffOn ℝ ∞ (L.B i) T) (hc : ContinuousOn L.C S)
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {D : Flat n → F →L[ℂ] H} (hd : ContDiffOn ℝ ∞ D T) (M : E →L[ℂ] H) :
    (∀ i, ∀ p ∈ S, ContDiffAt ℝ ∞ ((L.post D M).B i) p) ∧
    ContinuousOn (L.post D M).C S := by
  refine ⟨fun i p hp => (smoothComp hd (hb i)).contDiffAt (ho.mem_nhds (hs hp)), ?_⟩
  exact (hd.continuousOn.mono hs).clm_comp hc

set_option maxHeartbeats 800000 in

/-- Choose both strip operators once for the whole patch. Their classical
outputs recover the unsplit expression on the smaller cylinder. -/
theorem split_transfer (transfer : GraphStripTransfer.Expected.weak_to_strip)
    (e : E ≃L[ℂ] Fiber m) (f : F ≃L[ℂ] Fiber l)
    (L : System n E F) (D : Flat n → F →L[ℂ] E)
    (ha : 0 < a) (ho : IsOpen O) (hob : Bornology.IsBounded O)
    (hk : IsCompact K) (hkv : K ⊆ V) (hv : IsOpen V) (hvo : closure V ⊆ O)
    {T : Set (Flat n)} (ht : IsOpen T) (hst : closure (O ×ˢ Ioo (-a) 0) ⊆ T)
    (hA : ContDiffOn ℝ ∞ L.A T) (hB : ∀ i, ContDiffOn ℝ ∞ (L.B i) T)
    (hC : ContinuousOn L.C (closure (O ×ˢ Ioo (-a) 0)))
    (hD : ContDiffOn ℝ ∞ D T) (hinv : ∀ x ∈ T, Function.LeftInverse (D x) (L.A x)) :
    let U := O ×ˢ Ioo (-a) 0
    ∃ (B : Tang n → Coeff (n*2-1) m m) (G : Tang n → Coeff (n*2-1) m l)
      (c : Coeff (n*2-1) m m) (d : Coeff (n*2-1) m l),
      (∀ i, SmoothNear a K (B i)) ∧ (∀ i, SmoothNear a K (G i)) ∧
      BoundedZero a c ∧ BoundedZero a d ∧
      (∀ u : Flat n → E, ∀ p ∈ V ×ˢ Ioo (-a) 0, DifferentiableAt ℝ u p →
        L.A p (e.symm (applySystem (.id ℝ _) B c (e ∘ u) p)) +
          f.symm (applySystem 0 G d (e ∘ u) p) = classical L u p) ∧
      ∀ v : Flat n → E, MemLp v 2 (volume.restrict U) →
        (∀ᵐ p ∂volume.restrict U, p.1 ∉ K → v p = 0) → L.L2 U v →
        (∃ w, Graph a (.id ℝ _) B c (U.indicator (e ∘ v)) w) ∧
        (∃ y, Graph a 0 G d (U.indicator (e ∘ v)) y) := by
  intro U
  have ou : IsOpen U := ho.prod isOpen_Ioo
  have ku : IsCompact (closure U) := (hob.prod (Metric.isBounded_Ioo (-a) 0)).isCompact_closure
  have ut : U ⊆ T := subset_closure.trans hst
  have hP : ContDiffOn ℝ ∞ (complement L D) T :=
    contDiffOn_const.sub (smoothComp hA hD)
  obtain ⟨hb,hc⟩ := post_regular ht hst hB hC hD (.id ℂ _)
  obtain ⟨hg,hd⟩ := post_regular ht hst hB hC hP 0
  obtain ⟨B,c,breg,creg,_,bcl,bwk⟩ := transfer e e (L.post D (.id ℂ _))
    (.id ℂ _) ha ho hob hk hkv hv hvo (by intros; rfl) hb hc
  obtain ⟨G,d,greg,dreg,_,gcl,gwk⟩ := transfer e f (L.post (complement L D) 0)
    0 ha ho hob hk hkv hv hvo (by intros; rfl) hg hd
  rw [pack_id] at bcl bwk
  rw [pack_zero] at gcl gwk
  refine ⟨B,G,c,d,breg,greg,creg,dreg,?_,?_⟩
  · intro u p hp hu
    have hi := hinv p (ut ⟨hvo (subset_closure hp.1),hp.2⟩)
    have h1 : ContinuousLinearMap.id ℂ E = (D p).comp (L.A p) :=
      ContinuousLinearMap.ext (fun v => (hi v).symm)
    have h0 : (0 : E →L[ℂ] F) = (complement L D p).comp (L.A p) := by
      apply ContinuousLinearMap.ext
      intro v
      change 0 = L.A p v - L.A p (D p (L.A p v))
      rw [hi v, sub_self]
    rw [bcl u p hp hu, gcl u p hp hu, e.symm_apply_apply, f.symm_apply_apply]
    change L.A p (classical (L.post D (.id ℂ _)) u p) +
      classical (L.post (complement L D) 0) u p = _
    rw [classical_post L u p D _ h1, classical_post L u p _ _ h0]
    simp [complement]
  · intro v hm hs hw
    obtain ⟨⟨w,mw,ww⟩,⟨y,my,wy⟩⟩ :=
      (split_of_leftInverse L D ou ku (hA.mono hst) (hD.mono hst)
        (fun i => (hB i).mono ut) (fun x hx => hinv x (ut hx)) v hm).mp hw
    exact ⟨bwk v w hm mw hs ww, gwk v y hm my hs wy⟩

variable {Ω : Opens (Cn n)} {φ : Cn n → ℝ}
  {h : OpenPartialHomeomorph (Cn n) (Flat n)}
  {frame : Flat n → Fin n → Cn n} {k : Fin n}

lemma weight_mono {S T : Set (Cn n)} (hst : S ⊆ T) :
    weightedMeasure S φ ≤ weightedMeasure T φ := by
  apply Measure.le_iff.mpr
  intro s hs
  unfold weightedMeasure
  rw [withDensity_apply _ hs, withDensity_apply _ hs]
  exact lintegral_mono' (Measure.restrict_mono le_rfl (Measure.restrict_mono hst le_rfl)) le_rfl

/-- Pull the two actual graph images back together. The input field v in
frame coordinates need only represent the localized member on this chart. -/
theorem transport_graph (gi : D01_GRAPH.Expected.graph_interior)
    (ir : D01_GRAPH.Expected.interior_restrict)
    (hΩ : SmoothBoundedDomain (Ω : Set (Cn n))) (hφ : UpToClosure 2 Ω φ)
    (hh : GraphTrace.Adapted Ω h frame k)
    {U : Set (Flat n)} (ho : IsOpen U) (hc : IsCompact (closure U))
    (ht : closure U ⊆ h.target) (hn : ∀ x ∈ U, x.2 < 0)
    (L : System n (AntiFiber n (q+1)) (Output n))
    (tr : ∀ (v : Flat n → AntiFiber n (q+1)) (w : Cn n → Output n),
      MemLp v 2 (volume.restrict U) → MemLp w 2 (weightedMeasure (h.symm '' U) φ) →
      (Interior (h.symm '' U) φ (fun z => inFrame (frame (h z)) (v (h z))) w ↔
        L.Weak U v (w ∘ h.symm)))
    (u : WeightedL2 Ω φ (q+1)) (hu : u ∈ (hilbertDelBarAdjoint Ω φ q).domain)
    (hs : u ∈ (maximalDelBar Ω φ (q+1)).domain)
    (v : Flat n → AntiFiber n (q+1)) (hv : MemLp v 2 (volume.restrict U))
    (he : ∀ x ∈ U, inFrame (frame x) (v x) = u (h.symm x)) : L.L2 U v := by
  let b := hilbertDelBarAdjoint Ω φ q ⟨u,hu⟩
  let c := maximalDelBar Ω φ (q+1) ⟨u,hs⟩
  have hw : MemLp (graphOutput b c) 2 (weightedMeasure Ω φ) :=
    memLp_prod_iff.mpr ⟨MemLp.of_eval fun I => MemLp.of_eval fun J =>
      (antiCoord q I J).comp_memLp b, MemLp.of_eval fun I => MemLp.of_eval fun J =>
      (antiCoord (q+2) I J).comp_memLp c⟩
  have sub : h.symm '' U ⊆ (Ω : Set (Cn n)) := by
    rintro _ ⟨x,hx,rfl⟩
    have hx' := ht (subset_closure hx)
    apply (hh.2.2.1 _ (h.map_target hx')).mpr
    rw [h.right_inv hx']
    exact hn x hx
  refine ⟨_, GraphTrace.memLp_chart hΩ hφ hh hw ho.measurableSet hc subset_closure ht hn,
    (tr v _ hv (hw.mono_measure (weight_mono sub))).mp ?_⟩
  apply ir (gi hΩ hφ u hu hs) sub
  rintro _ ⟨x,hx,rfl⟩
  simp only [h.right_inv (ht (subset_closure hx)), he x hx]

set_option maxHeartbeats 800000 in
/-- On any relatively compact lower half-chart the transport and inverse
symbol can be chosen independently of the graph member. -/
theorem graph_system (gi : D01_GRAPH.Expected.graph_interior)
    (ir : D01_GRAPH.Expected.interior_restrict)
    (hq : q+1 ≤ n) (hΩ : SmoothBoundedDomain (Ω : Set (Cn n))) (hφ : UpToClosure 2 Ω φ)
    (hh : GraphTrace.Adapted Ω h frame k)
    {U : Set (Flat n)} (ho : IsOpen U) (hc : IsCompact (closure U))
    (ht : closure U ⊆ h.target) (hn : ∀ x ∈ U, x.2 < 0) :
    ∃ (L : System n (AntiFiber n (q+1)) (Output n))
      (D : Flat n → Output n →L[ℂ] AntiFiber n (q+1)),
      ContDiffOn ℝ ∞ L.A h.target ∧ (∀ i, ContDiffOn ℝ ∞ (L.B i) h.target) ∧
      ContinuousOn L.C (closure U) ∧ ContDiffOn ℝ ∞ D h.target ∧
      (∀ x ∈ h.target, Function.LeftInverse (D x) (L.A x)) ∧
      (∀ Q : Set (Flat n), IsOpen Q → Q ⊆ U →
        ∀ (v : Flat n → AntiFiber n (q+1)) (w : Cn n → Output n),
        MemLp v 2 (volume.restrict Q) → MemLp w 2 (weightedMeasure (h.symm '' Q) φ) →
        (Interior (h.symm '' Q) φ (fun z => inFrame (frame (h z)) (v (h z))) w ↔
          L.Weak Q v (w ∘ h.symm))) ∧
      ∀ u : WeightedL2 Ω φ (q+1), u ∈ (hilbertDelBarAdjoint Ω φ q).domain →
        u ∈ (maximalDelBar Ω φ (q+1)).domain →
        ∀ v : Flat n → AntiFiber n (q+1), MemLp v 2 (volume.restrict U) →
        (∀ x ∈ U, inFrame (frame x) (v x) = u (h.symm x)) → L.L2 U v := by
  obtain ⟨L,hA,hB,symb,transport⟩ := chartTransport Ω φ hq hΩ hφ h frame
    hh.1 hh.2.1 hh.2.2.1 hh.2.2.2.1 (fun x hx => (hh.2.2.2.2 x hx).2.2)
  have inj : ∀ x ∈ h.target, Function.Injective (L.A x) := by
    intro x hx v w eq
    have hx' := hh.2.2.2.2 x hx
    rw [symb x hx v,symb x hx w] at eq
    exact frameInjective frameKernel (frame x) hx'.2.2 ((injection _ hx'.1).2 eq)
  obtain ⟨D,hd,hi⟩ := normalInverse _ hA inj
  have tr := transport U ho hc ht
  dsimp only at tr
  rw [inter_eq_self_of_subset_left (show U ⊆ {x : Flat n | x.2 < 0} from fun x hx => hn x hx)] at tr
  refine ⟨L,D,hA,hB,tr.1,hd,hi,?_,transport_graph gi ir hΩ hφ hh ho hc ht hn L tr.2.2⟩
  intro Q hQ hqu
  have sub := closure_mono hqu
  have tq := transport Q hQ (hc.of_isClosed_subset isClosed_closure sub) (sub.trans ht)
  dsimp only at tq
  rw [inter_eq_self_of_subset_left
    (show Q ⊆ {x : Flat n | x.2 < 0} from fun x hx => hn x (hqu hx))] at tq
  exact tq.2.2

open Metric in
/-- Four concentric radii leave room for a trace test cutoff, for
smoothing, and for extending the coefficients past the lateral edge. -/
theorem cylinders {T : Set (Flat n)} (ho : IsOpen T) (h0 : (0 : Flat n) ∈ T) :
    ∃ b a : ℝ, 0 < b ∧ b < a ∧
      ∃ K R V O : Set (FaceSpace n),
        IsCompact K ∧ IsCompact R ∧ K ⊆ interior R ∧ R ⊆ V ∧ IsOpen V ∧
        closure V ⊆ O ∧ IsOpen O ∧ Bornology.IsBounded O ∧
        closure O ×ˢ Icc (-a) a ⊆ T ∧
        ball (0 : Flat n) b ∩ {x | x.2 < 0} ⊆ K ×ˢ Icc (-b) 0 := by
  obtain ⟨a,ha,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds h0)
  refine ⟨a/4,a,by linarith,by linarith,closedBall 0 (a/4),closedBall 0 (a/2),
    ball 0 (3*a/4),ball 0 a,isCompact_closedBall _ _,isCompact_closedBall _ _,
    ?_,closedBall_subset_ball (by linarith),isOpen_ball,
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith)),
    isOpen_ball,isBounded_ball,?_,?_⟩
  · exact (closedBall_subset_ball (by linarith : a/4 < a/2)).trans
      (interior_maximal ball_subset_closedBall isOpen_ball)
  · rintro ⟨x,t⟩ ⟨hx,ht⟩
    apply hsub
    change max (dist x 0) (dist t 0) ≤ a
    exact max_le (closure_ball_subset_closedBall hx : dist x 0 ≤ a)
      (by rw [Real.dist_eq,sub_zero,abs_le]; exact ⟨ht.1,ht.2⟩)
  · rintro ⟨x,t⟩ ⟨hx,ht⟩
    change max (dist x 0) (dist t 0) < a/4 at hx
    obtain ⟨h1,h2⟩ := max_lt_iff.mp hx
    rw [Real.dist_eq, sub_zero, abs_lt] at h2
    exact ⟨h1.le,h2.1.le,le_of_lt ht⟩

def pullFrame (h : OpenPartialHomeomorph (Cn n) (Flat n))
    (frame : Flat n → Fin n → Cn n) (u : Cn n → AntiFiber n q)
    (x : Flat n) : AntiFiber n q :=
  WithLp.toLp 2 (GraphTrace.coeff (frame x) (u (h.symm x)))

lemma pullFrame_mem (hΩ : SmoothBoundedDomain (Ω : Set (Cn n))) (hφ : UpToClosure 2 Ω φ)
    (hh : GraphTrace.Adapted Ω h frame k)
    {U : Set (Flat n)} (ho : IsOpen U) (hc : IsCompact (closure U))
    (ht : closure U ⊆ h.target) (hn : ∀ x ∈ U, x.2 < 0)
    (u : WeightedL2 Ω φ q) :
    MemLp (pullFrame h frame u) 2 (volume.restrict U) := by
  apply MemLp.of_eval_piLp
  intro J
  simp only [pullFrame, WithLp.ofLp_toLp, GraphTrace.coeff]
  apply memLp_finsetSum (f := fun I x =>
      conj (inFrame (frame x) (antiBasis n q J) I) * u (h.symm x) I)
  intro I _
  have hm := GraphTrace.memLp_chart hΩ hφ hh
    ((EuclideanSpace.proj I : AntiFiber n q →L[ℂ] ℂ).comp_memLp u)
    ho.measurableSet hc subset_closure ht hn
  have hs : ContinuousOn (fun x => star (inFrame (frame x) (antiBasis n q J) I)) (closure U) :=
    (continuous_star.comp (GraphTrace.inFrame_continuous _ I)).comp_continuousOn
      (hh.2.2.2.1.continuousOn.mono ht)
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hs
  have hb := memLp_top_of_bound ((hs.mono subset_closure).aestronglyMeasurable
    (μ := volume) ho.measurableSet) C
    ((ae_restrict_mem ho.measurableSet).mono fun x hx => hC x (subset_closure hx))
  exact hb.mul hm

lemma pullFrame_ae (hφ : UpToClosure 2 Ω φ) (hh : GraphTrace.Adapted Ω h frame k)
    {U : Set (Flat n)} (ho : IsOpen U) (ht : U ⊆ h.target) (hn : ∀ x ∈ U, x.2 < 0)
    {u v : Cn n → AntiFiber n q} (he : u =ᵐ[weightedMeasure Ω φ] v) :
    pullFrame h frame u =ᵐ[volume.restrict U] pullFrame h frame v := by
  have sub : h.symm '' U ⊆ (Ω : Set (Cn n)) := by
    rintro _ ⟨x,hx,rfl⟩
    apply (hh.2.2.1 _ (h.map_target (ht hx))).mpr
    rw [h.right_inv (ht hx)]
    exact hn x hx
  have he' : u =ᵐ[volume.restrict (h.symm '' U)] v :=
    ae_restrict_of_ae_restrict_of_subset sub ((Maximal.aeW (hφ.1.mono subset_closure)).mp he)
  have eq : ∀ᵐ x ∂volume.restrict U, u (h.symm x) = v (h.symm x) := by
    apply ae_of_ae_map ((h.continuousOn_symm.mono ht).aemeasurable ho.measurableSet)
      (p := fun z => u z = v z)
    rw [GraphTrace.chart_measure hh ho.measurableSet ht]
    apply (withDensity_absolutelyContinuous _ _).ae_le
    let := GraphTrace.cnHaar n
    rw [Measure.isAddLeftInvariant_eq_smul (GraphTrace.chartHaar k) volume,
      Measure.restrict_smul]
    exact Measure.ae_smul_measure he' _
  filter_upwards [eq] with x hx
  simp only [pullFrame,hx]

lemma graph_congr {A : Mat m l} {B : Tang n → Coeff (n*2-1) m l}
    {c : Coeff (n*2-1) m l} {u v : Field (n*2-1) m} {w : Field (n*2-1) l}
    (hw : Graph a A B c u w) (he : u =ᵐ[μ (n*2-1) a] v) :
    Graph a A B c v w := by
  refine ⟨hw.1.ae_eq he, hw.2.1, ?_⟩
  intro ψ hs hk ht
  refine (hw.2.2 ψ hs hk ht).trans (integral_congr_ae ?_)
  filter_upwards [he] with x hx
  simp only [hx]

lemma indicator_ae {U : Set (Flat n)} (ho : IsOpen U)
    {u v : Flat n → E} (he : u =ᵐ[volume.restrict U] v) (e : E ≃L[ℂ] Fiber m) :
    U.indicator (e ∘ u) =ᵐ[μ (n*2-1) a] U.indicator (e ∘ v) := by
  apply ae_restrict_of_ae
  filter_upwards [(ae_restrict_iff' ho.measurableSet).mp he] with x hx
  by_cases h : x ∈ U
  · simp [h,hx h]
  · simp [h]

set_option maxHeartbeats 800000 in
/-- Apply the two transfers to a localized graph element, then replace its
Lp representative by the pointwise cutoff for use in the endpoint proof. -/
theorem localized_pair
    (hq : q+1 ≤ n) (hΩ : SmoothBoundedDomain (Ω : Set (Cn n))) (hφ : UpToClosure 2 Ω φ)
    (hh : GraphTrace.Adapted Ω h frame k)
    {U : Set (Flat n)} (ho : IsOpen U) (hc : IsCompact (closure U))
    (ht : closure U ⊆ h.target) (hn : ∀ x ∈ U, x.2 < 0)
    (hinv : ∀ x ∈ U, ∀ z : AntiFiber n (q+1),
      inFrame (frame x) (WithLp.toLp 2 (GraphTrace.coeff (frame x) z)) = z)
    (L : System n (AntiFiber n (q+1)) (Output n))
    (hsys : ∀ u : WeightedL2 Ω φ (q+1), u ∈ (hilbertDelBarAdjoint Ω φ q).domain →
        u ∈ (maximalDelBar Ω φ (q+1)).domain →
        ∀ v : Flat n → AntiFiber n (q+1), MemLp v 2 (volume.restrict U) →
        (∀ x ∈ U, inFrame (frame x) (v x) = u (h.symm x)) → L.L2 U v)
    (e : AntiFiber n (q+1) ≃L[ℂ] Fiber m)
    {B : Tang n → Coeff (n*2-1) m m} {G : Tang n → Coeff (n*2-1) m l}
    {c : Coeff (n*2-1) m m} {d : Coeff (n*2-1) m l}
    (hw : ∀ v : Flat n → AntiFiber n (q+1), MemLp v 2 (volume.restrict U) →
        (∀ᵐ p ∂volume.restrict U, p.1 ∉ K → v p = 0) → L.L2 U v →
        (∃ w, Graph a (.id ℝ _) B c (U.indicator (e ∘ v)) w) ∧
        (∃ y, Graph a 0 G d (U.indicator (e ∘ v)) y))
    (v : WeightedL2 Ω φ (q+1)) (hv : v ∈ (hilbertDelBarAdjoint Ω φ q).domain)
    (hs : v ∈ (maximalDelBar Ω φ (q+1)).domain)
    {χ : Cn n → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hsupp : ∀ x ∈ U, χ (h.symm x) ≠ 0 → x.1 ∈ K) :
    let z := U.indicator (e ∘ pullFrame h frame (fun x => χ x • v x))
    (∃ w, Graph a (.id ℝ _) B c z w) ∧ (∃ y, Graph a 0 G d z y) := by
  obtain ⟨u,hu,hsu,hvu⟩ := localization Ω φ hq hΩ hφ
    (fun z => (χ z : ℂ)) (Complex.ofRealCLM.contDiff.comp hχ).contDiffOn v
  have eq : ⇑u =ᵐ[weightedMeasure Ω φ] fun z => χ z • v z := by
    filter_upwards [hu] with z hz
    rw [hz, Complex.coe_smul]
  have he := pullFrame_ae hφ hh ho (subset_closure.trans ht) hn eq
  have hm := pullFrame_mem hΩ hφ hh ho hc ht hn u
  have hl := hsys u (hvu hv) (hsu hs) _ hm (fun x hx => hinv x hx _)
  have hk : ∀ᵐ x ∂volume.restrict U, x.1 ∉ K → pullFrame h frame u x = 0 := by
    filter_upwards [he,ae_restrict_mem ho.measurableSet] with x hx hU hxK
    have hz := not_not.mp (mt (hsupp x hU) hxK)
    rw [hx]
    ext J
    simp [pullFrame,GraphTrace.coeff,hz]
  obtain ⟨⟨w,h1⟩,⟨y,h2⟩⟩ := hw _ hm hk hl
  exact ⟨⟨w,graph_congr h1 (indicator_ae ho he e)⟩,
         ⟨y,graph_congr h2 (indicator_ae ho he e)⟩⟩

def enumerate (σ : Fin m ≃ AntiIndex n q) : AntiFiber n q ≃L[ℂ] Fiber m :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : AntiIndex n q => ℂ)).trans
    (ContinuousLinearEquiv.piCongrLeft ℂ (fun _ : AntiIndex n q => ℂ) σ).symm

lemma enumerate_apply (σ : Fin m ≃ AntiIndex n q) (u : AntiFiber n q) (i : Fin m) :
    enumerate σ u i = u (σ i) := rfl

def extract (n q : ℕ) : Forms n →L[ℂ] AntiFiber n q :=
  LinearMap.toContinuousLinearMap {
    toFun := fun w => WithLp.toLp 2 (fun I : AntiIndex n q => w ∅ I.val)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

lemma extract_expand (u : AntiFiber n q) : extract n q (expand u) = u := by
  ext I
  change antiCoord q ∅ I.val u = u I
  simp [antiCoord,I.property]

def lowerMap (n q : ℕ) : Output n →L[ℂ] AntiFiber n q :=
  (extract n q).comp (.fst ℂ _ _)

def upperMap (n q : ℕ) : Output n →L[ℂ] AntiFiber n (q+2) :=
  (extract n (q+2)).comp (.snd ℂ _ _)

def firstMatrix (π : F →L[ℂ] AntiFiber n q) (e : E ≃L[ℂ] Fiber m)
    (A : E →L[ℂ] F) : Fiber m →L[ℝ] AntiFiber n q :=
  (π.comp (A.comp e.symm.toContinuousLinearMap)).restrictScalars ℝ

def secondMatrix (π : F →L[ℂ] AntiFiber n q) (f : F ≃L[ℂ] Fiber l) :
    Fiber l →L[ℝ] AntiFiber n q :=
  (π.comp f.symm.toContinuousLinearMap).restrictScalars ℝ

lemma firstMatrix_continuous (π : F →L[ℂ] AntiFiber n q) (e : E ≃L[ℂ] Fiber m) :
    Continuous (firstMatrix π e) := by
  unfold firstMatrix
  apply Continuous.comp (g := ContinuousLinearMap.restrictScalars ℝ)
    (f := fun A : E →L[ℂ] F => π.comp (A.comp e.symm.toContinuousLinearMap))
  · exact ContinuousLinearMap.continuous_restrictScalars _
  · fun_prop

lemma extract_pair (e : E ≃L[ℂ] Fiber m) (f : Output n ≃L[ℂ] Fiber l)
    (A : E →L[ℂ] Output n) (x : Fiber m) (y : Fiber l)
    (b : AntiFiber n q) (c : AntiFiber n (q+2))
    (he : A (e.symm x) + f.symm y = (expand b, expand c)) :
    firstMatrix (lowerMap n q) e A x + secondMatrix (lowerMap n q) f y = b ∧
    firstMatrix (upperMap n q) e A x + secondMatrix (upperMap n q) f y = c := by
  have h1 := congrArg (lowerMap n q) he
  have h2 := congrArg (upperMap n q) he
  rw [map_add] at h1 h2
  exact ⟨h1.trans (extract_expand b),h2.trans (extract_expand c)⟩

variable {U : Set (Flat n)}

/-- The two product rule terms from a single principal coefficient have
zero total integral. Only the test must vanish near the chart edges. -/
lemma row_balance {ψ : Flat n → F →L[ℂ] ℂ}
    (ho : IsOpen U) (hs : ContDiffOn ℝ ∞ ψ U)
    (hk : HasCompactSupport ψ) (ht : tsupport ψ ⊆ U)
    {A : Flat n → E →L[ℂ] F} (ha : ContDiffOn ℝ ∞ A U)
    {v : Flat n → E} (hv : ContDiff ℝ ∞ v) (r : Flat n) :
    let t := fun x => (ψ x).comp (A x)
    let g := fun x => t x (fderiv ℝ v x r) + fderiv ℝ t x r (v x)
    IntegrableOn g U ∧ (∫ x in U, g x) = 0 := by
  intro t g
  have sub : tsupport t ⊆ tsupport ψ := by
    apply closure_mono
    intro x hx he
    exact hx (by simp [t,he])
  have st : ContDiff ℝ ∞ t := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · exact (smoothComp hs ha).contDiffAt (ho.mem_nhds hx)
    exact (contDiffAt_const (c := (0 : E →L[ℂ] ℂ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp ((fun hx' : x ∈ tsupport t => hx (ht (sub hx')))))
  have help {j : Flat n → ℂ} (hj : Continuous j) (hz : ∀ x ∉ tsupport t, j x = 0) :
      Integrable j volume := by
    apply hj.integrable_of_hasCompactSupport
    apply IsCompact.of_isClosed_subset hk (isClosed_tsupport _)
    apply Subset.trans _ sub
    exact closure_minimal (fun x hx => Classical.byContradiction fun hn => hx (hz x hn)) (isClosed_tsupport _)
  have h1 : Integrable (fun x => t x (fderiv ℝ v x r)) volume := by
    apply help (st.continuous.clm_apply ((hv.continuous_fderiv (by simp)).clm_apply continuous_const))
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport hx]
    rfl
  have h2 : Integrable (fun x => fderiv ℝ t x r (v x)) volume := by
    apply help (((st.continuous_fderiv (by simp)).clm_apply continuous_const).clm_apply hv.continuous)
    intro x hx
    rw [fderiv_of_notMem_tsupport ℝ hx]
    rfl
  have h3 : Integrable (fun x => t x (v x)) volume := by
    apply help (st.continuous.clm_apply hv.continuous)
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport hx]
    rfl
  refine ⟨(h1.add h2).integrableOn,?_⟩
  have hzero (x) (hx : x ∉ U) : g x = 0 := by
    have he := (fun hx' : x ∈ tsupport t => hx (ht (sub hx')))
    simp [g,image_eq_zero_of_notMem_tsupport he,fderiv_of_notMem_tsupport ℝ he]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have : (volume : Measure (Flat n)).IsAddHaarMeasure := by
    change ((volume : Measure (FaceSpace n)).prod (volume : Measure ℝ)).IsAddHaarMeasure
    infer_instance
  have hi := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.restrictScalarsL ℂ E ℂ ℝ ℝ)
    (f := t) (g := v) (v := r) (μ := volume) h2 h1 h3
    (fun x _ => st.differentiable (by simp) x) (fun x _ => hv.differentiable (by simp) x)
  exact (integral_add h1 h2).trans (eq_neg_iff_add_eq_zero.mp hi)

set_option maxHeartbeats 600000 in
lemma weak_balance_smooth {L : System n E F}
    (ho : IsOpen U) (ha : ContDiffOn ℝ ∞ L.A U)
    (hb : ∀ i, ContDiffOn ℝ ∞ (L.B i) U)
    {v : Flat n → E} (hv : ContDiff ℝ ∞ v)
    {w : Flat n → F} (hw : L.Weak U v w)
    {ψ : Flat n → F →L[ℂ] ℂ} (hs : ContDiffOn ℝ ∞ ψ U)
    (hk : HasCompactSupport ψ) (ht : tsupport ψ ⊆ U) :
    (∫ x in U, ψ x (w x - classical L v x)) = 0 := by
  let row := fun (A : Flat n → E →L[ℂ] F) (r : Flat n) (x : Flat n) =>
    (ψ x).comp (A x) (fderiv ℝ v x r) +
      fderiv ℝ (fun y => (ψ y).comp (A y)) x r (v x)
  let a := row L.A (0,1)
  let b := fun i => row (L.B i) (axis i,0)
  have ia : IntegrableOn a U := (row_balance ho hs hk ht ha hv _).1
  have ib (i) (_ : i ∈ Finset.univ) : IntegrableOn (b i) U :=
    (row_balance ho hs hk ht (hb i) hv _).1
  have za : (∫ x in U, a x) = 0 := (row_balance ho hs hk ht ha hv _).2
  have zb (i) : (∫ x in U, b i x) = 0 := (row_balance ho hs hk ht (hb i) hv _).2
  have ir : IntegrableOn (NormalSymbol.residual L v w ψ) U := (hw ψ hs hk ht).1
  have zr : (∫ x in U, NormalSymbol.residual L v w ψ x) = 0 := (hw ψ hs hk ht).2
  have eq (x) : ψ x (w x - classical L v x) = NormalSymbol.residual L v w ψ x -
      a x - ∑ i, b i x := by
    simp only [classical,NormalSymbol.residual,a,b,row,axis,ContinuousLinearMap.comp_apply,
      map_sub,map_add,map_sum,Finset.sum_add_distrib]
    abel
  simp_rw [eq]
  rw [integral_sub (ir.sub' ia) (integrable_finsetSum _ ib), integral_sub ir ia,
    integral_finsetSum _ ib,za,zr]
  simp [zb]

/-- A continuous representative of a smooth field's weak image agrees
everywhere on the open chart with its classical first-order expression. -/
theorem weak_classical {L : System n E F}
    (ho : IsOpen U) (ha : ContDiffOn ℝ ∞ L.A U)
    (hb : ∀ i, ContDiffOn ℝ ∞ (L.B i) U) (hc : ContinuousOn L.C U)
    {v : Flat n → E} (hv : ContDiff ℝ ∞ v)
    {w : Flat n → F} (hw : L.Weak U v w) (hcont : ContinuousOn w U) :
    EqOn w (classical L v) U := by
  have : (volume : Measure (Flat n)).IsAddHaarMeasure := by
    change ((volume : Measure (FaceSpace n)).prod (volume : Measure ℝ)).IsAddHaarMeasure
    infer_instance
  have hd (r : Flat n) : ContinuousOn (fun x => fderiv ℝ v x r) U :=
    ((hv.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
  have hcl : ContinuousOn (classical L v) U :=
    ((ha.continuousOn.clm_apply (hd _)).add
      (continuousOn_finsetSum _ fun i _ => (hb i).continuousOn.clm_apply (hd _))).add
      (hc.clm_apply hv.continuous.continuousOn)
  intro p hp
  apply sub_eq_zero.mp
  apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℂ)
  intro f
  let j := fun x => f (w x - classical L v x)
  have hj : ContinuousOn j U := f.continuous.comp_continuousOn (hcont.sub hcl)
  suffices j =ᵐ[volume.restrict U] 0 from
    Measure.eqOn_open_of_ae_eq this ho hj continuousOn_const hp
  rw [Filter.EventuallyEq,ae_restrict_iff' ho.measurableSet]
  apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hj.locallyIntegrableOn ho.measurableSet)
  intro φ hs hk ht
  let ψ : Flat n → F →L[ℂ] ℂ := fun x => φ x • f
  have sub : tsupport ψ ⊆ tsupport φ := by
    apply closure_mono
    intro x hx he
    apply hx
    apply ContinuousLinearMap.ext
    intro z
    change φ x • f z = 0
    rw [he,zero_smul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
    (fun x hx => by simp [image_eq_zero_of_notMem_tsupport (mt (@ht x) hx)])]
  exact weak_balance_smooth ho ha hb hv hw (ψ := ψ)
    (hs.smul contDiff_const).contDiffOn
    (IsCompact.of_isClosed_subset hk (isClosed_tsupport _) sub) (sub.trans ht)

lemma interior_representatives (gi : D01_GRAPH.Expected.graph_interior)
    (hΩ : SmoothBoundedDomain (Ω : Set (Cn n))) (hφ : UpToClosure 2 Ω φ)
    {u : Cn n → AntiFiber n (q+1)} {b : Cn n → AntiFiber n q}
    {c : Cn n → AntiFiber n (q+2)}
    (hu : MemLp u 2 (weightedMeasure Ω φ)) (hb : MemLp b 2 (weightedMeasure Ω φ))
    (hc : MemLp c 2 (weightedMeasure Ω φ))
    (hg : (hu.toLp u,hb.toLp b,hc.toLp c) ∈ jointGraph Ω φ q) :
    Interior Ω φ u (graphOutput b c) := by
  obtain ⟨gt,gs⟩ := hg
  obtain ⟨⟨v,hv⟩,ev,eb⟩ := (LinearPMap.mem_graph_iff _).mp gt
  obtain ⟨⟨w,hw⟩,ew,ec⟩ := (LinearPMap.mem_graph_iff _).mp gs
  change v = hu.toLp u at ev
  change w = hu.toLp u at ew
  subst v w
  have hi := gi hΩ hφ (hu.toLp u) hv hw
  change hilbertDelBarAdjoint Ω φ q ⟨_,hv⟩ = hb.toLp b at eb
  change maximalDelBar Ω φ (q+1) ⟨_,hw⟩ = hc.toLp c at ec
  rw [eb,ec] at hi
  intro ψ hs hk ht
  refine Eq.trans ?_ ((hi ψ hs hk ht).trans ?_)
  · apply integral_congr_ae
    filter_upwards [(Maximal.aeW (hφ.1.mono subset_closure)).mp hb.coeFn_toLp,
      (Maximal.aeW (hφ.1.mono subset_closure)).mp hc.coeFn_toLp] with x hx hy
    simp only [graphOutput,hx,hy]
  · apply integral_congr_ae
    filter_upwards [(Maximal.aeW (hφ.1.mono subset_closure)).mp hu.coeFn_toLp] with x hx
    simp only [hx]

theorem classical_images (ir : D01_GRAPH.Expected.interior_restrict)
    (hh : GraphTrace.Adapted Ω h frame k)
    (ho : IsOpen U) (ht : U ⊆ h.target) (hn : ∀ x ∈ U, x.2 < 0)
    {L : System n (AntiFiber n (q+1)) (Output n)}
    (ha : ContDiffOn ℝ ∞ L.A h.target) (hb : ∀ i, ContDiffOn ℝ ∞ (L.B i) h.target)
    (hc : ContinuousOn L.C (closure U))
    (tr : ∀ (v : Flat n → AntiFiber n (q+1)) (w : Cn n → Output n),
      MemLp v 2 (volume.restrict U) → MemLp w 2 (weightedMeasure (h.symm '' U) φ) →
      (Interior (h.symm '' U) φ (fun z => inFrame (frame (h z)) (v (h z))) w ↔
        L.Weak U v (w ∘ h.symm)))
    {v : Flat n → AntiFiber n (q+1)} (hv : ContDiff ℝ ∞ v)
    (hm : MemLp v 2 (volume.restrict U))
    {u : Cn n → AntiFiber n (q+1)} {w : Cn n → Output n}
    (hi : Interior Ω φ u w) (hw : MemLp w 2 (weightedMeasure Ω φ))
    (hcont : ContinuousOn w Ω)
    (he : ∀ x ∈ U, u (h.symm x) = inFrame (frame x) (v x)) :
    EqOn (w ∘ h.symm) (classical L v) U := by
  have sub : h.symm '' U ⊆ (Ω : Set (Cn n)) := by
    rintro _ ⟨x,hx,rfl⟩
    apply (hh.2.2.1 _ (h.map_target (ht hx))).mpr
    rw [h.right_inv (ht hx)]
    exact hn x hx
  refine weak_classical ho (ha.mono ht) (fun i => (hb i).mono ht) (hc.mono subset_closure)
    hv ((tr v w hm (hw.mono_measure (weight_mono sub))).mp ?_)
    (hcont.comp (h.continuousOn_symm.mono ht) (mapsTo_iff_image_subset.mpr sub))
  apply ir hi sub
  rintro _ ⟨x,hx,rfl⟩
  simp only [h.right_inv (ht hx), he x hx]

/-- The strip transfer uses the outer cylinder. The actual lift uses
the inner cylinder where the classical coefficient formulas hold. -/
lemma shrink_cutoff {Q : Set (Flat n)} (hqu : Q ⊆ U)
    (ht : U ⊆ h.target) (σ : Fin m ≃ AntiIndex n q)
    (χ : Cn n → ℝ) (v : Cn n → AntiFiber n q)
    (hs : ∀ x ∈ U, χ (h.symm x) ≠ 0 → x ∈ Q) :
    U.indicator (enumerate σ ∘ pullFrame h frame (fun z => χ z • v z)) =
    Q.indicator (fun x => χ (h.symm x) •
      (fun i => GraphTrace.coeff (frame (h (h.symm x))) (v (h.symm x)) (σ i))) := by
  funext x
  by_cases hx : x ∈ Q
  · rw [indicator_of_mem (hqu hx),indicator_of_mem hx,h.right_inv (ht (hqu hx))]
    funext i
    simp [enumerate_apply,pullFrame,GraphTrace.coeff,Complex.real_smul,
      Finset.mul_sum,mul_left_comm]
  rw [indicator_of_notMem hx]
  by_cases hu : x ∈ U
  · have hz := not_not.mp (mt (hs x hu) hx)
    rw [indicator_of_mem hu]
    funext i
    simp [enumerate_apply,pullFrame,GraphTrace.coeff,hz]
  exact indicator_of_notMem hu _

lemma matrix_bound {S : Set (Cn n)} {g : Cn n → Flat n}
    (hg : ContinuousOn g S) (hgc : IsCompact (closure (g '' S)))
    (π : F →L[ℂ] AntiFiber n q) (e : E ≃L[ℂ] Fiber m)
    {A : Flat n → E →L[ℂ] F} (ha : ContinuousOn A (closure (g '' S))) :
    ContinuousOn (fun z => firstMatrix π e (A (g z))) S ∧
    ∃ M : ℝ, ∀ z ∈ S, ‖firstMatrix π e (A (g z))‖ ≤ M := by
  have h := (firstMatrix_continuous π e).comp_continuousOn ha
  obtain ⟨M,hM⟩ := hgc.exists_bound_of_continuousOn h
  exact ⟨h.comp hg (fun z hz => subset_closure (mem_image_of_mem _ hz)),
    M,fun z hz => hM _ (subset_closure (mem_image_of_mem _ hz))⟩

open BoundaryAdjoint

lemma smooth_output {r : Cn n → ℝ} (hq : q+1 ≤ n)
    (hΩ : SmoothBoundedDomain (n := n) Ω) (hr : IsDefiningFunction ∞ Ω r)
    (hφ : UpToClosure 2 Ω φ) {t : Cn n → AntiFiber n (q+1)}
    (ht : ∀ I, ContDiff ℝ ∞ (fun z => t z I)) (hbd : adjointBoundary Ω r t) :
    let w := graphOutput (formalAdjoint φ t) (exterior t)
    Interior Ω φ t w ∧ MemLp w 2 (weightedMeasure Ω φ) ∧ ContinuousOn w Ω := by
  have hs : ∀ I, UpToClosure ∞ Ω (fun z => t z I) := fun I =>
    ⟨(ht I).continuous.continuousOn, (ht I).contDiffOn, fun j hj =>
      ⟨_, ((ht I).continuous_iteratedFDeriv hj).continuousOn, fun _ _ => rfl⟩⟩
  obtain ⟨hm,hf,hi,he⟩ := smoothAdjoint Ω r φ hq hΩ hr hφ t hs
  have hd := continuous_memLp hΩ.2.1 hφ.1 (exterior_continuous ht)
  have ha : ContinuousOn (formalAdjoint φ t) Ω := by
    apply (PiLp.continuous_toLp 2 (fun _ : AntiIndex n q => ℂ)).comp_continuousOn
    apply continuousOn_pi.mpr
    intro J
    choose f hF ef using signedExtension Ω.isOpen (lowerOrder hφ (by norm_num))
      (v := t) (fun I => lowerOrder (hs I) (by simp)) J
    have hc : ContinuousOn (fun z => -(∑ j, f j z)) (closure (Ω : Set (Cn n))) := by
      fun_prop
    exact (hc.mono subset_closure).congr fun z hz =>
      congrArg Neg.neg (Finset.sum_congr rfl fun j _ => (ef j hz).symm)
  refine ⟨interior_representatives (@graph_interior) hΩ hφ hm hf hd
    ⟨(LinearPMap.mem_graph_iff _).mpr ⟨⟨_,hi.mpr hbd⟩,rfl,he (hi.mpr hbd)⟩,
    exterior_graph (hφ.1.mono subset_closure) ht hm hd⟩,?_,?_⟩
  · apply MemLp.ae_eq _ (graphOutput_memLp (hf.toLp _) (hd.toLp _))
    filter_upwards [hf.coeFn_toLp,hd.coeFn_toLp] with z hz hz'
    simp only [graphOutput,hz,hz']
  · exact ContinuousOn.prodMk
      (continuousOn_pi.mpr fun I => continuousOn_pi.mpr fun J =>
        (antiCoord q I J).continuous.comp_continuousOn ha)
      (continuousOn_pi.mpr fun I => continuousOn_pi.mpr fun J =>
        ((antiCoord (q+2) I J).continuous.comp (exterior_continuous ht)).continuousOn)

lemma from_enum (σ : Fin m ≃ AntiIndex n q) (E : Fin n → Cn n) (w : Fiber m) :
    fromFrame σ E w = inFrame E ((enumerate σ).symm w) := by
  rw [fromFrame_apply]
  apply congrArg (inFrame E)
  apply (enumerate σ).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  funext i
  simp [enumerate_apply]

lemma smooth_calc {r : Cn n → ℝ} (hq : q+1 ≤ n)
    (hΩ : SmoothBoundedDomain (n := n) Ω) (hr : IsDefiningFunction ∞ Ω r)
    (hφ : UpToClosure 2 Ω φ) (hh : GraphTrace.Adapted Ω h frame k)
    (ho : IsOpen U) (hk : IsCompact (closure U))
    (ht : U ⊆ h.target) (hn : ∀ x ∈ U, x.2 < 0)
    {L : System n (AntiFiber n (q+1)) (Output n)}
    (ha : ContDiffOn ℝ ∞ L.A h.target) (hb : ∀ i, ContDiffOn ℝ ∞ (L.B i) h.target)
    (hc : ContinuousOn L.C (closure U))
    (tr : ∀ (v : Flat n → AntiFiber n (q+1)) (w : Cn n → Output n),
      MemLp v 2 (volume.restrict U) → MemLp w 2 (weightedMeasure (h.symm '' U) φ) →
      (Interior (h.symm '' U) φ (fun z => inFrame (frame (h z)) (v (h z))) w ↔
        L.Weak U v (w ∘ h.symm)))
    (σ : Fin m ≃ AntiIndex n (q+1)) (f : Output n ≃L[ℂ] Fiber l)
    {B : Tang n → Coeff (n*2-1) m m} {G : Tang n → Coeff (n*2-1) m l}
    {c : Coeff (n*2-1) m m} {d : Coeff (n*2-1) m l}
    (recn : ∀ v : Flat n → AntiFiber n (q+1), ∀ p ∈ U, DifferentiableAt ℝ v p →
      L.A p ((enumerate σ).symm (applySystem (.id ℝ _) B c (enumerate σ ∘ v) p)) +
        f.symm (applySystem 0 G d (enumerate σ ∘ v) p) = classical L v p)
    {t : Cn n → AntiFiber n (q+1)} (hs : ∀ I, ContDiff ℝ ∞ (fun z => t z I))
    (hbd : adjointBoundary Ω r t) {u : Flat n → Fiber m} (hu : ContDiff ℝ ∞ u)
    (he : ∀ x ∈ U, t (h.symm x) = fromFrame σ (frame x) (u x)) (x : Flat n) (hx : x ∈ U) :
    L.A x ((enumerate σ).symm (applySystem (.id ℝ _) B c u x)) +
      f.symm (applySystem 0 G d u x) = graphOutput (formalAdjoint φ t) (exterior t) (h.symm x) := by
  let v := (enumerate σ).symm ∘ u
  have hv : ContDiff ℝ ∞ v := ((enumerate σ).symm.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp hu
  have hm : MemLp v 2 (volume.restrict U) := by
    have : IsFiniteMeasure (volume.restrict U) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono subset_closure).trans_lt hk.measure_lt_top⟩
    obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hv.continuous.continuousOn
    exact MemLp.of_bound hv.continuous.aestronglyMeasurable C
      ((ae_restrict_mem ho.measurableSet).mono fun z hz => hC z (subset_closure hz))
  obtain ⟨hi,hw,hco⟩ := smooth_output hq hΩ hr hφ hs hbd
  have eq := classical_images (@interior_restrict) hh ho ht hn ha hb hc tr hv hm hi hw hco
    (fun y hy => (he y hy).trans (from_enum _ _ _)) hx
  have R := recn v x hx (hv.differentiable (by simp) x)
  rw [show enumerate σ ∘ v = u from funext fun y => (enumerate σ).apply_symm_apply (u y)] at R
  exact R.trans eq.symm

lemma bounded_const (P : Patch Ω (n*2-1) a) (A : Fiber m →L[ℝ] AntiFiber n q) :
    P.MatrixBound (fun _ => A) :=
  ⟨continuousOn_const,‖A‖,fun _ _ => le_rfl⟩

end FourVolumes.AN05.D01_GRAPH.BoundaryChart

namespace FourVolumes.AN05.D01_GRAPH
open BoundaryChart NormalSymbol Tangential GraphSmoothing GraphStripTransfer Module Metric

set_option maxHeartbeats 2400000 in
theorem boundary_local : Expected.boundary_local := by
  intro n q Ω r φ hq hΩ hr hφ x hx p hp
  let k : Fin n := ⟨q,hq⟩
  obtain ⟨h,E,hp₀,hp₁,htime,hh⟩ := adapted_defining (hr.2 p hp) k
  obtain ⟨b,a,hb,hba,K,R,V,O,hK,hR,hKR,hRV,hV,hVO,hO,hOb,box,small⟩ :=
    cylinders h.open_target (hp₁ ▸ h.map_source hp₀)
  have ha := hb.trans hba
  have vo : V ⊆ O := subset_closure.trans hVO
  have kv : K ⊆ V := hKR.trans (interior_subset.trans hRV)
  let U := O ×ˢ Ioo (-a) 0
  let Q := V ×ˢ Ioo (-a) 0
  have ou : IsOpen U := hO.prod isOpen_Ioo
  have oq : IsOpen Q := hV.prod isOpen_Ioo
  have qu : Q ⊆ U := prod_mono vo Subset.rfl
  have ku : IsCompact (closure U) :=
    (hOb.prod (isBounded_Ioo (-a) 0)).isCompact_closure
  have kq := ku.of_isClosed_subset isClosed_closure (closure_mono qu)
  have ut : closure U ⊆ h.target := by
    unfold U
    rw [closure_prod_eq]
    exact (prod_mono Subset.rfl ((closure_minimal Ioo_subset_Icc_self isClosed_Icc).trans
      (Icc_subset_Icc le_rfl ha.le))).trans box
  have qt := (closure_mono qu).trans ut
  have qt' : Q ⊆ h.target := subset_closure.trans qt
  have negU : ∀ y ∈ U, y.2 < 0 := fun _ hy => hy.2.2
  have inside : ∀ y ∈ U, h.symm y ∈ Ω := by
    intro y hy
    have yt := ut (subset_closure hy)
    apply (hh.2.2.1 _ (h.map_target yt)).mpr
    rw [h.right_inv yt]
    exact negU y hy
  have dim : finrank ℝ (Cn n) = finrank ℝ (Flat n) := by
    simp [Flat,FaceSpace,Cn,finrank_prod,finrank_pi_fintype]
    omega
  obtain ⟨P,hS,hch,hinv,himg,hi,Lip,hlip⟩ :=
    Patch.of_coordinates Ω h dim hh.1 hh.2.1 oq kq qt
      (show Q ⊆ strip (n*2-1) a from fun _ hy => hy.2)
  have src : P.S ⊆ h.source := by
    rw [hS]
    exact image_subset_iff.mpr fun _ hy => h.map_target (qt' hy)
  have domain : P.S ⊆ Ω := by
    rw [hS]
    exact image_subset_iff.mpr fun y hy => inside y (qu hy)
  have img : h '' P.S = Q := hch ▸ himg
  have clS : IsCompact (h.symm '' closure Q) :=
    kq.image_of_continuousOn (h.continuousOn_symm.mono qt)
  have src' : h.symm '' closure Q ⊆ h.source :=
    image_subset_iff.mpr fun _ hy => h.map_target (qt hy)
  have sub : P.S ⊆ h.symm '' closure Q := hS ▸ image_mono subset_closure
  let σ : Fin (Fintype.card (AntiIndex n (q+1))) ≃ AntiIndex n (q+1) :=
    (Fintype.equivFin _).symm
  let f : Output n ≃L[ℂ] Fiber (finrank ℂ (Output n)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Fiber])
  obtain ⟨L,D,hA,hB,hC,hD,left,tr,sys⟩ :=
    graph_system (@graph_interior) (@interior_restrict) hq hΩ hφ hh ou ku ut negU
  obtain ⟨B,G,c,d,hF,hG,hc,hd,recn,weak⟩ :=
    split_transfer weak_to_strip (enumerate σ) f L D ha hO hOb hK kv hV hVO
      h.open_target ut hA hB hC hD left
  have hmat := h.continuousOn.mono src
  have hcomp : IsCompact (closure (h '' P.S)) := by rw [img]; exact kq
  have hAc : ContinuousOn L.A (closure (h '' P.S)) := by
    rw [img]; exact hA.continuousOn.mono qt
  obtain ⟨M,hM⟩ := clS.exists_bound_of_continuousOn
    ((toFrame_smooth σ hh).continuousOn.mono src')
  obtain ⟨N,hN⟩ := clS.exists_bound_of_continuousOn
    ((fromFrame_smooth σ hh).continuousOn.mono src')
  let W := interior R ×ˢ Ioo (-(a+b)/2) a
  have wopen : IsOpen W := isOpen_interior.prod isOpen_Ioo
  have kw : K ×ˢ Icc (-b) 0 ⊆ W := by
    rintro y ⟨hy,hl,hu⟩
    exact ⟨hKR hy,by linarith,by linarith⟩
  have wa : W ⊆ {y | -a < y.2} := fun y hy =>
    lt_trans (by linarith : -a < -(a+b)/2) hy.2.1
  let Z := h.source ∩ h ⁻¹' ball 0 b
  have pZ : p ∈ Z := ⟨hp₀,by simpa [hp₁] using hb⟩
  have cut : ∀ z ∈ (Ω : Set (Cn n)), z ∈ Z → z ∈ P.S ∧ P.chart z ∈ K ×ˢ Icc (-b) 0 := by
    intro z hz hz'
    have hn := (hh.2.2.1 z hz'.1).mp hz
    have hs := small (show h z ∈ ball 0 b ∩ {y | y.2 < 0} from ⟨hz'.2,hn⟩)
    rw [hch,hS]
    exact ⟨⟨h z,⟨kv hs.1,lt_of_lt_of_le (neg_lt_neg hba) hs.2.1,hn⟩,h.left_inv hz'.1⟩,hs⟩
  refine P.localApprox BoundaryAdjoint.smoothAdjoint smoothing hq hΩ hr hφ hb hba hK
    wopen kw wa {i | k ∈ (σ i).val} B G c d hF hG hc hd
    (B := fun z => fromFrame σ (E (h z)))
    ⟨(fromFrame_smooth σ hh).continuousOn.mono src,N,fun z hz => hN z (sub hz)⟩
    (matrix_bound hmat hcomp (lowerMap n q) (enumerate σ) hAc)
    (bounded_const P (secondMatrix (lowerMap n q) f))
    (matrix_bound hmat hcomp (upperMap n q) (enumerate σ) hAc)
    (bounded_const P (secondMatrix (upperMap n q) f))
    ?_ domain (by rw [himg]; exact oq.measurableSet) (by rw [himg]; exact hi) hlip
    (D := fun z => toFrame σ (E (h z))) ((toFrame_smooth σ hh).continuousOn.mono src)
    (fun z hz => hM z (sub hz))
    (fun z hz => frame_leftInverse σ (hh.2.2.2.2 _ (h.map_source (src hz))).2.2)
    (h.isOpen_inter_preimage isOpen_ball) pZ cut x.1 ?_
  · intro u hu
    let H := R ×ˢ Icc (-(a+b)/2) a
    have ht : H ⊆ h.target := by
      rintro y ⟨hy,hl,hu'⟩
      exact box ⟨subset_closure (vo (hRV hy)),by linarith,hu'⟩
    have hH : IsCompact (h.symm '' H) :=
      (hR.prod isCompact_Icc).image_of_continuousOn (h.continuousOn_symm.mono ht)
    have Hs : h.symm '' H ⊆ h.source :=
      image_subset_iff.mpr fun _ hy => h.map_target (ht hy)
    have HΩ : ∀ z ∈ h.symm '' H, z ∈ Ω → z ∈ P.S := by
      rintro _ ⟨y,hy,rfl⟩ hz
      have hn := (hh.2.2.1 _ (h.map_target (ht hy))).mp hz
      rw [h.right_inv (ht hy)] at hn
      rw [hS]
      exact ⟨y,⟨hRV hy.1,lt_of_lt_of_le (by linarith) hy.2.1,hn⟩,rfl⟩
    have sup : ∀ z ∈ h.source, P.chart z ∈ W → z ∈ h.symm '' H := by
      rw [hch]
      exact fun z hz hw => ⟨h z,⟨interior_subset hw.1,hw.2.1.le,hw.2.2.le⟩,h.left_inv hz⟩
    obtain ⟨t,hs,bd,eq,onS,offS⟩ := P.extend_smooth (r := r) h.open_source hH Hs src HΩ
      (by rw [hch]; exact hh.1) (fromFrame_smooth σ hh) hu
      (by rw [hch]; exact fun z hz hz' => ((hh.2.2.1 z hz).mp hz').le) sup
      (by rw [hch]; exact fun z _ hz => (congrFun htime z).trans (hr.2 z hz).1)
      (fun _ hz _ => frame_boundary σ hh htime hz)
    refine ⟨t,hs,bd,eq,P.extend_images onS offS ?_⟩
    have val : ∀ y ∈ Q, t (h.symm y) = fromFrame σ (E y) (u y) := by
      intro y hy
      have sy : h.symm y ∈ P.S := by rw [hS]; exact mem_image_of_mem _ hy
      have e := (onS _ (domain sy) sy).eq_of_nhds
      rw [hch,h.right_inv (qt' hy)] at e
      exact e
    intro z hz
    have hz' : h z ∈ Q := img ▸ mem_image_of_mem h hz
    have hcalc := smooth_calc hq hΩ hr hφ hh oq kq qt' (fun _ hy => hy.2.2)
      hA hB (hC.mono (closure_mono qu)) (tr Q oq qu) σ f recn hs bd hu.1 val (h z) hz'
    rw [h.left_inv (src hz)] at hcalc
    have ev := onS z (domain hz) hz
    rw [← formalAdjoint_congr ev,← exterior_congr ev,hch]
    exact extract_pair (enumerate σ) f (L.A (h z)) _ _ _ _ hcalc
  · intro χ hχ hsup u _
    obtain ⟨⟨v,hv⟩,ev,_⟩ := (LinearPMap.mem_graph_iff _).mp hx.1
    obtain ⟨⟨w,hw⟩,ew,_⟩ := (LinearPMap.mem_graph_iff _).mp hx.2
    change v = x.1 at ev
    change w = x.1 at ew
    subst v w
    have loc : ∀ y ∈ U, χ (h.symm y) ≠ 0 → y ∈ Q ∧ y.1 ∈ K := by
      intro y hy hn
      obtain ⟨hz,hk⟩ := cut _ (inside y hy) (hsup (subset_tsupport χ hn))
      rw [hch,h.right_inv (ut (subset_closure hy))] at hk
      exact ⟨⟨kv hk.1,hy.2⟩,hk.1⟩
    have graph := localized_pair hq hΩ hφ hh ou ku ut negU
      (fun y hy => inFrame_coeff (hh.2.2.2.2 y (ut (subset_closure hy))).2.2)
      L sys (enumerate σ) weak x.1 hv hw hχ (fun y hy hn => (loc y hy hn).2)
    have ue : U.indicator (enumerate σ ∘ pullFrame h E (fun z => χ z • x.1 z)) = u := by
      rw [shrink_cutoff qu (subset_closure.trans ut) σ χ x.1 (fun y hy hn => (loc y hy hn).1)]
      dsimp only [u,Patch.localized]
      rw [himg,hinv]
      congr 1
      funext y
      congr 1
      funext i
      exact (toFrame_apply σ _ i).symm
    dsimp only at graph
    rw [ue] at graph
    refine ⟨graph.1,graph.2,?_⟩
    have rt : R ×ˢ Icc (-a) 0 ⊆ h.target := fun y hy =>
      box ⟨subset_closure (vo (hRV hy.1)),hy.2.1,hy.2.2.trans ha.le⟩
    have rq : R ×ˢ Ioo (-a) 0 ⊆ P.chart '' P.S := by
      rw [himg]
      exact prod_mono hRV Subset.rfl
    intro i hi ψ hψ _
    exact P.frame_endpoints hq hΩ hφ hh hinv ha hK hR hKR rt rq σ x.1 hv hw hχ
      (fun z hz hn => (cut z (domain hz) (hsup (subset_tsupport χ hn))).2.1) i hi ψ hψ

end FourVolumes.AN05.D01_GRAPH
