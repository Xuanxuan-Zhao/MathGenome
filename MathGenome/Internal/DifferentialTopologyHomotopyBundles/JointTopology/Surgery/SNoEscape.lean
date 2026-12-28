import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SNoEscape
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STubeShrink
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Flow
import Mathlib.Analysis.Calculus.MeanValue
namespace JointTopology.NoEscape
open SmoothManifolds Bundle TubeData Filter Set IntegralCurveData TangentBundleData VectorFieldData
open scoped Topology
noncomputable section
universe u v w z
variable {n m r : ℕ} {a b : ModelKind} {A : Type u} {M : Type v}
  [TopologicalSpace A] [TopologicalSpace M] {S : Manifold n a A} {T : Manifold m b M}
  {ι : Type w} {E : A → Type z}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E} {g : BundleMetricData.SmoothFiberMetric B}
  {i : A → M} (t : Tube S T i g)

theorem coords (p : A) : ContinuousOn (proj t p) t.domain ∧ ContinuousOn (rad t) t.domain := by
  have h := continuous_subtype_val.comp t.chart.symm.continuous
  constructor
  · apply continuousOn_iff_continuous_domRestrict.mpr
    exact ((STubeShrink.projCont B).comp h).congr fun y => by
      change t.pi y = proj t p y.val
      simp [proj,y.property]
  · apply continuousOn_iff_continuous_domRestrict.mpr
    exact ((STubeShrink.normCont g).comp h).congr fun y => by
      change t.rho y = rad t y.val
      simp [rad,y.property]

theorem smallDisk (V : Set M) (ho : IsOpen V) (hv : range i ⊆ V)
    (K : Set A) (hk : IsCompact K) :
    ∃ c : ℝ, 0 < c ∧ IsCompact (subdisk t K c) ∧ subdisk t K c ⊆ V := by
  let U := (fun p : disk g t.radius => (t.chart p).val) ⁻¹' V
  have hu : IsOpen U := ho.preimage (continuous_subtype_val.comp t.chart.continuous)
  have hz (x : A) : (⟨x,0⟩ : TotalSpace (Euclidean r) E) ∈ disk g t.radius := by
    change g.form x 0 0 < (t.radius x)^2
    rw [map_zero]
    exact pow_pos (t.positive x) _
  obtain ⟨d,hd,h⟩ := STubeShrink.compact g K hk _ (t.open_disk.isOpenMap_subtype_val U hu)
    (fun x _ => ⟨⟨_,hz x⟩,show (t.chart ⟨_,hz x⟩).val ∈ V by
      rw [t.zero]; exact hv ⟨x,rfl⟩,rfl⟩)
  obtain ⟨e,he,q⟩ := STubeShrink.tubeCompact t K hk
  have hp := lt_min hd he
  refine ⟨_,hp,(q _ hp.le (min_le_right _ _)).2,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨z,hz',heq⟩ := (h _ hp.le (min_le_left _ _)).2
    (show (t.chart.symm y).val ∈ _ from hy)
  have eq : z = t.chart.symm y := Subtype.ext heq
  change (t.chart z).val ∈ V at hz'
  rwa [eq,t.chart.apply_symm_apply] at hz'

theorem radPos {y : M} (hy : y ∈ t.domain) (hne : y ∉ range i) :
    0 < rad t y := by
  let q := t.chart.symm ⟨y,hy⟩
  rw [rad,dite_eq_left hy]
  apply g.positive
  change q.val.2 ≠ 0
  intro h
  have hz : (⟨q.val.proj,0⟩ : TotalSpace (Euclidean r) E) = q.val := by rw [← h]
  have hm := hz.symm ▸ q.property
  refine hne ⟨q.val.proj,?_⟩
  rw [← t.zero _ hm, show (⟨_,hm⟩ : disk g t.radius) = q from Subtype.ext hz]
  simp [q]

theorem trap : trapping.{u,v,w,z} := by
  intro n m r a b A M _ _ S T ι E _ _ _ B g i t k L D X V I γ p
    hV hI hγ K c _ _ hc hv J η hη H hH hi hj hk s hs hd he hr
  let := T.topologicalManifold.hausdorff
  let G := {u | γ u ∈ subdisk t K c ∧ proj t p (γ u) = η u ∧ rad t (γ u) = rad t (γ s)}
  have diskMem (u : ℝ) (hu : γ u ∈ t.domain) (huK : η u ∈ interior K)
      (eq : proj t p (γ u) = η u) (er : rad t (γ u) = rad t (γ s)) : u ∈ G := by
    refine ⟨⟨⟨_,hu⟩,?_,rfl⟩,eq,er⟩
    have mK := interior_subset huK
    rw [← eq] at mK
    have mr := (er.trans_le hr.le)
    simpa [proj,rad,hu] using And.intro mK mr
  have step : closure G ∩ H ⊆ interior G := by
    rintro x ⟨hx,hxH⟩
    have cx := hγ.1.continuousAt (hI.mem_nhds (hi hxH))
    have xd : γ x ∈ subdisk t K c := by
      by_contra hn
      obtain ⟨y,hy,hg⟩ := mem_closure_iff_nhds.mp hx _
        (cx.preimage_mem_nhds (hc.isClosed.isOpen_compl.mem_nhds hn))
      exact hy hg.1
    have xt : γ x ∈ t.domain := by
      obtain ⟨z,_,hz⟩ := xd
      exact hz ▸ z.property
    have ce := hη.1.continuousAt (J.isOpen.mem_nhds (hj hxH))
    have hn : ∀ᶠ y in 𝓝 x, y ∈ I ∧ y ∈ J.carrier ∧ γ y ∈ V ∧ γ y ∈ t.domain ∧
        η y ∈ interior K :=
      (hI.eventually_mem (hi hxH)).and
        ((J.isOpen.eventually_mem (hj hxH)).and
        ((cx.eventually (hV.eventually_mem (hv xd))).and
        ((cx.eventually (t.open_domain.eventually_mem xt)).and
        (ce.eventually (isOpen_interior.eventually_mem (hk hxH))))))
    obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp hn
    have hm := Metric.mem_ball_self (x := x) hε
    have pc := (convex_ball x ε).isPreconnected
    let W : D13Unified.OpenTimeInterval :=
      ⟨⟨Metric.ball x ε,⟨x,hm⟩,pc.ordConnected⟩,Metric.isOpen_ball⟩
    have hp : IsIntegralCurveOn X W.carrier (proj t p ∘ γ) :=
      ⟨(coords t p).1.comp (hγ.1.mono fun _ h => (hb h).1) (fun _ h => (hb h).2.2.2.1),
       fun u h => (hγ.2 u (hb h).1 (hb h).2.2.1 (hb h).2.2.2.1).2⟩
    have dr : ∀ u ∈ W.carrier, HasDerivAt (rad t ∘ γ) 0 u :=
      fun u h => (hγ.2 u (hb h).1 (hb h).2.2.1 (hb h).2.2.2.1).1
    obtain ⟨y,hy,hg⟩ := mem_closure_iff_nhds.mp hx W.carrier (Metric.ball_mem_nhds _ hε)
    have eq := Flow.curves.2.1 L D X W J _ _ hp hη y ⟨hy,(hb hy).2.1⟩ hg.2.1
    apply mem_interior_iff_mem_nhds.mpr
    apply mem_of_superset (Metric.ball_mem_nhds x hε)
    intro u hu
    apply diskMem u (hb hu).2.2.2.1 (hb hu).2.2.2.2 (eq ⟨hu,(hb hu).2.1⟩)
    exact (W.isOpen.is_const_of_deriv_eq_zero pc
      (fun z hz => (dr z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (dr z hz).deriv) hu hy).trans hg.2.2
  have start := diskMem s hd (hk hs) he rfl
  have sub := hH.subset_of_closure_inter_subset (u := interior G) isOpen_interior
    ⟨s,hs,step ⟨subset_closure start,hs⟩⟩
    (fun _ h => step ⟨closure_mono interior_subset h.1,h.2⟩)
  exact fun _ hu => show _ ∈ G from interior_subset (sub hu)

open MaximalFlowData

/-- Both time directions use the same late index. The time interval for
comparison is centered at that index and contains the limiting time. -/
theorem noLimit : exclusion.{u,v,w,z} := by
  intro n m r a b A M _ _ S T ι E _ _ _ B g i t k L D X V I γ p
    hV hv hI oi ctrl off τ s hi hs lim
  let := TopologicalManifold.locallyCompactSpace S.topologicalManifold
  obtain ⟨K,hK,hp,_⟩ := exists_compact_subset isOpen_univ (mem_univ p)
  obtain ⟨c,hc,compact,sub⟩ := smallDisk t V hV hv K hK
  obtain ⟨F,hF⟩ := Flow.flow.1 L D X
  obtain ⟨ho,sm⟩ := Flow.flow.2.1 L D X F hF
  have z : ((0,p) : ℝ × A) ∈ flowDomain F := (hF p).1
  have zp : flow F (0,p) ∈ interior K := by
    change F.curve p 0 ∈ interior K
    rwa [(hF p).2.1]
  obtain ⟨U,hU,W,hW,hw⟩ := mem_nhds_prod_iff.mp
    (inter_mem (ho.mem_nhds z) ((sm _ z).1.preimage_mem_nhds (isOpen_interior.mem_nhds zp)))
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp hU
  have hd := (STube.containsCenter t).1 (mem_range_self p)
  obtain ⟨ep,er⟩ := (STube.containsCenter t).2 p hd
  have lp : Tendsto (proj t p ∘ (γ ∘ s)) atTop (𝓝 p) := by
    have h := ((coords t p).1.continuousAt (t.open_domain.mem_nhds hd)).tendsto.comp lim
    simpa only [proj, dite_eq_left hd, ep] using h
  have lr : Tendsto (rad t ∘ (γ ∘ s)) atTop (𝓝 0) := by
    have h := ((coords t p).2.continuousAt (t.open_domain.mem_nhds hd)).tendsto.comp lim
    simpa only [rad, dite_eq_left hd, er] using h
  obtain ⟨j,hj,hdj,hwj,hrj⟩ := ((hs.eventually (Metric.ball_mem_nhds τ hδ)).and
    ((lim.eventually (t.open_domain.eventually_mem hd)).and
      ((lp.eventually hW).and (lr.eventually (gt_mem_nhds (pow_pos hc 2)))))).exists
  let q := proj t p (γ (s j))
  let H := I ∩ Metric.ball (s j) δ
  have near (x : ℝ) (hx : x ∈ H) :
      -(s j) + x ∈ (F.interval q).carrier ∧ F.curve q (-(s j) + x) ∈ interior K := by
    have hm : -(s j) + x ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, add_comm, ← sub_eq_add_neg]
      exact (Real.dist_eq x (s j)) ▸ (Metric.mem_ball.mp hx.2)
    exact hw (show (-(s j) + x,q) ∈ U ×ˢ W from ⟨hb hm,hwj⟩)
  have cv := MaximalFlow.integralCurve_translate (I := F.interval q) (hF q).2.2.1 (-(s j))
  have init : q = F.curve q (-(s j) + s j) := by rw [neg_add_cancel,(hF q).2.1]
  have stay := trap t X V I γ p hV hI ctrl K c hK hc compact sub _ _ cv H
    (oi.inter (convex_ball (s j) δ).isPreconnected.ordConnected).isPreconnected
    inter_subset_left (fun x hx => (near x hx).1) (fun x hx => (near x hx).2)
    (s j) ⟨hi j,Metric.mem_ball_self hδ⟩ hdj init hrj
  have pos := radPos t hdj (off _ (hi j))
  have tail := hs.eventually (Metric.isOpen_ball.eventually_mem (Metric.mem_ball_comm.mp hj))
  obtain ⟨l,hl,lt⟩ := (tail.and (lr.eventually (gt_mem_nhds pos))).exists
  exact lt.ne (stay (s l) ⟨hi l,hl⟩).2.2

end
end JointTopology.NoEscape
