import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SOverContinuityStep
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SOverExistence
import Batteries.Tactic.OpenPrivate

namespace JointTopology.OverFlow
open Whitney Control AmbientTubes ControlOver TargetFlow SmoothManifolds ModelData
  MaximalFlowData Set Filter NoEscape
open scoped Topology
open private TargetFlow.center TargetFlow.diskLimit TargetFlow.uniformSegment TargetFlow.represent
  from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C8_11
universe u v w z a b c d

private lemma uniformNear {A : Type*} {B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {K : Set A} (hk : IsCompact K) {x : B} (P : A → B → Prop)
    (hp : ∀ a ∈ K, ∀ᶠ q : A × B in 𝓝 (a,x), P q.1 q.2) :
    ∀ᶠ y in 𝓝 x, ∀ a ∈ K, P a y := by
  obtain ⟨V,W,_,hw,hV,hW,sub⟩ := generalized_tube_lemma hk
    (isCompact_singleton (x := x)) (isOpen_interior (s := {q : A × B | P q.1 q.2}))
    (by
      rintro ⟨a,y⟩ ⟨ha,hy⟩
      change y = x at hy
      subst y
      exact mem_interior_iff_mem_nhds.mpr (hp a ha))
  filter_upwards [hw.mem_nhds (hW (mem_singleton x))] with y hy
  exact fun a ha => interior_subset (s := {q : A × B | P q.1 q.2}) (a := (a,y)) (sub (show (a,y) ∈ V ×ˢ W from ⟨hV ha,hy⟩))

variable {n r : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n k M} {X : Set M} {ι : Type w} {D : Stratification S X ι}
  {i : ι} {P : Set (ModelData.Euclidean r)} {h : X → P} {b₀ : ModelData.Euclidean r}
  {Ψ : ℝ × X → X} {Q : ∀ j, Presentation (D.piece j)}
  {Z : ∀ j, VectorFieldData.SmoothField (Q j).bundle}
  {F : ∀ j, CurveFamily (D.piece j).carrier}

private lemma incidentOpen (D : Stratification S X ι) (i : ι) (closed : IsClosed X) :
    ∃ O : Set M, IsOpen O ∧ (D.piece i).carrier ⊆ O ∧
      ∀ j, i ≠ j → ∀ y : (D.piece j).carrier, y.val ∈ O → Incident X (D.piece i) (D.piece j) := by
  let C := fun j => closure {x : X | x.val ∈ (D.piece j).carrier}
  let J := {j | i ≠ j ∧ ¬ Incident X (D.piece i) (D.piece j)}
  let Bad := ⋃ j : J, C j.val
  have cb : IsClosed Bad := (D.locallyFinite.closure.comp_injective
    (Subtype.val_injective (p := fun j => j ∈ J))).isClosed_iUnion (fun _ => isClosed_closure)
  refine ⟨(Subtype.val '' Bad)ᶜ,(closed.isClosedEmbedding_subtypeVal.isClosedMap _ cb).isOpen_compl,
    ?_,?_⟩
  · rintro _ hx ⟨x,hb,rfl⟩
    obtain ⟨⟨j,hj⟩,hc⟩ := mem_iUnion.mp hb
    have ne : (D.piece i).carrier ≠ (D.piece j).carrier := fun e =>
      disjoint_left.mp (D.disjoint hj.1) hx (e ▸ hx)
    exact hj.2 ⟨ne,x.val,hx,x.property,
      (closure_minimal (show {y : X | y.val ∈ (D.piece j).carrier} ⊆
        Subtype.val ⁻¹' closure (D.piece j).carrier from fun _ hy => subset_closure hy)
        (isClosed_closure.preimage continuous_subtype_val)) hc⟩
  · intro j ne y hy
    by_contra hn
    exact hy ⟨inclusion D j y,mem_iUnion.mpr ⟨⟨j,ne,hn⟩,subset_closure y.property⟩,rfl⟩

private lemma avoidHigher (op : IsOpen P) (ch : Continuous h)
    (pres : ∀ j y t, (h (inclusion D j y)).val + t • b₀ ∈ P →
      (Ψ (t,inclusion D j y)).val ∈ (D.piece j).carrier)
    (laws : ∀ x s, (h x).val + s • b₀ ∈ P →
      (h (Ψ (s,x))).val = (h x).val + s • b₀ ∧ Ψ (-s,Ψ (s,x)) = x)
    (ih : ∀ j, (D.piece i).dim < (D.piece j).dim →
      ∀ y t, (h (inclusion D j y)).val + t • b₀ ∈ P →
        ContinuousWithinAt Ψ {q | (h q.2).val + q.1 • b₀ ∈ P} (t,inclusion D j y))
    (p : (D.piece i).carrier) {I : Set ℝ} (hi : IsCompact I)
    {C : Set X} (hc : IsCompact C)
    (high : ∀ j y, inclusion D j y ∈ C → (D.piece i).dim < (D.piece j).dim) :
    ∀ᶠ x in 𝓝 (inclusion D i p), ∀ s ∈ I, (h x).val + s • b₀ ∈ P → Ψ (s,x) ∉ C := by
  let := S.topologicalManifold.hausdorff
  let base : ℝ × X → ModelData.Euclidean r := fun q => (h q.2).val + q.1 • b₀
  have cb : Continuous base :=
    (continuous_subtype_val.comp (ch.comp continuous_snd)).add (continuous_fst.smul continuous_const)
  suffices ∀ᶠ x in 𝓝 (inclusion D i p), ∀ q ∈ I ×ˢ C,
      (h x).val + q.1 • b₀ ∈ P → Ψ (q.1,x) ≠ q.2 by
    exact this.mono fun x hx s hs ha hm => hx (s,Ψ (s,x)) ⟨hs,hm⟩ ha rfl
  apply uniformNear (hi.prod hc)
  rintro ⟨s,b⟩ ⟨_,hb⟩
  obtain ⟨j,y,rfl⟩ := TargetFlow.represent D b
  let rev : (ℝ × X) × X → ℝ × X := fun q => (-q.1.1,q.1.2)
  have cr : Continuous rev := (continuous_fst.fst.neg).prodMk continuous_fst.snd
  let q₀ := ((s,inclusion D j y),inclusion D i p)
  have back (q : (ℝ × X) × X) (ha : (h q.2).val + q.1.1 • b₀ ∈ P)
      (e : Ψ (q.1.1,q.2) = q.1.2) :
      base (rev q) = (h q.2).val ∧ Ψ (rev q) = q.2 := by
    obtain ⟨v,w⟩ := laws _ _ ha
    rw [e] at v w
    refine ⟨?_,w⟩
    simp [base,rev,v]
  by_cases ha : base (rev q₀) = (h q₀.2).val
  · have mem : base (rev q₀) ∈ P := ha.symm ▸ (h q₀.2).property
    have ct : ContinuousAt Ψ (rev q₀) := (ih j (high j y hb) y (-s) mem).continuousAt
      ((op.preimage cb).mem_nhds mem)
    have ne : (Ψ ∘ rev) q₀ ≠ q₀.2 := by
      intro eq
      have hy := pres j y (-s) mem
      change ((Ψ ∘ rev) q₀).val ∈ _ at hy
      rw [eq] at hy
      have ij : i ≠ j := fun e => (high j y hb).ne (by rw [e])
      exact disjoint_left.mp (D.disjoint ij) p.property hy
    filter_upwards [((ct.comp (x := q₀) cr.continuousAt).ne_iff_eventually_ne
      continuous_snd.continuousAt).mp ne] with q hq
    exact fun hq' eq => hq (back q hq' eq).2
  · have cd : Continuous (fun q : (ℝ × X) × X => (h q.2).val) :=
      continuous_subtype_val.comp (ch.comp continuous_snd)
    filter_upwards [(((cb.comp cr).continuousAt (x := q₀)).ne_iff_eventually_ne
      cd.continuousAt).mp ha] with q hq
    exact fun hq' eq => hq (back q hq' eq).1

/-- Continuation on a connected time set. At a putative first boundary
point, the projected equation continues uniquely and the side is excluded. -/
private lemma continueProjection {A : Stratum S} (B : StratumTube.{u,a,b} A)
    {R : Presentation A} {W : VectorFieldData.SmoothField R.bundle}
    {L : CurveFamily A.carrier} (hf : IsMaximalFamily W L)
    (p : A.carrier) {V : Set M} (ho : IsOpen V) (sub : V ⊆ B.tube.domain)
    {K : Set A.carrier} {c : ℝ} (ck : IsCompact (subdisk B.tube K c))
    (inside : subdisk B.tube K c ⊆ V)
    (γ : ℝ → M) (J : D13Unified.OpenTimeInterval)
    (cg : ContinuousOn γ J.carrier)
    (vel : ∀ s ∈ J.carrier, γ s ∈ V → Velocity R W (proj B.tube p ∘ γ) s)
    (H : Set ℝ) (hc : IsPreconnected H) (hz : 0 ∈ H) (hj : H ⊆ J.carrier)
    (y : A.carrier)
    (stay : ∀ s ∈ H, s ∈ (L.interval y).carrier ∧ L.curve y s ∈ interior K)
    (init : γ 0 ∈ B.tube.domain) (eq : proj B.tube p (γ 0) = y)
    (small : rad B.tube (γ 0) < c^2)
    (side : ∀ s ∈ H, γ s ∈ subdisk B.tube K c → rad B.tube (γ s) < c^2) :
    ∀ s ∈ H, γ s ∈ subdisk B.tube K c ∧ proj B.tube p (γ s) = L.curve y s := by
  let := S.topologicalManifold.hausdorff
  let G := {s | γ s ∈ subdisk B.tube K c ∧ proj B.tube p (γ s) = L.curve y s}
  have put (s) (hd : γ s ∈ B.tube.domain) (hk : L.curve y s ∈ interior K)
      (he : proj B.tube p (γ s) = L.curve y s) (hr : rad B.tube (γ s) < c^2) : s ∈ G := by
    refine ⟨⟨⟨_,hd⟩,?_,rfl⟩,he⟩
    rw [← he] at hk
    simpa [proj,rad,hd] using And.intro (interior_subset hk) hr.le
  have sol := (hf y).2.2.1
  have extend : closure G ∩ H ⊆ interior G := by
    rintro s ⟨hs,h⟩
    have ca := cg.continuousAt (J.isOpen.mem_nhds (hj h))
    have hd : γ s ∈ subdisk B.tube K c := by
      by_contra hn
      obtain ⟨_,h₁,h₂⟩ := mem_closure_iff_nhds.mp hs _
        (ca.preimage_mem_nhds (ck.isClosed.isOpen_compl.mem_nhds hn))
      exact h₁ h₂.1
    have lj := (L.interval y).isOpen.mem_nhds (stay s h).1
    have cr := ((NoEscape.coords B.tube p).2.continuousAt
      (B.tube.open_domain.mem_nhds (sub (inside hd)))).comp ca
    have near : ∀ᶠ t in 𝓝 s, t ∈ J.carrier ∧ γ t ∈ V ∧ t ∈ (L.interval y).carrier ∧
        L.curve y t ∈ interior K ∧ rad B.tube (γ t) < c^2 :=
      (J.isOpen.eventually_mem (hj h)).and ((ca.eventually (ho.eventually_mem (inside hd))).and
        (Eventually.and lj (((sol.1.continuousAt lj).eventually
          (isOpen_interior.eventually_mem (stay s h).2)).and
            (cr.eventually (gt_mem_nhds (side s h hd))))))
    obtain ⟨ε,he,hb⟩ := Metric.mem_nhds_iff.mp near
    let I : D13Unified.OpenTimeInterval :=
      ⟨⟨Metric.ball s ε,⟨s,Metric.mem_ball_self he⟩,
        (convex_ball s ε).isPreconnected.ordConnected⟩,Metric.isOpen_ball⟩
    have hp : IntegralCurveData.IsIntegralCurveOn W I.carrier (proj B.tube p ∘ γ) :=
      ⟨fun t ht => (vel t (hb ht).1 (hb ht).2.1).1.continuousWithinAt,
        fun t ht => (vel t (hb ht).1 (hb ht).2.1).2⟩
    obtain ⟨z,hz',hg⟩ := mem_closure_iff_nhds.mp hs I.carrier (Metric.ball_mem_nhds _ he)
    have same := Flow.curves.2.1 R.atlas R.bundle W I (L.interval y) _ _ hp sol z
      ⟨hz',(hb hz').2.2.1⟩ hg.2
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [Metric.ball_mem_nhds s he] with t ht
    obtain ⟨_,hv,hl,hk,hr⟩ := hb ht
    exact put t (sub hv) hk (same ⟨ht,hl⟩) hr
  have start := put 0 init (stay 0 hz).2 (eq.trans (hf y).2.1.symm) small
  have all := hc.subset_of_closure_inter_subset (u := interior G) isOpen_interior
    ⟨0,hz,extend ⟨subset_closure start,hz⟩⟩
    (fun _ h => extend ⟨closure_mono interior_subset h.1,h.2⟩)
  exact fun _ hs => show _ ∈ G from interior_subset (all hs)

private lemma nearCenter {A : Stratum S} (B : StratumTube.{u,a,b} A)
    (p : A.carrier) (K : Set A.carrier) (hp : p ∈ interior K)
    {c : ℝ} (hc : 0 < c) : subdisk B.tube K c ∈ 𝓝 p.val := by
  have hd := (STube.containsCenter B.tube).1 (mem_range_self p)
  have ho := B.tube.open_domain.mem_nhds hd
  obtain ⟨cp,cr⟩ := NoEscape.coords B.tube p
  obtain ⟨ep,er⟩ := TargetFlow.center A B p p
  have hk : proj B.tube p p.val ∈ interior K := ep.symm ▸ hp
  have hr : rad B.tube p.val < c^2 := er.trans_lt (pow_pos hc _)
  filter_upwards [ho,(cp.continuousAt ho).eventually (isOpen_interior.eventually_mem hk),
    (cr.continuousAt ho).eventually (gt_mem_nhds hr)] with y hy h₁ h₂
  refine ⟨⟨y,hy⟩,?_,rfl⟩
  simpa [proj,rad,hy] using And.intro (interior_subset h₁) h₂.le

private lemma stepAt (closed : IsClosed X) (op : IsOpen P) (ch : Continuous h)
    (hf : ∀ j, IsMaximalFamily (Z j) (F j))
    (dom : ∀ j x s, s ∈ ((F j).interval x).carrier ↔
      (h (inclusion D j x)).val + s • b₀ ∈ P)
    (agree : ∀ j x s, s ∈ ((F j).interval x).carrier →
      Ψ (s,inclusion D j x) = inclusion D j ((F j).curve x s))
    (laws : ∀ x s, (h x).val + s • b₀ ∈ P →
      (h (Ψ (s,x))).val = (h x).val + s • b₀ ∧ Ψ (-s,Ψ (s,x)) = x)
    (ih : ∀ j, (D.piece i).dim < (D.piece j).dim →
      ∀ y t, (h (inclusion D j y)).val + t • b₀ ∈ P →
        ContinuousWithinAt Ψ {q | (h q.2).val + q.1 • b₀ ∈ P} (t,inclusion D j y))
    (B : StratumTube.{u,a,b} (D.piece i)) (p : (D.piece i).carrier)
    (V : Set M) (ov : IsOpen V) (hv : (D.piece i).carrier ⊆ V)
    (sub : V ⊆ B.tube.domain)
    (vel : ∀ j, Incident X (D.piece i) (D.piece j) →
      ∀ y s, s ∈ ((F j).interval y).carrier → ((F j).curve y s).val ∈ V →
        Velocity (Q i) (Z i) (proj B.tube p ∘ Subtype.val ∘ (F j).curve y) s)
    (t : ℝ) (ht : (h (inclusion D i p)).val + t • b₀ ∈ P) :
    ContinuousAt Ψ (t,inclusion D i p) := by
  let := TopologicalManifold.locallyCompactSpace (D.piece i).smooth.topologicalManifold
  let π := proj B.tube p
  let ρ := rad B.tube
  let q₀ := (t,inclusion D i p)
  let I := uIcc 0 t ∪ Metric.closedBall t 1
  have ci : IsCompact I := isCompact_uIcc.union (isCompact_closedBall _ _)
  have time : ∀ᶠ q in 𝓝 q₀, uIcc 0 q.1 ⊆ I := by
    filter_upwards [(continuous_fst.tendsto q₀).eventually
      (Metric.closedBall_mem_nhds t zero_lt_one)] with q hq
    exact (uIcc_subset_uIcc_union_uIcc (b := t)).trans (union_subset_union_right _
      ((convex_closedBall t 1).isPreconnected.ordConnected.uIcc_subset
        (Metric.mem_closedBall_self zero_le_one) hq))
  have allowed : ∀ᶠ q in 𝓝 q₀, (h q.2).val + q.1 • b₀ ∈ P :=
    (((continuous_subtype_val.comp (ch.comp continuous_snd)).add
      (continuous_fst.smul continuous_const)).tendsto q₀).eventually (op.eventually_mem ht)
  have ht' := (dom i p t).mpr ht
  obtain ⟨ofl,sm⟩ := Flow.flow.2.1 _ _ _ _ (hf i)
  obtain ⟨K,hk,stay⟩ := TargetFlow.uniformSegment (F i) ofl
    (fun q hq => (sm q hq).1.continuousWithinAt) p t (hf i p).1 ht'
  obtain ⟨O,oo,ho,inc⟩ := incidentOpen D i closed
  obtain ⟨c,hc,ck,inside⟩ := smallDisk B.tube (V ∩ O) (ov.inter oo)
    (by rintro _ ⟨y,rfl⟩; exact ⟨hv y.property,ho y.property⟩) K hk
  let C := subdisk B.tube K c
  have cd : C ⊆ B.tube.domain := fun _ h => sub (inside h).1
  have pres : ∀ j y s, (h (inclusion D j y)).val + s • b₀ ∈ P →
      (Ψ (s,inclusion D j y)).val ∈ (D.piece j).carrier := by
    intro j y s hs
    rw [agree _ _ _ ((dom j y s).mpr hs)]
    exact ((F j).curve y s).property
  have away (ε : ℝ) (he : 0 < ε) : ∀ᶠ q in 𝓝 q₀, ∀ s ∈ I,
      (h q.2).val + s • b₀ ∈ P → (Ψ (s,q.2)).val ∈ C → ρ (Ψ (s,q.2)).val < ε := by
    let W := interior {x | ρ x < ε}
    have cc := closed.isClosedEmbedding_subtypeVal.isCompact_preimage
      (ck.inter_right (show IsClosed Wᶜ from isOpen_interior.isClosed_compl))
    have high : ∀ j y, inclusion D j y ∈ Subtype.val ⁻¹' (C ∩ Wᶜ) →
        (D.piece i).dim < (D.piece j).dim := by
      intro j y hy
      by_cases e : i = j
      · subst j
        apply False.elim
        apply hy.2
        apply mem_interior_iff_mem_nhds.mpr
        exact ((NoEscape.coords B.tube p).2.continuousAt
          (B.tube.open_domain.mem_nhds (cd hy.1))).eventually
          (gt_mem_nhds ((TargetFlow.center _ B p y).2.trans_lt he))
      exact (D.frontier i j (inc j e y (inside hy.1).2)).2
    filter_upwards [(continuous_snd.tendsto q₀).eventually
      (avoidHigher op ch pres laws ih p ci cc high)] with q hq
    intro s hs ha hm
    have hw : (Ψ (s,q.2)).val ∈ W := by
      by_contra hn
      exact hq s hs ha ⟨hm,hn⟩
    exact interior_subset (s := {x | ρ x < ε}) (a := (Ψ (s,q.2)).val) hw
  have lm : Tendsto (fun q : ℝ × X => q.2.val) (𝓝 q₀) (𝓝 p.val) :=
    (continuous_subtype_val.comp continuous_snd).tendsto q₀
  have hd := B.tube.open_domain.mem_nhds (sub (hv p.property))
  have lp : Tendsto (fun q : ℝ × X => π q.2.val) (𝓝 q₀) (𝓝 p) := by
    have hp := ((NoEscape.coords B.tube p).1.continuousAt hd).tendsto.comp lm
    rwa [(TargetFlow.center _ B p p).1] at hp
  have lr : Tendsto (fun q : ℝ × X => ρ q.2.val) (𝓝 q₀) (𝓝 0) := by
    have hr := ((NoEscape.coords B.tube p).2.continuousAt hd).tendsto.comp lm
    rwa [(TargetFlow.center _ B p p).2] at hr
  have pair := (continuous_fst.tendsto q₀).prodMk_nhds lp
  have ev : ∀ᶠ q in 𝓝 q₀, (Ψ q).val ∈ C ∧ π (Ψ q).val = (F i).curve (π q.2.val) q.1 := by
    filter_upwards [allowed,time,pair.eventually stay,away _ (pow_pos hc 2),
      lm.eventually (oo.eventually_mem (ho p.property)),lm.eventually hd,
      lr.eventually (gt_mem_nhds (pow_pos hc 2))] with q ha htime hs he hO hdom hr
    rcases q with ⟨s,x⟩
    obtain ⟨j,y,rfl⟩ := TargetFlow.represent D x
    have endpt := (dom j y s).mpr ha
    rw [agree j y s endpt]
    change ∀ u ∈ uIcc 0 s, u ∈ ((F i).interval (π y.val)).carrier ∧
      (F i).curve (π y.val) u ∈ interior K at hs
    by_cases e : i = j
    · subst j
      have ey : π y.val = y := (TargetFlow.center _ B p y).1
      rw [ey] at hs
      let z := (F i).curve y s
      change z.val ∈ C ∧ π z.val = (F i).curve (π y.val) s
      rw [ey]
      exact ⟨mem_of_mem_nhds (nearCenter B z K (hs s right_mem_uIcc).2 hc),
        (TargetFlow.center _ B p z).1⟩
    have ij := inc j e y hO
    have seg := ((F j).interval y).ordConnected.uIcc_subset (hf j y).1 endpt
    let γ := Subtype.val ∘ (F j).curve y
    have zero : γ 0 = y.val := congrArg Subtype.val (hf j y).2.1
    have side : ∀ u ∈ uIcc 0 s, γ u ∈ C → ρ (γ u) < c^2 := by
      intro u hu
      have h' := he u (htime hu) ((dom j y u).mp (seg hu))
      change (Ψ (u,inclusion D j y)).val ∈ C → ρ (Ψ (u,inclusion D j y)).val < c^2 at h'
      rw [agree j y u (seg hu)] at h'
      exact h'
    exact continueProjection B (hf i) p ov sub ck (fun _ h => (inside h).1) γ
      ((F j).interval y) (continuous_subtype_val.comp_continuousOn (hf j y).2.2.1.1)
      (vel j ij y) _ isPreconnected_uIcc left_mem_uIcc seg _ hs
      (by rw [zero]; exact hdom) (by rw [zero]) (by rw [zero]; exact hr)
      side s right_mem_uIcc
  change Tendsto Ψ (𝓝 q₀) (𝓝 (Ψ (t,inclusion D i p)))
  rw [agree i p t ht']
  apply tendsto_subtype_rng.mpr
  refine TargetFlow.diskLimit _ B p ((F i).curve p t) (fun q => (Ψ q).val)
    C ck cd (ev.mono fun _ h => h.1) ?_ ?_
  · exact ((sm (t,p) ht').1.tendsto.comp pair).congr' (ev.mono fun _ h => h.2.symm)
  apply tendsto_order.mpr
  constructor
  · intro ε he
    filter_upwards [ev] with q hq
    by_cases hy : (Ψ q).val ∈ range (Subtype.val : (D.piece i).carrier → M)
    · obtain ⟨y,hy⟩ := hy
      exact he.trans_eq (by rw [Function.comp_apply,show (Ψ q).val = y.val from hy.symm]
                            exact (TargetFlow.center _ B p y).2.symm)
    exact he.trans (radPos B.tube (cd hq.1) hy)
  · intro ε he
    filter_upwards [ev,time,allowed,away ε he] with q hq htime ha hε
    exact hε q.1 (htime right_mem_uIcc) ha hq.1

theorem continuityStep : continuityStepType.{u,v,w,z,a,b,c,d} := by
  intro n m r k l M N _ _ S R X Y ι κ D E U T g G ξ' ξ P h b₀ Q Z F Ψ
    closed op ch ctrl src hf dom agree laws i ih p
  let B := allTubes D U i
  have cont : ∀ t, (h (inclusion D i p)).val + t • b₀ ∈ P →
      ContinuousAt Ψ (t,inclusion D i p) := by
    by_cases low : Lower D i
    · obtain ⟨V,ov,hv,sub,der⟩ := tubeVelocity ctrl src i low
      apply stepAt closed op ch hf dom agree laws ih B p V ov hv sub
      exact fun j ij y s hs hv' => (der j ij _ s hv' (velocity (hf j) y s hs)).2 p
    -- Only the same-stratum smooth dependence case of stepAt can occur.
    apply stepAt closed op ch hf dom agree laws ih B p B.tube.domain B.tube.open_domain
      (fun x hx => (STube.containsCenter B.tube).1 (mem_range_self (⟨x,hx⟩ : (D.piece i).carrier)))
      (Subset.refl _)
    exact fun j ij => (low ⟨j,ij⟩).elim
  refine ⟨cont,?_⟩
  intro I hi _ _ hi' K hk orbit
  obtain ⟨δ,hd,compact⟩ := STubeShrink.tubeCompact B.tube K hk
  refine ⟨δ,hd,fun c hc hcd => ⟨(compact c hc.le hcd).2,?_⟩⟩
  apply uniformNear hi
  intro t ht
  have ha := (dom i p t).mp (hi' ht)
  have al : ∀ᶠ q : ℝ × X in 𝓝 (t,inclusion D i p), (h q.2).val + q.1 • b₀ ∈ P :=
    (((continuous_subtype_val.comp (ch.comp continuous_snd)).add
      (continuous_fst.smul continuous_const)).tendsto (t,inclusion D i p)).eventually
        (op.eventually_mem ha)
  have lim := (continuous_subtype_val.tendsto _).comp (cont t ha).tendsto
  rw [agree i p t (hi' ht)] at lim
  exact al.and (lim.eventually (nearCenter B _ K (orbit ht) hc))

end JointTopology.OverFlow
