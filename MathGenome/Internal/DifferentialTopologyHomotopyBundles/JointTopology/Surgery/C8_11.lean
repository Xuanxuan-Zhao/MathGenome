import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_11
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STargetExistence
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.FiniteRegularity

namespace JointTopology.TargetFlow
open SmoothManifolds ModelData Whitney Control MaximalFlowData Set Filter NoEscape
open scoped Topology
noncomputable section
universe u v w z

private lemma uniformSegment {A : Type u} [TopologicalSpace A] [LocallyCompactSpace A]
    (F : CurveFamily A) (ho : IsOpen (flowDomain F))
    (hc : ContinuousOn (flow F) (flowDomain F))
    (a : A) (t : ℝ) (hz : 0 ∈ (F.interval a).carrier) (ht : t ∈ (F.interval a).carrier) :
    ∃ K : Set A, IsCompact K ∧ ∀ᶠ q : ℝ × A in 𝓝 (t,a),
      ∀ r ∈ uIcc 0 q.1, (r,q.2) ∈ flowDomain F ∧ flow F (r,q.2) ∈ interior K := by
  have sub := (F.interval a).ordConnected.uIcc_subset hz ht
  have ck := isCompact_uIcc.image_of_continuousOn
    (hc.comp (continuous_id.prodMk continuous_const).continuousOn
      (show MapsTo (fun r => (r,a)) (uIcc 0 t) (flowDomain F) from fun _ h => sub h))
  obtain ⟨K,hK,hi,_⟩ := exists_compact_between ck isOpen_univ (subset_univ _)
  have op : IsOpen (flowDomain F ∩ flow F ⁻¹' interior K) :=
    isOpen_iff_mem_nhds.mpr fun q hq => inter_mem (ho.mem_nhds hq.1)
      ((hc q hq.1).continuousAt (ho.mem_nhds hq.1) |>.preimage_mem_nhds
        (isOpen_interior.mem_nhds hq.2))
  obtain ⟨U,W,hu,hw,hU,hW,h⟩ := generalized_tube_lemma isCompact_uIcc
    (isCompact_singleton (x := a)) op (by
      rintro ⟨r,y⟩ ⟨hr,hy⟩
      change y = a at hy
      subst y
      exact ⟨sub hr,hi ⟨r,hr,rfl⟩⟩ : uIcc 0 t ×ˢ {a} ⊆ _)
  obtain ⟨δ,hd,hb⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds (hU right_mem_uIcc))
  refine ⟨K,hK,?_⟩
  filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds t hd)
    (hw.mem_nhds (hW (mem_singleton a)))] with q hq
  intro r hr
  apply h (show (r,q.2) ∈ U ×ˢ W from ⟨?_,hq.2⟩)
  rcases (uIcc_subset_uIcc_union_uIcc (b := t) hr) with h₁|h₂
  · exact hU h₁
  · exact hb ((convex_ball t δ).isPreconnected.ordConnected.uIcc_subset
      (Metric.mem_ball_self hd) hq.1 h₂)

variable {n m : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n k M} {X : Set M} {ι : Type v}
  {D : Stratification S X ι} {T : System.{u,v,w,z} D}
  {R : ∀ i, Presentation (D.piece i)}
  {Y : ∀ i, VectorFieldData.SmoothField (R i).bundle}
  {P : Set (ModelData.Euclidean m)} {f : X → P} {b : ModelData.Euclidean m}
  {i : ι}

private lemma center (A : Stratum S) (B : StratumTube.{u,w,z} A) (p x : A.carrier) :
    proj B.tube p x.val = x ∧ rad B.tube x.val = 0 := by
  have hd := (STube.containsCenter B.tube).1 (mem_range_self x)
  rw [proj,rad,dite_eq_left hd,dite_eq_left hd]
  exact (STube.containsCenter B.tube).2 x hd

private lemma diskLimit (A : Stratum S) (B : StratumTube.{u,w,z} A) (p y : A.carrier)
    {α : Type*} {l : Filter α} (g : α → M) (C : Set M) (hc : IsCompact C)
    (sub : C ⊆ B.tube.domain) (hg : ∀ᶠ a in l, g a ∈ C)
    (hp : Tendsto (proj B.tube p ∘ g) l (𝓝 y))
    (hr : Tendsto (rad B.tube ∘ g) l (𝓝 0)) :
    Tendsto g l (𝓝 y.val) := by
  let := S.topologicalManifold.hausdorff
  let d := fun x => (proj B.tube p x, rad B.tube x)
  obtain ⟨cp,cr⟩ := coords B.tube p
  refine tendsto_nhds.mpr fun U hu hy => ?_
  have closed := ((hc.inter_right hu.isClosed_compl).image_of_continuousOn
    (show ContinuousOn d (C ∩ Uᶜ) from
      (cp.prodMk cr).mono (inter_subset_left.trans sub))).isClosed
  have out : (y,(0:ℝ)) ∉ d '' (C ∩ Uᶜ) := by
    rintro ⟨x,hx,he⟩
    have eq : rad B.tube x = 0 := congrArg Prod.snd he
    have mem : x ∈ range (Subtype.val : A.carrier → M) := by
      by_contra hn
      exact (radPos B.tube (sub hx.1) hn).ne eq.symm
    obtain ⟨q,rfl⟩ := mem
    have e := (center A B p q).1.symm.trans (congrArg Prod.fst he : proj B.tube p q.val = y)
    exact hx.2 (e.symm ▸ hy)
  filter_upwards [hg,(hp.prodMk_nhds hr).eventually
    (closed.isOpen_compl.eventually_mem out)] with a ha h
  by_contra hn
  exact h ⟨g a,⟨ha,hn⟩,rfl⟩

private lemma represent (D : Stratification S X ι) (x : X) :
    ∃ j, ∃ y, x = inclusion D j y := by
  obtain ⟨j,hj⟩ := mem_iUnion.mp (D.cover.ge x.property)
  exact ⟨j,⟨x.val,hj⟩,rfl⟩

variable (F : ∀ j, CurveFamily (D.piece j).carrier)
  (hf : ∀ j, IsMaximalFamily (Y j) (F j))
  (dom : ∀ j x s, s ∈ ((F j).interval x).carrier ↔
    (f (inclusion D j x)).val + s • b ∈ P)
  (Φ : ℝ × X → X)
  (agree : ∀ j x s, Φ (s,inclusion D j x) = inclusion D j ((F j).curve x s))

include hf dom agree in
private lemma lowerLimit (compat : Compatible D T f) (lift : Lift D T R Y P f b)
    (low : Lower D i) (a : (D.piece i).carrier) (t : ℝ)
    (ht : t ∈ ((F i).interval a).carrier) :
    ContinuousWithinAt Φ {q | (f q.2).val + q.1 • b ∈ P} (t,inclusion D i a) := by
  let := TopologicalManifold.locallyCompactSpace (D.piece i).smooth.topologicalManifold
  let B := T i low
  let π := proj B.tube a
  let ρ := rad B.tube
  let L := 𝓝[{q : ℝ × X | (f q.2).val + q.1 • b ∈ P}] (t,inclusion D i a)
  obtain ⟨U,ho,hu,sub,ctrl⟩ := lift.2 i low
  obtain ⟨op,sm⟩ := Flow.flow.2.1 _ _ _ _ (hf i)
  obtain ⟨K,hK,stay⟩ := uniformSegment (F i) op
    (fun q hq => (sm q hq).1.continuousWithinAt) a t (hf i a).1 ht
  obtain ⟨c,hc,ck,inside⟩ := smallDisk B.tube U ho
    (by rintro _ ⟨p,rfl⟩; exact hu p.property) K hK
  have hd : a.val ∈ B.tube.domain := sub (hu a.property)
  have lm : Tendsto (fun q : ℝ × X => q.2.val) L (𝓝 a.val) :=
    (continuous_subtype_val.comp continuous_snd).continuousWithinAt
  have lp : Tendsto (fun q : ℝ × X => π q.2.val) L (𝓝 a) := by
    have h := ((coords B.tube a).1.continuousAt (B.tube.open_domain.mem_nhds hd)).tendsto.comp lm
    rw [(center _ B a a).1] at h
    exact h
  have lr : Tendsto (fun q : ℝ × X => ρ q.2.val) L (𝓝 0) := by
    have h := ((coords B.tube a).2.continuousAt (B.tube.open_domain.mem_nhds hd)).tendsto.comp lm
    rw [(center _ B a a).2] at h
    exact h
  have pair := (show Tendsto Prod.fst L (𝓝 t) from
    continuous_fst.continuousWithinAt).prodMk_nhds lp
  have ev : ∀ᶠ q : ℝ × X in L,
      (Φ q).val ∈ subdisk B.tube K c ∧
      π (Φ q).val = (F i).curve (π q.2.val) q.1 ∧ ρ (Φ q).val = ρ q.2.val := by
    filter_upwards [show ∀ᶠ q : ℝ × X in L, (f q.2).val + q.1 • b ∈ P from self_mem_nhdsWithin,
      lm.eventually (B.tube.open_domain.eventually_mem hd),
      lr.eventually (gt_mem_nhds (pow_pos hc 2)),pair.eventually stay] with q hq hdq hr hs
    rcases q with ⟨s,x⟩
    obtain ⟨j,y,rfl⟩ := represent D x
    rw [agree]
    change ∀ r ∈ uIcc 0 s, r ∈ ((F i).interval (π y.val)).carrier ∧
      (F i).curve (π y.val) r ∈ interior K at hs
    by_cases e : i = j
    · subst j
      have eq : π y.val = y := (center _ B a y).1
      rw [eq] at hs
      let z := (F i).curve y s
      have hz := (STube.containsCenter B.tube).1 (mem_range_self z)
      obtain ⟨ez,rz⟩ := (STube.containsCenter B.tube).2 z hz
      have eqz := center _ B a z
      change z.val ∈ subdisk B.tube K c ∧ π z.val = (F i).curve (π y.val) s ∧
        ρ z.val = ρ y.val
      rw [eq]
      refine ⟨⟨⟨z.val,hz⟩,⟨?_,?_⟩,rfl⟩,eqz.1,eqz.2.trans (center _ B a y).2.symm⟩
      · rw [ez]
        exact interior_subset (hs s right_mem_uIcc).2
      · rw [rz]
        exact sq_nonneg _
    have inc := (compat.1 i low j e y hdq).1
    have ct : NoEscape.Controlled B.tube (Y i) U ((F j).interval y).carrier
        (Subtype.val ∘ (F j).curve y) a := by
      refine ⟨continuous_subtype_val.comp_continuousOn (hf j y).2.2.1.1,?_⟩
      intro r hrr hU _
      obtain ⟨dr,dp⟩ := ctrl j inc _ r hU (velocity (hf j) y r hrr)
      exact ⟨dr,(dp a).2⟩
    have hy := (dom j y s).mpr hq
    have init : π ((F j).curve y 0).val = (F i).curve (π y.val) 0 := by
      rw [(hf j y).2.1,(hf i _).2.1]
    have start : ((F j).curve y 0).val ∈ B.tube.domain ∧ ρ ((F j).curve y 0).val < c^2 := by
      rw [(hf j y).2.1]
      exact ⟨hdq,hr⟩
    have out := trap B.tube (Y i) U _ _ a ho ((F j).interval y).isOpen ct K c hK hc ck
      inside ((F i).interval (π y.val)) _ (hf i (π y.val)).2.2.1 (uIcc 0 s)
      isPreconnected_uIcc (((F j).interval y).ordConnected.uIcc_subset (hf j y).1 hy)
      (fun r h => (hs r h).1) (fun r h => (hs r h).2)
      0 left_mem_uIcc start.1 init start.2 s right_mem_uIcc
    simp only [Function.comp_apply,(hf j y).2.1] at out
    exact out
  change Tendsto Φ L _
  rw [agree]
  apply tendsto_subtype_rng.mpr
  refine diskLimit _ B a ((F i).curve a t) (fun q => (Φ q).val)
    _ ck (inside.trans sub) (ev.mono fun _ h => h.1) ?_ ?_
  · exact ((sm (t,a) ht).1.tendsto.comp pair).congr' (ev.mono fun _ h => h.2.1.symm)
  · exact lr.congr' (ev.mono fun _ h => h.2.2.symm)

include hf agree in
private lemma maximalLimit [Finite ι] (maxi : ¬ Lower D i) (a : (D.piece i).carrier)
    (t : ℝ) (ht : t ∈ ((F i).interval a).carrier) :
    ContinuousAt Φ (t,inclusion D i a) := by
  classical
  let L := 𝓝 (t,inclusion D i a)
  have lm : Tendsto (fun q : ℝ × X => q.2.val) L (𝓝 a.val) :=
    (continuous_subtype_val.comp continuous_snd).continuousAt
  have ev : ∀ᶠ q : ℝ × X in L, ∀ j, i ≠ j → q.2.val ∉ (D.piece j).carrier := by
    apply eventually_all.mpr
    intro j
    by_cases e : i = j
    · exact Eventually.of_forall fun _ h => (h e).elim
    have ne : (D.piece i).carrier ≠ (D.piece j).carrier := fun eq =>
      Set.disjoint_left.mp (D.disjoint e) a.property (eq ▸ a.property)
    have out : a.val ∉ closure (D.piece j).carrier := fun h =>
      maxi ⟨j,ne,a.val,a.property,(inclusion D i a).property,h⟩
    exact (lm.eventually (isClosed_closure.isOpen_compl.eventually_mem out)).mono
      fun _ h _ mem => h (subset_closure mem)
  let g : ℝ × X → (D.piece i).carrier :=
    fun q => if h : q.2.val ∈ (D.piece i).carrier then ⟨q.2.val,h⟩ else a
  have eg : ∀ᶠ q in L, q.2 = inclusion D i (g q) := by
    filter_upwards [ev] with q hq
    obtain ⟨j,hj⟩ := mem_iUnion.mp (D.cover.ge q.2.property)
    have e : i = j := Classical.byContradiction fun h => hq j h hj
    subst j
    simp only [g,dite_eq_left hj]
    rfl
  have lg : Tendsto g L (𝓝 a) := tendsto_subtype_rng.mpr
    (lm.congr' (eg.mono fun _ h => congrArg (fun x : X => x.val) h))
  have pair := (show Tendsto Prod.fst L (𝓝 t) from continuous_fst.continuousAt).prodMk_nhds lg
  have sm := (Flow.flow.2.1 _ _ _ _ (hf i)).2 (t,a) ht
  change Tendsto Φ L _
  rw [agree]
  apply tendsto_subtype_rng.mpr
  refine ((continuous_subtype_val.tendsto _).comp (sm.1.tendsto.comp pair)).congr' ?_
  filter_upwards [eg] with q hq
  exact congrArg Subtype.val ((agree i (g q) q.1).symm.trans
    (congrArg Φ (show (q.1, inclusion D i (g q)) = q from Prod.ext rfl hq.symm)))

theorem assembly : assemblyType.{u,v,w,z} := by
  classical
  intro n m k M _ S X ι D T R Y P f b fin compat cv proper lift
  choose F hf op sm laws using existence D T R Y P f b cv proper lift
  have dom := fun i x s => ((laws i x).2 s).1
  choose idx y hy using represent D
  let Φ : ℝ × X → X := fun q =>
    inclusion D (idx q.2) ((F (idx q.2)).curve (y q.2) q.1)
  have agree (j) (x : (D.piece j).carrier) (s : ℝ) :
      Φ (s,inclusion D j x) = inclusion D j ((F j).curve x s) := by
    suffices h : ∀ i (a : (D.piece i).carrier), inclusion D j x = inclusion D i a →
        inclusion D i ((F i).curve a s) = inclusion D j ((F j).curve x s) from
      h _ _ (hy _)
    intro i a he
    have eq : x.val = a.val := congrArg Subtype.val he
    have ij : i = j := by
      by_contra ne
      exact Set.disjoint_left.mp (D.disjoint ne) a.property (eq ▸ x.property)
    subst i
    rw [Subtype.ext eq]
  refine ⟨Φ,?_,fun i => ⟨F i,hf i,op i,sm i,fun x s => ⟨dom i x s,fun _ => agree i x s⟩⟩,?_⟩
  · rintro ⟨t,x⟩ ht
    obtain ⟨i,a,rfl⟩ := represent D x
    have ha := (dom i a t).mpr ht
    by_cases low : Lower D i
    · exact lowerLimit F hf dom Φ agree compat lift low a t ha
    · exact (maximalLimit F hf Φ agree low a t ha).continuousWithinAt
  intro x
  obtain ⟨i,a,rfl⟩ := represent D x
  constructor
  · rw [agree,(laws i a).1]
  intro s hs
  obtain ⟨base,inv,back,add⟩ := ((laws i a).2 s).2 ((dom i a s).mpr hs)
  rw [agree]
  refine ⟨base,(dom i _ _).mp inv,?_,fun t => ⟨?_,?_⟩⟩
  · rw [agree,back]
  · exact (dom i _ t).symm.trans ((add t).1.trans (dom i a _))
  · intro h
    rw [agree,agree,(add t).2 ((dom i a _).mpr h)]

open FiniteRegularityData TangentBundleData DifferentialData AtlasData
open SmoothManifolds.FiniteRegularity (tangentClass_eq_iff chartDerivative_id coordinateDerivative_eq)

private lemma class_inj (H : Manifold n k M) (x : M)
    (e : ModelData.ModelChart n k M) (he : e ∈ H.smoothStructure.val) (hx : x ∈ e.source) :
    Function.Injective (tangentClass _ x e he hx) := by
  intro a b h
  have eq := (tangentClass_eq_iff ⊤ le_top _ H.smoothStructure.property.1
    x e e he he hx hx a b).mp h
  rwa [chartDerivative_id e x hx, ContinuousLinearMap.id_apply] at eq

private lemma makeSection (H : Manifold n k M) (B : TangentBundleStructure H)
    (ξ : ∀ x, Tangent H x) (h : Control.SmoothField H ξ) :
    ∃ Z : VectorFieldData.SmoothField B, ∀ x e, ∀ he : e ∈ H.smoothStructure.val,
      ∀ hx : x ∈ e.source,
      tangentClass _ x e he hx (B.fiberCoordinates.equiv e he x hx (Z.val x)) = ξ x := by
  have point (x : M) : ∃ z : TangentSpace H x, ∀ d, ∀ hd : d ∈ H.smoothStructure.val,
      ∀ hy : x ∈ d.source,
      tangentClass _ x d hd hy (B.fiberCoordinates.equiv d hd x hy z) = ξ x := by
    obtain ⟨e,he,hx⟩ := H.smoothStructure.property.1.1 x
    obtain ⟨_,_,_,V,_,hv⟩ := h e he x hx
    obtain ⟨_,eq⟩ := hv.self_of_nhds
    let z := (B.fiberCoordinates.equiv e he x hx).symm (V (e x).val)
    refine ⟨z,?_⟩
    intro d hd hy
    apply Eq.trans _ eq
    symm
    apply (tangentClass_eq_iff ⊤ le_top _ H.smoothStructure.property.1
      x e d he hd hx hy _ _).mpr
    obtain ⟨U,ho,hu,F,hF,rep⟩ := chartContDiffAt_of_compatible
      (H.smoothStructure.property.1.2 e he d hd) hx hy
    have df := (hF.contDiffAt (ho.mem_nhds hu)).differentiableAt (by simp)
    have eqL : chartDerivative e d id x = fderiv ℝ F (e x).val :=
      coordinateDerivative_eq e _ x hx _ ⟨F,df.hasFDerivAt,rep⟩
    rw [eqL,TangentBundle.transition_jacobian H B.fiberCoordinates e d he hd x hx hy
      U F ho hu hF rep z, LinearEquiv.apply_symm_apply]
  choose Z hz using point
  refine ⟨⟨Z,?_⟩,hz⟩
  let := B.topology
  intro x
  obtain ⟨e,he,hx⟩ := H.smoothStructure.property.1.1 x
  obtain ⟨U,ho,hu,V,hV,hv⟩ := h e he x hx
  let w := fun y => V (e y).val
  apply TangentBundle.lift_smoothAt_of_coeff H B H (fun y => ⟨y,Z y⟩) x e he hx w
    (manifoldContDiff_id ⊤ _ H.smoothStructure.property.1 x)
    (TangentBundle.euclidean_smoothAt_of_chart H w x e he hx
      ⟨U,ho,hu,V,hV,Eventually.of_forall fun _ => rfl⟩)
  filter_upwards [hv] with y hy
  obtain ⟨hey,eq⟩ := hy
  exact ⟨hey,class_inj H y e he hey (eq.trans (hz y e he hey).symm)⟩

private lemma moveVelocity {l : ModelKind} {H : Manifold n k M} {J : Manifold n l M}
    (B : TangentBundleStructure H) (C : TangentBundleStructure J) (h : IsSmooth H J id)
    {γ : ℝ → M} {s : ℝ} (hc : ContinuousAt γ s) (v : TangentSpace H (γ s))
    (e : ModelData.ModelChart n k M) (he : e ∈ H.smoothStructure.val) (hx : γ s ∈ e.source)
    (sm : ContDiffAt ℝ (⊤ : ℕ∞) (fun t => (e (γ t)).val) s)
    (der : HasDerivAt (fun t => (e (γ t)).val) (B.fiberCoordinates.equiv e he _ hx v) s)
    (d : ModelData.ModelChart n l M) (hd : d ∈ J.smoothStructure.val) (hy : γ s ∈ d.source) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun t => (d (γ t)).val) s ∧
    HasDerivAt (fun t => (d (γ t)).val) (C.fiberCoordinates.equiv d hd _ hy
      (differential H J id h (γ s) v)) s := by
  obtain ⟨U,ho,hu,F,hF,rep⟩ := (h (γ s)).2 e he d hd hx hy
  have df := hF.contDiffAt (ho.mem_nhds hu)
  have eq : F ∘ (fun t => (e (γ t)).val) =ᶠ[𝓝 s] fun t => (d (γ t)).val :=
    rep.comp_tendsto hc
  have jac := differential_jacobian H J id h (γ s) _ (differential_spec H J id h _)
    e d he hd hx hy _ _ (B.fiberCoordinates.isCoordinates e he _ hx)
    (C.fiberCoordinates.isCoordinates d hd _ hy) U F ho hu hF rep v
  refine ⟨(df.comp s sm).congr_of_eventuallyEq eq.symm,?_⟩
  rw [jac]
  exact ((df.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s der).congr_of_eventuallyEq eq.symm

private lemma makeField {A : Stratum S} (Q : Presentation A)
    (ξ : ∀ x, Tangent A.smooth x) (h : Control.SmoothField A.smooth ξ) :
    ∃ Z : VectorFieldData.SmoothField Q.bundle,
    (∀ γ s, Velocity Q Z γ s →
      ∀ e, ∀ he : e ∈ A.smooth.smoothStructure.val, ∀ hx : γ s ∈ e.source,
      ∃ v, tangentClass _ (γ s) e he hx v = ξ (γ s) ∧
        ContDiffAt ℝ (⊤ : ℕ∞) (fun t => (e (γ t)).val) s ∧
        HasDerivAt (fun t => (e (γ t)).val) v s) ∧
    (∀ γ s, ContinuousAt γ s →
      ∀ e, ∀ he : e ∈ A.smooth.smoothStructure.val, ∀ hx : γ s ∈ e.source,
      ∀ v, tangentClass _ (γ s) e he hx v = ξ (γ s) →
        ContDiffAt ℝ (⊤ : ℕ∞) (fun t => (e (γ t)).val) s →
        HasDerivAt (fun t => (e (γ t)).val) v s → Velocity Q Z γ s) := by
  obtain ⟨B⟩ := TangentBundle.exists_bundle A.smooth
  obtain ⟨W,hw⟩ := makeSection A.smooth B ξ h
  let := B.topology
  let := Q.bundle.topology
  let L := differential A.smooth Q.atlas id Q.toAtlas
  let K := differential Q.atlas A.smooth id Q.fromAtlas
  have hs := TangentBundle.map_smooth A.smooth Q.atlas B Q.bundle id Q.toAtlas L
    (differential_spec _ _ _ Q.toAtlas)
  have ht := manifoldContDiff_comp (⊤ : ℕ∞) _ _ _ B.manifold.smoothStructure.property.1.1
    (fun x => ⟨x,W.val x⟩) (TangentBundleData.totalMap _ _ id L) W.smooth hs
  let Z : VectorFieldData.SmoothField Q.bundle :=
    ⟨fun x => L x (W.val x), manifoldContDiff_comp (⊤ : ℕ∞) _ _ _
      A.smooth.smoothStructure.property.1.1 id _ Q.fromAtlas ht⟩
  refine ⟨Z,?_,?_⟩
  · intro γ s hv e he hx
    obtain ⟨d,hd,hy⟩ := Q.atlas.smoothStructure.property.1.1 (γ s)
    obtain ⟨sm,der⟩ := hv.2 d hd hy
    have step := moveVelocity Q.bundle B Q.fromAtlas hv.1 (Z.val (γ s)) d hd hy sm der e he hx
    have inv : (K (γ s)).comp (L (γ s)) = LinearMap.id :=
      (differential_exists A.smooth A.smooth id
        (manifoldContDiff_id ⊤ _ A.smooth.smoothStructure.property.1) (γ s)).unique
        (differential_comp _ _ _ id id Q.toAtlas Q.fromAtlas (γ s) _ _
          (differential_spec _ _ _ Q.toAtlas _) (differential_spec _ _ _ Q.fromAtlas _))
        (differential_id _ _)
    have eq : K (γ s) (Z.val (γ s)) = W.val (γ s) :=
      LinearMap.congr_fun inv (W.val (γ s))
    refine ⟨_,hw _ e he hx,step.1,?_⟩
    rw [← eq]
    exact step.2
  · intro γ s hc e he hx v eq sm der
    have ev := class_inj A.smooth _ e he hx (eq.trans (hw _ e he hx).symm)
    rw [ev] at der
    exact ⟨hc,moveVelocity B Q.bundle Q.toAtlas hc (W.val (γ s)) e he hx sm der⟩

theorem realizeLift : realizeLiftType.{u,v,w,z} := by
  intro n m k M _ S X ι D T ξ P f b ctrl base R
  choose Y readVel writeVel using fun i => makeField (R i) (ξ i) (ctrl.1 i)
  refine ⟨Y,⟨?_,?_⟩,readVel⟩
  · intro i γ s vel
    obtain ⟨e,he,hx,v,L,eq,⟨G,dG,rep⟩,vb⟩ := base i (γ s)
    obtain ⟨w,ew,_,der⟩ := readVel i γ s vel e he hx
    have vw := class_inj (D.piece i).smooth _ e he hx (ew.trans eq.symm)
    subst w
    rw [← vb]
    exact (dG.comp_hasDerivAt s der).congr_of_eventuallyEq (rep.comp_tendsto vel.1).symm
  intro i hi
  obtain ⟨U,ho,sub,inside,control⟩ := ctrl.2 i hi
  refine ⟨U,ho,sub,inside,?_⟩
  intro j inc γ s hu vel
  let B := T i hi
  have hdom : (γ s).val ∈ B.tube.domain := inside hu
  let a := B.tube.pi ⟨(γ s).val,hdom⟩
  obtain ⟨e,he,hx⟩ := (D.piece j).smooth.smoothStructure.property.1.1 (γ s)
  obtain ⟨d,hd,ha⟩ := (D.piece i).smooth.smoothStructure.property.1.1 a
  obtain ⟨V,hV,hmem,G,hG,rep,L,dG,v,eq,pr,zero⟩ :=
    control j inc (γ s) hu e he d hd hx ha
  obtain ⟨w,ew,sm,der⟩ := readVel j γ s vel e he hx
  have vw := class_inj (D.piece j).smooth _ e he hx (ew.trans eq.symm)
  subst w
  let g := fun t => G (e (γ t)).val
  have cg : ContDiffAt ℝ (⊤ : ℕ∞) g s := (hG.contDiffAt (hV.mem_nhds hmem)).comp s sm
  have near := vel.1.tendsto.eventually rep
  constructor
  · have er : rad B.tube ∘ Subtype.val ∘ γ =ᶠ[𝓝 s] fun t => (g t).2 := by
      filter_upwards [near] with t ht
      obtain ⟨h,_,et⟩ := ht
      simp only [Function.comp_apply,rad,B,dite_eq_left h,g,et]
    rw [← zero]
    exact (dG.snd.comp_hasDerivAt s der).congr_of_eventuallyEq er
  intro p
  let δ := proj B.tube p ∘ Subtype.val ∘ γ
  have hc : ContinuousAt δ s :=
    ((coords B.tube p).1.continuousAt (B.tube.open_domain.mem_nhds hdom)).tendsto.comp
      ((continuous_subtype_val.tendsto (γ s)).comp vel.1.tendsto)
  have ea : δ s = a := by simp only [δ,Function.comp_apply,proj,dite_eq_left hdom,a]
  have ep : (fun t => (d (δ t)).val) =ᶠ[𝓝 s] fun t => (g t).1 := by
    filter_upwards [near] with t ht
    obtain ⟨h,_,et⟩ := ht
    simp only [δ,Function.comp_apply,proj,B,dite_eq_left h,g,et]
  refine writeVel i δ s hc d hd (ea.symm ▸ ha) (L v).1 ?_
    (cg.fst.congr_of_eventuallyEq ep) ((dG.fst.comp_hasDerivAt s der).congr_of_eventuallyEq ep)
  have hh : δ s ∈ d.source := ea.symm ▸ ha
  suffices ∀ y (hy : y ∈ d.source), y = a →
      tangentClass _ y d hd hy (L v).1 = ξ i y from this _ hh ea
  intro y hy ey
  subst y
  exact pr

end
end JointTopology.TargetFlow
