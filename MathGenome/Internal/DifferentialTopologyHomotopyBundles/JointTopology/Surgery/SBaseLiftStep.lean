import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SBaseLiftStep
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C8_A1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SAffineLift
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.MapClasses

namespace JointTopology.Control
open Whitney SmoothManifolds FiniteRegularityData
  Filter Topology Set FrameData
noncomputable section
universe u v w z t
variable {n m : ℕ} {k l : ModelKind} {M : Type u} [TopologicalSpace M]
  {P : Type t} [TopologicalSpace P] {S : Manifold n k M} {X : Set M} {ι : Type v}

section Charts
variable {R : Manifold n k M} {e c : ModelChart n k M} {x : M}
  {W Z : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private theorem uniqueRep (hx : x ∈ e.source) {F G : Euclidean n → W}
    {L K : Euclidean n →L[ℝ] W}
    (hf : HasFDerivAt F L (e x).val) (hg : HasFDerivAt G K (e x).val)
    (heq : ∀ᶠ y in 𝓝 x, F (e y).val = G (e y).val) : L = K := by
  obtain ⟨V,hv,ho,hxv⟩ := mem_nhds_iff.mp heq
  let s := e.target ∩ e.symm ⁻¹' V
  have hs : IsOpen s := e.symm.isOpen_inter_preimage ho
  have hm : (e x).val ∈ Subtype.val '' s :=
    ⟨e x, ⟨e.map_source hx, by change e.symm (e x) ∈ V; rwa [e.left_inv hx]⟩, rfl⟩
  apply (uniqueDiffOn_modelDomain hs).eq hm hf.hasFDerivWithinAt
  apply hg.hasFDerivWithinAt.congr' _ hm
  rintro _ ⟨p,hp,rfl⟩
  have h := hv hp.2
  change F (e (e.symm p)).val = G (e (e.symm p)).val at h
  rwa [e.right_inv hp.1] at h

private theorem transition (ae : e ∈ R.smoothStructure.val) (ac : c ∈ R.smoothStructure.val)
    (he : x ∈ e.source) (hc : x ∈ c.source) :
    HasCoordinateDerivative e (fun y => (c y).val) x (chartDerivative e c id x) :=
  FiniteRegularity.chartDerivative_exists ⊤ (by simp) e c id x
    (chartContDiffAt_of_compatible (R.smoothStructure.property.1.2 e ae c ac) he hc)

private theorem coordSmooth (ae : e ∈ R.smoothStructure.val) (he : x ∈ e.source) :
    VectorSmoothAt R.smoothStructure.val (fun y => (e y).val) x :=
  ⟨continuous_subtype_val.continuousAt.comp (e.continuousAt he), fun c ac hc =>
    chartContDiffAt_of_compatible (R.smoothStructure.property.1.2 c ac e ae) hc he⟩

private theorem fieldChange (ae : e ∈ R.smoothStructure.val) (he : x ∈ e.source)
    {v : M → Euclidean n} (hv : VectorSmoothAt R.smoothStructure.val v x)
    {s : ∀ y, Tangent R y}
    (hs : ∀ᶠ y in 𝓝 x, ∃ h : y ∈ e.source, tangentClass _ y e ae h (v y) = s y) :
    FieldAt R s x := by
  intro c ac hc
  obtain ⟨U,ho,hu,F,hf,hg⟩ := chartContDiffAt_of_compatible
    (R.smoothStructure.property.1.2 e ae c ac) he hc
  have h := coordSmooth (R := R) ae he
  have hd := (h.postcompOn ho hu (hf.fderiv_of_isOpen ho (by simp))).clm_apply hv
  obtain ⟨V,hV,xV,G,hG,hg'⟩ := hd.2 c ac hc
  refine ⟨V,hV,xV,G,hG,?_⟩
  filter_upwards [hs,hg',c.open_source.mem_nhds hc,
    h.1.preimage_mem_nhds (ho.mem_nhds hu), eventually_eventually_nhds.mpr hg] with y hy hy' yc yu gy
  obtain ⟨ye,r⟩ := hy
  refine ⟨yc,?_⟩
  rw [← r, show G (c y).val = fderiv ℝ F (e y).val (v y) from hy']
  have eq : chartDerivative e c id y = fderiv ℝ F (e y).val :=
    FiniteRegularity.coordinateDerivative_eq e _ y ye _
      ⟨F, ((hf.contDiffAt (ho.mem_nhds yu)).differentiableAt (by simp)).hasFDerivAt,gy⟩
  rw [← eq]
  exact (Quot.sound (show RepresentativeRel R.smoothStructure.val y
    (⟨e,ae,ye⟩,v y) (⟨c,ac,yc⟩,chartDerivative e c id y (v y)) from rfl)).symm

/-- A lift in a fixed source chart, tested against a composite in another chart. -/
private theorem transfer (ae : e ∈ R.smoothStructure.val) (ac : c ∈ R.smoothStructure.val)
    (he : x ∈ e.source) (hc : x ∈ c.source)
    {F : Euclidean n → W} {L : Euclidean n →L[ℝ] W}
    (hf : HasFDerivAt F L (e x).val)
    {H : W → Z} {K : W →L[ℝ] Z} (hh : HasFDerivAt H K (F (e x).val))
    {G : Euclidean n → Z} {J : Euclidean n →L[ℝ] Z} (hg : HasFDerivAt G J (c x).val)
    (eq : ∀ᶠ y in 𝓝 x, G (c y).val = H (F (e y).val))
    {v : Euclidean n} {a : Tangent R x} (ha : tangentClass _ x e ae he v = a) :
    ∃ r, tangentClass _ x c ac hc r = a ∧ J r = K (L v) := by
  obtain ⟨A,hA,ea⟩ := transition (R := R) ae ac he hc
  have h0 : A (e x).val = (c x).val := ea.eq_of_nhds
  have g' : HasFDerivAt G J (A (e x).val) := h0.symm ▸ hg
  have h := uniqueRep he (g'.comp _ hA) (hh.comp _ hf)
    ((ea.fun_comp G).trans eq)
  refine ⟨chartDerivative e c id x v,?_,DFunLike.congr_fun h v⟩
  rw [← ha]
  exact (Quot.sound (show RepresentativeRel R.smoothStructure.val x
    (⟨e,ae,he⟩,v) (⟨c,ac,hc⟩,chartDerivative e c id x v) from rfl)).symm

private theorem solve [FiniteDimensional ℝ W]
    (ae : e ∈ R.smoothStructure.val) (he : x ∈ e.source)
    {F : Euclidean n → W} {U : Set (Euclidean n)} (ho : IsOpen U)
    (hu : (e x).val ∈ U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) F U)
    (hs : Function.Surjective (fderiv ℝ F (e x).val))
    {b : W → W} {V : Set W} (hp : IsOpen V) (hv : F (e x).val ∈ V)
    (hb : ContDiffOn ℝ (⊤ : ℕ∞) b V) :
    ∃ s : ∀ y, Tangent R y, ∀ᶠ y in 𝓝 x, FieldAt R s y ∧
      ∃ (h : y ∈ e.source) (v : Euclidean n), tangentClass _ y e ae h v = s y ∧
        HasFDerivAt F (fderiv ℝ F (e y).val) (e y).val ∧
        fderiv ℝ F (e y).val v = b (F (e y).val) := by
  classical
  let T := fun y => fderiv ℝ F (e y).val
  have hc := coordSmooth (R := R) ae he
  obtain ⟨O,sub,hO,xO⟩ := mem_nhds_iff.mp (show ∀ᶠ y in 𝓝 x,
      y ∈ e.source ∧ (e y).val ∈ U ∧ F (e y).val ∈ V from
    Eventually.and (e.open_source.mem_nhds he) (Eventually.and
      (hc.1.preimage_mem_nhds (ho.mem_nhds hu))
      ((hc.postcompOn ho hu hf).1.preimage_mem_nhds (hp.mem_nhds hv))))
  obtain ⟨A,ha,xa,sa,J,hj,hj'⟩ := AffineLift.localInverse R O T x hO xO
    (fun _ h => (coordSmooth (R := R) ae (sub h).1).postcompOn ho
      (sub h).2.1 (hf.fderiv_of_isOpen ho (by simp))) hs
  let v := fun y => J y (b (F (e y).val))
  have zero (y : M) : Nonempty (Tangent R y) := by
    obtain ⟨c,ac,hy⟩ := R.smoothStructure.property.1.1 y
    exact ⟨tangentClass _ _ c ac hy 0⟩
  let s := fun y => if h : y ∈ e.source then tangentClass _ y e ae h (v y)
    else Classical.choice (zero y)
  refine ⟨s,?_⟩
  filter_upwards [ha.mem_nhds xa] with y hy
  obtain ⟨ye,yu,yv⟩ := sub (sa hy)
  refine ⟨?_,ye,v y,by simp [s,ye],
    ((hf.contDiffAt (ho.mem_nhds yu)).differentiableAt (by simp)).hasFDerivAt,hj' y hy _⟩
  have hJ : VectorSmoothAt R.smoothStructure.val J y := hj y hy
  apply fieldChange ae ye (hJ.clm_apply
    (((coordSmooth (R := R) ae ye).postcompOn ho yu hf).postcompOn hp yv hb))
  filter_upwards [e.open_source.mem_nhds ye] with p h
  exact ⟨h,by simp [s,h,v]⟩
end Charts

private theorem liftBase {R : Manifold n k M} {Q : Manifold m l P} {f : M → P}
    (hf : IsSmooth R Q f) (hs : MapClassData.IsSubmersion R Q f)
    {b : ∀ y, Tangent Q y} (hb : SmoothField Q b) (x : M) :
    ∃ s : ∀ y, Tangent R y, ∀ᶠ y in 𝓝 x, FieldAt R s y ∧ Push R Q f y (s y) b := by
  obtain ⟨e,ae,xe⟩ := R.smoothStructure.property.1.1 x
  obtain ⟨d,ad,xd⟩ := Q.smoothStructure.property.1.1 (f x)
  obtain ⟨U,ho,hu,F,hF,eq⟩ := (hf x).2 e ae d ad xe xd
  obtain ⟨V,hp,hv,B,hB,eb⟩ := hb d ad (f x) xd
  have sur := (MapClasses.chart_invariants R Q f
    (fun p => (hs p).1) x e d ae ad xe xd).2.2.mp (hs x)
  have der : chartDerivative e d f x = fderiv ℝ F (e x).val :=
    FiniteRegularity.coordinateDerivative_eq e _ x xe _
      ⟨F,((hF.contDiffAt (ho.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt,eq⟩
  rw [der] at sur
  have e0 : F (e x).val = (d (f x)).val := eq.eq_of_nhds
  obtain ⟨s,h⟩ := solve (R := R) ae xe ho hu hF sur hp (e0.symm ▸ hv) hB
  refine ⟨s,?_⟩
  filter_upwards [h, (hf x).1.tendsto.eventually eb, eventually_eventually_nhds.mpr eq]
    with y hy by' ey
  obtain ⟨fy,ye,v,vs,df,dv⟩ := hy
  obtain ⟨yd,bd⟩ := by'
  refine ⟨fy,?_⟩
  intro c ac r ar yc yr
  obtain ⟨H,hH,eh⟩ := transition (R := Q) ad ar yd yr
  obtain ⟨G,hG,eg⟩ := FiniteRegularity.chartDerivative_exists ⊤ (by simp) c r f y
    ((hf y).2 c ac r ar yc yr)
  have ey0 : F (e y).val = (d (f y)).val := ey.self_of_nhds
  rw [ey0] at dv
  rw [← ey0] at hH
  obtain ⟨u,us,du⟩ := transfer (R := R) ae ac ye yc df hH hG
    (by
      filter_upwards [eg,ey,(hf y).1.tendsto.eventually eh] with p gp ep hp'
      exact gp.trans (hp'.symm.trans (congrArg H ep.symm))) vs
  refine ⟨u,us,?_⟩
  rw [du,dv,← bd]
  exact (Quot.sound (show RepresentativeRel Q.smoothStructure.val (f y)
    (⟨d,ad,yd⟩,B (d (f y)).val) (⟨r,ar,yr⟩,chartDerivative d r id (f y) (B (d (f y)).val))
      from rfl)).symm

section Tubes
variable {A B : Stratum S} {T : StratumTube.{u,w,z} A} {x : B.carrier}

private theorem piNear (h : x.val ∈ T.tube.domain) {p : A.carrier → Prop}
    (hp : ∀ᶠ a in 𝓝 (T.tube.pi ⟨x.val,h⟩), p a) :
    ∀ᶠ y : B.carrier in 𝓝 x, ∃ hy : y.val ∈ T.tube.domain, p (T.tube.pi ⟨y.val,hy⟩) := by
  have hc : Continuous T.tube.pi := (STubeShrink.projCont T.bundle).comp
    (continuous_subtype_val.comp T.tube.chart.symm.continuous)
  obtain ⟨V,sub,ho,hv⟩ := mem_nhds_iff.mp (hc.continuousAt.tendsto.eventually hp)
  have hV := T.tube.open_domain.isOpenMap_subtype_val _ ho
  filter_upwards [(hV.preimage (show Continuous (fun y : B.carrier => y.val) from continuous_subtype_val)).mem_nhds
    (show x.val ∈ Subtype.val '' V from ⟨⟨x.val,h⟩,hv,rfl⟩)] with y hy
  obtain ⟨q,hq,e⟩ := hy
  change q.val = y.val at e
  have h' : y.val ∈ T.tube.domain := e ▸ q.property
  refine ⟨h',?_⟩
  have r : (⟨y.val,h'⟩ : T.tube.domain) = q := Subtype.ext e.symm
  rw [r]
  exact sub hq

private theorem liftPair (h : x.val ∈ T.tube.domain)
    (hs : PairDerivative (B := B) T x h (fun L _ _ => Function.Surjective L))
    {b : ∀ a, Tangent A.smooth a} (hb : SmoothField A.smooth b)
    (rank : ∀ (y : B.carrier) (hy : y.val ∈ T.tube.domain),
      PairDerivative (B := B) T y hy (fun L _ _ => Function.Surjective L)) :
    ∃ s : ∀ y, Tangent B.smooth y, ∀ᶠ y in 𝓝 x, FieldAt B.smooth s y ∧
      ∃ hy, TubeEq (B := B) T y hy (s y) b := by
  obtain ⟨e,ae,xe⟩ := B.smooth.smoothStructure.property.1.1 x
  obtain ⟨d,ad,xd⟩ := A.smooth.smoothStructure.property.1.1 (T.tube.pi ⟨x.val,h⟩)
  obtain ⟨U,ho,hu,F,hF,eq,L,dl,sur⟩ := hs e ae d ad xe xd
  obtain ⟨V,hp,hv,C,hC,ec⟩ := hb d ad _ xd
  rw [← dl.fderiv] at sur
  let b' : Euclidean A.dim × ℝ → Euclidean A.dim × ℝ := fun p => (C p.1,0)
  have hC' : ContDiffOn ℝ (⊤ : ℕ∞) b' (Prod.fst ⁻¹' V) :=
    (hC.comp contDiffOn_fst (fun _ h => h)).prodMk contDiffOn_const
  obtain ⟨s,hsol⟩ := solve (R := B.smooth) ae xe ho hu hF sur (hp.preimage continuous_fst)
    (by rw [eq.self_of_nhds.choose_spec.2]; exact hv) hC'
  refine ⟨s,?_⟩
  filter_upwards [hsol,piNear (T := T) (x := x) h ec,eventually_eventually_nhds.mpr eq]
    with y hy cy ey
  obtain ⟨fy,ye,v,vs,df,dv⟩ := hy
  obtain ⟨hy',yd,bd⟩ := cy
  refine ⟨fy,hy',?_⟩
  intro c ac r ar yc yr
  obtain ⟨O,hO,yo,G,hG,eg,J,dg,_⟩ := rank y hy' c ac r ar yc yr
  refine ⟨O,hO,yo,G,hG,eg,J,dg,?_⟩
  obtain ⟨H,hH,eh⟩ := transition (R := A.smooth) ad ar yd yr
  let p := T.tube.pi ⟨y.val,hy'⟩
  have ey0 : F (e y).val = ((d p).val,T.tube.rho ⟨y.val,hy'⟩) :=
    ey.self_of_nhds.choose_spec.2
  have h0 : (F (e y).val).1 = (d p).val := congrArg Prod.fst ey0
  change HasFDerivAt H _ (d p).val at hH
  rw [← h0] at hH
  have dh := (hH.comp (F (e y).val) hasFDerivAt_fst).prodMk hasFDerivAt_snd
  obtain ⟨u,us,du⟩ := transfer (R := B.smooth) ae ac ye yc df dh dg
    (by
      filter_upwards [eg,ey,piNear (T := T) (x := y) hy' eh] with q gq fq hq
      obtain ⟨i,_,gi⟩ := gq
      obtain ⟨j,_,fj⟩ := fq
      obtain ⟨k,hk⟩ := hq
      rw [gi,fj]
      exact Prod.ext hk.symm rfl) vs
  rw [dv,ey0] at du
  change J u = (chartDerivative d r id p (C (d p).val), (0 : ℝ)) at du
  refine ⟨u,us,?_,congrArg Prod.snd du⟩
  rw [du,← bd]
  exact (Quot.sound (show RepresentativeRel A.smooth.smoothStructure.val p
    (⟨d,ad,yd⟩,C (d p).val) (⟨r,ar,yr⟩,chartDerivative d r id p (C (d p).val))
      from rfl)).symm
end Tubes

section Chain
variable {A B D : Stratum S} {T : StratumTube.{u,w,z} B} {x : D.carrier}
  {h : x.val ∈ T.tube.domain} {a : Tangent D.smooth x} {b : ∀ p, Tangent B.smooth p}

private theorem through {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ht : TubeEq (B := D) T x h a b)
    {e : ModelChart D.dim D.kind D.carrier} {d : ModelChart B.dim B.kind B.carrier}
    (ae : e ∈ D.smooth.smoothStructure.val) (ad : d ∈ B.smooth.smoothStructure.val)
    (xe : x ∈ e.source) (pd : T.tube.pi ⟨x.val,h⟩ ∈ d.source)
    {u : Euclidean B.dim} (ub : tangentClass _ _ d ad pd u = b (T.tube.pi ⟨x.val,h⟩))
    {F : Euclidean D.dim → W} {L : Euclidean D.dim →L[ℝ] W}
    (df : HasFDerivAt F L (e x).val)
    {G : Euclidean B.dim → W} {K : Euclidean B.dim →L[ℝ] W}
    (dg : HasFDerivAt G K (d (T.tube.pi ⟨x.val,h⟩)).val)
    (eq : ∀ᶠ y in 𝓝 x, ∃ hy : y.val ∈ T.tube.domain,
      F (e y).val = G (d (T.tube.pi ⟨y.val,hy⟩)).val) :
    ∃ v, tangentClass _ _ e ae xe v = a ∧ L v = K u := by
  obtain ⟨_,_,_,H,_,eh,J,dh,v,va,vb,_⟩ := ht e ae d ad xe pd
  have vu := (FiniteRegularity.tangentClass_eq_iff ⊤ (by simp) _
    B.smooth.smoothStructure.property.1 _ d d ad ad pd pd _ _).mp (vb.trans ub.symm)
  rw [FiniteRegularity.chartDerivative_id d _ pd,ContinuousLinearMap.id_apply] at vu
  have ep : (H (e x).val).1 = (d (T.tube.pi ⟨x.val,h⟩)).val :=
    congrArg Prod.fst eh.self_of_nhds.choose_spec.2
  rw [← ep] at dg
  have ej := uniqueRep xe df (dg.comp (f := fun t => (H t).1) (e x).val dh.fst) (by
    filter_upwards [eq,eh] with y ey hy
    obtain ⟨_,r⟩ := ey
    obtain ⟨_,_,s⟩ := hy
    rw [r]
    exact congrArg G (congrArg Prod.fst s).symm)
  exact ⟨v,va,(DFunLike.congr_fun ej v).trans (congrArg K vu)⟩

private theorem rebase {Q : Manifold m l P} {r : ModelChart m l P}
    {p q : P} (ar : r ∈ Q.smoothStructure.val) (hp : p ∈ r.source)
    (hq : q ∈ r.source) {v : Euclidean m} {s : ∀ y, Tangent Q y}
    (eq : p = q) (hs : tangentClass _ p r ar hp v = s p) :
    tangentClass _ q r ar hq v = s q := by subst q; exact hs

private theorem pushThrough {Q : Manifold m l P} {f : D.carrier → P} {g : B.carrier → P}
    {s : ∀ y, Tangent Q y} (hf : IsSmooth D.smooth Q f) (hg : IsSmooth B.smooth Q g)
    (eq : ∀ (y : D.carrier) (hy : y.val ∈ T.tube.domain), f y = g (T.tube.pi ⟨y.val,hy⟩))
    (ht : TubeEq (B := D) T x h a b)
    (hb : Push B.smooth Q g (T.tube.pi ⟨x.val,h⟩) (b (T.tube.pi ⟨x.val,h⟩)) s) :
    Push D.smooth Q f x a s := by
  intro e ae r ar xe xr
  obtain ⟨d,ad,pd⟩ := B.smooth.smoothStructure.property.1.1 (T.tube.pi ⟨x.val,h⟩)
  have pr := eq x h ▸ xr
  obtain ⟨u,ub,us⟩ := hb d ad r ar pd pr
  obtain ⟨F,df,ef⟩ := FiniteRegularity.chartDerivative_exists ⊤ (by simp) e r f x
    ((hf x).2 e ae r ar xe xr)
  obtain ⟨G,dg,eg⟩ := FiniteRegularity.chartDerivative_exists ⊤ (by simp) d r g _
    ((hg _).2 d ad r ar pd pr)
  obtain ⟨v,va,ev⟩ := through ht ae ad xe pd ub df dg (by
    filter_upwards [ef,piNear (T := T) (x := x) h eg] with y ey hy
    obtain ⟨i,ei⟩ := hy
    refine ⟨i,?_⟩
    exact ey.trans ((congrArg (fun p => (r p).val) (eq y i)).trans ei.symm))
  refine ⟨v,va,?_⟩
  rw [ev]
  exact rebase (Q := Q) ar pr xr (eq x h).symm us

private theorem tubeThrough {R : StratumTube.{u,w,z} A}
    {s : ∀ y, Tangent A.smooth y}
    {hx : x.val ∈ R.tube.domain} {hp : (T.tube.pi ⟨x.val,h⟩).val ∈ R.tube.domain}
    (rank : PairDerivative (B := D) R x hx (fun L _ _ => Function.Surjective L))
    (eq : ∀ (y : D.carrier) (i : y.val ∈ R.tube.domain) (j : y.val ∈ T.tube.domain)
      (k : (T.tube.pi ⟨y.val,j⟩).val ∈ R.tube.domain),
        R.tube.pi ⟨_,k⟩ = R.tube.pi ⟨_,i⟩ ∧ R.tube.rho ⟨_,k⟩ = R.tube.rho ⟨_,i⟩)
    (ht : TubeEq (B := D) T x h a b)
    (hb : TubeEq (B := B) R (T.tube.pi ⟨x.val,h⟩) hp (b (T.tube.pi ⟨x.val,h⟩)) s) :
    TubeEq (B := D) R x hx a s := by
  intro e ae r ar xe xr
  obtain ⟨d,ad,pd⟩ := B.smooth.smoothStructure.property.1.1 (T.tube.pi ⟨x.val,h⟩)
  have ep := (eq x hx h hp).1
  have pr : R.tube.pi ⟨_,hp⟩ ∈ r.source := ep.symm ▸ xr
  obtain ⟨O,ho,xo,F,hf,ef,L,df,_⟩ := rank e ae r ar xe xr
  obtain ⟨_,_,_,G,_,eg,K,dg,u,ub,us,uz⟩ := hb d ad r ar pd pr
  obtain ⟨v,va,ev⟩ := through ht ae ad xe pd ub df dg (by
    filter_upwards [ef,piNear (T := T) (x := x) h eg] with y ey hy
    obtain ⟨i,_,ei⟩ := ey
    obtain ⟨j,k,_,ek⟩ := hy
    obtain ⟨a₁,a₂⟩ := eq y i j k
    refine ⟨j,?_⟩
    rw [ei,ek,a₁,a₂])
  refine ⟨O,ho,xo,F,hf,ef,L,df,v,va,?_,(congrArg Prod.snd ev).trans uz⟩
  rw [ev]
  exact rebase (Q := A.smooth) ar pr xr ep us
end Chain

set_option maxHeartbeats 1600000 in
theorem baseLiftStep : baseLiftStepSpec.{u,v,w,z,t} := by
  classical
  intro n m k l M _ P _ S X ι D T Q f data b hb d a U old ctrl
  obtain ⟨closed,fin,⟨_,_,base⟩,rank,fpi,comp⟩ := data
  let : Finite ι := fin
  let J : Set ι := {i | Lower D i ∧ (D.piece i).dim < d}
  let R := fun i : Earlier D d => T i i.property.1
  obtain ⟨q,C,hc,sep,proj⟩ := tubeBuffers D closed J (fun i => (R i).rank)
    (fun i => (R i).index) (fun i => (R i).E) (fun i => (R i).bundle)
    (fun i => (R i).metric) (fun i => (R i).tube) U (fun i => (ctrl i).1)
      (fun i => (ctrl i).2.1)
  have cq (i : Earlier D d) : C i ⊆ (q i).domain := (hc i).2.2.2.2.1
  have ct (i : Earlier D d) : C i ⊆ (R i).tube.domain := (cq i).trans (hc i).2.1
  have projU (i j : Earlier D d) (ij : Incident X (D.piece i) (D.piece j))
      (y : (R j).tube.domain) (hy : y.val ∈ C i ∩ C j) :
      ((R j).tube.pi y).val ∈ U i := by
    let y' : (q j).domain := ⟨y.val,cq j hy.2⟩
    have eq : (q j).pi y' = (R j).tube.pi y :=
      congrArg Bundle.TotalSpace.proj ((hc j).2.2.1 y' y.property)
    rw [← eq]
    exact (hc i).1 (proj i j ij y' hy)
  refine ⟨C,?_,fun i j ne h g => (sep i j ne h g).2,projU,?_⟩
  · intro i
    obtain ⟨u,_,_,h,_,dis,cl,_⟩ := hc i
    exact ⟨h,(cq i).trans u,dis,cl⟩
  intro j dj x
  have ne (i : Earlier D d) : i.val ≠ j := by
    intro eq
    have lt := i.property.2
    rw [eq,dj] at lt
    exact lt_irrefl _ lt
  have avoid : ∀ᶠ y in 𝓝 x, ∀ i : Earlier D d, y.val ∈ C i → x.val ∈ C i := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hi : x.val ∈ C i
    · exact Eventually.of_forall fun _ _ => hi
    have miss : x.val ∉ closure (C i) := by
      intro hx
      apply hi
      apply (hc i).2.2.2.2.2.2.1
      refine ⟨hx,fun hf => ?_⟩
      have inc : Incident X (D.piece j) (D.piece i) :=
        ⟨fun eq => disjoint_left.mp (D.disjoint (ne i).symm) x.property (eq ▸ x.property),
          x.val,x.property,(inclusion D j x).property,hf.1⟩
      exact lt_asymm (D.frontier _ _ inc).2 (dj.symm ▸ i.property.2)
    have co : Continuous (fun y : (D.piece j).carrier => y.val) := continuous_subtype_val
    filter_upwards [co.continuousAt.preimage_mem_nhds
      (isClosed_closure.isOpen_compl.mem_nhds miss)] with y hy
    exact fun h => (hy (subset_closure h)).elim
  let := Fintype.ofFinite (Earlier D d)
  let active := Finset.univ.filter (fun i : Earlier D d => x.val ∈ C i)
  by_cases hn : active.Nonempty
  · obtain ⟨r,hr,mx⟩ := active.exists_max_image (fun i => (D.piece i).dim) hn
    have xr := (Finset.mem_filter.mp hr).2
    have chain (i : Earlier D d) (hi : x.val ∈ C i) (ir : i ≠ r) :
        Incident X (D.piece i) (D.piece r) := by
      by_contra no
      have rev : ¬ Incident X (D.piece r) (D.piece i) := fun ri =>
        (not_lt_of_ge (mx i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)))
          (D.frontier _ _ ri).2
      exact disjoint_left.mp (sep i r ir no rev).2 hi xr
    have near : ∀ᶠ y in 𝓝 x, ∀ i : Earlier D d, x.val ∈ C i → i ≠ r →
        ∃ h : y.val ∈ (R r).tube.domain, ((R r).tube.pi ⟨y.val,h⟩).val ∈ U i := by
      apply Filter.eventually_all.mpr
      intro i
      by_cases h : x.val ∈ C i ∧ i ≠ r
      · have p := projU i r (chain i h.1 h.2) ⟨x.val,ct r xr⟩ ⟨h.1,xr⟩
        have co : Continuous (fun y : (D.piece r).carrier => y.val) := continuous_subtype_val
        have ev : ∀ᶠ z in 𝓝 ((R r).tube.pi ⟨x.val,ct r xr⟩), z.val ∈ U i :=
          co.continuousAt.preimage_mem_nhds ((ctrl i).1.mem_nhds p)
        exact (piNear (T := R r) (x := x) (ct r xr) ev).mono fun _ hy _ _ => hy
      exact Eventually.of_forall fun _ hi ir => (h ⟨hi,ir⟩).elim
    have topRank := rank r r.property.1 j (ne r)
    obtain ⟨s,hs⟩ := liftPair (T := R r) (B := D.piece j) (ct r xr)
      (topRank x _).2 (old r r.property.2).1 (fun y h => (topRank y h).2)
    obtain ⟨V,sub,ho,xv⟩ := mem_nhds_iff.mp (hs.and (avoid.and near))
    refine ⟨V,ho,xv,s,?_⟩
    intro y hy
    obtain ⟨⟨fy,yr,eqr⟩,av,pj⟩ := sub hy
    refine ⟨fy,pushThrough (base j).1 (base r).1
      (fun z h => fpi r r.property.1 (inclusion D j z) h) eqr ((old r r.property.2).2 _),?_⟩
    intro i yi
    have xi := av i yi
    refine ⟨xi,ct i yi,?_⟩
    by_cases ir : i = r
    · subst i
      exact eqr
    obtain ⟨_,pu⟩ := pj i xi ir
    have inc := chain i xi ir
    obtain ⟨_,lo⟩ := (ctrl i).2.2
    exact tubeThrough (rank i i.property.1 j (ne i) y (ct i yi)).2
      (fun z => comp i i.property.1 r r.property.1 inc (inclusion D j z))
      eqr (lo r r.property.2 inc _ pu)
  · obtain ⟨s,hs⟩ := liftBase (base j).1 (base j).2 hb x
    obtain ⟨V,sub,ho,xv⟩ := mem_nhds_iff.mp (hs.and avoid)
    refine ⟨V,ho,xv,s,?_⟩
    intro y hy
    obtain ⟨⟨fy,py⟩,av⟩ := sub hy
    exact ⟨fy,py,fun i hi =>
      (hn ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,av i hi⟩⟩).elim⟩
end
end JointTopology.Control
