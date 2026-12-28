import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.STargetStage
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C8_A1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C8_8
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.RegularLevels
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Products

namespace JointTopology.TargetStage
open Whitney Control SmoothManifolds AmbientTubes TubeData
   FiniteRegularity RegularLevels InteriorInverse
  Filter Topology ContDiff Bundle BundleData
noncomputable section
universe u v w z t a b
set_option maxHeartbeats 1200000

variable {n m : ℕ} {k l : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n k M} {X : Set M} {ι : Type v}
  {P : Type t} [TopologicalSpace P] {Q : Manifold m l P}
  {A B : Stratum S}

open private goodNear from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C8_8
open FrameData ProductData

private theorem squareSmooth (q : StratumTube.{u,w,z} A)
    (p : TotalSpace (Euclidean q.rank) q.E) :
    VectorSmoothAt q.bundle.totalManifold.smoothStructure.val (normSq q.metric) p := by
  let D := q.bundle
  let g := q.metric
  obtain ⟨i, hi⟩ := D.covers p.proj
  have h := Frames.trivializationCoordinates_smoothAt D i p hi
  have hp := D.projection_smooth p
  have H : VectorSmoothAt D.totalManifold.smoothStructure.val
      (fun y : TotalSpace (Euclidean q.rank) q.E =>
        ∑ j, (D.trivialization i y).2 j * ∑ l, (D.trivialization i y).2 l *
          g.form y.proj ((D.trivialization i).symm y.proj (Pi.single j 1))
            ((D.trivialization i).symm y.proj (Pi.single l 1))) p := by
    apply VectorSmoothAt.sum
    intro j
    have hj := h.postcomp (ContinuousLinearMap.proj (R := ℝ) j).contDiff
    refine (hj.prod ?_).postcomp (contDiff_fst.mul contDiff_snd)
    apply VectorSmoothAt.sum (f := fun l y => (D.trivialization i y).2 l *
      g.form y.proj ((D.trivialization i).symm y.proj (Pi.single j 1))
        ((D.trivialization i).symm y.proj (Pi.single l 1)))
    intro l
    have hl := h.postcomp (ContinuousLinearMap.proj (R := ℝ) l).contDiff
    exact (hl.prod (VectorSmoothAt.comp A.smooth.smoothStructure.property.1.1
      (g.smooth i j l _ hi) hp)).postcomp (contDiff_fst.mul contDiff_snd)
  apply H.congr
  filter_upwards [hp.1 ((STubeShrink.baseOpen D i).mem_nhds hi)] with y hy
  exact (STubeShrink.expand g i y.proj hy _ _).symm

private theorem reps (q : StratumTube.{u,w,z} A) (x : q.tube.domain) :
    ∃ (p : M → A.carrier) (r : M → ℝ),
      ManifoldSmoothAt S.smoothStructure.val A.smooth.smoothStructure.val p x.val ∧
      VectorSmoothAt S.smoothStructure.val r x.val ∧
      ∀ y : q.tube.domain, p y.val = q.tube.pi y ∧ r y.val = q.tube.rho y := by
  obtain ⟨f,hf,e⟩ := q.tube.backward x
  exact ⟨fun y => (f y).proj,fun y => normSq q.metric (f y),manifoldContDiffAt_comp q.bundle.totalManifold.smoothStructure.property.1.1
    hf (q.bundle.projection_smooth (f x.val)),
    VectorSmoothAt.comp q.bundle.totalManifold.smoothStructure.property.1.1
      (squareSmooth q (f x.val)) hf, fun y =>
    ⟨congrArg TotalSpace.proj (e y), congrArg (normSq q.metric) (e y)⟩⟩

private theorem chartSmooth {p : M → P} {x : M}
    (hp : ManifoldSmoothAt S.smoothStructure.val Q.smoothStructure.val p x)
    {c} (hc : c ∈ Q.smoothStructure.val) (hx : p x ∈ c.source) :
    VectorSmoothAt S.smoothStructure.val (fun y => (c (p y)).val) x :=
  ⟨continuous_subtype_val.continuousAt.comp ((c.continuousAt hx).comp hp.1),
    fun d hd hy => hp.2 d hd c hc hy hx⟩

private def copyReal : ℝ →L[ℝ] Euclidean 1 :=
  ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ

private def Builds (A : Stratum S)
    (R : Manifold (A.dim+1) .euclidean (A.carrier × Euclidean 1)) : Prop :=
  ∀ {m : ℕ} (p : Euclidean m → A.carrier) (r : Euclidean m → ℝ) (x : Euclidean m),
    ManifoldSmoothAt (standardEuclideanManifold m).smoothStructure.val
      A.smooth.smoothStructure.val p x →
    VectorSmoothAt (standardEuclideanManifold m).smoothStructure.val r x →
    ManifoldSmoothAt (standardEuclideanManifold m).smoothStructure.val
      R.smoothStructure.val (fun y => (p y,copyReal (r y))) x

private def Good (q : StratumTube.{u,w,z} A) (G : LocalMap.{u,u} S) : Prop :=
  ∃ (R : Manifold (A.dim+1) .euclidean (A.carrier × Euclidean 1))
    (hs : SmoothOnOpen S R q.tube.domain (pair q)), Builds A R ∧
    G = ⟨_,_,_,R,intrinsicBoundary_euclidean R,q.tube.domain,q.tube.open_domain,pair q,hs⟩

private theorem build {Y : Manifold m l P}
    {E : Manifold A.dim .euclidean A.carrier} (he : IsSmooth A.smooth E id)
    (C : ProductCoordinates A.dim .euclidean 1 .euclidean .euclidean)
    {R : Manifold (A.dim+1) .euclidean (A.carrier × Euclidean 1)}
    (hr : R.smoothStructure.val = maximalExtension ⊤ (productAtlas C E.smoothStructure.val
      (standardEuclideanManifold 1).smoothStructure.val))
    {p : P → A.carrier} {r : P → ℝ} {x : P}
    (hp : ManifoldSmoothAt Y.smoothStructure.val A.smooth.smoothStructure.val p x)
    (hr' : VectorSmoothAt Y.smoothStructure.val r x) :
    ManifoldSmoothAt Y.smoothStructure.val R.smoothStructure.val
      (fun y => (p y,copyReal (r y))) x := by
    let L := standardEuclideanManifold 1
    obtain ⟨c,hc,hx⟩ := E.smoothStructure.property.1.1 (p x)
    obtain ⟨d,hd,hu,ed⟩ := standardEuclideanManifold_standard 1
    obtain ⟨e,he',hy⟩ := Y.smoothStructure.property.1.1 x
    have hm : productChart C c d ∈ R.smoothStructure.val := by
      rw [hr]
      exact subset_maximalExtension (productAtlas_isContDiffAtlas C _ _ _
        E.smoothStructure.property.1 L.smoothStructure.property.1) ⟨c,hc,d,hd,rfl⟩
    apply (manifoldContDiffAt_iff_oneChart _ _ _ Y.smoothStructure.property.1
      R.smoothStructure.property.1 _ _).2
    refine ⟨hp.1.prodMk (copyReal.continuous.continuousAt.comp hr'.1),e,he',_,hm,hy,?_,?_⟩
    · rw [(productChart_source_apply C c d).1]
      exact ⟨hx,by rw [hu]; trivial⟩
    · have h := chartSmooth (manifoldContDiffAt_comp A.smooth.smoothStructure.property.1.1
        hp (he (p x))) hc hx
      have H := (h.prod (hr'.postcomp copyReal.contDiff)).postcomp C.linearEquiv.contDiff
      obtain ⟨W,hW,hw,F,hF,ef⟩ := H.2 e he' hy
      refine ⟨W,hW,hw,F,hF,?_⟩
      filter_upwards [ef] with y ey
      rw [ey,(productChart_source_apply C c d).2,ed]
      rfl
private theorem pairExists (q : StratumTube.{u,w,z} A) :
    ∃ G : LocalMap.{u,u} S, Good q G := by
  obtain ⟨E,he,_⟩ := exists_boundaryless_euclidean_smoothManifold A.smooth A.noBoundary
  let L := standardEuclideanManifold 1
  obtain ⟨C⟩ := exists_euclidean_productCoordinates A.dim 1
  obtain ⟨R,_,hr⟩ := exists_product_smoothManifold E L C
  have hs : SmoothOnOpen S R q.tube.domain (pair q) := by
    intro x
    obtain ⟨p,r,hp,hr',eq⟩ := reps q x
    refine ⟨fun y => (p y,copyReal (r y)), ?_, fun y =>
      Prod.ext (eq y).1 (congrArg copyReal (eq y).2)⟩
    exact build he C hr hp hr'
  exact ⟨_,R,hs,fun _ _ _ hp h => build he C hr hp h,rfl⟩

private theorem inside (hS : IsBoundaryless S) {e} (he : e ∈ S.smoothStructure.val)
    {x : M} (hx : x ∈ e.source) : x ∈ (ambientChart e).source := by
  refine ⟨hx,?_⟩
  change (e x).val ∈ interior (modelSet n k)
  by_contra hn
  have : x ∈ boundary S :=
    ⟨e,he,hx,(mem_modelFace_iff_not_mem_interior (e x)).2 hn⟩
  rw [hS] at this
  exact this

private theorem transition {e d} (he : e ∈ S.smoothStructure.val)
    (hd : d ∈ S.smoothStructure.val) {x : M} (hx : x ∈ e.source) (hy : x ∈ d.source) :
    ∃ (F : Euclidean n → Euclidean n) (L : Euclidean n →L[ℝ] Euclidean n),
      HasFDerivAt F L (e x).val ∧ Function.Surjective L ∧
      ∀ᶠ y in 𝓝 x, F (e y).val = (d y).val := by
  obtain ⟨F,hF,eq⟩ := chartDerivative_exists ⊤ (by simp) e d id x
    (chartContDiffAt_of_compatible (S.smoothStructure.property.1.2 e he d hd) hx hy)
  refine ⟨F,_,hF,?_,eq⟩
  obtain ⟨R⟩ := fiberModel_exists ⊤ (by simp) _ S.smoothStructure.property.1 x
  let := R.group
  let := R.module
  intro v
  obtain ⟨w,rfl⟩ := (R.coordinates d hd hy).surjective v
  exact ⟨_,(fiber_coordinates_change ⊤ (by simp) _ x R e d he hd hx hy w).symm⟩

/-- Transfer the derivative in 8.8 through source and target transitions.
The representative smooth on an open set comes from the actual tube coordinates. -/
private theorem rankChange (q : StratumTube.{u,w,z} A) (x : B.carrier)
    (hx : x.val ∈ q.tube.domain) (h : TubeSubmersionAt A B q.tube x hx) :
    PairDerivative (B := B) q x hx (fun L _ _ => Function.Surjective L) := by
  intro e he d hd hxe hxd
  obtain ⟨_,c,hc,hxc,b,hb,hxb,F,hF,hs,ef⟩ := h
  obtain ⟨p,r,hp,hr,eq⟩ := reps q ⟨x.val,hx⟩
  have ep : p x.val = q.tube.pi ⟨x.val,hx⟩ := (eq ⟨x.val,hx⟩).1
  have hpc := chartSmooth hp hd (ep.symm ▸ hxd)
  have hG := VectorSmoothAt.comp (x := x) (g := Subtype.val) S.smoothStructure.property.1.1
    (hpc.prod hr) (B.embedded.1 x)
  obtain ⟨U,hu,hxu,G,hg,eg⟩ := hG.2 e he hxe
  have dom := (continuous_subtype_val.tendsto x).eventually (q.tube.open_domain.eventually_mem hx)
  refine ⟨U,hu,hxu,G,hg,?_,?_⟩
  · filter_upwards [dom,eg,(continuous_subtype_val.tendsto x).eventually
      (hp.1.eventually (d.open_source.eventually_mem (ep.symm ▸ hxd)))] with y hy ey hd'
    obtain ⟨e1,e2⟩ := eq ⟨y.val,hy⟩
    exact ⟨hy,e1 ▸ hd',ey.trans (Prod.ext (congrArg (fun a => (d a).val) e1) e2)⟩
  obtain ⟨I,L,hi,hl,ei⟩ := transition (S := B.smooth) he hc hxe hxc
  obtain ⟨J,K,hj,hk,ej⟩ := transition (S := A.smooth) hb hd hxb hxd
  let H := Prod.map J (id : ℝ → ℝ) ∘ F ∘ I
  have hi0 := ei.self_of_nhds
  have hf := (hF.differentiableAt (by simp)).hasFDerivAt
  have hfi := (show HasFDerivAt F (fderiv ℝ F (c x).val) (I (e x).val) by rwa [hi0]).comp _ hi
  have hf0 : (F ∘ I) (e x).val = ((b (q.tube.pi ⟨x.val,hx⟩)).val,q.tube.rho ⟨x.val,hx⟩) := by
    rw [Function.comp_apply,hi0]
    exact ef.self_of_nhds.choose_spec.2
  have hj' := HasFDerivAt.prodMap ((F ∘ I) (e x).val)
    (show HasFDerivAt J K ((F ∘ I) (e x).val).1 by rw [hf0]; exact hj)
    (hasFDerivAt_id (𝕜 := ℝ) _)
  have eh : ∀ᶠ y in 𝓝 x, G (e y).val = H (e y).val := by
    have ht : Tendsto (fun y : B.carrier => p y.val) (𝓝 x) (𝓝 (q.tube.pi ⟨x.val,hx⟩)) :=
      ep ▸ hp.1.tendsto.comp (continuous_subtype_val.tendsto x)
    filter_upwards [ei,ef,eg,ht.eventually ej] with y yi yf yg yj
    obtain ⟨hy,_,fy⟩ := yf
    obtain ⟨py,ry⟩ := eq ⟨y.val,hy⟩
    change G (e y).val = ((d (p y.val)).val,r y.val) at yg
    unfold H
    rw [yg,Function.comp_apply,Function.comp_apply,yi,fy,← py,← ry]
    exact Prod.ext yj.symm rfl
  let E := ambientChart e
  have he' := inside B.noBoundary he hxe
  have ht : Tendsto E.symm (𝓝 (E x)) (𝓝 x) := by
    simpa only [E.left_inv he'] using (E.continuousAt_symm (E.map_source he')).tendsto
  have ee : G =ᶠ[𝓝 (e x).val] H := by
    filter_upwards [ht.eventually eh,E.open_target.eventually_mem (E.map_source he')] with y hy hyt
    change G (E (E.symm y)) = H (E (E.symm y)) at hy
    rwa [E.right_inv hyt] at hy
  refine ⟨_,(hj'.comp _ hfi).congr_of_eventuallyEq ee,?_⟩
  rintro ⟨v,s⟩
  obtain ⟨a,ha⟩ := hk v
  obtain ⟨b',hb'⟩ := hs (a,s)
  obtain ⟨c',hc'⟩ := hl b'
  refine ⟨c',?_⟩
  change (K (fderiv ℝ F (c x).val (L c')).1,(fderiv ℝ F (c x).val (L c')).2) = _
  rw [hc',hb']
  exact Prod.ext ha rfl

/-- Construct the tangent map at one point. The representative outside
the local domain need not be smooth. -/
private theorem localSub {f : M → P} {x : M}
    (hf : ManifoldSmoothAt S.smoothStructure.val Q.smoothStructure.val f x)
    {e} (he : e ∈ S.smoothStructure.val) {d} (hd : d ∈ Q.smoothStructure.val)
    (hx : x ∈ e.source) (hy : f x ∈ d.source)
    (hs : Function.Surjective (chartDerivative e d f x)) :
    MapClassData.IsSubmersionAt S Q f x := by
  obtain ⟨R⟩ := fiberModel_exists ⊤ (by simp) _ S.smoothStructure.property.1 x
  obtain ⟨T⟩ := fiberModel_exists ⊤ (by simp) _ Q.smoothStructure.property.1 (f x)
  let := R.group
  let := R.module
  let := T.group
  let := T.module
  let E := R.coordinates e he hx
  let D := T.coordinates d hd hy
  let L := D.symm.toLinearMap.comp ((chartDerivative e d f x).toLinearMap.comp E.toLinearMap)
  refine ⟨⟨hf.1,fun c hc b hb hp hq =>
    LocalCoordinateExtension.of_le (hf.2 c hc b hb hp hq) le_top⟩,R,T,L,?_,
    D.symm.surjective.comp (hs.comp E.surjective)⟩
  intro c b hc hb hp hq v
  rw [fiber_coordinates_change ⊤ (by simp) _ _ T d b hd hb hy hq]
  have el : D (L v) = chartDerivative e d f x (E v) := D.apply_symm_apply _
  change chartDerivative d b id (f x) (D (L v)) = _
  rw [el]
  have es := fiber_coordinates_change ⊤ (by simp) _ _ R c e hc he hp hx v
  change E v = _ at es
  have h1 := chartDerivative_comp ⊤ (by simp) c d b f id x hp hf.1
    (hf.2 c hc d hd hp hy)
    (chartContDiffAt_of_compatible (Q.smoothStructure.property.1.2 d hd b hb) hy hq)
  have h2 := chartDerivative_comp ⊤ (by simp) c e d id f x hp continuousAt_id
    (chartContDiffAt_of_compatible (S.smoothStructure.property.1.2 c hc e he) hp hx)
    (hf.2 e he d hd hx hy)
  change FiniteRegularityData.chartDerivative c b f x = _ at h1
  change FiniteRegularityData.chartDerivative c d f x = _ at h2
  rw [es,h1,h2]
  rfl

private abbrev Eu (m : ℕ) := standardEuclideanManifold m

private theorem toEu {f : M → Euclidean m} {x : M}
    (h : VectorSmoothAt S.smoothStructure.val f x) :
    ManifoldSmoothAt S.smoothStructure.val (Eu m).smoothStructure.val f x := by
  obtain ⟨e,he,hx⟩ := S.smoothStructure.property.1.1 x
  obtain ⟨d,hd,hu,ed⟩ := standardEuclideanManifold_standard m
  apply (manifoldContDiffAt_iff_oneChart _ _ _ S.smoothStructure.property.1
    (Eu m).smoothStructure.property.1 _ _).2
  refine ⟨h.1,e,he,d,hd,hx,by rw [hu]; trivial,?_⟩
  obtain ⟨U,o,u,F,hF,eq⟩ := h.2 e he hx
  exact ⟨U,o,u,F,hF,eq.mono fun y hy => hy.trans (ed _).symm⟩

private theorem linearEu {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : Euclidean m →L[ℝ] V) (x : Euclidean m) :
    VectorSmoothAt (Eu m).smoothStructure.val L x := by
  obtain ⟨d,hd,hu,ed⟩ := standardEuclideanManifold_standard m
  have h := chartSmooth (S := Eu m) (Q := Eu m)
    (manifoldContDiff_id ⊤ _ (Eu m).smoothStructure.property.1 x) hd
    (by rw [hu]; trivial)
  apply (h.postcomp L.contDiff).congr
  exact Eventually.of_forall fun y => congrArg L (ed y)

private theorem inverseChart {d} (hd : d ∈ S.smoothStructure.val)
    {z : Euclidean n} (hz : z ∈ (ambientChart d).target) :
    ManifoldSmoothAt (Eu n).smoothStructure.val S.smoothStructure.val (ambientChart d).symm z := by
  obtain ⟨e,he,hu,ee⟩ := standardEuclideanManifold_standard n
  apply (manifoldContDiffAt_iff_oneChart _ _ _ (Eu n).smoothStructure.property.1
    S.smoothStructure.property.1 _ _).2
  refine ⟨(ambientChart d).continuousAt_symm hz,e,he,d,hd,by rw [hu]; trivial,
    ((ambientChart d).map_target hz).1,Set.univ,isOpen_univ,Set.mem_univ _,id,
    contDiff_id.contDiffOn,?_⟩
  filter_upwards [(ambientChart d).open_target.eventually_mem hz] with y hy
  exact (ee y).trans ((ambientChart d).right_inv hy).symm

/-- A smooth factor defined on an open set containing nearby values of F. -/
private def Germ (G : LocalMap.{u,t} S) (x : M) (F : M → Euclidean m) : Prop :=
  ∃ (V : Set (Euclidean m)), IsOpen V ∧ ∃ g : V → G.Target,
    SmoothOnOpen (Eu m) G.manifold V g ∧
    ∀ᶠ y in 𝓝 x, ∃ (hy : y ∈ G.domain) (hz : F y ∈ V), G.map ⟨y,hy⟩ = g ⟨F y,hz⟩

private theorem pull (G : LocalMap.{u,t} S) {x : M} {F : M → Euclidean m}
    (V : Set (Euclidean m)) (ho : IsOpen V) (g : Euclidean m → M)
    (hg : ∀ z ∈ V, ManifoldSmoothAt (Eu m).smoothStructure.val S.smoothStructure.val g z)
    (h : ∀ᶠ y in 𝓝 x, ∃ (hy : y ∈ G.domain) (hz : g (F y) ∈ G.domain),
      F y ∈ V ∧ G.map ⟨y,hy⟩ = G.map ⟨g (F y),hz⟩) : Germ G x F := by
  refine ⟨V ∩ g ⁻¹' G.domain, (show ContinuousOn g V from fun z hz =>
    (hg z hz).1.continuousWithinAt).isOpen_inter_preimage ho G.isOpen,
    fun z => G.map ⟨_,z.property.2⟩,?_,?_⟩
  · intro z
    obtain ⟨p,hp,eq⟩ := G.smooth ⟨_,z.property.2⟩
    exact ⟨p ∘ g,manifoldContDiffAt_comp S.smoothStructure.property.1.1
      (hg _ z.property.1) hp,fun y => eq ⟨_,y.property.2⟩⟩
  · filter_upwards [h] with y hy
    obtain ⟨a,b,c,e⟩ := hy
    exact ⟨a,⟨c,b⟩,e⟩

private def Solved (B : Stratum S) (x : B.carrier) (H : LocalMap.{u,t} S)
    (C : ι → Set M) (G : ι → LocalMap.{u,u} S) : Prop :=
  ∃ F : LocalMap.{u,0} S, SubmersiveAlong B.smooth Subtype.val x F ∧
    FactorsThrough H F ∧ ∀ j, x.val ∈ C j → FactorsThrough (G j) F

private theorem reduceGerm {H : LocalMap.{u,t} S} {x : M} {f : M → Euclidean m}
    (h : Germ H x f) :
    ∃ V ∈ 𝓝 x, ∀ (W : Set M) (o : IsOpen W)
      (hW : SmoothOnOpen S (Eu m) W (fun y => f y.val)), W ⊆ V →
      FactorsThrough H (LocalMap.mk _ _ _ (Eu m) (intrinsicBoundary_euclidean _)
        W o (fun y => f y.val) hW) := by
  obtain ⟨U,hu,g,hg,eg⟩ := h
  refine ⟨_,eg,?_⟩
  intro W o hw sub
  exact ⟨fun _ hy => (sub hy).choose,U,hu,g,hg,fun y => (sub y.property).choose_spec⟩

/-- Intersect the finitely many neighborhoods before restricting the
common Euclidean coordinate map. -/
private theorem solve [Finite ι] {x : B.carrier} {H : LocalMap.{u,t} S}
    {C : ι → Set M} {G : ι → LocalMap.{u,u} S}
    (f : M → Euclidean m) (hf : ∀ᶠ y in 𝓝 x.val, VectorSmoothAt S.smoothStructure.val f y)
    {e} (he : e ∈ B.smooth.smoothStructure.val) (hx : x ∈ e.source)
    (L : Euclidean B.dim →L[ℝ] Euclidean m) (hl : Function.Surjective L)
    (hd : FiniteRegularityData.HasCoordinateDerivative e (fun y => f y.val) x L)
    (hH : Germ H x.val f) (hG : ∀ i, x.val ∈ C i → Germ (G i) x.val f) :
    Solved B x H C G := by
  classical
  obtain ⟨V,hV,v⟩ := reduceGerm hH
  let I := {i : ι | x.val ∈ C i}
  choose U hU u using fun i : I => reduceGerm (hG i i.property)
  have hn : ∀ᶠ y in 𝓝 x.val, y ∈ V ∧ (∀ i, y ∈ U i) ∧
      VectorSmoothAt S.smoothStructure.val f y :=
    Eventually.and hV ((eventually_all.mpr hU).and hf)
  obtain ⟨W,sub,o,hw⟩ := mem_nhds_iff.mp hn
  have hs : SmoothOnOpen S (Eu m) W (fun y => f y.val) :=
    fun y => ⟨f,toEu (sub y.property).2.2,fun _ => rfl⟩
  refine ⟨_,⟨hw,fun y => f y.val,fun _ _ => rfl,?_⟩,
    v W o hs (fun _ h => (sub h).1), fun i hi =>
      u ⟨i,hi⟩ W o hs (fun _ h => (sub h).2.1 _)⟩
  obtain ⟨d,h,hu,ed⟩ := standardEuclideanManifold_standard m
  apply localSub (S := B.smooth) (Q := Eu m)
    (manifoldContDiffAt_comp S.smoothStructure.property.1.1
      (B.embedded.1 x) (toEu hf.self_of_nhds)) he h hx (by rw [hu]; trivial)
  obtain ⟨F,hF,eq⟩ := hd
  have el : chartDerivative e d (fun y => f y.val) x = L :=
    coordinateDerivative_eq e _ x hx L ⟨F,hF,eq.mono fun y hy => hy.trans (ed _).symm⟩
  exact el.symm ▸ hl

private theorem inactive [Finite ι] {x : B.carrier}
    {C : ι → Set M} {G : ι → LocalMap.{u,u} S}
    {f : M → P} (hq : IsBoundaryless Q) (hf : IsSmooth S Q f)
    (hs : MapClassData.IsSubmersionAt B.smooth Q (fun y => f y.val) x)
    (hn : ∀ i, x.val ∉ C i) :
    Solved B x (base Q hq f hf) C G := by
  obtain ⟨e,he,hx⟩ := B.smooth.smoothStructure.property.1.1 x
  obtain ⟨d,hd,hy⟩ := Q.smoothStructure.property.1.1 (f x.val)
  let D := ambientChart d
  have hy' := inside hq hd hy
  have ht := (hf x.val).1.eventually (D.open_source.eventually_mem hy')
  obtain ⟨_,R,T,L,hL,hl⟩ := hs
  let := R.group
  let := R.module
  let := T.group
  let := T.module
  have h := (MapClasses.differential_chart_invariants B.smooth Q (fun y => f y.val)
    x R T e d he hd hx hy L hL).2.2.mp hl
  refine solve (fun y => D (f y)) (ht.mono fun y h => chartSmooth (hf y) hd h.1)
    he hx _ h ?_ ?_ (fun i hi => (hn i hi).elim)
  · exact chartDerivative_exists ⊤ (by simp) e d (fun y => f y.val) x
      ((manifoldContDiffAt_comp S.smoothStructure.property.1.1 (B.embedded.1 x)
        (hf x.val)).2 e he d hd hx hy)
  · refine ⟨D.target,D.open_target,fun z => D.symm z.val,
      fun z => ⟨D.symm,inverseChart hd z.property,fun _ => rfl⟩,?_⟩
    filter_upwards [ht] with y hy
    exact ⟨Set.mem_univ _,D.map_source hy,(D.left_inv hy).symm⟩

/-- Use the chart of the largest active stratum and keep the radius
as the last factor. Decoding the projection gives all smaller constraints. -/
private theorem active [Finite ι] {x : B.carrier}
    {C : ι → Set M} {G : ι → LocalMap.{u,u} S}
    {f : M → P} (hq : IsBoundaryless Q) (hf : IsSmooth S Q f)
    (i : ι) (q : StratumTube.{u,w,z} A) (hg : Good q (G i))
    (hx : x.val ∈ q.tube.domain)
    (hrank : PairDerivative (B := B) q x hx (fun L _ _ => Function.Surjective L))
    (hbase : ∀ y : q.tube.domain, f (q.tube.pi y).val = f y.val)
    (hold : ∀ j, x.val ∈ C j → j ≠ i →
      ∀ᶠ y in 𝓝 x.val, ∃ (h : y ∈ q.tube.domain) (ha : y ∈ (G j).domain)
        (hb : (q.tube.pi ⟨y,h⟩).val ∈ (G j).domain),
        (G j).map ⟨y,ha⟩ = (G j).map ⟨_,hb⟩) :
    Solved B x (base Q hq f hf) C G := by
  obtain ⟨e,he,hxe⟩ := B.smooth.smoothStructure.property.1.1 x
  obtain ⟨d,hd,hxd⟩ := A.smooth.smoothStructure.property.1.1 (q.tube.pi ⟨x.val,hx⟩)
  let D := ambientChart d
  obtain ⟨p,r,hp,_,eq⟩ := reps q ⟨x.val,hx⟩
  have hx' : p x.val ∈ D.source := (eq ⟨x.val,hx⟩).1.symm ▸ inside A.noBoundary hd hxd
  have hn := (q.tube.open_domain.eventually_mem hx).and
    (hp.1.eventually (D.open_source.eventually_mem hx'))
  let J : (Euclidean A.dim × ℝ) ≃L[ℝ] Euclidean (A.dim+1) :=
    ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := (Fin A.dim → ℝ) × ℝ)
      (F := Fin (A.dim+1) → ℝ) (by simp [Module.finrank_prod])
  let F := fun y => J (D (p y),r y)
  have smooth : ∀ᶠ y in 𝓝 x.val, VectorSmoothAt S.smoothStructure.val F y := by
    filter_upwards [hn] with y hy
    obtain ⟨a,b,ha,hb,eab⟩ := reps q ⟨y,hy.1⟩
    have ep : a =ᶠ[𝓝 y] p := (q.tube.open_domain.eventually_mem hy.1).mono
      fun z hz => (eab ⟨z,hz⟩).1.trans (eq ⟨z,hz⟩).1.symm
    have er : b =ᶠ[𝓝 y] r := (q.tube.open_domain.eventually_mem hy.1).mono
      fun z hz => (eab ⟨z,hz⟩).2.trans (eq ⟨z,hz⟩).2.symm
    exact ((chartSmooth (manifoldContDiffAt_congr ha ep) hd hy.2.1).prod
      (hb.congr er)).postcomp J.contDiff
  obtain ⟨_,_,_,K,_,ek,L,hL,hl⟩ := hrank e he d hd hxe hxd
  let a := (ContinuousLinearMap.fst ℝ (Euclidean A.dim) ℝ).comp J.symm.toContinuousLinearMap
  let b := (ContinuousLinearMap.snd ℝ (Euclidean A.dim) ℝ).comp J.symm.toContinuousLinearMap
  let V := a ⁻¹' D.target
  have ho : IsOpen V := D.open_target.preimage a.continuous
  let g := D.symm ∘ a
  have gs (z) (hz : z ∈ V) :
      ManifoldSmoothAt (Eu (A.dim+1)).smoothStructure.val A.smooth.smoothStructure.val g z :=
    manifoldContDiffAt_comp (Eu A.dim).smoothStructure.property.1.1
      (toEu (linearEu a z)) (inverseChart hd hz)
  have ha (y) : a (F y) = D (p y) := congrArg Prod.fst (J.symm_apply_apply _)
  have hb (y) : b (F y) = r y := congrArg Prod.snd (J.symm_apply_apply _)
  have dec : ∀ᶠ y in 𝓝 x.val, ∃ h : y ∈ q.tube.domain, F y ∈ V ∧
      g (F y) = q.tube.pi ⟨y,h⟩ ∧ b (F y) = q.tube.rho ⟨y,h⟩ := by
    filter_upwards [hn] with y hy
    refine ⟨hy.1,?_,?_,(hb y).trans (eq ⟨y,hy.1⟩).2⟩
    · change a (F y) ∈ D.target
      rw [ha]
      exact D.map_source hy.2
    · rw [show g (F y) = D.symm (a (F y)) from rfl,ha,D.left_inv hy.2]
      exact (eq ⟨y,hy.1⟩).1
  refine solve F smooth he hxe (J.toContinuousLinearMap.comp L) (J.surjective.comp hl) ?_ ?_ ?_
  · refine ⟨J ∘ K,J.hasFDerivAt.comp _ hL,?_⟩
    filter_upwards [ek] with y hy
    obtain ⟨h,_,ey⟩ := hy
    obtain ⟨py,ry⟩ := eq ⟨y.val,h⟩
    exact congrArg J (ey.trans (Prod.ext (congrArg D py.symm) ry.symm))
  · refine ⟨V,ho,fun z => f (g z.val).val,?_,?_⟩
    · intro z
      exact ⟨fun w => f (g w).val,manifoldContDiffAt_comp S.smoothStructure.property.1.1
        (manifoldContDiffAt_comp A.smooth.smoothStructure.property.1.1
          (gs _ z.property) (A.embedded.1 _)) (hf _),fun _ => rfl⟩
    · filter_upwards [dec] with y hy
      obtain ⟨h,hv,eg,_⟩ := hy
      exact ⟨Set.mem_univ _,hv,(hbase ⟨y,h⟩).symm.trans
        (congrArg (fun z : A.carrier => f z.val) eg.symm)⟩
  · intro j hj
    by_cases hji : j = i
    · subst j
      obtain ⟨R,hs,builds,hg'⟩ := hg
      rw [hg']
      refine ⟨V,ho,fun z => (g z.val,copyReal (b z.val)),?_,?_⟩
      · intro z
        exact ⟨_,builds g b _ (gs _ z.property) (linearEu b z.val),fun _ => rfl⟩
      · filter_upwards [dec] with y hy
        obtain ⟨h,hv,eg,eb⟩ := hy
        exact ⟨h,hv,Prod.ext eg.symm (congrArg copyReal eb.symm)⟩
    · apply pull (G j) V ho (fun z => (g z).val)
        (fun z hz => manifoldContDiffAt_comp A.smooth.smoothStructure.property.1.1
          (gs z hz) (A.embedded.1 _))
      filter_upwards [dec,hold j hj hji] with y hy h
      obtain ⟨_,hv,eg,_⟩ := hy
      obtain ⟨_,ha',hb',e'⟩ := h
      simp only [eg]
      exact ⟨ha',hb',hv,e'⟩

variable {D : Stratification S X ι} {I : Set ι}
  {T U : PartialSystem.{u,v,w,z} D I}

omit [TopologicalSpace P] in
theorem preserveShrink {f : M → P}
    (h : ∀ i hi, Shrinks (U i hi) (T i hi))
    (hf : Preserves D T f) (hp : ProjectionCommutes D T) (hr : RadiusCommutes D T) :
    Preserves D U f ∧ ProjectionCommutes D U ∧ RadiusCommutes D U := by
  have both (i) (hi : i ∈ I) (j) (hj : j ∈ I) (hij : Incident X (D.piece i) (D.piece j))
      (y : M) (a : y ∈ (U i hi).tube.domain) (b : y ∈ (U j hj).tube.domain)
      (c : ((U j hj).tube.pi ⟨y,b⟩).val ∈ (U i hi).tube.domain) :
      (U i hi).tube.pi ⟨_,c⟩ = (U i hi).tube.pi ⟨y,a⟩ ∧
      (U i hi).tube.rho ⟨_,c⟩ = (U i hi).tube.rho ⟨y,a⟩ := by
    have a' := (h i hi).1 a
    have b' := (h j hj).1 b
    have c' := (h i hi).1 c
    obtain ⟨p,r⟩ := (h i hi).2 ⟨_,c⟩ c'
    obtain ⟨p',r'⟩ := (h i hi).2 ⟨_,a⟩ a'
    rw [p,r,p',r']
    have eq := ((h j hj).2 ⟨y,b⟩ b').1
    have hnew : ((T j hj).tube.pi ⟨y,b'⟩).val ∈ (T i hi).tube.domain := by rw [← eq]; exact c'
    have ee : (⟨_,c'⟩ : (T i hi).tube.domain) = ⟨_,hnew⟩ := Subtype.ext (congrArg (fun z : (D.piece j).carrier => z.val) eq)
    exact ⟨(congrArg (T i hi).tube.pi ee).trans (hp i hi j hj hij y a' b' hnew),
      (congrArg (T i hi).tube.rho ee).trans (hr i hi j hj hij y a' b' hnew)⟩
  refine ⟨?_,fun i a j b h y c d e => (both i a j b h y c d e).1,
    fun i a j b h y c d e => (both i a j b h y c d e).2⟩
  intro i hi y a
  rw [((h i hi).2 ⟨y,a⟩ ((h i hi).1 a)).1]
  exact hf i hi y _

private theorem restrictRank {q t : StratumTube.{u,w,z} A} (h : Shrinks q t)
    (x : B.carrier) (hx : x.val ∈ q.tube.domain)
    (ht : TubeSubmersionAt A B t.tube x (h.1 hx)) :
    PairDerivative (B := B) q x hx (fun L _ _ => Function.Surjective L) := by
  apply rankChange
  obtain ⟨pos,e,he,a,d,hd,b,F,hf,hs,eg⟩ := ht
  obtain ⟨p,r⟩ := h.2 ⟨x.val,hx⟩ (h.1 hx)
  refine ⟨by rwa [r],e,he,a,d,hd,by rwa [p],F,hf,hs,?_⟩
  filter_upwards [eg,(continuous_subtype_val.tendsto x).eventually
    (q.tube.open_domain.eventually_mem hx)] with y hy hq
  obtain ⟨h',u,v⟩ := hy
  obtain ⟨p',r'⟩ := h.2 ⟨y.val,hq⟩ h'
  exact ⟨hq,by rwa [p'],by rwa [p',r']⟩

private theorem projected {q : StratumTube.{u,w,z} A} {r : StratumTube.{u,w,z} B}
    {x : M} (ha : x ∈ q.tube.domain) (hb : x ∈ r.tube.domain)
    (hp : (r.tube.pi ⟨x,hb⟩).val ∈ q.tube.domain) :
    ∀ᶠ y in 𝓝 x, ∃ (_a : y ∈ q.tube.domain) (b : y ∈ r.tube.domain),
      (r.tube.pi ⟨y,b⟩).val ∈ q.tube.domain := by
  obtain ⟨p,_,h,_,e⟩ := reps r ⟨x,hb⟩
  have h' : (p x).val ∈ q.tube.domain := by rwa [(e ⟨x,hb⟩).1]
  filter_upwards [q.tube.open_domain.eventually_mem ha,r.tube.open_domain.eventually_mem hb,
    (continuous_subtype_val.continuousAt.comp h.1).eventually
      (q.tube.open_domain.eventually_mem h')] with y a b c
  exact ⟨a,b,by rw [← (e ⟨y,b⟩).1]; exact c⟩

/-- Impose all higher-stratum rank tests before the common buffer shrink. -/
private theorem admissible [Finite ι] (hw : IsWhitney D)
    (i : ι) (q : StratumTube.{u,w,z} (D.piece i)) :
    ∃ V : Set M, IsOpen V ∧ (D.piece i).carrier ⊆ V ∧
      ∀ j, Incident X (D.piece i) (D.piece j) →
      ∀ x : (D.piece j).carrier, x.val ∈ V → ∀ h : x.val ∈ q.tube.domain,
        TubeSubmersionAt (D.piece i) (D.piece j) q.tube x h := by
  let W := {y : M | ∀ j, Incident X (D.piece i) (D.piece j) →
    ∀ (hy : y ∈ (D.piece j).carrier) (h : y ∈ q.tube.domain),
      TubeSubmersionAt (D.piece i) (D.piece j) q.tube ⟨y,hy⟩ h}
  refine ⟨interior W,isOpen_interior,?_,fun j hij x hx =>
    (show x.val ∈ W from interior_subset hx) j hij x.property⟩
  intro y hy
  apply mem_interior_iff_mem_nhds.mpr
  change ∀ᶠ z in 𝓝 y, ∀ j, _
  apply eventually_all.mpr
  intro j
  by_cases hij : Incident X (D.piece i) (D.piece j)
  · have ne : i ≠ j := fun e => hij.1 (by rw [e])
    exact (goodNear q.tube (D.disjoint ne) ⟨y,hy⟩ (hw i j hij _)).mono fun _ h _ => h
  · exact Eventually.of_forall fun _ h => (hij h).elim

private theorem traceEq {s i : ι} (hd : (D.piece i).dim < (D.piece s).dim)
    {C : Set M} (h : closure C \ (closure (D.piece i).carrier \ (D.piece i).carrier) ⊆ C) :
    closure C ∩ Set.range (Subtype.val : (D.piece s).carrier → M) =
      C ∩ Set.range (Subtype.val : (D.piece s).carrier → M) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨hx,y,rfl⟩
    refine ⟨h ⟨hx,?_⟩,y,rfl⟩
    intro hy
    have hX : y.val ∈ X := D.cover.le (Set.mem_iUnion.mpr ⟨s,y.property⟩)
    have inc : Incident X (D.piece s) (D.piece i) :=
      ⟨fun e => hy.2 (e ▸ y.property),y.val,y.property,hX,hy.1⟩
    exact (Nat.lt_asymm hd (D.frontier s i inc).2)
  · exact fun _ h => ⟨subset_closure h.1,h.2⟩

/-- One common choice of lower tubes and buffers works for the entire
next dimension, including when there are no lower strata. -/
theorem stage : stageSpec.{u,v,w,z,t} := by
  classical
  intro n m k l M _ S X ι _ D hX hw P _ Q hq f hf hs d T hpres hp hr
  let I := below D d
  let t := fun i : I => T i i.property
  choose V vo vc vr using fun i : I => admissible hw i.val (t i)
  obtain ⟨q,C,hc,sep,proj⟩ := tubeBuffers D hX I (fun i => (t i).rank)
    (fun i => (t i).index) (fun i => (t i).E) (fun i => (t i).bundle)
    (fun i => (t i).metric) (fun i => (t i).tube) V vo vc
  let U : PartialSystem.{u,v,w,z} D I :=
    fun i hi => { T i hi with tube := q ⟨i,hi⟩ }
  have shrink : ∀ i hi, Shrinks (U i hi) (T i hi) := by
    intro i hi
    obtain ⟨_,sub,eq,_⟩ := hc ⟨i,hi⟩
    exact ⟨sub,fun y h => ⟨congrArg TotalSpace.proj (eq y h),
      congrArg (normSq (T i hi).metric) (eq y h)⟩⟩
  obtain ⟨pres,comm,rad⟩ := preserveShrink shrink hpres hp hr
  have inc : Incidence D U := by
    intro i hi j ne x hx
    by_contra hn
    obtain ⟨_,_,_,_,_,_,_,avoid⟩ := hc ⟨i,hi⟩
    exact Set.disjoint_left.mp (avoid j ne hn) hx x.property
  have rank : Rank D U := by
    intro i hi j hij x hx
    exact restrictRank (shrink i hi) x hx
      (vr ⟨i,hi⟩ j hij x ((hc ⟨i,hi⟩).1 hx) _)
  have chain (i j : I) (ne : i ≠ j) (x : M) (hx : x ∈ C i ∩ C j) :
      Incident X (D.piece i) (D.piece j) ∨ Incident X (D.piece j) (D.piece i) := by
    by_contra! h
    exact Set.disjoint_left.mp (sep i j ne h.1 h.2).2 hx.1 hx.2
  choose G good using fun i : I => pairExists (U i i.property)
  have sub (i : I) : C i ⊆ (U i i.property).tube.domain := (hc i).2.2.2.2.1
  refine ⟨U,C,G,shrink,pres,comm,rad,inc,rank,?_,chain,proj,?_⟩
  · intro i
    obtain ⟨R,sm,_,e⟩ := good i
    exact ⟨(hc i).2.2.2.1,sub i,R,_,sm,e⟩
  intro s hd
  have lt (i : I) : (D.piece i).dim < (D.piece s).dim := hd.symm ▸
    (show (D.piece i).dim < d from i.property)
  have fact (x : (D.piece s).carrier) :
      Solved (D.piece s) x (base Q hq f hf) C G := by
    let J := {i : I | x.val ∈ C i}
    by_cases hj : J.Nonempty
    · obtain ⟨i,hi,maxi⟩ := Set.exists_max_image J (fun i => (D.piece i).dim)
        (Set.toFinite _) hj
      have hxi := sub i hi
      have ne : i.val ≠ s := fun e => Nat.ne_of_lt (lt i) (congrArg (fun j => (D.piece j).dim) e)
      have hij := inc i i.property s ne x hxi
      refine active hq hf i (U i i.property) (good i) hxi
        (rank i i.property s hij x hxi) (fun y => pres i i.property y.val y.property) ?_
      intro j hxj hne
      have hji : Incident X (D.piece j) (D.piece i) := by
        rcases chain j i hne _ ⟨hxj,hi⟩ with h|h
        · exact h
        · exact (Nat.not_lt_of_ge (maxi j hxj) (D.frontier i j h).2).elim
      have hproj := proj j i hji ⟨x.val,hxi⟩ ⟨hxj,hi⟩
      obtain ⟨R,sm,_,eg⟩ := good j
      rw [eg]
      filter_upwards [projected (q := U j j.property) (r := U i i.property)
        (sub j hxj) hxi hproj] with y hy
      obtain ⟨a,b,c⟩ := hy
      exact ⟨b,a,c,Prod.ext (comm j j.property i i.property hji y a b c).symm
        (congrArg copyReal (rad j j.property i i.property hji y a b c).symm)⟩
    · exact inactive hq hf (hs s x) (fun i h => hj ⟨i,h⟩)
  refine ⟨⟨(D.piece s).noBoundary,D.noBoundary,(D.piece s).embedded,?_,
    base Q hq f hf,fun _ _ => Set.mem_univ _,inferInstance,C,?_,G,?_,fact⟩,rfl,rfl,rfl⟩
  · rw [Subtype.range_val]
    exact (D.piece s).locallyClosed
  · intro i
    exact traceEq (D := D) (s := s) (i := i) (lt i) (hc i).2.2.2.2.2.2.1
  · intro i
    obtain ⟨R,sm,_,e⟩ := good i
    rw [e]
    exact fun _ h => sub i h.1

end
end JointTopology.TargetStage

