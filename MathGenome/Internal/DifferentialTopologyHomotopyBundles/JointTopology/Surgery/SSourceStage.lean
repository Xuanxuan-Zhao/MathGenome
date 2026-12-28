import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SSourceStage
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SSourceFactor
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C8_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C8_A1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SImageOrder
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STubeProblem
import Batteries.Tactic.OpenPrivate
namespace JointTopology.SourceStage
open Whitney Control AmbientTubes TubeData SmoothManifolds DifferentRank
  Filter Topology FiniteRegularity ProductData RegularDomainData ContDiff
open private valid onto onTube smooth center from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDifferentRank
open private goodNear tubeCoords radial iso chosen chosen_mem from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C8_8
open private euclideanInteriorAtlas_isContDiffAtlas euclideanInteriorChart
  euclideanInteriorChart_source chart_interior_of_boundary_empty from
  MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Products
noncomputable section
set_option maxHeartbeats 1500000
universe u v r w z b t
variable {n m : ℕ} {k l : ModelKind} {M N : Type u}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : Manifold n k M} {R : Manifold m l N}
  {X : Set M} {Y : Set N} {ι : Type v} {κ : Type r}
  {A B : Stratum S}

-- Transport one surjective chart derivative to the full coordinate tangent spaces.
private theorem subAt {f : M → N} {x : M}
    (hf : ManifoldContDiffAt ⊤ S.smoothStructure.val R.smoothStructure.val f x)
    {c : ModelChart n k M} {d : ModelChart m l N}
    (hc : c ∈ S.smoothStructure.val) (hx : x ∈ c.source)
    (hd : d ∈ R.smoothStructure.val) (hy : f x ∈ d.source)
    (sur : Function.Surjective (FiniteRegularityData.chartDerivative c d f x)) :
    MapClassData.IsSubmersionAt S R f x := by
  obtain ⟨F⟩ := fiberModel_exists ⊤ le_top _ S.smoothStructure.property.1 x
  obtain ⟨G⟩ := fiberModel_exists ⊤ le_top _ R.smoothStructure.property.1 (f x)
  let := F.group
  let := F.module
  let := G.group
  let := G.module
  let E := F.coordinates c hc hx
  let D := G.coordinates d hd hy
  refine ⟨⟨hf.1,fun e he j hj h i => LocalCoordinateExtension.of_le
    (hf.2 e he j hj h i) le_top⟩, F,G,
    D.symm.toLinearMap.comp ((FiniteRegularityData.chartDerivative c d f x).toLinearMap.comp E.toLinearMap), ?_,
    D.symm.surjective.comp (sur.comp E.surjective)⟩
  intro e j he hj h i v
  rw [fiber_coordinates_change ⊤ le_top _ _ G d j hd hj hy i]
  have h1 := chartDerivative_comp ⊤ le_top e d j f id x h hf.1
    (hf.2 e he d hd h hy)
    (chartContDiffAt_of_compatible (R.smoothStructure.property.1.2 d hd j hj) hy i)
  have h2 := chartDerivative_comp ⊤ le_top e c d id f x h continuousAt_id
    (chartContDiffAt_of_compatible (S.smoothStructure.property.1.2 e he c hc) h hx)
    (hf.2 c hc d hd hx hy)
  change FiniteRegularityData.chartDerivative e j f x = _ at h1
  change FiniteRegularityData.chartDerivative e d f x = _ at h2
  rw [h1,h2]
  change FiniteRegularityData.chartDerivative d j id (f x) (D (D.symm (FiniteRegularityData.chartDerivative c d f x (E v)))) = _
  rw [D.apply_symm_apply]
  unfold E
  rw [fiber_coordinates_change ⊤ le_top _ _ F e c he hc h hx]
  rfl

private def pair (U : StratumTube.{u,w,z} A) (x : M) := (retract U x, radius U x)

private theorem rad (U : StratumTube.{u,w,z} A) {x : M} (h : x ∈ U.tube.domain) :
    radius U x = U.tube.rho ⟨_,h⟩ := by simp [radius,h]

private def line : ℝ ≃L[ℝ] Euclidean 1 :=
  (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm

private def pack (C : ProductCoordinates n .euclidean 1 .euclidean .euclidean) :=
  (ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ (Euclidean n)) line).trans
    C.linearEquiv

-- Use the interior charts of the boundaryless center so their coordinate values stay unchanged.
private theorem pairAtlas (A : Stratum S) :
    ∃ (P : Manifold (A.dim+1) .euclidean (A.carrier × ℝ))
      (L : (Euclidean A.dim × ℝ) ≃L[ℝ] Euclidean (A.dim+1)),
      IsBoundaryless P ∧ IsSmooth P A.smooth Prod.fst ∧
      ∀ d ∈ A.smooth.smoothStructure.val, ∃ e ∈ P.smoothStructure.val,
        (∀ p : A.carrier × ℝ, p.1 ∈ d.source → p ∈ e.source) ∧
        ∀ p, (e p).val = L ((d p.1).val,p.2) := by
  let := A.smooth.topologicalManifold.hausdorff
  let := A.smooth.topologicalManifold.secondCountable
  obtain ⟨C⟩ := exists_euclidean_productCoordinates A.dim 1
  have h := productAtlas_isContDiffAtlas C ⊤ _ _
    (euclideanInteriorAtlas_isContDiffAtlas A.smooth A.noBoundary)
    RegularDomains.realChart_isContDiffAtlas
  let P : Manifold (A.dim+1) .euclidean (A.carrier × ℝ) :=
    { topologicalManifold := ⟨inferInstance,inferInstance,_,h.1⟩
      smoothStructure := ⟨_,maximalExtension_isMaximal h⟩ }
  have aux (d) (hd : d ∈ A.smooth.smoothStructure.val) :
      ∃ e ∈ P.smoothStructure.val, (∀ p : A.carrier × ℝ, p.1 ∈ d.source → p ∈ e.source) ∧
        ∀ p, (e p).val = pack C ((d p.1).val,p.2) := by
    refine ⟨productChart C (euclideanInteriorChart d) realChart,
      subset_maximalExtension h ⟨_,⟨d,hd,rfl⟩,_,Set.mem_singleton _,rfl⟩,?_,fun _ => rfl⟩
    intro p hp
    rw [productChart_source,euclideanInteriorChart_source]
    exact ⟨⟨hp,chart_interior_of_boundary_empty A.smooth A.noBoundary hd hp⟩,Set.mem_univ _⟩
  refine ⟨P,pack C,intrinsicBoundary_euclidean P,?_,aux⟩
  intro p
  obtain ⟨d,hd,hp⟩ := A.smooth.smoothStructure.property.1.1 p.1
  obtain ⟨e,he,hs,ev⟩ := aux d hd
  apply (manifoldContDiffAt_iff_oneChart _ _ _ P.smoothStructure.property.1
    A.smooth.smoothStructure.property.1 Prod.fst p).mpr
  refine ⟨continuous_fst.continuousAt,e,he,d,hd,hs p hp,hp,
    Set.univ,isOpen_univ,Set.mem_univ _,fun x => ((pack C).symm x).1,
    (pack C).symm.contDiff.fst.contDiffOn,?_⟩
  filter_upwards with q
  rw [ev,(pack C).symm_apply_apply]

private theorem pairData (U : StratumTube.{u,w,z} A) :
    ∃ P : Manifold (A.dim+1) .euclidean (A.carrier × ℝ),
      IsBoundaryless P ∧ IsSmooth P A.smooth Prod.fst ∧
      (∀ a : A.carrier, ∀ᶠ y in 𝓝 a.val,
        ManifoldContDiffAt ⊤ S.smoothStructure.val P.smoothStructure.val (pair U) y) ∧
      ∀ (B : Stratum S) (x : B.carrier) h, TubeSubmersionAt A B U.tube x h →
        ManifoldContDiffAt ⊤ S.smoothStructure.val P.smoothStructure.val (pair U) x.val →
        MapClassData.IsSubmersionAt B.smooth P (pair U ∘ Subtype.val) x := by
  obtain ⟨P,L,hP,hfst,charts⟩ := pairAtlas A
  refine ⟨P,hP,hfst,?_,?_⟩
  · intro a
    obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 a.val
    obtain ⟨F,p,_,_,he⟩ := tubeCoords U.tube a hc hx
    obtain ⟨e,hem,hs,ev⟩ := charts _ (chosen_mem A a).1
    let D := InteriorInverse.ambientChart c
    have ha : a.val ∈ D.source :=
      ⟨hx,chart_interior_of_boundary_empty S U.tube.ambient hc hx⟩
    let G := L ∘ radial F ∘ iso n
    have hg : ∀ᶠ y in 𝓝 a.val, ContDiffAt ℝ ∞ G (D y) ∧
        (e (pair U y)).val = G (D y) ∧ pair U y ∈ e.source ∧ y ∈ U.tube.domain := by
      filter_upwards [he] with y hy
      obtain ⟨hf,h,ep,hd,eq⟩ := hy
      have hr : ContDiffAt ℝ ∞ (radial F) (coords c y) :=
        hf.fst.prodMk (hf.snd.norm_sq ℝ)
      refine ⟨L.contDiff.contDiffAt.comp _ (hr.comp (f := iso n) (c y).val
        (iso n).contDiff.contDiffAt),?_,hs _ ?_,h⟩
      · rw [ev]
        change L ((chosen A a (retract U y)).val,radius U y) = L (radial F (coords c y))
        rw [onTube U h,rad U h,eq,ep]
      · change retract U y ∈ _
        rwa [onTube U h,← ep]
    have ht := D.symm.continuousAt (D.map_source ha) |>.tendsto
    rw [D.left_inv ha] at ht
    have hh : ∀ᶠ z in 𝓝 (D a.val), ContDiffAt ℝ ∞ G z := by
      filter_upwards [ht.eventually hg,D.open_target.eventually_mem (D.map_source ha)] with z hz h
      exact D.right_inv h ▸ hz.1
    obtain ⟨V,hv,hopen,hin⟩ := mem_nhds_iff.mp hh
    filter_upwards [hg.eventually_nhds,D.open_source.eventually_mem ha,
      (D.continuousAt ha).preimage_mem_nhds (hopen.mem_nhds hin)] with y hy hyD hyV
    obtain ⟨_,_,hey,hu⟩ := hy.self_of_nhds
    have cr : ContinuousAt (radius U) y := by
      obtain ⟨f,hf,ef⟩ := U.tube.backward ⟨y,hu⟩
      apply ((STubeShrink.normCont U.metric).continuousAt.comp hf.1).congr
      filter_upwards [U.tube.open_domain.eventually_mem hu] with z hz
      rw [Function.comp_apply,ef ⟨z,hz⟩,rad U hz]
      rfl
    apply (manifoldContDiffAt_iff_oneChart _ _ _ S.smoothStructure.property.1
      P.smoothStructure.property.1 (pair U) y).mpr
    exact ⟨(smooth U hu).1.prodMk cr,c,hc,e,hem,hyD.1,hey,V,hopen,hyV,G,
      fun z hz => (show ContDiffAt ℝ ∞ G z from hv hz).contDiffWithinAt,
      hy.mono fun _ h => h.2.1.symm⟩
  · rintro B x h ⟨_,c,hc,hx,d,hd,hy,F,hf,sur,eq⟩ sm
    obtain ⟨e,hem,hs,ev⟩ := charts d hd
    refine subAt (manifoldContDiffAt_comp S.smoothStructure.property.1.1
      (B.embedded.1 x) sm) hc hx hem (hs _ ?_) ?_
    · change retract U x.val ∈ _
      rwa [onTube U h]
    · have ed : FiniteRegularityData.chartDerivative c e (pair U ∘ Subtype.val) x =
          L.toContinuousLinearMap.comp (fderiv ℝ F (c x).val) := by
        refine coordinateDerivative_eq c _ x hx _ ⟨L ∘ F,
          L.hasFDerivAt.comp _ (hf.differentiableAt (by simp)).hasFDerivAt,?_⟩
        filter_upwards [eq] with y he
        obtain ⟨h',_,ef⟩ := he
        change L (F (c y).val) = (e (pair U y.val)).val
        rw [ev,ef]
        unfold pair
        simp only [onTube U h',rad U h']
      rw [ed]
      exact L.surjective.comp sur

private def Germ (R : Manifold m l N) (f : M → N) (x : M) (G : LocalMap.{u,u} S) : Prop :=
  ∃ (V : Set N), IsOpen V ∧ ∃ g : V → G.Target, SmoothOnOpen R G.manifold V g ∧
    ∀ᶠ y in 𝓝 x, ∃ (hy : y ∈ G.domain) (hv : f y ∈ V), G.map ⟨_,hy⟩ = g ⟨_,hv⟩

private theorem direct {f : M → N} {x : M}
    {p : ℕ} {j : ModelKind} {Z : Type u} [TopologicalSpace Z]
    {T : Manifold p j Z} {h O ho g hg}
    (q : N → Z) (hq : IsSmooth R T q) (he : ∀ᶠ y in 𝓝 x, y ∈ O ∧ g y = q (f y)) :
    Germ R f x (localMap S T h O ho g hg) := by
  refine ⟨Set.univ,isOpen_univ,fun z => q z.val, fun z => ⟨q,hq _,fun _ => rfl⟩,?_⟩
  filter_upwards [he] with y hy
  exact ⟨hy.1,Set.mem_univ _,hy.2⟩

private theorem smaller {f : M → N} {x : M}
    {U : StratumTube.{u,w,z} A} {same : Prop} {O : Set M} {G : LocalMap.{u,u} S}
    (hG : Constraint U same O G) (q : N → M) (hq : IsSmooth R S q)
    (he : ∀ᶠ y in 𝓝 x, y ∈ O ∧ q (f y) ∈ O ∧
      retract U (q (f y)) = retract U y ∧ (same → radius U (q (f y)) = radius U y)) :
    Germ R f x G := by
  have aux {p : ℕ} {j : ModelKind} {Z : Type u} [TopologicalSpace Z]
      {T : Manifold p j Z} {h ho g hg}
      (eq : ∀ᶠ y in 𝓝 x, g (q (f y)) = g y) :
      Germ R f x (localMap S T h O ho g hg) := by
    refine ⟨q ⁻¹' O,ho.preimage (continuous_iff_continuousAt.mpr fun z => (hq z).1),
      fun z => g (q z.val),fun z => ⟨g ∘ q,manifoldContDiffAt_comp
        S.smoothStructure.property.1.1 (hq _) (hg _ z.property),fun _ => rfl⟩,?_⟩
    filter_upwards [he,eq] with y hy ey
    exact ⟨hy.1,hy.2.1,ey.symm⟩
  by_cases hs : same
  · obtain ⟨P,h,ho,hg,rfl⟩ := hG.1 hs
    exact aux (he.mono fun _ a => Prod.ext a.2.2.1 (a.2.2.2 hs))
  · obtain ⟨ho,hg,rfl⟩ := hG.2 hs
    exact aux (he.mono fun _ a => a.2.2.1)

-- Intersect the finitely many ambient germs before forming the common local map.
private theorem assemble {J : Type v} [Finite J] {x : B.carrier}
    (H : LocalMap.{u,u} S) (C : J → Set M) (G : J → LocalMap.{u,u} S)
    (R : Manifold m l N) (hR : IsBoundaryless R) (f : M → N)
    (hf : ∀ᶠ y in 𝓝 x.val, ManifoldContDiffAt ⊤ S.smoothStructure.val R.smoothStructure.val f y)
    (sub : MapClassData.IsSubmersionAt B.smooth R (f ∘ Subtype.val) x)
    (hh : Germ R f x.val H) (hg : ∀ i, x.val ∈ C i → Germ R f x.val (G i)) :
    ∃ F : LocalMap.{u,u} S, SubmersiveAlong B.smooth Subtype.val x F ∧
      FactorsThrough H F ∧ ∀ i, x.val ∈ C i → FactorsThrough (G i) F := by
  let K := {i : J // x.val ∈ C i}
  have hg' : ∀ i : K, Germ R f x.val (G i.val) := fun i => hg _ i.property
  unfold Germ at hg'
  choose V hv g sg eg using hg'
  obtain ⟨W,hw,q,sq,eq⟩ := hh
  obtain ⟨O,ho,op,hx⟩ := mem_nhds_iff.mp (hf.and (eq.and (eventually_all.mpr eg)))
  refine ⟨localMap S R hR O op f (fun _ h => (ho h).1),
    ⟨hx,f ∘ Subtype.val,fun _ _ => rfl,sub⟩,?_,?_⟩
  · refine ⟨fun _ h => (ho h).2.1.choose,W,hw,q,sq,fun y => ?_⟩
    exact (ho y.property).2.1.choose_spec
  · intro i hi
    let a : K := ⟨i,hi⟩
    refine ⟨fun _ h => ((ho h).2.2 a).choose,V a,hv a,g a,sg a,fun y => ?_⟩
    exact ((ho y.property).2.2 a).choose_spec

private theorem transport {E : Stratification R Y κ} {i j : κ}
    (e : i = j) {A : Stratum S} (s : A.carrier → (E.piece i).carrier)
    (hs : IsSmooth A.smooth (E.piece i).smooth s) :
    ∃ r : A.carrier → (E.piece j).carrier, IsSmooth A.smooth (E.piece j).smooth r ∧
      ∀ x, (r x).val = (s x).val := by
  subst j
  exact ⟨s,hs,fun _ => rfl⟩

theorem stage : statement.{u,v,r,w,z,b,t} := by
  classical
  intro n m k l M N _ _ S R X Y ι κ _ _ D E g a s closed wh hg agree sm sub af
    T comm d I dim U image old proj
  let V := fun j => allTubes E T (a j)
  have cg := continuous_iff_continuousAt.mpr (fun y => (hg y).1)
  have order := Surgery.SImageOrder.imageOrder D E g a cg (by
    intro i x hx
    rw [← show (s i ⟨x,hx⟩).val = g x from agree i _]
    exact (s i ⟨x,hx⟩).property)
  choose P hp fst near rank using fun i => pairData (U i)
  -- Simultaneous fiber products are needed only for strictly different images.
  have diff (i : I) : ∃ O : Set M, IsOpen O ∧ (D.piece i).carrier ⊆ O ∧
      O ⊆ (U i).tube.domain ∧ ∀ j, Incident X (D.piece i) (D.piece j) →
      a i ≠ a j → ∀ x : (D.piece j).carrier, x.val ∈ O →
      rankAt _ _ _ _ (s i) (s j) (U i) (V i) x ∧
      SourceFactor.LocalFactor (D.piece j) g (s i) (U i) (V i) (V j) x := by
    let K := {j // Incident X (D.piece i) (D.piece j) ∧ a i ≠ a j}
    have h := SourceFactor.simultaneous (D.piece i) (E.piece (a i))
      (fun j : K => D.piece j) (fun j => E.piece (a j)) g (s i) (fun j => s j)
      hg (agree i) (fun j => agree j) (sm i) (fun j => sm j) (sub i) (fun j => sub j)
      (fun j => af i j j.property.1) (U i) (V i) (fun j => V j) (image i)
      (by
        intro x hx hy
        have e := old i x hx
        rw [onTube _ hx,onTube _ hy] at e
        exact e)
      (fun j => comm _ (Set.mem_univ _) _ (Set.mem_univ _)
        ((order i j j.property.1).resolve_left j.property.2))
    obtain ⟨O,op,inc,ss,test⟩ := h
    exact ⟨O,op,inc,ss,fun j e ne => test ⟨j,e,ne⟩⟩
  choose W hw aw sw tw using diff
  -- The Whitney rank test can be imposed on all incident pairs at once.
  let good (i : I) := {y : M |
    ManifoldContDiffAt ⊤ S.smoothStructure.val (P i).smoothStructure.val (pair (U i)) y ∧
    ∀ j, Incident X (D.piece i) (D.piece j) → ∀ (hy : y ∈ (D.piece j).carrier)
      (h : y ∈ (U i).tube.domain),
      TubeSubmersionAt (D.piece i) (D.piece j) (U i).tube ⟨y,hy⟩ h}
  have ag (i : I) : (D.piece i).carrier ⊆ interior (good i) := by
    intro y hy
    let x : (D.piece i).carrier := ⟨y,hy⟩
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.Eventually.and (near i x)
    apply eventually_all.mpr
    intro j
    apply eventually_all.mpr
    intro ij
    have ne : i.val ≠ j := by
      rintro rfl
      exact ij.1 rfl
    exact goodNear (U i).tube (D.disjoint ne) x (wh _ _ ij x)
  obtain ⟨q,C,hq,sep,pr⟩ := tubeBuffers D closed I
    (fun i => (U i).rank) (fun i => (U i).index) (fun i => (U i).E)
    (fun i => (U i).bundle) (fun i => (U i).metric) (fun i => (U i).tube)
    (fun i => W i ∩ interior (good i)) (fun i => (hw i).inter isOpen_interior)
    (fun i _ h => ⟨aw i h,ag i h⟩)
  let O := fun i => (q i).domain
  have inside (i) : O i ⊆ (U i).tube.domain := (hq i).2.1
  have co (i) : C i ⊆ O i := (hq i).2.2.2.2.1
  have gd (i) {y} (h : y ∈ O i) : y ∈ good i := interior_subset (((hq i).1 h).2)
  have cp (i j : I) (ij : Incident X (D.piece i) (D.piece j))
      (y) (h : y ∈ C i ∩ C j) : (retract (U j) y).val ∈ O i := by
    have hy := co j h.2
    have e : (q j).pi ⟨y,hy⟩ = retract (U j) y := by
      rw [onTube _ (inside j hy)]
      exact congrArg Bundle.TotalSpace.proj ((hq j).2.2.1 ⟨y,hy⟩ (inside j hy))
    rw [← e]
    exact pr i j ij _ h
  refine ⟨O,C,?_,fun i j ne h k => (sep i j ne h k).1,cp,?_,?_⟩
  · intro i
    obtain ⟨_,_,_,a',_,_,cl,av⟩ := hq i
    exact ⟨(q i).open_domain,inside i,a',co i,cl,av⟩
  · intro i j ij x hx
    exact ⟨fun _ => ⟨inside i hx,(gd i hx).2 j ij x.property _⟩,
      fun ne => (tw i j ij ne x ((hq i).1 hx).1).1⟩
  intro j hj J
  let B := D.piece j
  let Q := E.piece (a j)
  let H := retract (V j) ∘ g
  have op := (V j).tube.open_domain.preimage cg
  have hH (y) (hy : y ∈ g ⁻¹' (V j).tube.domain) :
      ManifoldContDiffAt ⊤ S.smoothStructure.val Q.smooth.smoothStructure.val H y :=
    manifoldContDiffAt_comp R.smoothStructure.property.1.1 (hg y) (smooth (V j) hy)
  let L := localMap S Q.smooth Q.noBoundary _ op H hH
  have nh (x : B.carrier) : x.val ∈ g ⁻¹' (V j).tube.domain ∧ H x.val = s j x := by
    change g x.val ∈ (V j).tube.domain ∧ retract (V j) (g x.val) = _
    rw [← agree j x]
    exact center (V j) _
  have gs (i) (y) (h : y ∈ O i) := (gd i h).1
  let G : J → LocalMap.{u,u} S := fun i =>
    if a i.val = a j then localMap S (P i.val) (hp i.val) _ (q i.val).open_domain
      (pair (U i.val)) (gs i.val)
    else localMap S (D.piece i.val).smooth (D.piece i.val).noBoundary _
      (q i.val).open_domain (retract (U i.val)) (fun _ h => smooth _ (inside _ h))
  have spec (i : J) : Constraint (U i.val) (a i.val = a j) (O i.val) (G i) := by
    constructor
    · intro e
      exact ⟨P i.val,hp _,(q _).open_domain,gs _,ite_eq_left e⟩
    · intro ne
      exact ⟨(q _).open_domain,fun _ h => smooth _ (inside _ h),ite_eq_right ne⟩
  have dom (i : J) : (G i).domain = O i.val := by
    unfold G
    split <;> rfl
  refine ⟨⟨B.noBoundary,D.noBoundary,B.embedded,?_,L,?_,inferInstance,
    fun i => C i.val,?_,G,?_,?_⟩,⟨op,hH,rfl⟩,fun i => ⟨rfl,spec i⟩⟩
  · rw [Subtype.range_val]
    exact B.locallyClosed
  · rintro _ ⟨x,rfl⟩
    exact (nh x).1
  · intro i
    apply Set.Subset.antisymm _ (
      (Set.inter_subset_inter subset_closure (Set.Subset.refl _)))
    rintro _ ⟨hc,x,rfl⟩
    refine ⟨(hq i.val).2.2.2.2.2.2.1 ⟨hc,?_⟩,Set.mem_range_self x⟩
    intro h
    have ji : Incident X (D.piece j) (D.piece i.val) :=
      ⟨Ne.symm i.property.1,x.val,x.property,(inclusion D j x).property,h.1⟩
    exact (Nat.lt_asymm (D.frontier _ _ ji).2 (D.frontier _ _ i.property).2)
  · intro i
    rw [dom]
    exact fun _ h => co _ h.1
  intro x
  let K := {i : J // x.val ∈ C i.val}
  have nhx := op.eventually_mem (nh x).1
  by_cases active : Nonempty K
  · let := Fintype.ofFinite K
    obtain ⟨b',_,mx⟩ := Finset.exists_max_image Finset.univ
      (fun i : K => (D.piece i.val.val).dim) (Finset.univ_nonempty_iff.mpr active)
    let b := b'.val
    have hb : x.val ∈ C b.val := b'.property
    have ob := co b.val hb
    have nb := (q b.val).open_domain.eventually_mem ob
    have ib (i : J) (hi : x.val ∈ C i.val) (ne : i ≠ b) :
        Incident X (D.piece i.val) (D.piece b.val) := by
      by_contra hn
      have rev : ¬ Incident X (D.piece b.val) (D.piece i.val) :=
        fun h => Nat.not_lt_of_le (mx ⟨i,hi⟩ (Finset.mem_univ _)) (D.frontier _ _ h).2
      exact Set.disjoint_left.mp (sep i.val b.val (fun h => ne (Subtype.ext h)) hn rev).2 hi hb
    have chain (i : J) (hi : x.val ∈ C i.val) (ne : i ≠ b)
        (same : a i.val = a j) : a i.val = a b.val := by
      rcases order _ _ (ib i hi ne) with e|e
      · exact e
      have lt := (E.frontier _ _ e).2
      rw [same] at lt
      rcases order _ _ b.property with h|h
      · rw [h] at lt
        exact (Nat.lt_irrefl _ lt).elim
      · exact (Nat.lt_asymm lt (E.frontier _ _ h).2).elim
    -- Every smaller active constraint agrees locally with its pullback by the largest projection.
    have lower {p : ℕ} {c : ModelKind} {Z : Type u} [TopologicalSpace Z]
        (T' : Manifold p c Z) (f : M → Z) (r : Z → (D.piece b.val).carrier)
        (sr : IsSmooth T' (D.piece b.val).smooth r)
        (er : ∀ᶠ y in 𝓝 x.val, r (f y) = retract (U b.val) y)
        (i : J) (hi : x.val ∈ C i.val) (ne : i ≠ b) : Germ T' f x.val (G i) := by
      have h := ib i hi ne
      have val : IsSmooth T' S (Subtype.val ∘ r) := fun z =>
        manifoldContDiffAt_comp (D.piece b.val).smooth.smoothStructure.property.1.1
          (sr z) ((D.piece b.val).embedded.1 _)
      apply smaller (spec i) _ val
      have ct := continuous_subtype_val.continuousAt.comp (smooth (U b.val) (inside _ ob)).1
      have ret := ct.preimage_mem_nhds
        ((q i.val).open_domain.mem_nhds (cp i.val b.val h _ ⟨hi,hb⟩))
      filter_upwards [er,nb,(q i.val).open_domain.eventually_mem (co _ hi),ret]
        with y ey hyb hyi hyr
      simp only [Function.comp_apply,ey]
      have pr' := proj _ _ h y (inside _ hyi) (inside _ hyb) (inside i.val hyr)
      exact ⟨hyi,hyr,pr'.1,fun e => pr'.2 (chain i hi ne e)⟩
    by_cases same : a b.val = a j
    · have test := (gd _ ob).2 j b.property x.property (inside _ ob)
      refine assemble L (fun i : J => C i.val) G (P b.val) (hp _) (pair (U b.val))
        (nb.mono fun _ h => gs _ _ h) (rank _ B x _ test (gs _ _ ob)) ?_ ?_
      · obtain ⟨r,sr,er⟩ := transport (E := E) same (s b.val) (sm b.val)
        apply direct (r ∘ Prod.fst) (fun z => manifoldContDiffAt_comp
          (D.piece b.val).smooth.smoothStructure.property.1.1 (fst b.val z) (sr _))
        filter_upwards [nhx,nb] with y hy hyb
        refine ⟨hy,Subtype.ext ?_⟩
        change (retract (allTubes E T (a j)) (g y)).val =
          (r (retract (U b.val) y)).val
        rw [er,agree,old _ _ (inside _ hyb),same]
      · intro i hi
        by_cases ne : i = b
        · subst i
          unfold G
          rw [ite_eq_left same]
          exact direct id (manifoldContDiff_id _ _ (P b.val).smoothStructure.property.1)
            (nb.mono fun _ h => ⟨h,rfl⟩)
        exact lower _ _ Prod.fst (fst _) (Eventually.of_forall fun _ => rfl) i hi ne
    · obtain ⟨_,D',T',F',_,_,_,_,hF,_,_,first,second,f,ef,c,hc,hy,sur⟩ :=
        tw b.val j b.property same x ((hq _).1 ob).1
      have sf := ef.mono (fun _ h => h.2.2.2.1)
      have eq := ef.mono (fun _ h => h.2.2.2.2)
      have vx := valid B x
      refine assemble L (fun i : J => C i.val) G F' hF f sf
        (subAt (manifoldContDiffAt_comp S.smoothStructure.property.1.1 (B.embedded.1 x)
          sf.self_of_nhds) vx.1 vx.2 hc hy sur) ?_ ?_
      · exact direct _ first ((nhx.and eq).mono fun _ h => ⟨h.1,h.2.1.symm⟩)
      · intro i hi
        by_cases ne : i = b
        · subst i
          unfold G
          rw [ite_eq_right same]
          exact direct _ second ((nb.and eq).mono fun _ h => ⟨h.1,h.2.2.1.symm⟩)
        exact lower _ _ _ second (eq.mono fun _ h => h.2.1) i hi ne
  · have es : H ∘ (Subtype.val : B.carrier → M) = s j := funext fun y => (nh y).2
    refine assemble L (fun i : J => C i.val) G Q.smooth Q.noBoundary H
      (nhx.mono fun _ h => hH _ h) ?_ ?_ (fun i hi => (active ⟨⟨i,hi⟩⟩).elim)
    · rw [es]
      exact sub j x
    · exact direct id (manifoldContDiff_id _ _ Q.smooth.smoothStructure.property.1)
        (nhx.mono fun _ h => ⟨h,rfl⟩)
end
end JointTopology.SourceStage
