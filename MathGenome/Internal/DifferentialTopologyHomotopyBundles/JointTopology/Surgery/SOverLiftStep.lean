import Mathlib.Analysis.Normed.Operator.Prod
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SOverLiftStep
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C8_20
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C8_A1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SAffineLift
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SImageOrder
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.Tensors
import Batteries.Tactic.OpenPrivate

namespace JointTopology.OverStep
open Whitney Control ControlOver AmbientTubes DifferentRank SourceRank SmoothManifolds
  FiniteRegularityData BundleData Set Filter Topology
noncomputable section
universe u v w z a b c d
open private miss neighborhoods projectBuffers from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C8_A1
open private valid onto center smooth onTube from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDifferentRank
open FrameData
open FiniteRegularity (chartDerivative_comp chartDerivative_id coordinateDerivative_eq tangentClass_eq_iff chartDerivative_exists)
set_option maxHeartbeats 1000000
/-- Intersect the pairwise rank neighborhoods before choosing any buffers. -/
private theorem shrink :
  ∀ {n m : ℕ} {k l : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : Manifold n k M} {R : Manifold m l N}
    {X : Set M} {Y : Set N} {ι : Type w} {κ : Type z} [Finite ι] [Finite κ]
    (D : Stratification S X ι) (E : Stratification R Y κ)
    (f : M → N) (hf : MapsTo f X Y) (G : Along D E (MapsTo.restrict f X Y hf))
    (U : FullSystem.{u,w,a,b} D) (T : FullSystem.{v,z,c,d} E),
    Continuous f → IsWhitney D → CompatibleOver D E U T G →
    (∀ i, MapClassData.IsSubmersion (D.piece i).smooth (E.piece (G.star i)).smooth (G.restr i)) →
    (∀ i j, Incident X (D.piece i) (D.piece j) →
      ∀ x : (D.piece i).carrier, ∀ e ∈ S.smoothStructure.val, x.val ∈ e.source →
      ConditionAf e (D.piece i) (D.piece j) (E.piece (G.star i)) (E.piece (G.star j))
        (G.restr i) (G.restr j) x) →
    ∀ (ξ : Fields E) (η : Fields D) (r : ℕ) (O : ι → Set M) (V : κ → Set N),
      Target T ξ V → Prior G U ξ η r O →
      ∃ W C, Buffers G U T f O V W C := by
  classical
  intro n m k l M N _ _ S R X Y ι κ _ _ D E f hf G U T cf wh co sub af ξ η r O V tv old
  let := SmoothManifolds.TopologicalManifold.regularSpace S.topologicalManifold
  let := S.topologicalManifold.secondCountable
  obtain ⟨L,hl,al,sep⟩ := neighborhoods D
  let good := fun (i j : ι) (p : M) =>
    (i ≠ j → ¬ Incident X (D.piece i) (D.piece j) → p ∉ closure (D.piece j).carrier) ∧
    (Incident X (D.piece i) (D.piece j) → ∀ x : (D.piece j).carrier, x.val = p →
      rankAt (D.piece i) (D.piece j) (E.piece (G.star i)) (E.piece (G.star j))
        (G.restr i) (G.restr j) (allTubes D U i) (allTubes E T (G.star i)) x ∧
      (G.star i = G.star j →
      radialRankAt (D.piece i) (D.piece j) (E.piece (G.star i)) (E.piece (G.star j))
        (G.restr i) (G.restr j) (allTubes D U i) (allTubes E T (G.star i)) x))
  have agree (i) (x : (D.piece i).carrier) : (G.restr i x).val = f x.val := G.agrees i x
  have nearGood (i j) (x : (D.piece i).carrier) : ∀ᶠ p in 𝓝 x.val, good i j p := by
    by_cases h : Incident X (D.piece i) (D.piece j)
    · have ne : i ≠ j := fun e => h.1 (congrArg (fun i => (D.piece i).carrier) e)
      have hh := SourceRank.near _ _ _ _ f _ _ (D.disjoint ne) (wh i j h) cf
        (agree i) (agree j) (G.smooth i) (G.smooth j) (sub i) (sub j) (af i j h)
        (allTubes D U i) (allTubes E T (G.star i))
        (fun y hy q => co.1 i (inclusion D j y) hy q) x
      filter_upwards [hh] with p hp
      exact ⟨fun _ hn => (hn h).elim, fun _ y e =>
        ⟨(hp y e).1,fun eq => (hp y e).2 (congrArg E.piece eq)⟩⟩
    by_cases e : i = j
    · exact Eventually.of_forall fun _ => ⟨fun hn => (hn e).elim, fun hi => (h hi).elim⟩
    have hx : x.val ∈ (closure (D.piece j).carrier)ᶜ :=
      fun hc => disjoint_left.mp (miss D e h) x.property hc
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with p hp
    exact ⟨fun _ _ => hp,fun hi => (h hi).elim⟩
  let W := fun i => interior {p | p ∈ O i ∧ p ∈ (allTubes D U i).tube.domain ∧
    f p ∈ V (G.star i) ∧ p ∈ L i ∧ ∀ j, good i j p}
  have inside (i) : (D.piece i).carrier ⊆ W i := by
    intro p hp
    let x : (D.piece i).carrier := ⟨p,hp⟩
    have hy := (tv.2 (G.star i)).2.1 (G.restr i x).property
    rw [agree] at hy
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [(old.1 i).1.mem_nhds ((old.1 i).2 hp),
      (allTubes D U i).tube.open_domain.mem_nhds (center (allTubes D U i) x).1,
      (cf.continuousAt (x := p)).preimage_mem_nhds ((tv.2 _).1.mem_nhds hy),
      (hl i).mem_nhds (al i hp), eventually_all.mpr (fun j => nearGood i j x)]
      with q h1 h2 h3 h4 h5
    exact ⟨h1,h2,h3,h4,h5⟩
  have data (i) {p} (hp : p ∈ W i) := interior_subset hp
  let proj := fun (i : (univ : Set ι)) (y : W i) => (retract (allTubes D U i) y.val).val
  have pc (i) : Continuous (proj i) := continuous_iff_continuousAt.mpr fun y =>
    continuousAt_subtype_val.comp ((smooth (allTubes D U i) (data i y.property).2.1).1.comp
      continuousAt_subtype_val)
  obtain ⟨C,hc,hp⟩ := projectBuffers D univ (fun i => W i) (fun _ => isOpen_interior)
    (fun i => inside i) proj pc (fun i x _ => congrArg Subtype.val (center (allTubes D U i) x).2)
  let idx := fun i : ι => (⟨i,mem_univ i⟩ : (univ : Set ι))
  refine ⟨W,fun i => C (idx i),?_,?_⟩
  · intro i
    obtain ⟨h1,h2,_,h3⟩ := hc (idx i)
    exact ⟨isOpen_interior,fun _ h => (data i h).1,fun _ h => (data i h).2.1,
      fun _ h => (data i h).2.2.1,h1,h2,h3⟩
  intro i j
  have wl (i) : W i ⊆ L i := fun _ h => (data i h).2.2.2.1
  exact ⟨fun ne hn => ⟨disjoint_left.mpr fun _ h => ((data i h).2.2.2.2 j).1 ne hn,
    fun h => ((sep i j ne hn).2 h).mono (wl i) (wl j)⟩,
    fun h => ⟨fun p he => hp (idx i) (idx j) h ⟨p,(hc (idx j)).2.1 he.2⟩ he,
      fun x hx => ((data i hx).2.2.2.2 j).2 h x rfl⟩⟩

section Coordinates
variable {n m : ℕ} {k l : ModelKind} {M : Type u} {N : Type v}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : Manifold n k M} {R : Manifold m l N}
  {e e' : ModelChart n k M} {d d' : ModelChart m l N}
  {x : M} {f : M → N}

private theorem uniqueV (S : Manifold n k M) (he : e ∈ S.smoothStructure.val)
    (hx : x ∈ e.source) : Function.Injective (tangentClass _ x e he hx) := by
  intro a b h
  have eq := (tangentClass_eq_iff ⊤ le_top _ S.smoothStructure.property.1
    x e e he he hx hx a b).mp h
  rwa [chartDerivative_id e x hx] at eq

private theorem transport (hs : ManifoldContDiffAt ⊤ S.smoothStructure.val R.smoothStructure.val f x)
    (he : e ∈ S.smoothStructure.val) (hd : d ∈ R.smoothStructure.val)
    (hx : x ∈ e.source) (hy : f x ∈ d.source)
    (he' : e' ∈ S.smoothStructure.val) (hd' : d' ∈ R.smoothStructure.val)
    (hx' : x ∈ e'.source) (hy' : f x ∈ d'.source)
    (v : Euclidean n) :
    tangentClass _ _ d' hd' hy' (chartDerivative e' d' f x (chartDerivative e e' id x v)) =
    tangentClass _ _ d hd hy (chartDerivative e d f x v) := by
  symm
  apply (tangentClass_eq_iff ⊤ le_top _ R.smoothStructure.property.1 _ _ _ hd hd' hy hy' _ _).mpr
  have h1 := chartDerivative_comp ⊤ le_top e d d' f id x hx hs.1 (hs.2 _ he _ hd hx hy)
    (chartContDiffAt_of_compatible (R.smoothStructure.property.1.2 _ hd _ hd') hy hy')
  have h2 := chartDerivative_comp ⊤ le_top e e' d' id f x hx continuousAt_id
    (chartContDiffAt_of_compatible (S.smoothStructure.property.1.2 _ he _ he') hx hx')
    (hs.2 _ he' _ hd' hx' hy')
  exact DFunLike.congr_fun (h1.symm.trans h2) v

private theorem changeV (S : Manifold n k M) (he : e ∈ S.smoothStructure.val)
    (hx : x ∈ e.source) (he' : e' ∈ S.smoothStructure.val) (hx' : x ∈ e'.source)
    (v : Euclidean n) :
    tangentClass _ _ e' he' hx' (chartDerivative e e' id x v) = tangentClass _ _ e he hx v :=
  ((tangentClass_eq_iff ⊤ le_top _ S.smoothStructure.property.1 _ _ _ he he' hx hx' _ _).mpr rfl).symm

private theorem smoothD (S : Manifold n k M) (he : e ∈ S.smoothStructure.val)
    (hx : x ∈ e.source) {g : M → Euclidean m}
    (hg : VectorSmoothAt S.smoothStructure.val g x) :
    VectorSmoothAt S.smoothStructure.val (coordinateDerivative e g) x := by
  obtain ⟨U,ho,hp,F,hF,eq⟩ := hg.2 e he hx
  have h := (Tensors.chartCoordinate_smoothAt S e he x hx).postcompOn ho hp
    (hF.fderiv_of_isOpen ho (by simp))
  apply h.congr
  filter_upwards [eq.eventuallyEq_nhds, e.open_source.mem_nhds hx,
    (Tensors.chartCoordinate_smoothAt S e he x hx).1.preimage_mem_nhds
      (ho.mem_nhds hp)] with y hq hy hu
  exact (coordinateDerivative_eq e g y hy _
    ⟨F,((hF.contDiffAt (ho.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt,hq⟩).symm

private theorem smoothChartD
    (hs : ManifoldContDiffAt ⊤ S.smoothStructure.val R.smoothStructure.val f x)
    (he : e ∈ S.smoothStructure.val) (hd : d ∈ R.smoothStructure.val)
    (hx : x ∈ e.source) (hy : f x ∈ d.source) :
    VectorSmoothAt S.smoothStructure.val (chartDerivative e d f) x :=
  smoothD S he hx (VectorSmoothAt.comp (g := f) R.smoothStructure.property.1.1
    (Tensors.chartCoordinate_smoothAt R d hd _ hy) hs)

private theorem components {ξ : ∀ y, Tangent R y} (hξ : SmoothField R ξ)
    (hs : ∀ᶠ p in 𝓝 x, ManifoldContDiffAt ⊤ S.smoothStructure.val R.smoothStructure.val f p)
    (hd : d ∈ R.smoothStructure.val) (hy : f x ∈ d.source) :
    ∃ w : M → Euclidean m, ∀ᶠ y in 𝓝 x, VectorSmoothAt S.smoothStructure.val w y ∧
      ∃ h : f y ∈ d.source, tangentClass _ _ d hd h (w y) = ξ (f y) := by
  obtain ⟨U,ho,hp,F,hF,eq⟩ := hξ d hd _ hy
  refine ⟨fun y => F (d (f y)).val,?_⟩
  have h := hs.self_of_nhds.1
  filter_upwards [hs,h.tendsto.eventually eq,
    ((Tensors.chartCoordinate_smoothAt R d hd _ hy).1.comp h).preimage_mem_nhds
      (ho.mem_nhds hp)] with y hsy hey hu
  exact ⟨VectorSmoothAt.comp (g := f) R.smoothStructure.property.1.1
    ((Tensors.chartCoordinate_smoothAt R d hd _ hey.choose).postcompOn ho hu hF) hsy,hey⟩
end Coordinates

section Scalar
variable {n m : ℕ} {k l : ModelKind} {M : Type u} {N : Type v}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : Manifold n k M} {R : Manifold m l N}
  {e : ModelChart n k M} {d : ModelChart m l N} {x : M}

private def scalarD (e : ModelChart n k M) (r : M → ℝ) (x : M) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
    (coordinateDerivative e (fun y _ => r y) x)

private theorem scalarEq (hx : x ∈ e.source) {r : M → ℝ} {F : Euclidean n → ℝ}
    {L : Euclidean n →L[ℝ] ℝ} (hF : HasFDerivAt F L (e x).val)
    (eq : (fun y => F (e y).val) =ᶠ[𝓝 x] r) : scalarD e r x = L := by
  unfold scalarD
  rw [coordinateDerivative_eq e _ x hx (ContinuousLinearMap.pi (fun _ => L))
    ⟨fun y _ => F y, hasFDerivAt_pi.mpr (fun _ => hF),?_⟩]
  · rfl
  filter_upwards [eq] with y hy
  exact funext fun _ => hy

private theorem scalarChain {f : M → N} {r : N → ℝ} {s : M → ℝ}
    (hx : x ∈ e.source) (hy : f x ∈ d.source)
    (hd : d ∈ R.smoothStructure.val)
    (hf : MapData.ChartContDiffAt ⊤ e d f x) (hc : ContinuousAt f x)
    (hr : VectorSmoothAt R.smoothStructure.val r (f x)) (eq : r ∘ f =ᶠ[𝓝 x] s) :
    scalarD e s x = (scalarD d r (f x)).comp (chartDerivative e d f x) := by
  obtain ⟨U,ho,hp,F,hF,hg⟩ := hr.2 d hd hy
  have hh := ((hF.contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨G,hG,he⟩ := chartDerivative_exists ⊤ le_top e d f x hf
  rw [scalarEq hy hh hg]
  apply scalarEq hx (F := F ∘ G)
  · exact (show HasFDerivAt F _ (G (e x).val) by rw [he.eq_of_nhds]; exact hh).comp _ hG
  exact (he.fun_comp F).trans ((hg.comp_tendsto hc).trans eq)

private def rad {A : Stratum S} (U : StratumTube.{u,a,b} A) (p : M) : ℝ := by
  classical
  exact if h : p ∈ U.tube.domain then U.tube.rho ⟨_,h⟩ else 0

private theorem radEq {A : Stratum S} (U : StratumTube.{u,a,b} A)
    {p : M} (h : p ∈ U.tube.domain) : rad U p = U.tube.rho ⟨_,h⟩ := by simp [rad,h]

private theorem radSmooth {A : Stratum S} (U : StratumTube.{u,a,b} A)
    {p : M} (h : p ∈ U.tube.domain) :
    VectorSmoothAt S.smoothStructure.val (rad U) p := by
  obtain ⟨F,hF,he⟩ := U.tube.backward ⟨p,h⟩
  obtain ⟨i,hi⟩ := U.bundle.covers (F p).proj
  have hc := VectorSmoothAt.comp (g := F) U.bundle.totalManifold.smoothStructure.property.1.1
    (Frames.trivializationCoordinates_smoothAt U.bundle i (F p) hi) hF
  have hj (j : Fin U.rank) := hc.postcomp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin U.rank => ℝ) j).contDiff
  have hp := manifoldContDiffAt_comp U.bundle.totalManifold.smoothStructure.property.1.1 hF
    (U.bundle.projection_smooth _)
  apply VectorSmoothAt.congr (f := fun q =>
    ∑ j, (U.bundle.trivialization i (F q)).2 j *
      ∑ k, (U.bundle.trivialization i (F q)).2 k *
        U.metric.form (F q).proj ((U.bundle.trivialization i).symm (F q).proj (Pi.single j 1))
          ((U.bundle.trivialization i).symm (F q).proj (Pi.single k 1)))
  · apply VectorSmoothAt.sum
    intro j
    refine ((hj j).prod ?_).postcomp (contDiff_fst.mul contDiff_snd)
    apply VectorSmoothAt.sum (f := fun k q => (U.bundle.trivialization i (F q)).2 k *
      U.metric.form (F q).proj ((U.bundle.trivialization i).symm (F q).proj (Pi.single j 1))
        ((U.bundle.trivialization i).symm (F q).proj (Pi.single k 1)))
    intro k
    have hg := VectorSmoothAt.comp (g := fun q => (F q).proj)
      A.smooth.smoothStructure.property.1.1 (U.metric.smooth i j k _ hi) hp
    exact ((hj k).prod hg).postcomp (contDiff_fst.mul contDiff_snd)
  filter_upwards [hp.1.preimage_mem_nhds ((STubeShrink.baseOpen U.bundle i).mem_nhds hi),
    U.tube.open_domain.mem_nhds h] with y hy hu
  rw [radEq U hu,← STubeShrink.expand U.metric i (F y).proj hy (F y).2 (F y).2,he ⟨y,hu⟩]
  rfl
end Scalar

section TubeCalc
variable {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n k M} {A B : Stratum S}
  (U : StratumTube.{u,a,b} A) {x : B.carrier}

private abbrev pr (B : Stratum S) := (retract U ∘ Subtype.val : B.carrier → A.carrier)
private abbrev sq (B : Stratum S) := (rad U ∘ Subtype.val : B.carrier → ℝ)

private theorem prSm (h : x.val ∈ U.tube.domain) :
    ManifoldContDiffAt ⊤ B.smooth.smoothStructure.val A.smooth.smoothStructure.val (pr U B) x :=
  manifoldContDiffAt_comp S.smoothStructure.property.1.1 (B.embedded.1 x) (smooth U h)

private theorem sqSm (h : x.val ∈ U.tube.domain) :
    VectorSmoothAt B.smooth.smoothStructure.val (sq U B) x :=
  VectorSmoothAt.comp (g := Subtype.val) S.smoothStructure.property.1.1 (radSmooth U h) (B.embedded.1 x)

private theorem readPair (h : x.val ∈ U.tube.domain)
    {v : Tangent B.smooth x} {η : ∀ y, Tangent A.smooth y} {P : Prop}
    (ht : PairDerivative (B := B) U x h fun L src tgt =>
      ∃ u, src u = v ∧ tgt (L u).1 = η (U.tube.pi ⟨_,h⟩) ∧ (P → (L u).2 = 0))
    {e : ModelChart B.dim B.kind B.carrier} {d : ModelChart A.dim A.kind A.carrier}
    (he : e ∈ B.smooth.smoothStructure.val) (hd : d ∈ A.smooth.smoothStructure.val)
    (hx : x ∈ e.source) (hy : pr U B x ∈ d.source) :
    ∃ u, tangentClass _ x e he hx u = v ∧
      tangentClass _ _ d hd hy (chartDerivative e d (pr U B) x u) = η (pr U B x) ∧
      (P → scalarD e (sq U B) x u = 0) := by
  have ep : pr U B x = U.tube.pi ⟨_,h⟩ := onTube U h
  obtain ⟨_,_,_,F,_,rep,L,hl,u,hu,hv,hq⟩ := ht e he d hd hx (ep ▸ hy)
  have a1 : chartDerivative e d (pr U B) x =
      (ContinuousLinearMap.fst ℝ (Euclidean A.dim) ℝ).comp L := by
    apply coordinateDerivative_eq e _ x hx
    refine ⟨_,hl.fst,?_⟩
    filter_upwards [rep] with y hg
    obtain ⟨h',_,eq⟩ := hg
    change (F (e y).val).1 = (d (retract U y.val)).val
    rw [eq,onTube U h']
  have a2 : scalarD e (sq U B) x = (ContinuousLinearMap.snd ℝ (Euclidean A.dim) ℝ).comp L := by
    apply scalarEq hx hl.snd
    filter_upwards [rep] with y hg
    obtain ⟨h',_,eq⟩ := hg
    change (F (e y).val).2 = rad U y.val
    rw [eq,radEq U h']
  rw [a1,a2]
  refine ⟨u,hu,?_,hq⟩
  generalize pr U B x = y at ep hy ⊢
  subst y
  exact hv

private theorem writePair (h : x.val ∈ U.tube.domain)
    {η : ∀ y, Tangent A.smooth y} {P : Prop}
    {e : ModelChart B.dim B.kind B.carrier} {d : ModelChart A.dim A.kind A.carrier}
    (he : e ∈ B.smooth.smoothStructure.val) (hd : d ∈ A.smooth.smoothStructure.val)
    (hx : x ∈ e.source) (hy : pr U B x ∈ d.source) (v : Euclidean B.dim)
    (hv : tangentClass _ _ d hd hy (chartDerivative e d (pr U B) x v) = η (pr U B x))
    (hq : P → scalarD e (sq U B) x v = 0) :
    PairDerivative (B := B) U x h fun L src tgt =>
      ∃ u, src u = tangentClass _ _ e he hx v ∧ tgt (L u).1 = η (U.tube.pi ⟨_,h⟩) ∧
        (P → (L u).2 = 0) := by
  intro c hc f hf xc yf
  have ep : pr U B x = U.tube.pi ⟨_,h⟩ := onTube U h
  have yf' : pr U B x ∈ f.source := ep.symm ▸ yf
  have hs := prSm U h
  obtain ⟨V,ho,hp,F,hF,hg⟩ := hs.2 c hc f hf xc yf'
  obtain ⟨W,hw,hxw,H,hH,hh⟩ := (sqSm U h).2 c hc xc
  have df := ((hF.contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have dh := ((hH.contDiffAt (hw.mem_nhds hxw)).differentiableAt (by simp)).hasFDerivAt
  refine ⟨V ∩ W,ho.inter hw,⟨hp,hxw⟩,fun z => (F z,H z),
    (hF.mono inter_subset_left).prodMk (hH.mono inter_subset_right),?_,_,df.prodMk dh,
    _,changeV B.smooth he hx hc xc v,?_,?_⟩
  · filter_upwards [hg,hh,hs.1.preimage_mem_nhds (f.open_source.mem_nhds yf'),
      continuousAt_subtype_val.preimage_mem_nhds (U.tube.open_domain.mem_nhds h)]
      with y hy1 hy2 hy3 hy4
    have hp' : pr U B y = U.tube.pi ⟨_,hy4⟩ := onTube U hy4
    refine ⟨hy4,hp' ▸ (show pr U B y ∈ f.source from hy3),Prod.ext ?_ ?_⟩
    · exact hy1.trans (congrArg (fun z => (f z).val) hp')
    · exact hy2.trans (radEq U hy4)
  · have ht := (transport hs he hd hx hy hc hf xc yf' v).trans hv
    have eq : chartDerivative c f (pr U B) x = fderiv ℝ F (c x).val :=
      coordinateDerivative_eq c _ x xc _ ⟨F,df,hg⟩
    rw [eq] at ht
    generalize pr U B x = y at ep yf' ht
    subst y
    exact ht
  · have eq := scalarChain (f := id) (s := sq U B) hx xc hc
      (chartContDiffAt_of_compatible (B.smooth.smoothStructure.property.1.2 _ he _ hc) hx xc)
      continuousAt_id (sqSm U h) EventuallyEq.rfl
    change scalarD e _ x = (scalarD c (sq U B) x).comp _ at eq
    rw [scalarEq xc dh hh] at eq
    rw [eq] at hq
    exact hq
end TubeCalc

section Solve
variable {n m i j : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n k M} {x : M}
  {V W Z : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private theorem pairOp {L : M → V →L[ℝ] W} {H : M → V →L[ℝ] Z}
    (hl : VectorSmoothAt S.smoothStructure.val L x)
    (hh : VectorSmoothAt S.smoothStructure.val H x) :
    VectorSmoothAt S.smoothStructure.val (fun y => (L y).prod (H y)) x :=
  (hl.prod hh).postcomp (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := V) (F := W) (G := Z)
    ℝ).toContinuousLinearEquiv.contDiff

private theorem inv [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (S : Manifold n k M) (L : M → V →L[ℝ] W)
    (hl : ∀ᶠ y in 𝓝 x, VectorSmoothAt S.smoothStructure.val L y)
    (sur : Function.Surjective (L x)) :
    ∃ R : M → W →L[ℝ] V, ∀ᶠ y in 𝓝 x,
      VectorSmoothAt S.smoothStructure.val R y ∧ ∀ w, L y (R y w) = w := by
  obtain ⟨O,ho,op,hx⟩ := mem_nhds_iff.mp hl
  obtain ⟨U,hu,hp,_,R,hr,he⟩ := AffineLift.localInverse S O L x op hx (fun _ h => ho h) sur
  exact ⟨R,(eventually_mem_set.mpr (hu.mem_nhds hp)).mono fun y h => ⟨hr y h,he y h⟩⟩

private theorem solve [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (S : Manifold n k M) (L : M → V →L[ℝ] W) (b : M → W)
    (hl : ∀ᶠ y in 𝓝 x, VectorSmoothAt S.smoothStructure.val L y)
    (hb : ∀ᶠ y in 𝓝 x, VectorSmoothAt S.smoothStructure.val b y)
    (sur : Function.Surjective (L x)) :
    ∃ s : M → V, ∀ᶠ y in 𝓝 x,
      VectorSmoothAt S.smoothStructure.val s y ∧ L y (s y) = b y := by
  obtain ⟨R,hr⟩ := inv S L hl sur
  refine ⟨fun y => R y (b y),?_⟩
  filter_upwards [hr,hb] with y hy h
  exact ⟨hy.1.clm_apply h,hy.2 _⟩

/-- Add a right inverse of J in the second row to solve onto a fixed product.
The two compatibility equations force the auxiliary input to vanish.
When the radius is unconstrained, the last row just copies a dummy input. -/
private theorem joint (S : Manifold n k M)
    (L : M → Euclidean n →L[ℝ] Euclidean m) (H : M → Euclidean n →L[ℝ] Euclidean i)
    (J : M → Euclidean i →L[ℝ] Euclidean j) (K : M → Euclidean m →L[ℝ] Euclidean j)
    (D : M → Euclidean n →L[ℝ] ℝ) (P : Prop) (w : M → Euclidean m) (v : M → Euclidean i)
    (sm : ∀ᶠ y in 𝓝 x, VectorSmoothAt S.smoothStructure.val L y ∧
      VectorSmoothAt S.smoothStructure.val H y ∧ VectorSmoothAt S.smoothStructure.val J y ∧
      VectorSmoothAt S.smoothStructure.val D y ∧ VectorSmoothAt S.smoothStructure.val w y ∧
      VectorSmoothAt S.smoothStructure.val v y ∧ K y (w y) = J y (v y) ∧
      ∀ u, K y (L y u) = J y (H y u))
    (sur : Function.Surjective (J x))
    (rank : ∀ w v (r : ℝ), K x w = J x v →
      ∃ u, L x u = w ∧ H x u = v ∧ (P → D x u = r)) :
    ∃ s : M → Euclidean n, ∀ᶠ y in 𝓝 x, VectorSmoothAt S.smoothStructure.val s y ∧
      L y (s y) = w y ∧ H y (s y) = v y ∧ (P → D y (s y) = 0) := by
  classical
  obtain ⟨R,hr⟩ := inv S J (sm.mono fun _ h => h.2.2.1) sur
  let a := ContinuousLinearMap.fst ℝ (Euclidean n) (Euclidean j × ℝ)
  let b := ContinuousLinearMap.snd ℝ (Euclidean n) (Euclidean j × ℝ)
  let t := (ContinuousLinearMap.fst ℝ (Euclidean j) ℝ).comp b
  let q := (ContinuousLinearMap.snd ℝ (Euclidean j) ℝ).comp b
  let A := fun y => ((L y).comp a).prod (((H y).comp a + (R y).comp t).prod
    (if P then (D y).comp a else q))
  have sa : ∀ᶠ y in 𝓝 x, VectorSmoothAt S.smoothStructure.val A y := by
    filter_upwards [sm,hr] with y hy h
    obtain ⟨hl,hh,_,hd,_⟩ := hy
    refine pairOp (S := S) (hl.postcomp (contDiff_id.clm_comp contDiff_const))
      (pairOp (S := S) (((hh.postcomp (h := fun l => l.comp a)
        (contDiff_id.clm_comp contDiff_const)).prod (h.1.postcomp (h := fun l => l.comp t)
        (contDiff_id.clm_comp contDiff_const))).postcomp (contDiff_fst.add contDiff_snd)) ?_)
    by_cases hp : P
    · simp only [ite_eq_left hp]
      exact hd.postcomp (contDiff_id.clm_comp contDiff_const)
    · simp only [ite_eq_right hp]
      exact VectorSmoothAt.const _ _ _
  have ontoA : Function.Surjective (A x) := by
    rintro ⟨w,v,r⟩
    let z := J x v - K x w
    obtain ⟨u,h1,h2,h3⟩ := rank w (v - R x z) r (by
      rw [map_sub,hr.self_of_nhds.2]; exact (sub_sub_cancel _ _).symm)
    refine ⟨(u,z,r),Prod.ext h1 (Prod.ext ?_ ?_)⟩
    · change H x u + R x z = v
      rw [h2,sub_add_cancel]
    · by_cases hp : P
      · simp only [A,ContinuousLinearMap.prod_apply,ite_eq_left hp]
        exact h3 hp
      · simp only [A,ContinuousLinearMap.prod_apply,ite_eq_right hp]
        rfl
  obtain ⟨s,hs⟩ := solve S A (fun y => (w y,v y,(0 : ℝ))) sa
    (sm.mono fun y h => h.2.2.2.2.1.prod (h.2.2.2.2.2.1.prod (VectorSmoothAt.const _ _ _))) ontoA
  refine ⟨fun y => (s y).1,?_⟩
  filter_upwards [sm,hs,hr] with y hy h hR
  have h1 : L y (s y).1 = w y := congrArg Prod.fst h.2
  have h2 : H y (s y).1 + R y (s y).2.1 = v y := congrArg (fun z => z.2.1) h.2
  obtain ⟨_,_,_,_,_,_,eq,chain⟩ := hy
  rw [← h1,chain,← h2,map_add,hR.2] at eq
  have hz : (s y).2.1 = 0 := add_left_cancel (eq.symm.trans (add_zero _).symm)
  rw [hz,map_zero,add_zero] at h2
  refine ⟨h.1.postcomp contDiff_fst,h1,h2,fun hp => ?_⟩
  have h3 := congrArg (fun z => z.2.2) h.2
  simp only [A,ContinuousLinearMap.prod_apply,ite_eq_left hp] at h3
  exact h3
end Solve

section Stage
variable {n m : ℕ} {k l : ModelKind} {M : Type u} {N : Type v}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : Manifold n k M} {R : Manifold m l N}
  {X : Set M} {Y : Set N} {ι : Type w} {κ : Type z}
  {D : Stratification S X ι} {E : Stratification R Y κ}
  {g : X → Y} {G : Along D E g}
  {U : FullSystem.{u,w,a,b} D} {T : FullSystem.{v,z,c,d} E}
  {ξ : Fields E} {η : Fields D} {V : κ → Set N}
  {r : ℕ} {O W C : ι → Set M} {f : M → N} {i j : ι}

private theorem targetEq (tv : Target T ξ V) {i j : κ}
    (ord : i = j ∨ Incident Y (E.piece i) (E.piece j))
    {x : (E.piece j).carrier} (hx : x.val ∈ V i)
    {e : ModelChart (E.piece j).dim (E.piece j).kind (E.piece j).carrier}
    {d : ModelChart (E.piece i).dim (E.piece i).kind (E.piece i).carrier}
    (he : e ∈ (E.piece j).smooth.smoothStructure.val)
    (hd : d ∈ (E.piece i).smooth.smoothStructure.val)
    (xe : x ∈ e.source) (yd : pr (allTubes E T i) (E.piece j) x ∈ d.source)
    {v} (hv : tangentClass _ _ e he xe v = ξ j x) :
    tangentClass _ _ d hd yd (chartDerivative e d (pr (allTubes E T i) (E.piece j)) x v) =
      ξ i (pr (allTubes E T i) (E.piece j) x) := by
  rcases ord with rfl|ord
  · have eq : pr (allTubes E T i) (E.piece i) = id := funext fun y => (center _ y).2
    revert yd
    rw [eq]
    intro yd
    exact (changeV _ he xe hd yd v).trans hv
  obtain ⟨sub,ht⟩ := (tv.2 i).2.2
  have hp : PairDerivative (B := E.piece j) (allTubes E T i) x (sub hx) fun L src tgt =>
      ∃ u, src u = ξ j x ∧ tgt (L u).1 = ξ i ((allTubes E T i).tube.pi ⟨_,sub hx⟩) ∧
        (True → (L u).2 = 0) := by
    simpa only [true_implies] using ht j ord x hx
  obtain ⟨u,hu,eq,_⟩ := readPair _ (sub hx) (η := ξ i) (P := True) hp he hd xe yd
  rwa [← uniqueV _ he xe (hu.trans hv.symm)]

private theorem pushOf {x : (D.piece j).carrier}
    {e : ModelChart (D.piece j).dim (D.piece j).kind (D.piece j).carrier}
    {d : ModelChart (E.piece (G.star j)).dim (E.piece (G.star j)).kind
      (E.piece (G.star j)).carrier}
    (he : e ∈ (D.piece j).smooth.smoothStructure.val)
    (hd : d ∈ (E.piece (G.star j)).smooth.smoothStructure.val)
    (xe : x ∈ e.source) (yd : G.restr j x ∈ d.source)
    {v} (hv : tangentClass _ _ d hd yd (chartDerivative e d (G.restr j) x v) =
      ξ (G.star j) (G.restr j x)) :
    Push G ξ j x (tangentClass _ _ e he xe v) := by
  intro c hc a ha xc ya
  exact ⟨_,changeV _ he xe hc xc v,
    (transport (S := (D.piece j).smooth) (R := (E.piece (G.star j)).smooth)
      (G.smooth j x) he hd xe yd hc ha xc ya v).trans hv⟩

private theorem free (tv : Target T ξ V)
    (sub : MapClassData.IsSubmersion (D.piece j).smooth (E.piece (G.star j)).smooth (G.restr j))
    (x : (D.piece j).carrier) :
    ∃ e, ∃ he : e ∈ (D.piece j).smooth.smoothStructure.val,
    ∃ s : (D.piece j).carrier → Euclidean (D.piece j).dim, ∀ᶠ y in 𝓝 x,
      VectorSmoothAt (D.piece j).smooth.smoothStructure.val s y ∧
      ∃ h : y ∈ e.source, Push G ξ j y (tangentClass _ _ e he h (s y)) := by
  obtain ⟨he,xe⟩ := valid (D.piece j) x
  obtain ⟨hd,yd⟩ := valid (E.piece (G.star j)) (G.restr j x)
  obtain ⟨w,hw⟩ := components (S := (D.piece j).smooth) (f := G.restr j) (x := x)
    (tv.1 _) (Eventually.of_forall (G.smooth j)) hd yd
  have ev := hw.and ((chart (D.piece j) x).open_source.eventually_mem xe)
  obtain ⟨s,hs⟩ := solve (D.piece j).smooth
    (chartDerivative (chart _ x) (chart _ (G.restr j x)) (G.restr j)) w
    (ev.mono fun y h => smoothChartD (G.smooth j y) he hd h.2 h.1.2.choose)
    (hw.mono fun _ h => h.1) (onto sub _ he xe hd yd)
  refine ⟨_,he,s,?_⟩
  filter_upwards [ev,hs] with y hy h
  obtain ⟨a,b⟩ := hy.1.2
  exact ⟨h.1,hy.2,pushOf he hd hy.2 a (by rw [h.2]; exact b)⟩

private theorem rankForm {A B : Stratum S} {P Q : Stratum R}
    {u : StratumTube.{u,a,b} A} {t : StratumTube.{v,c,d} P}
    {s : B.carrier → Q.carrier} {l : A.carrier → P.carrier}
    {x : B.carrier} {p : Prop}
    (h : rankAt A B P Q l s u t x ∧ (p → radialRankAt A B P Q l s u t x)) :
    ∃ e ∈ B.smooth.smoothStructure.val, x ∈ e.source ∧
    ∃ d ∈ A.smooth.smoothStructure.val, pr u B x ∈ d.source ∧
      ∀ w v (r : ℝ),
      chartDerivative (chart Q (s x)) (chart P (l (pr u B x))) (pr t Q) (s x) w =
        chartDerivative d (chart P (l (pr u B x))) l (pr u B x) v →
      ∃ a, chartDerivative e (chart Q (s x)) s x a = w ∧
        chartDerivative e d (pr u B) x a = v ∧ (p → scalarD e (sq u B) x a = r) := by
  by_cases hp : p
  · obtain ⟨_,_,_,e,he,xe,d,hd,yd,F,hF,rep,sur⟩ := h.2 hp
    refine ⟨e,he,xe,d,hd,yd,?_⟩
    have df := (hF.differentiableAt (by simp)).hasFDerivAt
    have proj : chartDerivative e d (pr u B) x =
        (ContinuousLinearMap.fst ℝ (Euclidean A.dim) ℝ).comp (fderiv ℝ F (e x).val) := by
      refine coordinateDerivative_eq e _ x xe _ ⟨_,df.fst,?_⟩
      filter_upwards [rep] with z hz
      obtain ⟨hu,_,eq⟩ := hz
      change (F (e z).val).1 = (d (retract u z.val)).val
      rw [eq,onTube u hu]
    have radius : scalarD e (sq u B) x =
        (ContinuousLinearMap.snd ℝ (Euclidean A.dim) ℝ).comp (fderiv ℝ F (e x).val) := by
      apply scalarEq xe df.snd
      filter_upwards [rep] with z hz
      obtain ⟨hu,_,eq⟩ := hz
      change (F (e z).val).2 = rad u z.val
      rw [eq,radEq u hu]
    intro w v r eq
    obtain ⟨a,ha,hb⟩ := (sur w v r).mpr eq
    rw [proj,radius]
    exact ⟨a,ha,congrArg Prod.fst hb,fun _ => congrArg Prod.snd hb⟩
  obtain ⟨_,_,_,d,hd,yd,_,sur⟩ := h.1
  refine ⟨_,(valid B x).1,(valid B x).2,d,hd,yd,?_⟩
  intro w v r eq
  obtain ⟨a,ha,hb⟩ := (sur w v).mpr eq
  exact ⟨a,ha,hb,fun h => (hp h).elim⟩

private theorem smoothScalar {A B : Stratum S} {u : StratumTube.{u,a,b} A}
    {x : B.carrier} (h : x.val ∈ u.tube.domain)
    {e : ModelChart B.dim B.kind B.carrier}
    (he : e ∈ B.smooth.smoothStructure.val) (xe : x ∈ e.source) :
    VectorSmoothAt B.smooth.smoothStructure.val (scalarD e (sq u B)) x := by
  have hh : VectorSmoothAt B.smooth.smoothStructure.val
      (fun y (_ : Fin 1) => sq u B y) x := VectorSmoothAt.pi fun _ => sqSm u h
  exact (smoothD B.smooth he xe hh).postcomp (contDiff_const.clm_comp contDiff_id)

private theorem active (tv : Target T ξ V) (old : Prior G U ξ η r O)
    (buf : Buffers G U T f O V W C)
    (agree : ∀ j (x : (D.piece j).carrier), (G.restr j x).val = f x.val)
    (sub : MapClassData.IsSubmersion (D.piece i).smooth (E.piece (G.star i)).smooth (G.restr i))
    (lo : (D.piece i).dim < r) (inc : Incident X (D.piece i) (D.piece j))
    (ord : G.star i = G.star j ∨ Incident Y (E.piece (G.star i)) (E.piece (G.star j)))
    (x : (D.piece j).carrier) (hx : x.val ∈ W i) :
    ∃ e, ∃ he : e ∈ (D.piece j).smooth.smoothStructure.val,
    ∃ s : (D.piece j).carrier → Euclidean (D.piece j).dim, ∀ᶠ y in 𝓝 x,
      VectorSmoothAt (D.piece j).smooth.smoothStructure.val s y ∧
      ∃ h : y ∈ e.source, Push G ξ j y (tangentClass _ _ e he h (s y)) ∧
        EqAt G U η i j y (tangentClass _ _ e he h (s y)) := by
  let A := D.piece i
  let B := D.piece j
  let P := E.piece (G.star i)
  let Q := E.piece (G.star j)
  let u := allTubes D U i
  let t := allTubes E T (G.star i)
  let p := pr u B
  let q := pr t Q
  let l := G.restr i
  let g := G.restr j
  have rk := ((buf.2 i j).2 inc).2
  obtain ⟨e,he,xe,d,hd,ad,rank⟩ := rankForm (rk x hx)
  let c := chart Q (g x)
  let b := chart P (l (p x))
  obtain ⟨hc,yc⟩ := valid Q (g x)
  obtain ⟨hb,ab⟩ := valid P (l (p x))
  have ev : ∀ᶠ y : B.carrier in 𝓝 x, y.val ∈ W i :=
    continuousAt_subtype_val.preimage_mem_nhds ((buf.1 i).1.mem_nhds hx)
  have ps : ∀ᶠ y in 𝓝 x, ManifoldContDiffAt ⊤ B.smooth.smoothStructure.val
      A.smooth.smoothStructure.val p y := ev.mono fun y h => prSm u ((buf.1 i).2.2.1 h)
  obtain ⟨w,hw⟩ := components (S := B.smooth) (f := g) (x := x)
    (tv.1 _) (Eventually.of_forall (G.smooth j)) hc yc
  obtain ⟨v,hv⟩ := components (old.2 i lo).1 ps hd ad
  have comm : l ∘ p =ᶠ[𝓝 x] q ∘ g := ev.mono fun y h => (rk y h).1.2.2.1
  have base : ∀ᶠ y in 𝓝 x, l (p y) ∈ b.source :=
    ((G.smooth i (p x)).1.comp ps.self_of_nhds.1).preimage_mem_nhds (b.open_source.mem_nhds ab)
  let L := chartDerivative e c g
  let H := chartDerivative e d p
  let J := fun y => chartDerivative d b l (p y)
  let K := fun y => chartDerivative c b q (g y)
  have domain := e.open_source.eventually_mem xe
  obtain ⟨s,hs⟩ := joint (x := x) B.smooth L H J K (scalarD e (sq u B))
    (G.star i = G.star j) w v (by
      filter_upwards [ev,ps,hw,hv,base,domain,comm.eventuallyEq_nhds] with y hy hp h1 h2 h3 h4 eq
      obtain ⟨sw,gy,ew⟩ := h1
      obtain ⟨sv,py,ev'⟩ := h2
      have hu : y.val ∈ u.tube.domain := (buf.1 i).2.2.1 hy
      have ht : (g y).val ∈ V (G.star i) := by
        rw [show (g y).val = f y.val from agree j y]
        exact (buf.1 i).2.2.2.1 hy
      have hq := prSm (B := Q) t ((tv.2 _).2.2.choose ht)
      have ey : l (p y) = q (g y) := eq.eq_of_nhds
      have qy : q (g y) ∈ b.source := ey ▸ h3
      refine ⟨smoothChartD (G.smooth j y) he hc h4 gy, smoothChartD hp he hd h4 py,
        VectorSmoothAt.comp (g := p) A.smooth.smoothStructure.property.1.1
          (smoothChartD (G.smooth i (p y)) hd hb py h3) hp,
        smoothScalar (u := u) hu he h4,sw,sv,?_,?_⟩
      · obtain ⟨z,hz,ez⟩ := (old.2 i lo).2.1 (p y) d hd b hb py h3
        have ze := uniqueV A.smooth hd py (hz.trans ev'.symm)
        subst z
        have et := targetEq tv ord ht hc hb gy qy ew
        change tangentClass _ (q (g y)) b hb qy (K y (w y)) = ξ (G.star i) (q (g y)) at et
        revert et
        generalize q (g y) = z at ey qy ⊢
        subst z
        intro et
        exact uniqueV P.smooth hb h3 (et.trans ez.symm)
      · intro z
        have left := chartDerivative_comp ⊤ le_top e d b p l y h4 hp.1
          (hp.2 e he d hd h4 py) ((G.smooth i _).2 d hd b hb py h3)
        have right := chartDerivative_comp ⊤ le_top e c b g q y h4 (G.smooth j y).1
          ((G.smooth j _).2 e he c hc h4 gy) (hq.2 c hc b hb gy qy)
        exact DFunLike.congr_fun (right.symm.trans
          ((DomainDefiningFunctions.chartDerivative_congr e b eq.symm).trans left)) z)
    (onto sub _ hd ad hb ab) rank
  refine ⟨e,he,s,?_⟩
  filter_upwards [ev,hw,hv,domain,hs] with y hy h1 h2 h3 h4
  obtain ⟨_,gy,ew⟩ := h1
  obtain ⟨_,py,ev'⟩ := h2
  obtain ⟨sm,hg,hh,hr⟩ := h4
  refine ⟨sm,h3,pushOf he hc h3 gy ?_,(buf.1 i).2.2.1 hy,
    writePair u _ (η := η i) (P := G.star i = G.star j) he hd h3 py (s y) ?_ hr⟩
  · exact (congrArg (tangentClass _ _ c hc gy) hg).trans ew
  · exact (congrArg (tangentClass _ _ d hd py) hh).trans ev'

/-- Differentiate the older commutations on the overlap where the upper
projection lands in the lower control neighborhood. -/
private theorem lower {a : ι} (co : CompatibleOver D E U T G)
    (old : Prior G U ξ η r O) (buf : Buffers G U T f O V W C)
    (lo : (D.piece i).dim < r) (inc : Incident X (D.piece a) (D.piece i))
    (same : G.star a = G.star j → G.star a = G.star i)
    (x : (D.piece j).carrier) (hx : x.val ∈ C a ∩ C i) :
    ∀ᶠ y in 𝓝 x, ∀ v, EqAt G U η i j y v → EqAt G U η a j y v := by
  let A := D.piece a
  let B := D.piece i
  let Z := D.piece j
  let u := allTubes D U a
  let t := allTubes D U i
  let p := pr t Z
  have ctx (l) : C l ⊆ W l := (buf.1 l).2.2.2.2.2.1
  have ht : x.val ∈ t.tube.domain := (buf.1 i).2.2.1 (ctx i hx.2)
  have hp : (p x).val ∈ W a := ((buf.2 a i).2 inc).1 _ hx
  have ev : ∀ᶠ y in 𝓝 x, y.val ∈ W a ∧ y.val ∈ t.tube.domain ∧ (p y).val ∈ W a :=
    Eventually.and (continuousAt_subtype_val.preimage_mem_nhds ((buf.1 a).1.mem_nhds (ctx a hx.1)) :
      ∀ᶠ y in 𝓝 x, y.val ∈ W a) (Eventually.and
        (continuousAt_subtype_val.preimage_mem_nhds (t.tube.open_domain.mem_nhds ht))
        ((continuousAt_subtype_val.comp (prSm t ht (B := Z)).1).preimage_mem_nhds
          ((buf.1 a).1.mem_nhds hp)))
  have comm : ∀ᶠ y in 𝓝 x, pr u B (p y) = pr u Z y ∧
      (G.star a = G.star i → sq u B (p y) = sq u Z y) := by
    filter_upwards [ev] with y hy
    have hu : y.val ∈ u.tube.domain := (buf.1 a).2.2.1 hy.1
    have hpu : (p y).val ∈ u.tube.domain := (buf.1 a).2.2.1 hy.2.2
    have ep : p y = t.tube.pi ⟨_,hy.2.1⟩ := onTube t hy.2.1
    change retract u (p y).val = retract u y.val ∧
      (G.star a = G.star i → rad u (p y).val = rad u y.val)
    rw [ep] at hpu ⊢
    rw [onTube u hpu,onTube u hu,radEq u hpu,radEq u hu]
    exact co.2 a i inc (inclusion D j y) hu hy.2.1 hpu
  filter_upwards [ev,comm.eventually_nhds] with y hy hcomm
  intro v eq
  obtain ⟨hty,hv⟩ := eq
  obtain ⟨hua,ha⟩ := (old.2 i lo).2.2 a inc (p y) ((buf.1 a).2.1 hy.2.2)
  have hu : y.val ∈ u.tube.domain := (buf.1 a).2.2.1 hy.1
  obtain ⟨he,xe⟩ := valid Z y
  obtain ⟨hd,yd⟩ := valid B (p y)
  obtain ⟨hc,zc⟩ := valid A (pr u B (p y))
  let e := chart Z y
  let d := chart B (p y)
  let c := chart A (pr u B (p y))
  have ep : pr u B ∘ p =ᶠ[𝓝 y] pr u Z := hcomm.mono fun _ h => h.1
  have ey : pr u B (p y) = pr u Z y := ep.eq_of_nhds
  have zc' : pr u Z y ∈ c.source := ey ▸ zc
  obtain ⟨w,hw,hw',_⟩ := readPair t hty (η := η i) (P := G.star i = G.star j) hv he hd xe yd
  obtain ⟨z,hz,hz',hr⟩ := readPair u hua (η := η a) (P := G.star a = G.star i) ha hd hc yd zc
  have eqz := uniqueV B.smooth hd yd (hz.trans hw'.symm)
  subst z
  have hs := prSm t hty (B := Z)
  have hb := prSm u hua (B := B)
  have chain := chartDerivative_comp ⊤ le_top e d c p (pr u B) y xe hs.1
    (hs.2 e he d hd xe yd) (hb.2 d hd c hc yd zc)
  rw [← hw]
  refine ⟨hu,writePair u hu (η := η a) (P := G.star a = G.star j) he hc xe zc' w ?_ ?_⟩
  · rw [← DomainDefiningFunctions.chartDerivative_congr e c ep,chain]
    generalize pr u Z y = z at ey zc' ⊢
    subst z
    exact hz'
  · intro h
    have er : sq u B ∘ p =ᶠ[𝓝 y] sq u Z := hcomm.mono fun _ hh => hh.2 (same h)
    rw [scalarChain xe yd hd (hs.2 e he d hd xe yd) hs.1 (sqSm u hua (B := B)) er]
    exact hr (same h)

private theorem finish [Finite ι] (buf : Buffers G U T f O V W C)
    (x : (D.piece j).carrier)
    (e : ModelChart (D.piece j).dim (D.piece j).kind (D.piece j).carrier)
    (he : e ∈ (D.piece j).smooth.smoothStructure.val)
    (s : (D.piece j).carrier → Euclidean (D.piece j).dim)
    (hs : ∀ᶠ y in 𝓝 x, VectorSmoothAt (D.piece j).smooth.smoothStructure.val s y ∧
      ∃ h : y ∈ e.source, Push G ξ j y (tangentClass _ _ e he h (s y)) ∧
        ∀ i, (D.piece i).dim < (D.piece j).dim → x.val ∈ C i →
          EqAt G U η i j y (tangentClass _ _ e he h (s y))) : Patch G U ξ η C j x := by
  have avoid (i : ι) : ∀ᶠ y in 𝓝 x, (D.piece i).dim < (D.piece j).dim →
      x.val ∉ C i → y.val ∉ C i := by
    by_cases h : (D.piece i).dim < (D.piece j).dim ∧ x.val ∉ C i
    · have ne : j ≠ i := by rintro rfl; exact lt_irrefl _ h.1
      have no : ¬ Incident X (D.piece j) (D.piece i) :=
        fun hi => lt_asymm h.1 (D.frontier _ _ hi).2
      have hc : x.val ∈ (closure (C i))ᶜ := fun hx =>
        h.2 ((buf.1 i).2.2.2.2.2.2 ⟨hx,fun hf =>
          disjoint_left.mp (miss D ne no) x.property hf.1⟩)
      filter_upwards [continuousAt_subtype_val.preimage_mem_nhds
        (isClosed_closure.isOpen_compl.mem_nhds hc)] with y hy
      exact fun _ _ h => hy (subset_closure h)
    exact Eventually.of_forall fun _ hi hn => (h ⟨hi,hn⟩).elim
  obtain ⟨P,hp,ho,hx⟩ := mem_nhds_iff.mp (hs.and (eventually_all.mpr avoid))
  refine ⟨e,he,P,ho,hx,s,fun _ h => (hp h).1.1,?_⟩
  intro y hy
  obtain ⟨h,h1,h2⟩ := (hp hy).1.2
  exact ⟨h,he,h1,fun i hi => ⟨h2 i hi,(hp hy).2 i hi⟩⟩
end Stage

/-- One simultaneous induction step, with the same buffers on every new piece. -/
theorem liftStep : statement.{u,v,w,z,a,b,c,d} := by
  classical
  intro n m k l M N _ _ S R X Y ι κ _ _ D E f hf G U T cf wh co sub af ξ η r O V tv old
  obtain ⟨W,C,buf⟩ := shrink D E f hf G U T cf wh co sub af ξ η r O V tv old
  refine ⟨W,C,buf,?_⟩
  intro j hj x
  subst r
  have agree (i) (x : (D.piece i).carrier) : (G.restr i x).val = f x.val := G.agrees i x
  have ord := Surgery.SImageOrder.imageOrder D E f G.star cf (by
    intro i y hy
    rw [← show (G.restr i ⟨y,hy⟩).val = f y from agree i ⟨y,hy⟩]
    exact (G.restr i ⟨y,hy⟩).property)
  let := Fintype.ofFinite ι
  let I := Finset.univ.filter fun i => (D.piece i).dim < (D.piece j).dim ∧ x.val ∈ C i
  have mem (i) : i ∈ I ↔ (D.piece i).dim < (D.piece j).dim ∧ x.val ∈ C i := by simp [I]
  by_cases h : I.Nonempty
  · obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image I (fun i => (D.piece i).dim) h
    obtain ⟨lo,xi⟩ := (mem i).mp hi
    have wc (a) : C a ⊆ W a := (buf.1 a).2.2.2.2.2.1
    have inc : Incident X (D.piece i) (D.piece j) := by
      by_contra hn
      have ne : i ≠ j := by rintro rfl; exact lt_irrefl _ lo
      exact disjoint_left.mp (((buf.2 i j).1 ne hn).1) (wc i xi) (subset_closure x.property)
    obtain ⟨e,he,s,hs⟩ := active tv old buf agree (sub i) lo inc (ord i j inc) x (wc i xi)
    have all (a : ι) : ∀ᶠ y in 𝓝 x, ∀ v, EqAt G U η i j y v →
        (D.piece a).dim < (D.piece j).dim → x.val ∈ C a → EqAt G U η a j y v := by
      by_cases ha : a ∈ I
      · by_cases eq : a = i
        · subst a
          exact Eventually.of_forall fun _ _ hv _ _ => hv
        have xa := ((mem a).mp ha).2
        have ai : Incident X (D.piece a) (D.piece i) := by
          by_contra hn
          have no : ¬ Incident X (D.piece i) (D.piece a) :=
            fun h => not_lt_of_ge (hmax a ha) (D.frontier _ _ h).2
          exact disjoint_left.mp (((buf.2 a i).1 eq hn).2 no) (wc a xa) (wc i xi)
        have same : G.star a = G.star j → G.star a = G.star i := by
          intro h
          rcases ord a i ai with h'|h'
          · exact h'
          rcases ord i j inc with h''|h''
          · exact h.trans h''.symm
          rw [h] at h'
          exact (lt_asymm (E.frontier _ _ h').2 (E.frontier _ _ h'').2).elim
        exact (lower co old buf lo ai same x ⟨xa,xi⟩).mono fun _ h v hv _ _ => h v hv
      exact Eventually.of_forall fun _ _ _ h1 h2 => (ha ((mem a).mpr ⟨h1,h2⟩)).elim
    apply finish buf x e he s
    filter_upwards [hs,eventually_all.mpr all] with y hy ha
    obtain ⟨sm,hp,push,eq⟩ := hy
    exact ⟨sm,hp,push,fun a => ha a _ eq⟩
  obtain ⟨e,he,s,hs⟩ := free tv (sub j) x
  apply finish buf x e he s
  filter_upwards [hs] with y hy
  obtain ⟨sm,hp,push⟩ := hy
  exact ⟨sm,hp,push,fun i hi hx => (h ⟨i,(mem i).mpr ⟨hi,hx⟩⟩).elim⟩
end
end JointTopology.OverStep
