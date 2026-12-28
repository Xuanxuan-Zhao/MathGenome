import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SSourceFactor
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDifferentRank
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C1_8
import Batteries.Tactic.OpenPrivate
namespace JointTopology.SourceFactor
open Whitney Control DifferentRank SmoothManifolds FiniteRegularityData Filter Topology
noncomputable section
universe u v w z b t
variable {n m : ℕ} {k l : ModelKind} {M N : Type u}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : Manifold n k M} {R : Manifold m l N}
  {A B : Stratum S} {P Q : Stratum R}
open private valid onto onTube smooth center from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDifferentRank
open LinearMap Module Diagonal
set_option maxHeartbeats 1200000

private theorem full {a q p : ℕ}
    (L : Euclidean n →L[ℝ] Euclidean q) (H : Euclidean n →L[ℝ] Euclidean a)
    (K : Euclidean q →L[ℝ] Euclidean p) (J : Euclidean a →L[ℝ] Euclidean p)
    (D : Euclidean n →L[ℝ] Euclidean (q+a-p))
    (hj : Function.Surjective J)
    (pair : ∀ w v, (∃ u, L u = w ∧ H u = v) ↔ K w = J v)
    (hz : ∀ u, D u = 0 → L u = 0 ∧ H u = 0) : Function.Surjective D := by
  let E := L.toLinearMap.prod H.toLinearMap
  let G := J.toLinearMap.comp (snd ℝ (Euclidean q) (Euclidean a)) -
    K.toLinearMap.comp (fst ℝ (Euclidean q) (Euclidean a))
  have hg : Function.Surjective G := by
    intro y
    obtain ⟨v,hv⟩ := hj y
    refine ⟨(0,v),?_⟩
    change J v - K 0 = y
    rw [map_zero,sub_zero,hv]
  have eq : range E = ker G := by
    ext ⟨w,v⟩
    change (∃ u, (L u,H u) = (w,v)) ↔ J v - K w = 0
    simp only [Prod.mk.injEq, pair, sub_eq_zero]
    exact eq_comm
  have inc : ker D.toLinearMap ≤ ker E := fun u hu => Prod.ext (hz u hu).1 (hz u hu).2
  have le := Submodule.finrank_mono inc
  have e := E.finrank_range_add_finrank_ker
  rw [eq] at e
  have g := G.finrank_range_add_finrank_ker
  rw [range_eq_top.mpr hg, finrank_top, finrank_prod] at g
  have d := D.toLinearMap.finrank_range_add_finrank_ker
  have h := (range D.toLinearMap).finrank_le
  change Function.Surjective D.toLinearMap
  apply range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  simp only [Euclidean,finrank_pi, Fintype.card_fin] at g d e h le ⊢
  omega

private theorem sum {a : ℕ} {j : ModelKind} {X : Type u} [TopologicalSpace X]
    (D : Manifold a j X) (f : X → P.carrier) (r : A.carrier → P.carrier)
    (hf : IsSmooth D P.smooth f) (hr : IsSmooth A.smooth P.smooth r)
    (hs : MapClassData.IsSubmersion A.smooth P.smooth r) :
    ∀ x y, SumAt D A.smooth P.smooth f r x y := by
  intro x y h
  obtain ⟨U⟩ := (DCoordinates.differential D P.smooth f hf x).1
  obtain ⟨V⟩ := (DCoordinates.differential A.smooth P.smooth r hr y).1
  obtain ⟨F⟩ := (DCoordinates.differential P.smooth P.smooth _root_.id
    (manifoldContDiff_id _ _ P.smooth.smoothStructure.property.1) (f x)).1
  let := U.group; let := U.module; let := V.group; let := V.module
  let := F.group; let := F.module
  let := (move P.smooth h F).group; let := (move P.smooth h F).module
  obtain ⟨L,hl,_⟩ := (DCoordinates.differential D P.smooth f hf x).2 U F
  obtain ⟨K,hk,_⟩ := (DCoordinates.differential A.smooth P.smooth r hr y).2 V (move P.smooth h F)
  refine ⟨U,V,F,L,K,hl,hk,?_⟩
  have sur : Function.Surjective K := by
    obtain ⟨e,he,xe⟩ := A.smooth.smoothStructure.property.1.1 y
    obtain ⟨d,hd,yd⟩ := P.smooth.smoothStructure.property.1.1 (r y)
    intro w
    obtain ⟨v,hv⟩ := onto hs y he xe hd yd ((move P.smooth h F).coordinates d hd yd w)
    refine ⟨(V.coordinates e he xe).symm v, ((move P.smooth h F).coordinates d hd yd).injective ?_⟩
    rw [hk.2 e d he hd xe yd, LinearEquiv.apply_symm_apply, hv]
  have hh : range ((back P.smooth h F).toLinearMap.comp K) = ⊤ := by
    apply range_eq_top.mpr
    intro y
    obtain ⟨z,rfl⟩ := (back P.smooth h F).surjective y
    obtain ⟨u,rfl⟩ := sur z
    exact ⟨u,rfl⟩
  simp [hh]

private theorem sectionOpen (O : Set M) (ho : IsOpen O) (x : O) :
    ∃ (Z : Manifold n k O) (j : M → O), IsSmooth Z S Subtype.val ∧
      ∀ p, p ∈ O → (j p).val = p ∧
        ManifoldContDiffAt ⊤ S.smoothStructure.val Z.smoothStructure.val j p := by
  classical
  obtain ⟨Z,_,hz,hi⟩ := exists_openSubset_smoothManifold S O ho
  let j : M → O := fun y => if h : y ∈ O then ⟨y,h⟩ else x
  have eq (p) (hp : p ∈ O) : (j p).val = p := by simp [j,hp]
  refine ⟨Z,j,hi,fun p hp => ⟨eq p hp,?_⟩⟩
  obtain ⟨c,hc,pc⟩ := S.smoothStructure.property.1.1 p
  have germ : (Subtype.val ∘ j) =ᶠ[𝓝 p] _root_.id :=
    by filter_upwards [ho.mem_nhds hp] with y hy using eq y hy
  have sm := manifoldContDiffAt_congr (manifoldContDiff_id ⊤ _
    S.smoothStructure.property.1 p) germ.symm
  apply (manifoldContDiffAt_iff_oneChart ⊤ _ _ S.smoothStructure.property.1
    Z.smoothStructure.property.1 j p).mpr
  refine ⟨tendsto_subtype_rng.mpr sm.1,c,hc,c.subtypeRestr (s := ⟨O,ho⟩) ⟨x⟩,?_,pc,?_,?_⟩
  · rw [hz]
    exact subset_maximalExtension (openSubsetAtlas_isContDiffAtlas ⊤ _
      S.smoothStructure.property.1 O ho) ⟨⟨x⟩,c,hc,rfl⟩
  · simpa [eq p hp] using pc
  · exact sm.2 c hc c hc pc (by simpa [eq p hp] using pc)

private theorem zero_comp {a : ℕ} {j : ModelKind} {X : Type u} [TopologicalSpace X]
    (D : Manifold a j X) {f : M → X} {p : X → N} {g : M → N} {x : M}
    (hf : ManifoldContDiffAt ⊤ S.smoothStructure.val D.smoothStructure.val f x)
    (hp : IsSmooth D R p) (eq : p ∘ f =ᶠ[𝓝 x] g)
    {c : ModelChart n k M} {d : ModelChart a j X} {e : ModelChart m l N}
    (hc : c ∈ S.smoothStructure.val) (cx : x ∈ c.source)
    (hd : d ∈ D.smoothStructure.val) (dx : f x ∈ d.source)
    (he : e ∈ R.smoothStructure.val) (ex : g x ∈ e.source)
    (u : Euclidean n) (hu : chartDerivative c d f x u = 0) :
    chartDerivative c e g x u = 0 := by
  have ep : p (f x) ∈ e.source := by change (p ∘ f) x ∈ e.source; rw [eq.eq_of_nhds]; exact ex
  rw [← DomainDefiningFunctions.chartDerivative_congr c e eq,
    FiniteRegularity.chartDerivative_comp ⊤ le_top c d e f p x cx hf.1
      (hf.2 c hc d hd cx dx) ((hp _).2 d hd e he dx ep),
    ContinuousLinearMap.comp_apply, hu, map_zero]

private theorem liftRank {r : A.carrier → P.carrier} {s : B.carrier → Q.carrier}
    {U : StratumTube.{u,w,z} A} {V : StratumTube.{u,b,t} P} {x : B.carrier}
    (sub : MapClassData.IsSubmersion A.smooth P.smooth r)
    (rank : rankAt A B P Q r s U V x)
    {X : Type u} [TopologicalSpace X] (C : Manifold (Q.dim+A.dim-P.dim) .euclidean X)
    (F : M → X) (p : X → Q.carrier) (q : X → A.carrier)
    (hp : IsSmooth C Q.smooth p) (hq : IsSmooth C A.smooth q)
    (hf : ManifoldContDiffAt ⊤ S.smoothStructure.val C.smoothStructure.val F x.val)
    (e : p ∘ F ∘ Subtype.val =ᶠ[𝓝 x] s)
    (j : q ∘ F ∘ Subtype.val =ᶠ[𝓝 x] retract U ∘ Subtype.val) :
    ∃ d ∈ C.smoothStructure.val, F x.val ∈ d.source ∧
      Function.Surjective (chartDerivative (chart B x) d (F ∘ Subtype.val) x) := by
  obtain ⟨_,_,_,a,ha,ax,_,pair⟩ := rank
  obtain ⟨d,hd,dx⟩ := C.smoothStructure.property.1.1 (F x.val)
  have h := manifoldContDiffAt_comp S.smoothStructure.property.1.1 (B.embedded.1 x) hf
  obtain ⟨hc,cx⟩ := valid B x
  obtain ⟨hy,yx⟩ := valid Q (s x)
  obtain ⟨ht,tx⟩ := valid P (r (retract U x.val))
  refine ⟨d,hd,dx,full _ _ _ _ _ (onto sub _ ha ax ht tx) pair ?_⟩
  intro u hu
  exact ⟨zero_comp (S := B.smooth) (R := Q.smooth) C h hp e hc cx hd dx hy yx u hu,
    zero_comp (S := B.smooth) (R := A.smooth) C h hq j hc cx hd dx ha ax u hu⟩

private theorem factor {g : M → N} {r : A.carrier → P.carrier} {s : B.carrier → Q.carrier}
    {U : StratumTube.{u,w,z} A} {V : StratumTube.{u,b,t} P}
    (W : StratumTube.{u,b,t} Q) {x : B.carrier}
    (hg : IsSmooth S R g) (hr : ∀ a, (r a).val = g a.val)
    (hs : ∀ y, (s y).val = g y.val) (sr : IsSmooth A.smooth P.smooth r)
    (sub : MapClassData.IsSubmersion A.smooth P.smooth r)
    (image : Set.MapsTo g U.tube.domain V.tube.domain)
    (old : ∀ p (h : p ∈ U.tube.domain) (q : g p ∈ V.tube.domain),
      g (U.tube.pi ⟨_,h⟩).val = (V.tube.pi ⟨_,q⟩).val)
    (comm : ∀ y (h : y ∈ V.tube.domain) (j : y ∈ W.tube.domain)
      (e : (W.tube.pi ⟨_,j⟩).val ∈ V.tube.domain),
      V.tube.pi ⟨_,e⟩ = V.tube.pi ⟨_,h⟩)
    (rank : rankAt A B P Q r s U V x) : LocalFactor B g r U V W x := by
  have op : IsOpen (overlap Q V) := V.tube.open_domain.preimage continuous_subtype_val
  obtain ⟨D,emb,bd⟩ := TransversePreimage.open_subset_embedded Q.smooth _ op
  have no : IsBoundaryless D := bd.trans (by
    change Subtype.val ⁻¹' boundary Q.smooth = ∅
    rw [Q.noBoundary,Set.preimage_empty])
  have sf : IsSmooth D P.smooth (baseMap Q V) := by
    intro y
    exact manifoldContDiffAt_comp Q.smooth.smoothStructure.property.1.1 (emb.1 y)
      (manifoldContDiffAt_comp R.smoothStructure.property.1.1 (Q.embedded.1 y.val)
        (smooth V y.property))
  obtain ⟨_,_,T,C,prod,bc,ic,tang,pr,ps,lift⟩ :=
    FiberProduct.transverse.{u,u} D A.smooth P.smooth (baseMap Q V) r no A.noBoundary
      P.noBoundary sf sr (sum D _ r sf sr sub)
  have proj := (DCoordinates.chain C D Q.smooth _ _ pr emb.1).1
  refine ⟨D,T,C,no,emb,sf,prod,bc,ic,tang,proj,ps,?_⟩
  let H := retract W ∘ g
  have fixed (y : B.carrier) : H y.val = s y := by
    unfold H
    rw [Function.comp_apply, ← hs, (center W (s y)).2]
  have wx : g x.val ∈ W.tube.domain := by rw [← hs]; exact (center W (s x)).1
  have sh (p) (h : g p ∈ W.tube.domain) :
      ManifoldContDiffAt ⊤ S.smoothStructure.val Q.smooth.smoothStructure.val H p :=
    manifoldContDiffAt_comp R.smoothStructure.property.1.1 (hg p) (smooth W h)
  have hx : (H x.val).val ∈ V.tube.domain := by rw [fixed]; exact rank.2.1
  have ev : ∀ᶠ p in 𝓝 x.val, p ∈ U.tube.domain ∧ g p ∈ W.tube.domain ∧
      (H p).val ∈ V.tube.domain :=
    by
      filter_upwards [U.tube.open_domain.mem_nhds rank.1,
        (hg x.val).1.preimage_mem_nhds (W.tube.open_domain.mem_nhds wx),
        (sh _ wx).1.preimage_mem_nhds (op.mem_nhds hx)] with p hu hw hv
      exact ⟨hu,hw,hv⟩
  obtain ⟨O,good,ho,xo⟩ := mem_nhds_iff.mp ev
  obtain ⟨Z,j,inc,sec⟩ := sectionOpen (S := S) O ho ⟨x.val,xo⟩
  let i : O → overlap Q V := fun p => ⟨H p.val,(good p.property).2.2⟩
  let a : O → A.carrier := fun p => retract U p.val
  have si : IsSmooth Z D i := (DTransversality.corestrict Z Q.smooth D i emb).mpr
    (fun p => manifoldContDiffAt_comp S.smoothStructure.property.1.1 (inc p)
      (sh p.val (good p.property).2.1))
  have sa : IsSmooth Z A.smooth a := fun p =>
    manifoldContDiffAt_comp S.smoothStructure.property.1.1 (inc p)
      (smooth U (good p.property).1)
  have ids (p) (h : p ∈ O) :
      retract V (H p).val = retract V (g p) ∧ retract V (g p) = r (retract U p) := by
    obtain ⟨hu,hw,hv⟩ := good h
    have q := image hu
    constructor
    · have e : H p = W.tube.pi ⟨_,hw⟩ := onTube W hw
      rw [e] at hv ⊢
      rw [onTube V hv, onTube V q]
      exact comm _ q hw hv
    · apply Subtype.ext
      rw [hr, onTube U hu, onTube V q, old _ hu q]
  obtain ⟨l,⟨sl,il,al⟩,_⟩ := lift Z i a si sa (fun p =>
    (ids _ p.property).1.trans (ids _ p.property).2)
  let F := l ∘ j
  have localF (p) (h : p ∈ O) :
      ManifoldContDiffAt ⊤ S.smoothStructure.val C.smoothStructure.val F p ∧
      (F p).val.1.val = H p ∧ (F p).val.2 = retract U p := by
    obtain ⟨eq,sj⟩ := sec p h
    refine ⟨manifoldContDiffAt_comp Z.smoothStructure.property.1.1 sj (sl _),?_,?_⟩
    · exact (congrArg Subtype.val (il (j p))).trans (congrArg H eq)
    · exact (al (j p)).trans (congrArg (retract U) eq)
  refine ⟨F,?_,?_⟩
  · filter_upwards [ho.mem_nhds xo] with p h
    obtain ⟨hu,hw,_⟩ := good h
    obtain ⟨sm,e,f⟩ := localF p h
    exact ⟨hu,image hu,hw,sm,e,f,ids p h⟩
  · apply liftRank sub rank C F _ _ proj ps (localF _ xo).1
    · filter_upwards [continuousAt_subtype_val.preimage_mem_nhds (ho.mem_nhds xo)] with y h
      exact (localF _ h).2.1.trans (fixed y)
    · filter_upwards [continuousAt_subtype_val.preimage_mem_nhds (ho.mem_nhds xo)] with y h
      exact (localF _ h).2.2

theorem simultaneous : SourceFactor.statement.{u,v,w,z,b,t} := by
  intro n m k l M N _ _ S R ι _ A P B Q g r s hg hr hs sr ss sub subs af U V W image old comm
  let good : Set M := {p | p ∈ U.tube.domain ∧ ∀ i (x : (B i).carrier),
    x.val = p → rankAt A (B i) P (Q i) r (s i) U V x}
  refine ⟨interior good,isOpen_interior,?_,fun _ h => (interior_subset h).1,?_⟩
  · intro p hp
    let a : A.carrier := ⟨p,hp⟩
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.Eventually.and (U.tube.open_domain.mem_nhds (center U a).1)
    apply eventually_all.mpr
    intro i
    exact DifferentRank.near A (B i) P (Q i) g r (s i)
      (continuous_iff_continuousAt.mpr fun y => (hg y).1) hr (hs i) sr (ss i)
      sub (subs i) (af i) U V (fun y => old y.val) a
  · intro i x h
    have rank := (interior_subset h).2 i x rfl
    exact ⟨rank,factor (W i) hg hr (hs i) sr sub image old (comm i) rank⟩
end
end JointTopology.SourceFactor
