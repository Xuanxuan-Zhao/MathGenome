import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SPunctured
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C8_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Tubular
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Products
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.TransversePreimage

namespace JointTopology.Whitney
open SmoothManifolds BundleData BundleMetricData Bundle TubeData Set Filter Topology
  InteriorInverse AbstractTubularData TransversePreimage
open private goodNear from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C8_8
open private localRadius from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Tubular
noncomputable section
universe u v
set_option maxHeartbeats 1200000
variable {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n k M} {X : Set M} {ι : Type v}

private theorem pieceSub (D : Stratification S X ι) (i : ι) : (D.piece i).carrier ⊆ X :=
  (subset_iUnion (fun j => (D.piece j).carrier) i).trans D.cover.subset

private theorem inc (D : Stratification S X ι) {i j : ι} (h : i ≠ j)
    {x : M} (hx : x ∈ (D.piece i).carrier) (hy : x ∈ closure (D.piece j).carrier) :
    Incident X (D.piece i) (D.piece j) :=
  ⟨fun e => disjoint_left.mp (D.disjoint h) hx (e ▸ hx),x,hx,pieceSub D i hx,hy⟩

private theorem restrictWhitney (D : Stratification S X ι) (hc : IsClosed X) (hw : IsWhitney D)
    {W : Set M} (ho : IsOpen W) (hf : {j | (W ∩ (D.piece j).carrier).Nonempty}.Finite) :
    RestrictedWhitney D W := by
  refine ⟨ho,hc.preimage continuous_subtype_val,hf,?_,fun i j h =>
    (D.disjoint h).mono inter_subset_right inter_subset_right,
    fun i => ho.isLocallyClosed.inter (D.piece i).locallyClosed,?_⟩
  · rw [← inter_iUnion, D.cover]
  rintro i j h ⟨x,⟨_,hx⟩,hy⟩
  have hi := inc D h hx (closure_mono inter_subset_right hy)
  obtain ⟨hs,hd⟩ := D.frontier i j hi
  exact ⟨fun y h => ⟨ho.inter_closure ⟨h.1,(hs h.2).1.2⟩,fun e => (hs h.2).2 e.2⟩,
    hd,fun a _ => hw i j hi a⟩

private theorem idEmb {l : ModelKind} (T : Manifold n l M)
    (h : IsSmooth S T id) (g : IsSmooth T S id) : IsSmoothEmbedding S T id := by
  refine ⟨h,Function.injective_id,?_,IsEmbedding.id.toHomeomorph,fun _ => rfl⟩
  intro x
  obtain ⟨F,hF,_⟩ := differential_exists S T id h x
  obtain ⟨G,hG,_⟩ := differential_exists T S id g x
  have he := differential_comp S T S id id h g x F G hF hG
  have eq := (differential_exists S S id
    (fun p => manifoldContDiffAt_comp T.smoothStructure.property.1.1 (h p) (g p)) x).unique
      he (differential_id S x)
  apply (MapClasses.smooth_tangent_invariants S T id h x F hF).2.1.mpr
  exact Function.Injective.of_comp (f := G) (show Function.Injective (G.comp F) by
    rw [eq]; exact Function.injective_id)

private theorem extendOpen {m : ℕ} {l : ModelKind} {N : Type u} [TopologicalSpace N]
    (T : Manifold m l N) (U : Set M) (V : Set N) (hu : IsOpen U) (hv : IsOpen V)
    (f : U → V)
    (hf : ManifoldSmooth (openSubsetAtlas S.smoothStructure.val U hu)
      (openSubsetAtlas T.smoothStructure.val V hv) f) :
    SmoothOnOpen S T U (fun x => (f x).val) := by
  classical
  intro x
  let F := fun y : M => if h : y ∈ U then (f ⟨y,h⟩).val else (f x).val
  have eq (y : U) : F y.val = (f y).val := dite_eq_left y.property
  have nh : map (Subtype.val : U → M) (𝓝 x) = 𝓝 x.val :=
    hu.isOpenEmbedding_subtypeVal.map_nhds_eq x
  refine ⟨F,⟨?_,?_⟩,eq⟩
  · unfold ContinuousAt
    rw [← nh,tendsto_map'_iff]
    simpa only [Function.comp_def,eq] using
      (continuousAt_subtype_val.comp (hf x).1).tendsto
  intro c hc d hd hx hy
  rw [eq] at hy
  obtain ⟨W,hw,hx',G,hG,he⟩ := (hf x).2
    (c.subtypeRestr (s := ⟨U,hu⟩) ⟨x⟩) ⟨⟨x⟩,c,hc,rfl⟩
    (d.subtypeRestr (s := ⟨V,hv⟩) ⟨f x⟩) ⟨⟨f x⟩,d,hd,rfl⟩
    (by simpa using hx) (by simpa using hy)
  refine ⟨W,hw,hx',G,hG,?_⟩
  rw [← nh]
  apply eventually_map.mpr
  filter_upwards [he] with y hy'
  rw [eq]
  exact hy'

section TubeConstruction
variable {m r : ℕ} {P : Type u} [TopologicalSpace P] {T : Manifold m .euclidean P}
    {E : P → Type u} [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    {B : BundleData.SmoothVectorBundle T r P E} {g : SmoothFiberMetric B} {i : P → M}

private theorem makeTube (hS : IsBoundaryless S) (hi : IsSmoothEmbedding T S i)
    {V : Set (TotalSpace (Euclidean r) E)} {W : Set M}
    (hv : IsOpen V) (hw : IsOpen W) (hz : ∀ p, ⟨p,0⟩ ∈ V)
    (f : V ≃ₜ W) (hf : ∀ p, (f ⟨⟨p,0⟩,hz p⟩).val = i p)
    (hs : SmoothOnOpen B.totalManifold S V (fun z => (f z).val))
    (ht : SmoothOnOpen S B.totalManifold W (fun y => (f.symm y).val)) :
    Nonempty (Tube T S i g) := by
  obtain ⟨R,_,hR,ho,hsub,_⟩ := Tubular.shrink B g V hv hz
  have sub : disk g R ⊆ V := fun z h => hsub z.proj z.snd (le_of_lt h)
  let j := inclusion sub
  let e := (Subtype.val : W → M) ∘ f ∘ j
  have hj : IsOpenEmbedding j := by
    exact IsOpenEmbedding.inclusion sub (ho.preimage continuous_subtype_val)
  have he : IsOpenEmbedding e := hw.isOpenEmbedding_subtypeVal.comp (f.isOpenEmbedding.comp hj)
  let q := he.toIsEmbedding.toHomeomorph
  have back (y : range e) : (q.symm y).val = (f.symm (f (j (q.symm y)))).val := by
    rw [f.symm_apply_apply]
  refine ⟨⟨intrinsicBoundary_euclidean T,hS,hi,R,hR,ho,range e,he.isOpen_range,q,?_,?_,
    fun p _ => hf p⟩⟩
  · intro z
    obtain ⟨F,hF,h⟩ := hs (j z)
    exact ⟨F,hF,fun x => h (j x)⟩
  · intro y
    obtain ⟨F,hF,h⟩ := ht (f (j (q.symm y)))
    have eq (x : range e) : (f (j (q.symm x))).val = x.val :=
      congrArg Subtype.val (q.apply_symm_apply x)
    rw [eq] at hF
    refine ⟨F,hF,fun x => ?_⟩
    exact (congrArg F (eq x).symm).trans ((h _).trans (back x).symm)

attribute [local instance] normalTopology
private theorem ordinary (hS : IsBoundaryless S) (hi : IsSmoothEmbedding T S i) :
    ∃ (E : P → Type u) (_ : ∀ p, AddCommGroup (E p)) (_ : ∀ p, Module ℝ (E p))
      (_ : TopologicalSpace (TotalSpace (Euclidean (n - m)) E))
      (B : BundleData.SmoothVectorBundle T (n - m) P E)
      (g : SmoothFiberMetric B), Nonempty (Tube T S i g) := by
  obtain ⟨L,hsl,hls⟩ := exists_boundaryless_euclidean_smoothManifold S hS
  obtain ⟨N,H,_,⟨g⟩⟩ := Tubular.tubular T L i
    (smoothEmbedding_comp T S L i id hi (idEmb L hsl hls))
  let B := normalBundle N
  refine ⟨NormalFiber N,inferInstance,inferInstance,normalTopology N,B,g,
    makeTube hS hi H.isOpen_domain H.isOpen_target H.zero_mem H.homeomorph H.zero_eq ?_ ?_⟩
  · intro x
    obtain ⟨F,hF,h⟩ := extendOpen (S := B.totalManifold) L _ _ H.isOpen_domain
      H.isOpen_target H.homeomorph H.smooth x
    exact ⟨F,manifoldContDiffAt_comp L.smoothStructure.property.1.1 hF (hls _),h⟩
  · intro x
    obtain ⟨F,hF,h⟩ := extendOpen (S := L) B.totalManifold _ _ H.isOpen_target
      H.isOpen_domain H.homeomorph.symm H.inverse_smooth x
    exact ⟨F,manifoldContDiffAt_comp L.smoothStructure.property.1.1 (hsl x.val) hF,h⟩
end TubeConstruction

variable {A : Stratum S} {r : ℕ} {J : Type u} {E : A.carrier → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    {B : BundleData.SmoothVectorBundle A.smooth r J E} {g : SmoothFiberMetric B}
    (t : Tube A.smooth S Subtype.val g)

private theorem nearStrata (D : Stratification S X ι) (hw : IsWhitney D)
    (i : ι) (hA : A.carrier = (D.piece i).carrier) (a : A.carrier) :
    ∃ V ∈ 𝓝 a.val, {j | (V ∩ (D.piece j).carrier).Nonempty}.Finite ∧
      ∀ j, ∀ b : (D.piece j).carrier, ∀ h : b.val ∈ t.domain, b.val ∈ V →
        j = i ∨ (Incident X (D.piece i) (D.piece j) ∧ TubeSubmersionAt A (D.piece j) t b h) := by
  have ha : a.val ∈ (D.piece i).carrier := hA ▸ a.property
  obtain ⟨L,hl,hf⟩ := D.locallyFinite ⟨a.val,pieceSub D i ha⟩
  rw [IsInducing.subtypeVal.nhds_eq_comap] at hl
  obtain ⟨U,hu,hsub⟩ := mem_comap.mp hl
  let I := {j | (U ∩ (D.piece j).carrier).Nonempty}
  have hI : I.Finite := by
    apply hf.subset
    rintro j ⟨x,hx,hj⟩
    exact ⟨⟨x,pieceSub D j hj⟩,hj,hsub hx⟩
  let P := fun j (x : M) => ∀ (hx : x ∈ (D.piece j).carrier) (h : x ∈ t.domain),
    j = i ∨ (Incident X (D.piece i) (D.piece j) ∧ TubeSubmersionAt A (D.piece j) t ⟨x,hx⟩ h)
  have hp : ∀ᶠ x in 𝓝 a.val, ∀ j ∈ I, P j x := by
    apply (eventually_all_finite hI).mpr
    intro j _
    by_cases e : j = i
    · exact Eventually.of_forall fun _ _ _ => Or.inl e
    by_cases h : a.val ∈ closure (D.piece j).carrier
    · have hi := inc D (Ne.symm e) ha h
      have hd : Disjoint A.carrier (D.piece j).carrier := by rw [hA]; exact D.disjoint (Ne.symm e)
      apply (goodNear t hd a ?_).mono (fun _ hx hy ht => Or.inr ⟨hi,hx hy ht⟩)
      intro c hc hx
      have hb : ConditionB c A (D.piece j) a := by
        intro b τ hh p hp ℓ hl
        exact (hw i j hi ⟨a.val,ha⟩ c hc hx).2 b τ hh
          (fun l => ⟨(p l).val,hA ▸ (p l).property⟩) hp ℓ hl
      exact ⟨secantTest D.noBoundary A (D.piece j) a c hc hx hb,hb⟩
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with y hy
    exact fun hj _ => (hy (subset_closure hj)).elim
  refine ⟨U ∩ {x | ∀ j ∈ I, P j x},inter_mem hu hp,hI.subset ?_,?_⟩
  · rintro j ⟨x,hx,hj⟩
    exact ⟨x,hx.1,hj⟩
  exact fun j b h hb => hb.2 j ⟨b.val,hb.1,b.property⟩ b.property h

private theorem smallBox (A : Stratum S) (a : A.carrier) {V : Set A.carrier} (hv : V ∈ 𝓝 a) :
    ∃ U : Set A.carrier, IsOpen U ∧ a ∈ U ∧ IsCompact (closure U) ∧ closure U ⊆ V ∧
    ∃ c ∈ A.smooth.smoothStructure.val, closure U ⊆ c.source ∧
      ∃ δ : ℝ, 0 < δ ∧ (fun x => (c x).val) '' U = Metric.ball (c a).val δ := by
  let : T2Space A.carrier := A.smooth.topologicalManifold.hausdorff
  let : LocallyCompactSpace A.carrier :=
    TopologicalManifold.locallyCompactSpace A.smooth.topologicalManifold
  obtain ⟨c,hc,ha⟩ := A.smooth.smoothStructure.property.1.1 a
  let d := ambientChart c
  have h : a ∈ d.source := by
    refine ⟨ha,?_⟩
    by_contra hn
    have hb : a ∈ boundary A.smooth :=
      ⟨c,hc,ha,(mem_modelFace_iff_not_mem_interior (c a)).mpr hn⟩
    rw [A.noBoundary] at hb
    exact hb
  obtain ⟨K,hk,haK,hsub⟩ := exists_compact_subset (isOpen_interior.inter d.open_source)
    (show a ∈ interior V ∩ d.source from ⟨mem_interior_iff_mem_nhds.mpr hv,h⟩)
  have ht := d.symm.continuousAt (d.map_source h) |>.tendsto
  rw [d.left_inv h] at ht
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (d.open_target.mem_nhds (d.map_source h)) (ht (isOpen_interior.mem_nhds haK)))
  let U := d.source ∩ d ⁻¹' Metric.ball (d a) δ
  have hU : U ⊆ K := by
    intro x hx
    have hm : d.symm (d x) ∈ interior K := (hs hx.2).2
    rw [d.left_inv hx.1] at hm
    exact interior_subset hm
  have hcl := closure_minimal hU hk.isClosed
  refine ⟨U,d.isOpen_inter_preimage Metric.isOpen_ball,⟨h,Metric.mem_ball_self hδ⟩,
    hk.of_isClosed_subset isClosed_closure hcl,fun _ hx => interior_subset (hsub (hcl hx)).1,
    c,hc,fun _ hx => (hsub (hcl hx)).2.1,δ,hδ,Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact hx.2
  intro y hy
  have hy' := (hs hy).1
  exact ⟨d.symm y,⟨d.map_target hy',show d (d.symm y) ∈ Metric.ball (d a) δ by
    rw [d.right_inv hy']; exact hy⟩,d.right_inv hy'⟩

/-- Pull a compact neighborhood back to the bundle. Outside a closed
base neighborhood allow the whole fiber, so that localRadius applies
to an open set containing the entire zero section. -/
private theorem uniformDisk (a : A.carrier) {V : Set M} (hv : V ∈ 𝓝 a.val) :
    ∃ (C : Set t.domain) (ε : ℝ), IsCompact C ∧ (∀ y ∈ C, y.val ∈ V) ∧ 0 < ε ∧
    ∀ᶠ p in 𝓝 a, ∀ v : E p, g.form p v v ≤ ε →
      ∃ h : (⟨p,v⟩ : TotalSpace (Euclidean r) E) ∈ disk g t.radius,
        t.chart ⟨⟨p,v⟩,h⟩ ∈ C := by
  let : T2Space M := S.topologicalManifold.hausdorff
  let : LocallyCompactSpace M := TopologicalManifold.locallyCompactSpace S.topologicalManifold
  let : LocallyCompactSpace t.domain := t.open_domain.locallyCompactSpace
  let z : A.carrier → t.domain := fun x => ⟨x.val,(STube.containsCenter t).1 ⟨x,rfl⟩⟩
  have hc : Continuous z := continuous_subtype_val.subtype_mk _
  obtain ⟨C,hC,hz,hCV⟩ := exists_compact_subset
    (isOpen_interior.preimage (continuous_subtype_val : Continuous (Subtype.val : t.domain → M)))
    (show z a ∈ Subtype.val ⁻¹' interior V from mem_interior_iff_mem_nhds.mpr hv)
  let : LocallyCompactSpace A.carrier := TopologicalManifold.locallyCompactSpace A.smooth.topologicalManifold
  obtain ⟨L,hl,ha,hsub⟩ := exists_compact_subset (isOpen_interior.preimage hc) hz
  have hp : Continuous (TotalSpace.proj : TotalSpace (Euclidean r) E → A.carrier) :=
    continuous_iff_continuousAt.mpr fun x => (B.projection_smooth x).1
  let U := Subtype.val '' (t.chart ⁻¹' interior C) ∪ TotalSpace.proj ⁻¹' Lᶜ
  have hu : IsOpen U := (t.open_disk.isOpenMap_subtype_val _
    (isOpen_interior.preimage t.chart.continuous)).union (hl.isClosed.isOpen_compl.preimage hp)
  have h0 (p : A.carrier) : (⟨p,0⟩ : TotalSpace (Euclidean r) E) ∈ U := by
    by_cases h : p ∈ L
    · have hd : (⟨p,0⟩ : TotalSpace (Euclidean r) E) ∈ disk g t.radius := by
        change g.form p 0 0 < t.radius p ^ 2
        rw [map_zero]
        exact pow_pos (t.positive p) _
      have he : t.chart ⟨⟨p,0⟩,hd⟩ = z p := Subtype.ext (t.zero p hd)
      exact Or.inl ⟨⟨⟨p,0⟩,hd⟩,show t.chart _ ∈ interior C by rw [he]; exact hsub h,rfl⟩
    exact Or.inr h
  obtain ⟨c,hs⟩ := localRadius B g U hu h0 a
  refine ⟨C,c^2,hC,fun _ hx => interior_subset (hCV hx),pow_pos hs.self_of_nhds.1 _,?_⟩
  filter_upwards [hs,mem_interior_iff_mem_nhds.mp ha] with p h hL
  intro v hv'
  rcases h.2 v hv' with ⟨⟨y,hy⟩,hm,he⟩|hn
  · change y = _ at he
    subst y
    exact ⟨hy,interior_subset hm⟩
  exact (hn hL).elim

private theorem box (D : Stratification S X ι) (hc : IsClosed X) (hw : IsWhitney D)
    (i : ι) (hA : A.carrier = (D.piece i).carrier) (a : A.carrier) :
    PuncturedBox D i A a t := by
  let : T2Space M := S.topologicalManifold.hausdorff
  obtain ⟨V,hv,hfin,hgood⟩ := nearStrata t D hw i hA a
  obtain ⟨C,ε,hC,hCV,hε,hs⟩ := uniformDisk t a hv
  obtain ⟨j,hj⟩ := B.covers a
  have hbase : IsOpen (B.baseSet j) := by
    rw [← B.trivialization_baseSet j]
    exact (B.trivialization j).open_baseSet
  obtain ⟨U,ho,ha,hk,hsub,hbox⟩ := smallBox A a (inter_mem (hbase.mem_nhds hj) hs)
  refine ⟨U,ε,ho,ha,hk,⟨j,fun _ hx => (hsub hx).1⟩,hbox,hε,
    fun z hz => ((hsub hz.1).2 z.snd hz.2).choose,?_⟩
  let f := fun y : t.domain => (t.pi y,t.rho y)
  let W := Subtype.val '' (f ⁻¹' (U ×ˢ Ioo 0 ε))
  let K := {y : t.domain | t.pi y ∈ closure U ∧ t.rho y ≤ ε}
  have hp : Continuous (TotalSpace.proj : TotalSpace (Euclidean r) E → A.carrier) :=
    continuous_iff_continuousAt.mpr fun x => (B.projection_smooth x).1
  have hf : Continuous f := (hp.prodMk (Tubular.continuousSquaredNorm B g)).comp
    (continuous_subtype_val.comp t.chart.symm.continuous)
  have hKC : K ⊆ C := by
    intro y hy
    have hm : t.chart (t.chart.symm y) ∈ C :=
      ((hsub hy.1).2 (t.chart.symm y).val.snd hy.2).choose_spec
    rwa [t.chart.apply_symm_apply] at hm
  have hK : IsCompact K := hC.of_isClosed_subset
    ((isClosed_closure.preimage hf.fst).inter (isClosed_le hf.snd continuous_const)) hKC
  have hW : IsOpen W := t.open_domain.isOpenMap_subtype_val _
    ((ho.prod isOpen_Ioo).preimage hf)
  have wk (y : t.domain) (hy : f y ∈ U ×ˢ Ioo 0 ε) : y ∈ K :=
    ⟨subset_closure hy.1,hy.2.2.le⟩
  have wv : W ⊆ V := by
    rintro _ ⟨y,hy,rfl⟩
    exact hCV y (hKC (wk y hy))
  refine ⟨hf,hK,restrictWhitney D hc hw hW (hfin.subset ?_),
    fun l b h hb => hgood l b h (hCV _ (hKC hb)),?_,?_⟩
  · rintro l ⟨x,hx,hl⟩
    exact ⟨x,wv hx,hl⟩
  · intro l b h hb
    rcases hgood l b h (wv hb) with rfl|hg
    · have hba : b.val ∈ A.carrier := hA.symm ▸ b.property
      have hz := ((STube.containsCenter t).2 ⟨b.val,hba⟩ h).2
      obtain ⟨y,hy,ey⟩ := hb
      have eq : y = ⟨b.val,h⟩ := Subtype.ext ey
      subst y
      exact (hy.2.1.ne hz.symm).elim
    exact hg.2
  intro L hl hL
  exact hK.of_isClosed_subset ((hc.preimage continuous_subtype_val).inter
    (hl.isClosed.preimage hf)) (fun y hy => wk y (hL hy.2))

theorem punctured : puncturedType.{u,v} := by
  intro n k M _ S X ι D hc hw i a
  obtain ⟨T,hT,hT'⟩ := exists_boundaryless_euclidean_smoothManifold (D.piece i).smooth
    (D.piece i).noBoundary
  have he : IsSmoothEmbedding T S Subtype.val :=
    smoothEmbedding_comp T (D.piece i).smooth S id Subtype.val
      (idEmb _ hT' hT) (D.piece i).embedded
  obtain ⟨E,ag,mod,top,B,g,⟨t⟩⟩ := ordinary D.noBoundary he
  refine ⟨T,hT,hT',intrinsicBoundary_euclidean T,he,E,ag,mod,top,B,g,t,?_⟩
  let A : Stratum S := ⟨(D.piece i).carrier,(D.piece i).nonempty,(D.piece i).locallyClosed,
    (D.piece i).dim,.euclidean,T,intrinsicBoundary_euclidean T,he⟩
  exact box (A := A) (B := B) (g := g) t D hc hw i rfl a

end
end JointTopology.Whitney
