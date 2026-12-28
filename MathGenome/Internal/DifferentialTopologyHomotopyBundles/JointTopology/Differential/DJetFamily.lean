import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DJetFamily
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DJetAtlas
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C1_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DFamily

namespace JointTopology.DJetFamily
open SmoothManifolds JetAtlas JetFamily DJetAtlas Filter Topology Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
universe u v
variable {m n q r : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : Manifold m a M} {T : Manifold n b N}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → SmoothMaps S T} {p : E}

theorem derivative_direction {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {J : E → V} (hd : DifferentiableAt ℝ J p) (L : V →L[ℝ] E) :
    HasFDerivAt (fun t => J (p + L t)) ((fderiv ℝ J p).comp L) 0 := by
  have hg : HasFDerivAt (fun t => p + L t) L 0 := L.hasFDerivAt.const_add p
  have h : HasFDerivAt J (fderiv ℝ J p) (p + L 0) := by simpa using hd.hasFDerivAt
  exact h.comp (f := fun t => p + L t) 0 hg

theorem zero_direction {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {J : E → V} (hd : DifferentiableAt ℝ J p) (L : V →L[ℝ] E)
    (eq : (fun t => J (p + L t)) =ᶠ[𝓝 0] fun _ => J p) :
    (fderiv ℝ J p).comp L = 0 :=
  (derivative_direction hd L).unique ((hasFDerivAt_const (J p) (0 : V) (𝕜 := ℝ)).congr_of_eventuallyEq eq)

theorem off_diagonal {x : M} {J : E → Vertical m n r}
    (hJ : Represents r F p x J) (hd : DifferentiableAt ℝ J p)
    (L : Vertical m n r →L[ℝ] E)
    (he : ∀ᶠ z : Vertical m n r × M in 𝓝 (0,x), (F (p + L z.1)).val z.2 = (F p).val z.2) :
    (fderiv ℝ J p).comp L = 0 := by
  obtain ⟨c,d,h⟩ := hJ
  let g := fun t => p + L t
  have ht : Tendsto g (𝓝 0) (𝓝 p) := by
    have ht : Tendsto g (𝓝 0) (𝓝 (g 0)) := (continuous_const.add L.continuous : Continuous g).tendsto 0
    rwa [show g 0 = p by simp [g]] at ht
  have eq : J ∘ g =ᶠ[𝓝 0] fun _ => J p := by
    have hi : ContinuousAt (fun t : Vertical m n r => (t,x)) 0 :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [ht.eventually h, hi.eventually he.eventually_nhds] with t ht' he'
    have eq : jetExtension r (F (g t)) x = jetExtension r (F p) x := by
      have hv : ContinuousAt (fun y : M => (t,y)) x := continuousAt_const.prodMk continuousAt_id
      exact congrArg (fun z => (⟨x,z⟩ : Jet S T r))
        (Jets.jet_eq_of_same_germ r ⟨_,(F (g t)).property x⟩ ⟨_,(F p).property x⟩ (hv.eventually he'))
    rw [eq] at ht'
    exact congrArg Prod.snd (coord_unique (c := c) (d := d) ht' h.self_of_nhds)
  have hh := zero_direction (V := Vertical m n r) (E := E) (p := p) (J := J) hd L
  exact hh eq

theorem sum_onto {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (D : Fin q → E →L[ℝ] V) (L : Fin q → V →L[ℝ] E)
    (hs : ∀ i, Function.Surjective ((D i).comp (L i)))
    (he : ∀ i j, j ≠ i → (D j).comp (L i) = 0) :
    Function.Surjective (ContinuousLinearMap.pi D) := by

  intro w
  choose v hv using fun i => hs i (w i)
  refine ⟨∑ i, L i (v i), ?_⟩
  funext j
  change D j (∑ i, L i (v i)) = w j
  rw [map_sum, Finset.sum_eq_single j]
  · exact hv j
  · intro i _ hij
    exact DFunLike.congr_fun (he i j hij.symm) (v i)
  · simp

theorem combine {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : Fin q → (E → V) → Prop) (B : Fin q → (V →L[ℝ] E) → Prop)
    (h : ∀ i, ∃ (J : E → V) (L : V →L[ℝ] E), A i J ∧ DifferentiableAt ℝ J p ∧
      Function.Surjective ((fderiv ℝ J p).comp L) ∧ B i L)
    (e : ∀ i j, j ≠ i → ∀ J L, A j J → DifferentiableAt ℝ J p → B i L →
      (fderiv ℝ J p).comp L = 0) :
    ∃ J : E → Fin q → V, (∀ i, A i (fun t => J t i)) ∧ DifferentiableAt ℝ J p ∧
      Function.Surjective (fderiv ℝ J p) := by
  choose J L hJ hd hs he using h
  refine ⟨fun t i => J i t,hJ,differentiableAt_pi.mpr hd,?_⟩
  rw [fderiv_pi hd]
  exact sum_onto _ L hs fun i j hij => e i j hij _ _ (hJ j) (hd j) (he i)

theorem blocks_onto {x : Fin q → M} (h : ∀ i, Block r F p x i) : Onto r F p x :=
  combine (V := Vertical m n r) (p := p) (fun i => Represents r F p (x i))
    (fun i L => ∀ j, j ≠ i → ∀ᶠ z : Vertical m n r × M in 𝓝 (0,x j),
      (F (p + L z.1)).val z.2 = (F p).val z.2) h
    (fun _i j hij _J L hJ hd he => off_diagonal hJ hd L (he j hij))

theorem full_of_relative (H : relativeType.{u,v}) : fullType.{u,v} := by
  intro m n q a b M N _ _ S T hS hT hq r f K hK hi
  obtain ⟨E,inst,ns,fd,F,R,U,hF,ho,hsub,h⟩ :=
    H hS hT hq r f ∅ isClosed_empty (K ×ˢ univ) (hK.prod isCompact_univ)
      (fun z hz => ⟨hi _ hz.1,notMem_empty _⟩)
  refine ⟨E,inst,ns,fd,F,R,⋂ i : Fin q, (fun x => (x,i)) ⁻¹' U,hF,
    isOpen_iInter_of_finite (fun i => ho.preimage (continuous_id.prodMk continuous_const)),
    fun x hx => mem_iInter.mpr fun i => hsub ⟨hx,mem_univ i⟩,?_⟩
  intro x hx
  have e (i : Fin q) := h (x,i) (mem_iInter.mp hx i)
  exact ⟨(e ⟨0,hq⟩).1,fun p hp => blocks_onto fun i => (e i).2.2 p hp⟩

/-- At the Taylor center all symmetric coordinates are independent, including order zero. -/
theorem pack_shift {x : Euclidean m} {g : Euclidean m → Euclidean n}
    (hg : Local g x) (v : Vertical m n r) :
    (pack r (g + polynomial (x,v)) x).2 = (pack r g x).2 + v := by
  obtain ⟨hp,hx,hd⟩ := polynomialLaw (m := m) (n := n) (r := r) (x,v)
  apply Prod.ext
  · exact congrArg (g x + ·) hx
  funext i
  change project m n _ (iteratedFDeriv ℝ (i.val+1) (g + polynomial (x,v)) x) =
    project m n _ (iteratedFDeriv ℝ (i.val+1) g x) + v.2 i
  have hle : ((i.val+1 : ℕ) : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) := by simp
  rw [iteratedFDeriv_add_apply (hg.atPoint.of_le hle) (hp.contDiffAt.of_le hle), hd i, map_add]
  exact congrArg (_ + ·) (Subtype.ext (project_eq (v.2 i).property))

omit [NormedSpace ℝ E] in
/-- Compactness gives a common parameter radius and a configuration neighborhood. -/
theorem uniform_ball {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {P : E → X → Prop} (h : ∀ x ∈ K, ∀ᶠ z : E × X in 𝓝 (0,x), P z.1 z.2)
    {R : ℝ} (hR : 0 < R) :
    ∃ (δ : ℝ) (U : Set X), 0 < δ ∧ δ ≤ R ∧ IsOpen U ∧ K ⊆ U ∧
      ∀ x ∈ U, ∀ t ∈ Metric.ball 0 δ, P t x := by
  let W : Set (E × X) := {z | P z.1 z.2}
  have sub : ({0} : Set E) ×ˢ K ⊆ interior W := by
    rintro ⟨p,x⟩ ⟨hp,hx⟩
    change p = 0 at hp
    subst p
    exact mem_interior_iff_mem_nhds.mpr (h x hx)
  obtain ⟨A,U,ha,hu,h0,hk,hw⟩ :=
    generalized_tube_lemma isCompact_singleton hK isOpen_interior sub
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp (ha.mem_nhds (h0 (mem_singleton 0)))
  exact ⟨min ε R,U,lt_min hε hR,min_le_right _ _,hu,hk,fun x hx t ht =>
    (interior_subset : interior W ⊆ W) (hw (show (t,x) ∈ A ×ˢ U from
      ⟨hb (Metric.ball_subset_ball (min_le_left _ _) ht),hx⟩))⟩

theorem family_coordinates (hS : IsBoundaryless S) (r : ℕ) {x : M}
    (hf : SmoothAt S T (fun t => (F t).val) p x)
    (c : Chart S) (d : Chart T) (hx : x ∈ c.val.source) (hy : (F p).val x ∈ d.val.source) :
    ∃ J : E × Euclidean m → Vertical m n r, Local J (p,(c.val x).val) ∧
      ∀ᶠ z : E × M in 𝓝 (p,x), HasJetCoordinates c.val d.val (jetExtension r (F z.1) z.2)
        ((c.val z.2).val,J (z.1,(c.val z.2).val)) := by
  obtain ⟨G,U,ho,hu,hs,eq⟩ := hf.2 c d hx hy
  refine ⟨fun z => (prolong r G z).2,⟨U,ho,hu,(smooth_prolong r ho hs).snd⟩,?_⟩
  have hc : ContinuousAt (fun y : E × M => (y.1,(c.val y.2).val)) (p,x) :=
    continuousAt_fst.prodMk (continuous_subtype_val.continuousAt.comp
      ((c.val.continuousAt hx).comp continuousAt_snd))
  filter_upwards [hc.eventually (ho.eventually_mem hu),
    continuousAt_snd.eventually (c.val.open_source.eventually_mem hx),
    hf.1.eventually (d.val.open_source.eventually_mem hy),
    eventually_eventually_nhds.mpr eq] with y h1 h2 h3 h4
  apply pack_graph hS c d (x := y.2) ⟨_,(F y.1).property y.2⟩ h2 h3
    (G := fun u => G (y.1,u))
  let I (u : Euclidean m) := (y.1,u)
  have hi : ContDiff ℝ (⊤ : ℕ∞) I := contDiff_const.prodMk contDiff_id
  have ht : Tendsto (fun z => (y.1,z)) (𝓝 y.2) (𝓝 y) :=
    (continuous_const.prodMk continuous_id).continuousAt
  exact ⟨I ⁻¹' U,ho.preimage hi.continuous,h1,hs.comp hi.contDiffOn (fun _ h => h),ht.eventually h4⟩

/-- Isolate the moving point in a source chart with image in one target chart. -/
theorem isolate (f : SmoothMaps S T) {C : Set M} (hC : IsClosed C)
    {x : Fin q → M} {i : Fin q} (hi : Function.Injective x) (hm : x i ∉ C) :
    ∃ (c : Chart S) (d : Chart T) (χ : M → ℝ),
      PartitionData.ScalarSmooth S.smoothStructure.val χ ∧
      IsCompact (tsupport χ) ∧ Disjoint (tsupport χ) C ∧
      (∀ j, j ≠ i → x j ∉ tsupport χ) ∧
      tsupport χ ⊆ c.val.source ∩ f.val ⁻¹' d.val.source ∧
      ∀ᶠ y in 𝓝 (x i), χ y = 1 := by
  let := S.topologicalManifold.hausdorff
  obtain ⟨⟨c,d⟩,hx,hy⟩ := base_cover S T (x i) (f.val (x i))
  let D := x '' ({i}ᶜ : Set (Fin q))
  have hD : IsClosed D := ((Set.toFinite _).image x).isClosed
  have hn : x i ∉ D := by
    rintro ⟨j,hj,e⟩
    exact hj (hi e)
  have hf : Continuous f.val := continuous_iff_continuousAt.mpr fun z => (f.property z).1
  have ho := (c.val.open_source.inter (d.val.open_source.preimage hf)).inter
    (hC.isOpen_compl.inter hD.isOpen_compl)
  obtain ⟨χ,hs,hk,hu,V,hV,hxV,he⟩ := Differential.fixedCutoff S {x i} _
    isCompact_singleton ho (singleton_subset_iff.mpr ⟨⟨hx,hy⟩,hm,hn⟩)
  exact ⟨c,d,fun y => (χ y).val,hs,hk,disjoint_left.mpr fun _ h => (hu h).2.1,
    fun j hj h => (hu h).2.2 ⟨j,hj,rfl⟩,fun _ h => (hu h).1,
    (hV.eventually_mem (hxV (mem_singleton _))).mono he⟩
section
variable {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem open_partial {J : E × X → V} {x : X} (hj : Local J (p,x)) (L : V →L[ℝ] E)
    (h : ((fderiv ℝ (fun t => J (t,x)) p).comp L).IsInvertible) :
    ∀ᶠ z : E × X in 𝓝 (p,x), DifferentiableAt ℝ (fun t => J (t,z.2)) z.1 ∧
      ((fderiv ℝ (fun t => J (t,z.2)) z.1).comp L).IsInvertible := by
  let I := ContinuousLinearMap.inl ℝ E X
  have e (z : E × X) (hz : Local J z) :
      HasFDerivAt (fun t => J (t,z.2)) ((fderiv ℝ J z).comp I) z.1 := by
    have hd := (hz.atPoint.differentiableAt (by simp)).hasFDerivAt
    have hi : HasFDerivAt (fun t => (t,z.2)) I z.1 :=
      (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
    exact hd.comp (f := fun t => (t,z.2)) z.1 hi
  rw [(e _ hj).fderiv] at h
  have hc : ContinuousAt (fun z => ((fderiv ℝ J z).comp I).comp L) (p,x) :=
    ((hj.atPoint.continuousAt_fderiv (by simp)).clm_comp continuousAt_const).clm_comp continuousAt_const
  filter_upwards [hj.eventually,hc.eventually h.eventually_nhds] with z hz hv
  exact ⟨(e z hz).differentiableAt,by rw [(e z hz).fderiv]; exact hv⟩
end

theorem comp_zero {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : E → V} (L : V →L[ℝ] E) (hg : DifferentiableAt ℝ g 0) :
    fderiv ℝ (g ∘ L) 0 = (fderiv ℝ g 0).comp L := by
  have hd : DifferentiableAt ℝ g (L 0) := by rwa [map_zero]
  rw [fderiv_comp _ hd L.differentiableAt, map_zero,L.fderiv]

/-- Test the parameter derivative along a single linear block at the origin. -/
def Axis (r : ℕ) (F : E → SmoothMaps S T) (x : M) (L : Vertical m n r →L[ℝ] E) :=
  ∃ J : Vertical m n r → Vertical m n r, Represents r (fun t => F (L t)) 0 x J ∧
    DifferentiableAt ℝ J 0 ∧ (fderiv ℝ J 0).IsInvertible

def Rank (r : ℕ) (F : E → SmoothMaps S T) (p : E) (x : M) (L : Vertical m n r →L[ℝ] E) :=
  ∃ J : E → Vertical m n r, Represents r F p x J ∧ DifferentiableAt ℝ J p ∧
    ((fderiv ℝ J p).comp L).IsInvertible

theorem axis_iff {x : M} {L : Vertical m n r →L[ℝ] E}
    (hS : IsBoundaryless S) (hf : SmoothAt S T (fun t => (F t).val) 0 x) :
    Axis r F x L ↔ Rank r F 0 x L := by
  have ht : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
  constructor
  · rintro ⟨J,⟨c,d,h⟩,_,hv⟩
    have hh := h.self_of_nhds
    dsimp only at hh
    rw [map_zero] at hh
    obtain ⟨G,hG,he⟩ := family_coordinates (F := F) hS r hf c d hh.2.2.1 hh.2.2.2.1
    let g := fun t => G (t,(c.val x).val)
    have hg : DifferentiableAt ℝ g 0 :=
      (hG.atPoint.differentiableAt (by simp)).comp (f := fun t => (t,(c.val x).val)) _
        (differentiableAt_id.prodMk (differentiableAt_const _))
    have hi : ContinuousAt (fun t : E => (t,x)) 0 := continuousAt_id.prodMk continuousAt_const
    have rep := hi.eventually he
    refine ⟨g,⟨c,d,rep⟩,hg,?_⟩
    have eq : J =ᶠ[𝓝 0] g ∘ L := by
      filter_upwards [h,ht.eventually rep] with t h1 h2
      exact congrArg Prod.snd (coord_unique (c := c) (d := d) h1 h2)
    have hc := comp_zero (V := Vertical m n r) (g := g) L hg
    rw [eq.fderiv_eq, hc] at hv
    exact hv
  · rintro ⟨J,⟨c,d,h⟩,hd,hv⟩
    have hd' : DifferentiableAt ℝ J (L 0) := by rwa [map_zero]
    refine ⟨J ∘ L,⟨c,d,ht.eventually h⟩,?_,?_⟩
    · exact DifferentiableAt.comp (f := ⇑L) (g := J) 0 hd' (ContinuousLinearMap.differentiableAt (𝕜 := ℝ) (E := Vertical m n r) (F := E) L)
    rw [comp_zero (V := Vertical m n r) (g := J) L hd]
    exact hv

theorem rank_near {x : M} {L : Vertical m n r →L[ℝ] E}
    (hS : IsBoundaryless S) (hf : SmoothAt S T (fun t => (F t).val) p x)
    (h : Rank r F p x L) :
    ∀ᶠ z : E × M in 𝓝 (p,x), Rank r F z.1 z.2 L := by
  obtain ⟨J,⟨c,d,h⟩,_,hv⟩ := h
  have hx : x ∈ c.val.source := h.self_of_nhds.2.2.1
  obtain ⟨G,hG,he⟩ := family_coordinates (F := F) hS r hf c d hx h.self_of_nhds.2.2.2.1
  have hi : ContinuousAt (fun t : E => (t,x)) p := continuousAt_id.prodMk continuousAt_const
  have eq : J =ᶠ[𝓝 p] (fun t => G (t,(c.val x).val)) := by
    filter_upwards [h,hi.eventually he] with t h1 h2
    exact congrArg Prod.snd (coord_unique (c := c) (d := d) h1 h2)
  rw [eq.fderiv_eq] at hv
  have hc : ContinuousAt (fun y : E × M => (y.1,(c.val y.2).val)) (p,x) :=
    continuousAt_fst.prodMk (continuous_subtype_val.continuousAt.comp
      ((c.val.continuousAt hx).comp continuousAt_snd))
  have ho := open_partial (V := Vertical m n r) hG L hv
  filter_upwards [hc.eventually ho,he.eventually_nhds] with z hz he'
  have hi' : ContinuousAt (fun t : E => (t,z.2)) z.1 := continuousAt_id.prodMk continuousAt_const
  exact ⟨_,⟨c,d,hi'.eventually he'⟩,hz⟩

/-- Varying this block fixes the family near the indicated source point. -/
def Free (r : ℕ) (F : E → SmoothMaps S T) (L : Vertical m n r →L[ℝ] E) (x : M) :=
  ∀ᶠ z : E × Vertical m n r × M in 𝓝 (0,0,x),
    (F (z.1 + L z.2.1)).val z.2.2 = (F z.1).val z.2.2

def Active (r : ℕ) (F : E → SmoothMaps S T) (x : Fin q → M) (i : Fin q) :=
  ∃ L : Vertical m n r →L[ℝ] E, Axis r F (x i) L ∧ ∀ j, j ≠ i → Free r F L (x j)

theorem block_near {x : Fin q → M} {i : Fin q} (hS : IsBoundaryless S)
    (hf : SmoothAt S T (fun t => (F t).val) 0 (x i)) (h : Active r F x i) :
    ∀ᶠ z : E × (Fin q → M) in 𝓝 (0,x), Block r F z.1 z.2 i := by
  obtain ⟨L,ha,he⟩ := h
  have hi (j : Fin q) : ContinuousAt (fun z : E × (Fin q → M) => (z.1,z.2 j)) (0,x) :=
    continuousAt_fst.prodMk ((continuous_apply _).continuousAt.comp continuousAt_snd)
  have hn := (hi i).eventually (rank_near hS hf ((axis_iff hS hf).mp ha))
  have ho : ∀ᶠ z : E × (Fin q → M) in 𝓝 (0,x), ∀ j, j ≠ i →
      ∀ᶠ t : Vertical m n r × M in 𝓝 (0,z.2 j), (F (z.1 + L t.1)).val t.2 = (F z.1).val t.2 := by
    apply eventually_all.mpr
    intro j
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ h => False.elim (h hj)
    have hc : ContinuousAt (fun z : E × (Fin q → M) => (z.1,(0 : Vertical m n r),z.2 j)) (0,x) :=
      continuousAt_fst.prodMk (continuousAt_const.prodMk
        ((continuous_apply _).continuousAt.comp continuousAt_snd))
    filter_upwards [hc.eventually (eventually_eventually_nhds.mpr (he j hj))] with z hz
    intro _
    have h' : ContinuousAt (fun t : Vertical m n r × M => (z.1,t)) (0,z.2 j) :=
      continuousAt_const.prodMk continuousAt_id
    exact h'.eventually hz
  filter_upwards [hn,ho] with z hz ho'
  obtain ⟨J,hJ,hd,e,eq⟩ := hz
  exact ⟨J,L,hJ,hd,by rw [← eq]; exact e.surjective,ho'⟩

abbrev Marked (M : Type u) (q : ℕ) := (Fin q → M) × Fin q

def Covers (r : ℕ) (f : SmoothMaps S T) (C : Set M) (A : Set (Marked M q)) :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
    (F : E → SmoothMaps S T) (R : ℝ), Through f C F R ∧ ∀ z ∈ A, Active r F z.1 z.2

theorem empty_cover (r : ℕ) (f : SmoothMaps S T) (C : Set M) :
    Covers r f C (∅ : Set (Marked M q)) := by
  refine ⟨ℝ,inferInstance,inferInstance,inferInstance,fun _ => f,1,
    ⟨one_pos,rfl,?_,∅,isCompact_empty,by simp,fun _ _ _ _ => rfl⟩,
    fun _ h => (notMem_empty _ h).elim⟩
  intro p _ x
  refine ⟨(f.property x).1.comp continuousAt_snd,?_⟩
  intro c d hx hy
  obtain ⟨G,U,ho,hu,hs,he⟩ := extension (S := S) (T := T) ⟨_,f.property x⟩ c d hx hy
  exact ⟨G ∘ Prod.snd,Prod.snd ⁻¹' U,ho.preimage continuous_snd,hu,
    hs.comp contDiff_snd.contDiffOn (mapsTo_preimage _ _),he.comp_tendsto (continuousAt_snd (p := (p,x)))⟩

theorem cover_finite {r : ℕ} {f : SmoothMaps S T} {C : Set M} {K : Set (Marked M q)}
    (hK : IsCompact K)
    (add : ∀ z ∈ K, ∃ U ∈ 𝓝 z, ∀ A, Covers r f C A → Covers r f C (U ∪ A)) :
    Covers r f C K := by
  classical
  choose U hu ha using add
  obtain ⟨t,ht⟩ := hK.elim_nhds_subcover_nhdsSet' U hu
  have cov : Covers r f C (⋃ z ∈ t, U z.val z.property) := by
    clear ht
    induction t using Finset.induction_on with
    | empty => simpa using (empty_cover (q := q) r f C)
    | @insert z t _ ih =>
      rw [Finset.set_biUnion_insert]
      exact ha _ z.property _ ih
  obtain ⟨E,g,norm,fd,F,R,hF,h⟩ := cov
  exact ⟨E,g,norm,fd,F,R,hF,fun z hz => h _ (subset_of_mem_nhdsSet ht hz)⟩

theorem relative_of_cover (hS : IsBoundaryless S) {r : ℕ} {f : SmoothMaps S T} {C : Set M}
    (hC : IsClosed C) {K : Set (Marked M q)} (hK : IsCompact K)
    (hi : ∀ z ∈ K, Function.Injective z.1 ∧ z.1 z.2 ∉ C)
    (cov : Covers r f C K) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
      (F : E → SmoothMaps S T) (R : ℝ) (U : Set (Marked M q)),
      Through f C F R ∧ IsOpen U ∧ K ⊆ U ∧
      ∀ z ∈ U, Function.Injective z.1 ∧ z.1 z.2 ∉ C ∧ ∀ p ∈ Metric.ball 0 R, Block r F p z.1 z.2 := by
  let := S.topologicalManifold.hausdorff
  obtain ⟨E,g,norm,fd,F,R,⟨hR,h0,hs,B,hB,hD,hb⟩,h⟩ := cov
  let P (p : E) (z : Marked M q) := Function.Injective z.1 ∧ z.1 z.2 ∉ C ∧ Block r F p z.1 z.2
  have near (z) (hz : z ∈ K) : ∀ᶠ t : E × Marked M q in 𝓝 (0,z), P t.1 t.2 := by
    have hc : Continuous (fun t : E × Marked M q => (t.1,t.2.1)) :=
      continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    have ht : Continuous (fun t : E × Marked M q => t.2.2) := continuous_snd.comp continuous_snd
    have hu : Continuous (fun t : E × Marked M q => t.2.1) := continuous_fst.comp continuous_snd
    have hn := block_near hS (hs 0 (Metric.mem_ball_self hR) _) (h z hz)
    have inj : IsOpen {x : Fin q → M | Function.Injective x} := open_tuples (M := M) continuous_id q
    filter_upwards [hc.continuousAt.eventually hn,
      ht.continuousAt.eventually ((isOpen_discrete ({z.2} : Set (Fin q))).eventually_mem (mem_singleton _)),
      hu.continuousAt.eventually (inj.eventually_mem (hi z hz).1),
      ((continuous_apply z.2).comp hu).continuousAt.eventually
        (hC.isOpen_compl.eventually_mem (hi z hz).2)] with t ht' he h1 h2
    change t.2.2 = z.2 at he
    unfold P
    rw [he]
    exact ⟨h1,h2,ht'⟩
  obtain ⟨δ,U,hδ,hle,ho,hsub,hu⟩ := uniform_ball (P := P) hK near hR
  have sub := Metric.ball_subset_ball (x := (0 : E)) hle
  refine ⟨E,g,norm,fd,F,δ,U,⟨hδ,h0,fun p hp => hs p (sub hp),B,hB,hD,
    fun p hp => hb p (sub hp)⟩,ho,hsub,?_⟩
  intro z hz
  have hv := hu z hz 0 (Metric.mem_ball_self hδ)
  exact ⟨hv.1,hv.2.1,fun p hp => (hu z hz p hp).2.2⟩

variable {H : E → M → N} {x : M}

theorem smooth_one (c : Chart S) (d : Chart T) (hx : x ∈ c.val.source)
    (hy : H p x ∈ d.val.source) (hc : ContinuousAt (fun z : E × M => H z.1 z.2) (p,x))
    {G : E × Euclidean m → Euclidean n} (hg : Local G (p,(c.val x).val))
    (he : ∀ᶠ z : E × M in 𝓝 (p,x), G (z.1,(c.val z.2).val) = (d.val (H z.1 z.2)).val) :
    SmoothAt S T H p x := by
  refine ⟨hc,?_⟩
  intro a b ha hb
  obtain ⟨A,hA⟩ := transition a c ha hx
  obtain ⟨B,hB⟩ := transition d b hy hb
  obtain ⟨⟨U,ho,hu,hs⟩,ea⟩ := unpack hA
  obtain ⟨hB,eb⟩ := unpack hB
  let I := fun z : E × Euclidean m => (z.1,A z.2)
  have hi : Local I (p,(a.val x).val) :=
    ⟨Prod.snd ⁻¹' U,ho.preimage continuous_snd,hu,contDiffOn_fst.prodMk
      (hs.comp contDiff_snd.contDiffOn (mapsTo_preimage _ _))⟩
  have e : I (p,(a.val x).val) = (p,(c.val x).val) := Prod.ext rfl ea.eq_of_nhds
  have g := Local.compose (g := G) (by rwa [e]) hi
  have e' : (G ∘ I) (p,(a.val x).val) = (d.val (H p x)).val := by
    rw [Function.comp_apply,e]; exact he.self_of_nhds
  obtain ⟨V,hv,hw,ht⟩ := Local.compose (g := B) (by rw [e']; exact hB) g
  refine ⟨_,V,hv,hw,ht,?_⟩
  filter_upwards [ea.comp_tendsto (continuousAt_snd (p := (p,x))),he,eb.comp_tendsto hc]
    with z h1 h2 h3
  exact (congrArg B ((congrArg (fun u => G (z.1,u)) h1).trans h2)).trans h3

theorem smooth_near (c : Chart S) (d : Chart T) (hx : x ∈ c.val.source)
    {G : E × Euclidean m → Euclidean n} (hg : Local G (p,(c.val x).val))
    (he : ∀ᶠ z : E × M in 𝓝 (p,x), H z.1 z.2 ∈ d.val.source ∧
      G (z.1,(c.val z.2).val) = (d.val (H z.1 z.2)).val) :
    ∀ᶠ z : E × M in 𝓝 (p,x), SmoothAt S T H z.1 z.2 := by
  have hi : ContinuousAt (fun z : E × M => (z.1,(c.val z.2).val)) (p,x) :=
    continuousAt_fst.prodMk (continuous_subtype_val.continuousAt.comp
      ((c.val.continuousAt hx).comp continuousAt_snd))
  filter_upwards [he.eventually_nhds,hi.eventually hg.eventually,
    continuousAt_snd.eventually (c.val.open_source.eventually_mem hx)] with z hz hG h1
  apply smooth_one c d h1 hz.self_of_nhds.1 _ hG (hz.mono fun _ h => h.2)
  have hi' : ContinuousAt (fun t : E × M => (t.1,(c.val t.2).val)) z :=
    continuousAt_fst.prodMk (continuous_subtype_val.continuousAt.comp
      ((c.val.continuousAt h1).comp continuousAt_snd))
  have h2 : ContinuousAt (fun t : E × M => (d.val (H t.1 t.2)).val) z :=
    (hG.atPoint.continuousAt.comp (f := fun t : E × M => (t.1,(c.val t.2).val)) hi').congr (hz.mono fun _ h => h.2)
  have h3 : ContinuousAt (fun t : E × M => d.val (H t.1 t.2)) z :=
    Topology.IsInducing.subtypeVal.continuousAt_iff.mpr h2
  apply ((d.val.continuousAt_symm (d.val.map_source hz.self_of_nhds.1)).comp (f := fun t : E × M => d.val (H t.1 t.2)) h3).congr
  exact hz.mono fun _ h => d.val.left_inv h.1

open scoped Classical in
def shift (c : Chart S) (d : Chart T) (χ : M → ℝ) (u : Euclidean m)
    (v : Vertical m n r) (y : M) (w : N) : N :=
  let z := (d.val w).val + χ y • polynomial (u,v) (c.val y).val
  if w ∈ d.val.source then
    if h : z ∈ modelSet n b then d.val.symm ⟨z,h⟩ else w
  else w

variable (c : Chart S) (d : Chart T) (χ : M → ℝ) (u : Euclidean m)

theorem shift_eq (v : Vertical m n r) (y : M) (w : N) (h : χ y = 0 ∨ v = 0) :
    shift c d χ u v y w = w := by
  have hz : χ y • polynomial (u,v) (c.val y).val = 0 := by
    rcases h with h|rfl
    · rw [h,zero_smul]
    · simp [polynomial]
  by_cases hw : w ∈ d.val.source
  · simp [shift,hz,hw,(d.val w).property,d.val.left_inv hw]
  · simp [shift,hw]

theorem shift_coord (hT : IsBoundaryless T) {w : N} (hw : w ∈ d.val.source)
    {y : M} (hy : y ∈ c.val.source) (hχ : ContinuousAt χ y) :
    ∀ᶠ z : Vertical m n r × M × N in 𝓝 (0,y,w),
      shift c d χ u z.1 z.2.1 z.2.2 ∈ d.val.source ∧
      (d.val (shift c d χ u z.1 z.2.1 z.2.2)).val =
      (d.val z.2.2).val + χ z.2.1 • polynomial (u,z.1) (c.val z.2.1).val := by
  let g := fun z : Vertical m n r × M × N =>
    (d.val z.2.2).val + χ z.2.1 • polynomial (u,z.1) (c.val z.2.1).val
  have hc : ContinuousAt g (0,y,w) := by
    have a : ContinuousAt (fun y => (c.val y).val) y := continuous_subtype_val.continuousAt.comp (c.val.continuousAt hy)
    have bw : ContinuousAt (fun w => (d.val w).val) w := continuous_subtype_val.continuousAt.comp (d.val.continuousAt hw)
    have h1 : ContinuousAt (fun t : Vertical m n r × M × N => t.2.1) (0,y,w) :=
      continuousAt_fst.comp continuousAt_snd
    have h2 : ContinuousAt (fun t : Vertical m n r × M × N => t.2.2) (0,y,w) :=
      continuousAt_snd.comp continuousAt_snd
    have hc1 := a.comp (f := fun t : Vertical m n r × M × N => t.2.1) h1
    have hv : ContinuousAt (fun t : Vertical m n r × M × N => ((u,t.1),(c.val t.2.1).val)) (0,y,w) :=
      (continuousAt_const.prodMk continuousAt_fst).prodMk hc1
    have hp := (smooth_poly (m := m) (n := n) (r := r)).continuous.continuousAt
      (x := ((u,(0 : Vertical m n r)),(c.val y).val))
    exact (bw.comp (f := fun t : Vertical m n r × M × N => t.2.2) h2).add
      ((hχ.comp (f := fun t : Vertical m n r × M × N => t.2.1) h1).smul
        (hp.comp (f := fun t : Vertical m n r × M × N => ((u,t.1),(c.val t.2.1).val)) hv))
  have e : g (0,y,w) = (d.val w).val := by simp [g,polynomial]
  have H : ∀ᶠ z in 𝓝 (d.val w).val, z ∈ Subtype.val '' d.val.target := by
    rw [← coord_nhds hT d hw,eventually_map]
    filter_upwards [d.val.open_source.mem_nhds hw] with t ht using ⟨_,d.val.map_source ht,rfl⟩
  rw [← e] at H
  filter_upwards [hc.eventually H, (continuousAt_snd.comp continuousAt_snd).eventually
    (d.val.open_source.eventually_mem hw)] with z hz hw'
  obtain ⟨t,ht,eq⟩ := hz
  have hh : g z ∈ modelSet n b := eq ▸ t.property
  have he : shift c d χ u z.1 z.2.1 z.2.2 = d.val.symm t := by
    unfold shift
    dsimp only
    change z.2.2 ∈ d.val.source at hw'
    unfold g at hh
    rw [ite_eq_left hw',dite_eq_left hh]
    exact congrArg d.val.symm (Subtype.ext eq.symm)
  rw [he,d.val.right_inv ht]
  exact ⟨d.val.map_target ht,eq⟩

/-- Shift on the source support only. Compactness and continuity keep values
in the target chart for small parameters, so a target cutoff is unnecessary. -/
def shifted (F : E → SmoothMaps S T) (p : E × Vertical m n r) (x : M) :=
  shift c d χ u p.2 x ((F p.1).val x)

theorem shifted_near (hT : IsBoundaryless T) (hf : SmoothAt S T (fun t => (F t).val) 0 x)
    (hs : PartitionData.ScalarSmooth S.smoothStructure.val χ)
    (hx : x ∈ c.val.source) (hy : (F 0).val x ∈ d.val.source) :
    ∀ᶠ z : (E × Vertical m n r) × M in 𝓝 (0,x),
      SmoothAt S T (shifted c d χ u F) z.1 z.2 := by
  obtain ⟨G,U,ho,hu,hG,eG⟩ := hf.2 c d hx hy
  obtain ⟨A,ha,hm,W,hw,ew⟩ := (hs x).2 c.val c.property hx
  have hχ : ContinuousAt χ x := (continuous_apply (0 : Fin 1)).continuousAt.comp (hs x).1
  let I := fun z : (E × Vertical m n r) × Euclidean m => (z.1.1,z.2)
  let P := fun z : (E × Vertical m n r) × Euclidean m => ((u,z.1.2),z.2)
  let D := I ⁻¹' U ∩ Prod.snd ⁻¹' A
  have hi : ContDiff ℝ (⊤ : ℕ∞) I := (contDiff_fst.fst).prodMk contDiff_snd
  have hp : ContDiff ℝ (⊤ : ℕ∞) P := (contDiff_const.prodMk contDiff_fst.snd).prodMk contDiff_snd
  let J := fun z : (E × Vertical m n r) × Euclidean m =>
    G (I z) + W z.2 0 • polynomial (u,z.1.2) z.2
  have hj : Local J (0,(c.val x).val) := by
    refine ⟨D,(ho.preimage hi.continuous).inter (ha.preimage continuous_snd),⟨hu,hm⟩,?_⟩
    have hw' : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => W z.2 0) D :=
      (contDiffOn_pi.mp (hw.comp contDiff_snd.contDiffOn (s := D) (fun _ h => h.2))) 0
    exact (hG.comp hi.contDiffOn (fun _ h => h.1)).add (hw'.smul
      (((smooth_poly (m := m) (n := n) (r := r)).comp hp).contDiffOn))
  apply smooth_near c d hx hj
  have ht : Tendsto (fun z : (E × Vertical m n r) × M => (z.1.1,z.2)) (𝓝 (0,x)) (𝓝 (0,x)) :=
    (continuous_fst.fst.prodMk continuous_snd).continuousAt
  have ht' : Tendsto (fun z : (E × Vertical m n r) × M => (z.1.2,z.2,(F z.1.1).val z.2))
      (𝓝 (0,x)) (𝓝 (0,x,(F 0).val x)) :=
    (continuous_fst.snd.continuousAt.prodMk (continuousAt_snd.prodMk (Tendsto.comp hf.1 ht)))
  filter_upwards [ht.eventually eG,ew.comp_tendsto (continuousAt_snd (p := ((0 : E × Vertical m n r),x))),
    ht'.eventually (shift_coord c d χ u hT hy hx hχ)] with z h1 h2 h3
  refine ⟨h3.1,Eq.trans ?_ h3.2.symm⟩
  exact congrArg₂ (· + ·) h1 (congrArg (fun a => a (0 : Fin 1) • polynomial (u,z.1.2) (c.val z.2).val) h2)

theorem slice_smooth (hs : ∀ x, SmoothAt S T H p x) : IsSmooth S T (H p) := by
  intro x
  have ht : ContinuousAt (fun y : M => (p,y)) x := continuousAt_const.prodMk continuousAt_id
  refine ⟨(hs x).1.comp (f := fun y : M => (p,y)) ht,?_⟩
  intro c hc d hd hx hy
  obtain ⟨G,U,ho,hu,hG,he⟩ := (hs x).2 ⟨_,hc⟩ ⟨_,hd⟩ hx hy
  exact ⟨(fun t => (p,t)) ⁻¹' U,ho.preimage (continuous_const.prodMk continuous_id),hu,
    fun t => G (p,t),hG.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (mapsTo_preimage _ _),ht.eventually he⟩

theorem smooth_congr {H' : E → M → N} (hs : SmoothAt S T H p x)
    (he : ∀ᶠ z : E × M in 𝓝 (p,x), H z.1 z.2 = H' z.1 z.2) :
    SmoothAt S T H' p x := by
  refine ⟨hs.1.congr he,?_⟩
  intro c d hx hy
  obtain ⟨G,U,ho,hu,hG,h⟩ := hs.2 c d hx ((show H p x = H' p x from he.self_of_nhds).symm ▸ hy)
  refine ⟨G,U,ho,hu,hG,?_⟩
  filter_upwards [he,h] with z e hz using hz.trans (congrArg (fun y => (d.val y).val) e)

theorem package_family {f : SmoothMaps S T} {C B : Set M} (hB : IsCompact B) (hd : Disjoint B C)
    (h0 : H 0 = f.val) (hs : ∀ x ∈ B, ∀ᶠ z : E × M in 𝓝 (0,x), SmoothAt S T H z.1 z.2)
    (ho : ∀ᶠ t in 𝓝 0, ∀ x ∉ B, H t x = f.val x) :
    ∃ (G : E → SmoothMaps S T) (δ : ℝ), Through f C G δ ∧ ∀ᶠ t in 𝓝 0, (G t).val = H t := by
  classical
  let := S.topologicalManifold.hausdorff
  obtain ⟨R,hR,hr⟩ := Metric.mem_nhds_iff.mp ho
  obtain ⟨δ,U,hδ,hle,_,hsub,h⟩ := uniform_ball (P := SmoothAt S T H) hB hs hR
  have hb (p) (hp : p ∈ Metric.ball (0 : E) δ) : ∀ x ∉ B, H p x = f.val x :=
    hr (Metric.ball_subset_ball hle hp)
  have smooth (p) (hp : p ∈ Metric.ball (0 : E) δ) (x) : SmoothAt S T H p x := by
    by_cases hx : x ∈ B
    · exact h x (hsub hx) p hp
    have hc : SmoothAt S T (fun _ : E => f.val) p x := by
      refine ⟨(f.property x).1.comp continuousAt_snd,?_⟩
      intro c d hx hy
      obtain ⟨G,U,ho,hu,hs,he⟩ := extension (S := S) (T := T) ⟨_,f.property x⟩ c d hx hy
      exact ⟨G ∘ Prod.snd,Prod.snd ⁻¹' U,ho.preimage continuous_snd,hu,
        hs.comp contDiff_snd.contDiffOn (mapsTo_preimage _ _),he.comp_tendsto (continuousAt_snd (p := (p,x)))⟩
    apply smooth_congr hc
    filter_upwards [continuousAt_fst.eventually (Metric.isOpen_ball.eventually_mem hp),
      continuousAt_snd.eventually (hB.isClosed.isOpen_compl.eventually_mem hx)] with z h1 h2
    exact (hb z.1 h1 z.2 h2).symm
  let G := fun p => if hp : p ∈ Metric.ball (0 : E) δ then
    (⟨H p,slice_smooth (smooth p hp)⟩ : SmoothMaps S T) else f
  have e (p) (hp : p ∈ Metric.ball (0 : E) δ) : (G p).val = H p := by simp only [G,dite_eq_left hp]
  refine ⟨G,δ,⟨hδ,Subtype.ext ((e 0 (Metric.mem_ball_self hδ)).trans h0),?_,B,hB,hd,?_⟩,
    (Metric.isOpen_ball.eventually_mem (Metric.mem_ball_self hδ)).mono e⟩
  · intro p hp x
    apply smooth_congr (smooth p hp x)
    filter_upwards [continuousAt_fst.eventually (Metric.isOpen_ball.eventually_mem hp)] with z hz
    exact congrFun (e z.1 hz).symm z.2
  · intro p hp
    rw [e p hp]
    exact hb p hp

variable {f : SmoothMaps S T} {C : Set M} {R : ℝ}

theorem add_shift (r : ℕ) (hT : IsBoundaryless T) (hf : Through f C F R)
    (hs : PartitionData.ScalarSmooth S.smoothStructure.val χ)
    (hk : IsCompact (tsupport χ)) (hd : Disjoint (tsupport χ) C)
    (hu : tsupport χ ⊆ c.val.source ∩ f.val ⁻¹' d.val.source) :
    ∃ (G : E × Vertical m n r → SmoothMaps S T) (δ : ℝ), Through f C G δ ∧
      ∀ᶠ t in 𝓝 0, (G t).val = shifted c d χ u F t := by
  let := S.topologicalManifold.hausdorff
  obtain ⟨hR,h0,hF,B,hB,hD,hb⟩ := hf
  apply package_family (hk.union hB) (disjoint_union_left.mpr ⟨hd,hD⟩)
  · funext x
    exact (shift_eq _ _ _ _ _ _ _ (Or.inr rfl)).trans (congrArg (fun g : SmoothMaps S T => g.val x) h0)
  · intro x _
    by_cases hx : x ∈ tsupport χ
    · exact shifted_near c d χ u hT (hF 0 (Metric.mem_ball_self hR) x) hs (hu hx).1
        (by rw [h0]; exact (hu hx).2)
    have hn : ∀ᶠ y in 𝓝 x, y ∉ tsupport χ :=
      (isClosed_tsupport χ).isOpen_compl.eventually_mem hx
    filter_upwards [continuousAt_snd.eventually hn,
      (continuous_fst.fst.continuousAt).eventually (Metric.ball_mem_nhds (0 : E) hR)] with z hz hp
    have h : SmoothAt S T (fun t : E × Vertical m n r => (F t.1).val) z.1 z.2 := by
      have ht : ContinuousAt (fun y : (E × Vertical m n r) × M => (y.1.1,y.2)) z :=
        (continuous_fst.fst.prodMk continuous_snd).continuousAt
      have hh := hF z.1.1 hp z.2
      refine ⟨Tendsto.comp hh.1 ht,?_⟩
      intro a b ha hb
      obtain ⟨J,U,ho,hm,hj,he⟩ := hh.2 a b ha hb
      let I := fun y : (E × Vertical m n r) × Euclidean m => (y.1.1,y.2)
      have hi : ContDiff ℝ (⊤ : ℕ∞) I := contDiff_fst.fst.prodMk contDiff_snd
      exact ⟨J ∘ I,I ⁻¹' U,ho.preimage hi.continuous,hm,
        hj.comp hi.contDiffOn (mapsTo_preimage _ _),ht.eventually he⟩
    apply smooth_congr h
    filter_upwards [continuousAt_snd.eventually ((isClosed_tsupport χ).isOpen_compl.eventually_mem hz)]
      with t ht
    exact (shift_eq c d χ u t.1.2 t.2 _ (Or.inl (image_eq_zero_of_notMem_tsupport ht))).symm
  · filter_upwards [continuousAt_fst.eventually (Metric.ball_mem_nhds (0 : E) hR)] with t ht
    intro x hx
    exact (shift_eq c d χ u t.2 x _ (Or.inl (image_eq_zero_of_notMem_tsupport
      (fun hh => hx (Or.inl hh))))).trans (hb t.1 ht x fun hh => hx (Or.inr hh))

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {G : E × Vertical m n r → SmoothMaps S T}

theorem axis_transport {G' : E' → SmoothMaps S T}
    {L : Vertical m n r →L[ℝ] E} {L' : Vertical m n r →L[ℝ] E'}
    (h : Axis r F x L) (e : ∀ᶠ t in 𝓝 0, F (L t) = G' (L' t)) :
    Axis r G' x L' := by
  obtain ⟨J,⟨a,b,ha⟩,hd,hv⟩ := h
  refine ⟨J,⟨a,b,?_⟩,hd,hv⟩
  filter_upwards [ha,e] with t ht he
  rw [← he]
  exact ht

theorem add_axis_tendsto {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (L : V →L[ℝ] E)
    (y : M) : Tendsto (fun z : E × V × M => z.1 + L z.2.1) (𝓝 (0,0,y)) (𝓝 0) := by
  have hc : Continuous (fun z : E × V × M => z.1 + L z.2.1) :=
    continuous_fst.add (L.continuous.comp continuous_snd.fst)
  simpa using hc.tendsto (0,0,y)

theorem active_old (e : ∀ᶠ t in 𝓝 0, (G t).val = shifted c d χ u F t)
    {y : Fin q → M} {i : Fin q} (h : Active r F y i) : Active r G y i := by
  obtain ⟨L,ha,he⟩ := h
  let I := ContinuousLinearMap.inl ℝ E (Vertical m n r)
  refine ⟨I.comp L,axis_transport ha ?_,?_⟩
  · have ht : Tendsto (I.comp L) (𝓝 0) (𝓝 0) := by simpa using (I.comp L).continuous.tendsto 0
    filter_upwards [ht.eventually e] with t ht'
    apply Subtype.ext
    rw [ht']
    funext x
    exact (shift_eq c d χ u 0 x _ (Or.inr rfl) (r := r)).symm
  intro j hj
  let Z := (E × Vertical m n r) × Vertical m n r × M
  have ht : Tendsto (fun z : Z => (z.1.1,z.2)) (𝓝 (0,0,y j)) (𝓝 (0,0,y j)) :=
    (continuous_fst.fst.prodMk continuous_snd).continuousAt
  have hc := add_axis_tendsto (V := Vertical m n r) (E := E × Vertical m n r) (I.comp L) (y j)
  unfold Free
  filter_upwards [ht.eventually (he j hj),hc.eventually e,continuousAt_fst.eventually e]
    with z hz h1 h2
  rw [h1,h2]
  change shift c d χ u (z.1.2 + 0) z.2.2 _ = shift c d χ u z.1.2 z.2.2 _
  rw [add_zero]
  exact congrArg (shift c d χ u z.1.2 z.2.2) hz

omit [NormedSpace ℝ E] in
theorem along_new (h0 : F 0 = f)
    (e : ∀ᶠ t in 𝓝 0, (G t).val = shifted c d χ u F t) :
    ∀ᶠ v : Vertical m n r in 𝓝 0, (G (0,v)).val = fun y => shift c d χ u v y (f.val y) := by
  have ht : Tendsto (fun v : Vertical m n r => ((0 : E),v)) (𝓝 0) (𝓝 0) :=
    (continuous_const.prodMk continuous_id).continuousAt
  filter_upwards [ht.eventually e] with t ht'
  rw [ht']
  funext y
  exact congrArg (fun f : SmoothMaps S T => shift c d χ u t y (f.val y)) h0

theorem add_id_deriv {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (w : V) :
    HasFDerivAt (fun t => w + t) (ContinuousLinearMap.id ℝ V) 0 :=
  (hasFDerivAt_id (𝕜 := ℝ) (0 : V)).const_add w

theorem new_axis (hS : IsBoundaryless S) (hT : IsBoundaryless T)
    (hx : x ∈ c.val.source) (hy : f.val x ∈ d.val.source)
    (hχ : ∀ᶠ y in 𝓝 x, χ y = 1)
    (he : ∀ᶠ v : Vertical m n r in 𝓝 0, (G (0,v)).val =
      fun y => shift c d χ (c.val x).val v y (f.val y)) :
    Axis r G x (ContinuousLinearMap.inr ℝ E (Vertical m n r)) := by
  obtain ⟨g,hg⟩ := extension (S := S) (T := T) ⟨_,f.property x⟩ c d hx hy
  obtain ⟨hg',eg⟩ := unpack hg
  let w := (pack r g (c.val x).val).2
  have hd : HasFDerivAt (fun t => w + t) (ContinuousLinearMap.id ℝ (Vertical m n r)) 0 :=
    add_id_deriv (V := Vertical m n r) w
  refine ⟨_,⟨c,d,?_⟩,hd.differentiableAt,by rw [hd.fderiv]; exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩⟩
  have hc : ContinuousAt χ x := continuousAt_const.congr (show (fun _ => (1:ℝ)) =ᶠ[𝓝 x] χ from
    hχ.mono fun _ h => h.symm)
  have ht : Tendsto (fun z : Vertical m n r × M => (z.1,z.2,f.val z.2))
      (𝓝 (0,x)) (𝓝 (0,x,f.val x)) :=
    continuousAt_fst.prodMk (continuousAt_snd.prodMk ((f.property x).1.comp continuousAt_snd))
  have hs := ht.eventually (shift_coord c d χ (c.val x).val hT hy hx hc)
  have hi : ContinuousAt (fun v : Vertical m n r => (v,x)) 0 :=
    continuousAt_id.prodMk continuousAt_const
  filter_upwards [he,hi.eventually hs.eventually_nhds] with v hv hv'
  let P := polynomial (m := m) (n := n) (r := r) ((c.val x).val,v)
  have hh : (G (0,v)).val x ∈ d.val.source := by rw [hv]; exact hv'.self_of_nhds.1
  have hG : ChartExtension c.val d.val (G (0,v)).val x (g + P) := by
    obtain ⟨U,ho,hu,hgU⟩ := hg'
    refine ⟨U,ho,hu,hgU.add (polynomialLaw _).1.contDiffOn,?_⟩
    have hj : ContinuousAt (fun y : M => (v,y)) x := continuousAt_const.prodMk continuousAt_id
    filter_upwards [hj.eventually hv',eg,hχ] with y h1 h2 h3
    rw [hv,Pi.add_apply,h2]
    have H : (d.val (shift c d χ (c.val x).val v y (f.val y))).val =
        (d.val (f.val y)).val + χ y • P (c.val y).val := h1.2
    rw [h3,one_smul] at H
    exact H.symm
  have h := pack_graph (r := r) hS c d (x := x) ⟨_,(G (0,v)).property x⟩ hx hh hG
  have eq : pack r (g + P) (c.val x).val = ((c.val x).val,w + v) := Prod.ext rfl (pack_shift hg' v)
  rw [eq] at h
  exact h

theorem free_new (e : ∀ᶠ t in 𝓝 0, (G t).val = shifted c d χ u F t)
    (hx : x ∉ tsupport χ) :
    Free r G (ContinuousLinearMap.inr ℝ E (Vertical m n r)) x := by
  let I := ContinuousLinearMap.inr ℝ E (Vertical m n r)
  have hc := add_axis_tendsto (V := Vertical m n r) (E := E × Vertical m n r) I x
  unfold Free
  filter_upwards [hc.eventually e,continuousAt_fst.eventually e,
    (continuous_snd.snd.continuousAt).eventually
      ((isClosed_tsupport χ).isOpen_compl.eventually_mem hx)] with z h1 h2 h3
  have hv : χ z.2.2 = 0 := image_eq_zero_of_notMem_tsupport h3
  rw [h1,h2]
  unfold shifted
  rw [shift_eq _ _ _ _ _ _ _ (Or.inl hv),shift_eq _ _ _ _ _ _ _ (Or.inl hv)]
  change (F (z.1.1 + 0)).val z.2.2 = _
  rw [add_zero]

theorem active_near_axis (hS : IsBoundaryless S) {L : Vertical m n r →L[ℝ] E}
    {y : Fin q → M} {i : Fin q} (hf : Through f C F R) (h : Axis r F (y i) L) :
    ∀ᶠ z : Marked M q in 𝓝 (y,i), Axis r F (z.1 z.2) L := by
  have hs := hf.2.2.1 0 (Metric.mem_ball_self hf.1)
  have hn := rank_near hS (hs _) ((axis_iff hS (hs _)).mp h)
  have hc : ContinuousAt (fun z : Marked M q => ((0 : E),z.1 i)) (y,i) :=
    continuousAt_const.prodMk ((continuous_apply i).continuousAt.comp continuousAt_fst)
  filter_upwards [hc.eventually hn,continuousAt_snd.eventually
    ((isOpen_discrete ({i} : Set (Fin q))).eventually_mem (mem_singleton _))] with z hz he
  change z.2 = i at he
  rw [he]
  exact (axis_iff hS (hs _)).mpr hz

/-- Use a reference family to choose the neighborhood independently of the
previous blocks. Every extension agrees with this family on the new axis. -/
theorem local_cover (r : ℕ) (hS : IsBoundaryless S) (hT : IsBoundaryless T)
    (f : SmoothMaps S T) (hC : IsClosed C) (y : Fin q → M) (i : Fin q)
    (hi : Function.Injective y) (hm : y i ∉ C) :
    ∃ U ∈ 𝓝 (y,i), ∀ A, Covers r f C A → Covers r f C (U ∪ A) := by
  let := S.topologicalManifold.hausdorff
  obtain ⟨a,b,ψ,hs,hk,hd,hj,hu,he⟩ := isolate f hC hi hm
  have hx : y i ∈ tsupport ψ := subset_closure (show ψ (y i) ≠ 0 by rw [he.self_of_nhds]; exact one_ne_zero)
  let w := (a.val (y i)).val
  obtain ⟨D,gD,nD,fdD,F₀,R₀,hF₀,_⟩ := empty_cover (q := q) r f C
  obtain ⟨G₀,δ₀,hG₀,e₀⟩ := add_shift a b ψ w r hT hF₀ hs hk hd hu
  have v₀ := along_new a b ψ w hF₀.2.1 e₀
  have ax := new_axis a b ψ hS hT (hu hx).1 (show f.val (y i) ∈ b.val.source from (hu hx).2) he v₀
  have hn := active_near_axis (y := y) (i := i) hS hG₀ ax
  have ho : ∀ᶠ z : Marked M q in 𝓝 (y,i), ∀ j, j ≠ z.2 → z.1 j ∉ tsupport ψ := by
    apply eventually_all.mpr
    intro j
    by_cases h : j = i
    · filter_upwards [continuousAt_snd.eventually
        ((isOpen_discrete ({i} : Set (Fin q))).eventually_mem (mem_singleton _))] with z hz
      exact fun hj' => (hj' (h.trans (show z.2 = i from hz).symm)).elim
    · have hc : Continuous (fun z : Marked M q => z.1 j) := (continuous_apply _).comp continuous_fst
      filter_upwards [hc.continuousAt.eventually (hk.isClosed.isOpen_compl.eventually_mem (hj j h))]
        with z hz using fun _ => hz
  refine ⟨_,hn.and ho,?_⟩
  rintro A ⟨E,g,norm,fd,F,R,hF,ha⟩
  obtain ⟨G,δ,hG,e⟩ := add_shift a b ψ w r hT hF hs hk hd hu
  have v := along_new a b ψ w hF.2.1 e
  refine ⟨E × Vertical m n r,inferInstance,inferInstance,inferInstance,G,δ,hG,?_⟩
  intro z hz
  rcases hz with ⟨hax,hother⟩|hz
  · refine ⟨ContinuousLinearMap.inr ℝ E (Vertical m n r),axis_transport hax ?_,
      fun j h => free_new a b ψ w e (hother j h)⟩
    filter_upwards [v₀,v] with t ht₀ ht
    exact Subtype.ext (ht₀.trans ht.symm)
  · exact active_old a b ψ w e (ha z hz)

theorem relative : relativeType.{u,v} := by
  intro m n q a b M N _ _ S T hS hT _ r f C hC K hK hi
  apply relative_of_cover hS hC hK hi
  exact cover_finite hK fun z hz =>
    local_cover r hS hT f hC z.1 z.2 (hi z hz).1 (hi z hz).2

theorem full : fullType.{u,v} := full_of_relative relative

end
end JointTopology.DJetFamily
