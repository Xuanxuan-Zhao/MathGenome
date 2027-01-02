import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SeamBoundaryClasses
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CutExteriorCap
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.CompactOrientation
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section
namespace IndexGeometry.TOP08.SeamBoundaryClasses
open SeamBoundaryClassesSpec DualCells FlagComparison FlagCap SmoothBoundaryOrientation
open P202Specs.RelativeSingularChains P202Specs.SingularChains P202Specs.Topology
open CategoryTheory Set Topology
open scoped Classical
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

section
open P202Specs.LocalOrientation P202.LocalOrientation
variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] {n : ℕ}

/-- On a compact open connected piece a single point detects top classes.
Equality of two local values is locally constant by restriction to chart balls. -/
lemma detect (D : Manifold n X) {C : Set X} (ho : IsOpen C) (hc : IsCompact C)
    (hp : IsPreconnected C) (x : C) :
    Function.Injective (restrictPoint ℤ x.property n) := by
  intro a b he
  let P : C → Prop := fun t => restrictPoint ℤ t.property n a = restrictPoint ℤ t.property n b
  have h : IsLocallyConstant P := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro y
    obtain ⟨B,hy,hs⟩ := coordinateBall_basis D y.val ho y.property
    have e (z : C) (hz : z.val ∈ B.interior) :
        P z ↔ supportLinear ℤ hs n a = supportLinear ℤ hs n b := by
      rw [← ((ballRestriction ℤ n X D B).2 z.val hz).injective.eq_iff]
      rw [restrictPoint_supportLinear,restrictPoint_supportLinear]
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      ((ball_interior_open B).mem_nhds hy)] with z hz
    exact propext ((e z hz).trans (e y hy).symm)
  have : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp hp
  apply P202.CompactOrientation.localDetection ℤ n X D C hc
  funext y
  change P y
  rw [← h.apply_eq_of_preconnectedSpace x y]
  exact he

/-- Excision identifies the product with the support of one component.
The discarded chain misses the chosen point, so the local class is unchanged. -/
lemma componentGen [T2Space X] [CompactSpace Z] [ConnectedSpace Z]
    (D : Manifold n X) (f : C(Z,X)) (hf : IsEmbedding f) (ho : IsOpen (range f))
    {b : ZChain X n} (hb : fundamental ∅ b) {z : ZChain Z n} (hz : relCycle ∅ z)
    (hr : supported (range f)ᶜ (b - pushL f n z)) :
    IsGenerator ℤ (cls ∅ z hz) := by
  let C := range f
  have hc : IsCompact C := isCompact_range f.continuous
  let e : Z ≃ₜ C := hf.toHomeomorph
  let j : subPair (∅ : Set Z) ≅ supportedPair C (Subtype.val ⁻¹' C) :=
    { hom := ⟨TopCat.ofHom ⟨e,e.continuous⟩,fun _ h => h.elim⟩
      inv := ⟨TopCat.ofHom ⟨e.symm,e.symm.continuous⟩,fun y h => (h y.property).elim⟩
      hom_inv_id := PairMap.ext _ _ (by ext y; exact e.symm_apply_apply y)
      inv_hom_id := PairMap.ext _ _ (by ext y; exact e.apply_symm_apply y) }
  let F := relativeHomologyFunctor ℤ ℤ (n : ℤ)
  let u := j.hom ≫ openSupportInclusion C C
  have : IsIso (F.map (openSupportInclusion C C)) :=
    openSupportInclusion_isIso ℤ C ho C hc.isClosed Subset.rfl n
  have : IsIso (F.map u) := by
    unfold u
    rw [Functor.map_comp]
    exact (F.mapIso j ≪≫ asIso (F.map (openSupportInclusion C C))).isIso_hom
  obtain ⟨y⟩ := (inferInstance : Nonempty Z)
  let x : C := e y
  let g := (restrictPoint ℤ x.property n).comp (F.map u).hom
  have inj : Function.Injective g :=
    (detect D ho hc (isPreconnected_range f.continuous) x).comp
      ((ModuleCat.mono_iff_injective (F.map u)).mp inferInstance)
  have hx := cycle_mono (empty_subset ({x.val}ᶜ : Set X)) hb.1
  have hs : supported {x.val}ᶜ (b - pushL f n z) :=
    sup_mono (compl_subset_compl.mpr (singleton_subset_iff.mpr x.property)) hr
  have hq : relCycle {x.val}ᶜ (pushL f n z) := by
    cases n with
    | zero => trivial
    | succ k =>
      have h := integralD_supported hs
      rw [map_sub] at h
      simpa only [sub_sub_cancel] using! sup_sub (show supported _ (integralD X k b) from hx) h
  have eq : g (cls ∅ z hz) = cls {x.val}ᶜ b hx := by
    change (F.map u ≫ F.map (pointMap x.property)) _ = _
    rw [← Functor.map_comp]
    have a := SmoothPD.Skeletal.cls_map (u ≫ pointMap x.property) z hz hq
    refine a.trans ?_
    symm
    simpa only [one_smul] using! (cls_multiple _ _ _ hx hq 1).mp
      (by exact ⟨0,by simpa only [one_smul,map_zero,sub_zero] using hs⟩)
  have hg := (generator_iff _ _ hx).mpr (hb.2 x.val (by simp))
  rw [← eq,generator_zsmul] at hg
  rw [generator_zsmul]
  constructor
  · intro i j h
    apply hg.1
    exact (map_zsmul g i _).symm.trans ((congrArg g h).trans (map_zsmul g j _))
  · intro w
    obtain ⟨i,hi⟩ := hg.2 (g w)
    exact ⟨i,inj ((map_zsmul g i _).trans hi)⟩
end

section
open P202Specs.LocalOrientation HomologicalComplex
variable {Z : Type} [TopologicalSpace Z] {n : ℕ}

/-- Read the integral generator in the nonnegative complex used in Generator.
The same raw representatives test equality modulo boundaries in both complexes. -/
lemma toGenerator {z : ZChain Z n} (hz : relCycle ∅ z)
    (hg : IsGenerator ℤ (cls ∅ z hz)) : Generates z := by
  let A : Set Z := ∅
  let L := relK A
  have hclosed : L.d n (n-1) ((projK A).f n z) = 0 := by
    cases n with
    | zero =>
      rw [Nat.zero_sub,L.shape _ _ (by simp)]
      rfl
    | succ n =>
      rw [Nat.succ_sub_one]
      exact (proj_boundary A z).trans ((proj_zero A _).mpr hz)
  let u := L.cyclesMk ((projK A).f n z) (n-1) (by cases n <;> simp) hclosed
  have hu : L.iCycles n u = (projK A).f n z := L.i_cyclesMk _ _ _ _
  let v := L.homologyπ n u
  have unique (w : L.homology n) : ∃! i : ℤ, i • v = w := by
    obtain ⟨t,rfl⟩ := (ModuleCat.epi_iff_surjective (L.homologyπ n)).mp inferInstance w
    obtain ⟨b,hb⟩ := proj_surj A n (L.iCycles n t)
    change ZChain Z n at b
    have hc : relCycle A b := by
      cases n with
      | zero => trivial
      | succ n =>
        apply (proj_zero A _).mp
        change (projK A).f n (integralD Z n b) = 0
        rw [← proj_boundary,hb]
        exact ConcreteCategory.congr_hom (L.iCycles_d (n+1) n) t
    have hiff (i : ℤ) : i • v = L.homologyπ n t ↔ relZero A (b - i • z) := by
      have hzero : L.homologyπ n (t - i • u) = 0 ↔
          ∃ a, L.d (n+1) n a = L.iCycles n (t - i • u) := by
        have e := P202.CupProduct.shortComplex_homologyπ_eq_zero_iff ℤ (L.sc n) (t - i • u)
        change _ ↔ ∃ a, L.d ((ComplexShape.down ℕ).prev n) n a = L.iCycles n (t - i • u) at e
        rwa [show (ComplexShape.down ℕ).prev n = n+1 by simp] at e
      rw [map_sub,map_zsmul,sub_eq_zero,eq_comm] at hzero
      rw [hzero, map_sub, map_zsmul, hu, ← hb]
      constructor
      · rintro ⟨a,ha⟩
        obtain ⟨c,rfl⟩ := proj_surj A (n+1) a
        change ZChain Z (n+1) at c
        refine ⟨c,(proj_zero A _).mp ?_⟩
        change (projK A).f n (b - i • z - integralD Z n c) = 0
        rw [map_sub,map_sub,map_zsmul,← proj_boundary,sub_eq_zero]
        exact ha.symm
      · rintro ⟨c,hc⟩
        refine ⟨(projK A).f (n+1) c,?_⟩
        change supported A (b - i • z - integralD Z n c) at hc
        rw [← proj_zero,map_sub,map_sub,map_zsmul,sub_eq_zero,← proj_boundary] at hc
        exact hc.symm
    exact (existsUnique_congr hiff).mpr ((generator_iff _ _ hz).mp hg b hc)
  let p : ℤ →ₗ[ℤ] L.homology n := LinearMap.toSpanSingleton ℤ _ v
  have ep (i : ℤ) : p i = i • v := int_smul_eq_zsmul (L.homology n).isModule i v
  have hp : Function.Bijective p := by
    constructor
    · intro i j e
      exact (unique (p j)).unique ((ep i).symm.trans e) (ep j).symm
    · intro w
      obtain ⟨i,hi⟩ := (unique w).exists
      exact ⟨i,(ep i).trans hi⟩
  refine ⟨hz,u,LinearEquiv.ofBijective p hp,hu,?_⟩
  exact ((ep 1).trans (one_smul ℤ v)).symm
end

section Split
variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] {n : ℕ}

lemma allInside (C : Set X) (hc : IsClopen C) (s : S X n) {u : D n}
    (hu : eval s u ∈ C) : inside C s := by
  intro t
  change t ∈ (eval s) ⁻¹' C
  rw [(hc.preimage (eval s).continuous).eq_univ ⟨u,hu⟩]
  trivial

lemma splitOff (C : Set X) (hc : IsClopen C) (b : ZChain X n) (hb : relCycle ∅ b) :
    ∃ w : ZChain C n, relCycle ∅ w ∧ supported Cᶜ (b - includeChain C n w) := by
  let c := b.filter (inside C)
  have h : supported C c := fun s hs => (Finset.mem_filter.mp
    (show s ∈ b.support.filter (inside C) by simpa [c] using hs)).2
  have hr : supported Cᶜ (b-c) := by
    intro s hs u hu
    have hi := allInside C hc s hu
    exact (Finsupp.mem_support_iff.mp hs) (by simp [c,hi])
  obtain ⟨w,hw⟩ := include_lift h
  refine ⟨w,?_,by rw [hw]; exact hr⟩
  cases n with
  | zero => trivial
  | succ n =>
    have h₀ : integralD X n b = 0 := by
      ext s
      exact (sup_iff _).mp hb s (fun a => a (base n))
    have h₁ := integralD_supported hr
    rw [map_sub,h₀,zero_sub] at h₁
    have h₂ := integralD_supported h
    have h₃ : integralD X n c = 0 := by
      ext s
      by_contra hn
      have ht : s ∈ (integralD X n c).support := Finsupp.mem_support_iff.mpr hn
      exact h₁ s (by simpa using ht) (base n) (h₂ s ht (base n))
    have inj : Function.Injective (includeChain C n) :=
      P202.RelativeSingularChains.inclusion_injective ℤ ℤ (subPair C) n
    have e : integralD C n w = 0 := inj (by rw [include_boundary,hw,h₃,map_zero])
    change supported ∅ (integralD C n w)
    rw [e]
    exact sup_zero

lemma splitProduct [T2Space X] [CompactSpace Z] [ConnectedSpace Z]
    (D : P202Specs.LocalOrientation.Manifold n X) (f : C(Z,X)) (hf : IsEmbedding f)
    (ho : IsOpen (range f)) {b : ZChain X n} (hb : fundamental ∅ b) :
    ∃ z : ZChain Z n, Generates z ∧ supported (range f)ᶜ (b - pushL f n z) := by
  obtain ⟨w,hw,hr⟩ := splitOff (range f) ⟨(isCompact_range f.continuous).isClosed,ho⟩ b hb.1
  let e : Z ≃ₜ range f := hf.toHomeomorph
  let g : C(range f,Z) := ⟨e.symm,e.symm.continuous⟩
  let z := pushL g n w
  have hz : relCycle ∅ z := by
    cases n with
    | zero => trivial
    | succ n =>
      change supported ∅ (integralD Z n (pushL g (n+1) w))
      have eq : integralD Z n (pushL g (n+1) w) = pushL g n (integralD _ n w) :=
        congrArg (fun a => a.hom w) ((chainMap ℤ ℤ (TopCat.ofHom g)).comm (n+1) n)
      have h : integralD _ n w = 0 := by
        ext s
        exact (sup_iff _).mp hw s (fun a => a (base n))
      rw [eq,h,map_zero]
      exact sup_zero
  have he : pushL f n z = includeChain (range f) n w := by
    have q : f.comp g = inc (range f) :=
      ContinuousMap.ext fun y => congrArg Subtype.val (e.apply_symm_apply y)
    exact (TubeTarget.abs_comp g f n w).symm.trans (by rw [q]; rfl)
  rw [← he] at hr
  exact ⟨z,toGenerator hz (componentGen D f hf ho hb hz hr),hr⟩
end Split

open P202.Cellular CutExteriorCap
open SmoothManifolds.ModelData SmoothManifolds.AtlasData Structures
open IndexGeometry.TOP05.Collars
open P202Specs.RelativeFundamentalClass
open scoped ContDiff Manifold

lemma boundaryData (M : Geometry.Space) [CompactSpace M] {n : ℕ} (dim : M.dim = n+1) :
    let A := TOP05.CollarSpec.Boundary M
    Nonempty (P202Specs.LocalOrientation.Manifold n A) ∧ Nonempty (Collar A) := by
  intro A
  obtain ⟨B,hB,a,ha⟩ := Triangulations.BoundaryPresentation.face_exists M dim
  have : CompactSpace B := hB.1
  have ca : Continuous a.incl := a.embed.2.continuous.subtype_mk _
  have ia : Function.Injective a.incl :=
    fun _ _ h => a.embed.2.injective (congrArg Subtype.val h)
  let e : B ≃ₜ A := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective a.incl ⟨ia,ha⟩) ca
  have : CompactSpace A := e.compactSpace
  obtain ⟨V,J,h,hreg,hs⟩ := Triangulations.closed B hB
  have d : B.dim = n := Nat.succ.inj (a.dim.symm.trans dim)
  rw [d] at hs
  obtain ⟨D,_,_⟩ := transport_pl (h.trans e) hreg.1 hs
  obtain ⟨c⟩ := TOP05.Collars.collars M
  exact ⟨⟨D⟩,⟨⟨c.neighborhood,c.isOpen_neighborhood,c.toHomeomorph,c.zero_section⟩⟩⟩

lemma presentedBoundary {Z : Type} [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
    [CompactSpace Z] [CWStructure Z] {d : ℕ} {L : Subcomplex Z}
    (hp : Presented d L) (x : TubeTarget.Cy L.carrier (d+1))
    (hx : fundamental L.carrier x.val) :
    Nonempty (P202Specs.LocalOrientation.Manifold d L.carrier) ∧
    ∃ b : ZChain L.carrier d, fundamental ∅ b ∧
      includeChain L.carrier d b = integralD Z d x.val := by
  obtain ⟨A,ha,_,hb,_⟩ := hp
  let M := fromAtlas (lastModel d) (fun _ => rfl) A ha
  have eq : L.carrier = M.model.boundary M := by
    rw [Assembly.boundary_eq]
    ext z
    obtain ⟨e,he,hz⟩ := ha.1 z
    exact (hb e he z hz).trans ((fromAtlas_boundary (lastModel d) (fun _ => rfl)
      A ha he hz).symm)
  have : CompactSpace M := inferInstanceAs (CompactSpace Z)
  have h : Nonempty (P202Specs.LocalOrientation.Manifold d L.carrier) ∧
      Nonempty (Collar L.carrier) := by
    rw [eq,Assembly.boundary_eq]
    exact boundaryData M rfl
  obtain ⟨⟨D⟩,⟨c⟩⟩ := h
  obtain ⟨b,he,_⟩ := connecting x hx.1
  exact ⟨⟨D⟩,b.val,boundary_fundamental c D hx b.val (representative_cycle b) he,he⟩

section Family
variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] {n m : ℕ}

lemma pushSupport {B : Set X} (f : C(Z,X)) (w : ZChain Z n)
    (hw : supported (f ⁻¹' B) w) : supported B (pushL f n w) := by
  intro s hs
  change s ∈ (Finsupp.mapDomain _ w).support at hs
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hs)
  exact fun u => hw t ht u

/-- Each simplex meeting a product piece lies entirely in it. Subtracting
all those pieces leaves a chain on B, which may be empty. -/
lemma sumPieces [T2Space X] [CompactSpace Z] [ConnectedSpace Z]
    (D : P202Specs.LocalOrientation.Manifold n X)
    (B : Set X) (hB : IsClosed B) (f : Fin m → C(Z,X))
    (hi : Function.Injective (fun p : Fin m × Z => f p.1 p.2))
    (hd : ∀ i z, f i z ∉ B) (cover : ∀ x, x ∈ B ∨ ∃ i, x ∈ range (f i))
    (b : ZChain X n) (hb : fundamental ∅ b) :
    ∃ (z : Fin m → ZChain Z n) (w : ZChain X n), (∀ i, Generates (z i)) ∧
      supported B w ∧ b = w + ∑ i, pushL (f i) n (z i) := by
  have sep (i j : Fin m) (x : X) (h : x ∈ range (f i)) (h' : x ∈ range (f j)) : i = j := by
    obtain ⟨u,rfl⟩ := h
    obtain ⟨v,hv⟩ := h'
    exact congrArg Prod.fst (hi (a₁ := (i,u)) (a₂ := (j,v)) hv.symm)
  have op (i) : IsOpen (range (f i)) := by
    apply isClosed_compl_iff.mp
    have e : (range (f i))ᶜ = B ∪ ⋃ j ∈ ({i}ᶜ : Set (Fin m)), range (f j) := by
      ext x
      constructor
      · intro hx
        rcases cover x with h|⟨j,h⟩
        · exact Or.inl h
        exact Or.inr (mem_iUnion₂.mpr ⟨j,fun eq => hx (eq ▸ h),h⟩)
      · rintro (h|h) hx
        · obtain ⟨u,rfl⟩ := hx
          exact hd i u h
        obtain ⟨j,hj,h⟩ := mem_iUnion₂.mp h
        exact hj (sep j i x h hx)
    rw [e]
    exact hB.union ((Set.toFinite _).isClosed_biUnion fun j _ => (isCompact_range (f j).continuous).isClosed)
  have emb (i) : IsEmbedding (f i) :=
    ((f i).continuous.isClosedEmbedding fun u v h =>
      congrArg Prod.snd (hi (a₁ := (i,u)) (a₂ := (i,v)) h)).isEmbedding
  choose z hz hr using fun i => splitProduct D (f i) (emb i) (op i) hb
  let t := fun i => pushL (f i) n (z i)
  have ht (i) : supported (range (f i)) (t i) :=
    pushSupport _ _ (fun _ _ _ => mem_range_self _)
  refine ⟨z,b - ∑ i, t i,hz,?_,(sub_add_cancel _ _).symm⟩
  intro s hs u
  rcases cover (eval s u) with h|⟨i,h⟩
  · exact h
  exfalso
  apply Finsupp.mem_support_iff.mp hs
  rw [Finsupp.sub_apply,Finsupp.finsetSum_apply,Finset.sum_eq_single i]
  · exact (sup_iff _).mp (hr i) s (fun a => a u h)
  · exact fun j _ ne => (sup_iff _).mp (ht j) s (fun a => ne (sep j i _ (a u) h))
  · simp
end Family

open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open NormalSpec NormalMapSpec CoreSpec TubeSpec TubeSpec.Conclusion
open Subdivision
open KTheoryFoundations.RelativeObstructionStages
attribute [local instance] subcomplexCWStructure

lemma fromBoundary {M : Manifold} [CWStructure M] {k m : ℕ} (hk : 2 ≤ k)
    (dim : M.dim = 2*k+1) (a : Fin m → Tube M (k+1) (k+1))
    (hi : Function.Injective (fun u : Fin m × Face (k+1) (k+1) => attach (a u.1) u.2))
    (V : Subcomplex M) (he : V.carrier = exterior a)
    (L : Subcomplex V) (hl : L.carrier = (TubeSpec.Conclusion.inclusion V) ⁻¹' (seam a ∪ NormalMapSpec.bd M))
    (D : P202Specs.LocalOrientation.Manifold (2*k) L.carrier)
    (x : ZChain V (2*k+1)) (b : ZChain L.carrier (2*k)) (hb : fundamental ∅ b)
    (eq : includeChain L.carrier (2*k) b = integralD V (2*k) x) :
    Decomposition a V x := by
  have : ConnectedSpace (CoreSpec.Sphere (k+1)) :=
    isConnected_iff_connectedSpace.mp (isConnected_sphere
      (Module.one_lt_rank_of_one_lt_finrank (by rw [finrank_euclideanSpace_fin]; omega))
      (0 : E (k+1)) zero_le_one)
  obtain ⟨_,_,_,inter,_,_,dis,_⟩ := Tubes.pieces a (by omega) (by omega) hi
  let t := fun i (z : ProductSphere k) => attach (a i) (z.1,rim z.2)
  have st (i z) : t i z ∈ seam a := ⟨(i,z),rfl⟩
  have vt (i z) : t i z ∈ V.carrier := by
    rw [he]
    exact (show t i z ∈ unionTubes a ∩ exterior a by rw [inter]; exact st i z).2
  let r := fun i z => (⟨t i z,vt i z⟩ : V)
  have lt (i z) : r i z ∈ L.carrier := by
    rw [hl]
    exact Or.inl (st i z)
  have ct (i) : Continuous (t i) := by
    refine (a i).embedded.continuous.comp (show Continuous (fun z : ProductSphere k => (z.1,rim z.2)) from ?_)
    exact continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  let f : Fin m → C(ProductSphere k,L.carrier) := fun i =>
    ⟨fun z => ⟨r i z,lt i z⟩,((ct i).subtype_mk _).subtype_mk _⟩
  let B := (TubeSpec.Conclusion.inclusion V) ⁻¹' (NormalMapSpec.bd M)
  have closed : IsClosed B :=
    (M.model.isClosed_boundary (M := M) (n := ∞) (by simp)).preimage continuous_subtype_val
  have inj : Function.Injective (fun p : Fin m × ProductSphere k => f p.1 p.2) := by
    rintro ⟨i,u,v⟩ ⟨j,s,t⟩ h
    have e := @hi (i,u,rim v) (j,s,rim t) (congrArg (fun y : L.carrier => y.val.val) h)
    have e₁ := Prod.mk.inj e
    have e₂ := Prod.mk.inj e₁.2
    have same := congrArg Subtype.val e₂.2
    have ev : v = t := Subtype.ext same
    exact Prod.ext e₁.1 (Prod.ext e₂.1 ev)
  have hd (i z) : f i z ∉ (inc L.carrier) ⁻¹' B :=
    fun h => disjoint_left.mp dis h ⟨(i,z.1,rim z.2),rfl⟩
  have cover (y : L.carrier) : y ∈ (inc L.carrier) ⁻¹' B ∨ ∃ i, y ∈ range (f i) := by
    have hy := hl.subset y.property
    rcases hy with ⟨⟨i,z⟩,e⟩ | h
    · exact Or.inr ⟨i,z,Subtype.ext (Subtype.ext e)⟩
    exact Or.inl h
  obtain ⟨z,w,hz,hw,eb⟩ := sumPieces D _ (closed.preimage (inc L.carrier).continuous) f inj hd cover b hb
  refine ⟨fun i => (inc L.carrier).comp (f i),z,includeChain L.carrier _ w,
    fun _ _ => rfl,hz,pushSupport (inc L.carrier) w hw,?_⟩
  change integralD V (2*k) x = _
  rw [← eq,eb,map_add,map_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (TubeTarget.abs_comp (f i) (inc L.carrier) _ (z i)).symm

theorem proof : SeamBoundaryClassesSpec.statement := by
  intro Y _ _ _ _ X ξ k m hk hm A Q z hz hd hq P a v hv hQ hi g h hg deg J hJ hbd T
  let := T.cw
  intro fin U S V hu hs he
  let := subcomplexCWStructure V
  intro L hl x hr
  rw [T.carrier] at hl
  have hx := restrictedFundamental P a hi U S V hu hs he L hl x hr (ambientFundamental P (by omega))
  have : CompactSpace P.M := P.compact
  have : CompactSpace V := isCompact_iff_compactSpace.mp
    (show IsCompact V.carrier by rw [he]; exact isClosed_closure.isCompact)
  rw [hs] at hl
  have cover : ∀ y : V, ∃ c, AdaptedChart V (2*k) L.carrier c ∧ y ∈ c.source := by
    rw [hl]
    intro y
    by_cases hy : y.val ∈ seam a
    · obtain ⟨p,away⟩ := exteriorBands P.dim hi
      exact seamPatch p away P.dim hi V he y hy
    exact oldPatch P.dim hi V he y hy
  let W : Tri P.M := ⟨T.V,T.K,T.finite,T.h,T.cells,T.interiors⟩
  obtain ⟨⟨D⟩,b,hb,eq⟩ := presentedBoundary (presentOfCharts W V P.dim L T.smooth cover) x hx
  exact fromBoundary hk P.dim a hi V he L hl D x.val b hb eq

end IndexGeometry.TOP08.SeamBoundaryClasses
