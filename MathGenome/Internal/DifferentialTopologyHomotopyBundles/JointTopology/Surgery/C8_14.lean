import Mathlib.Topology.LocalAtTarget
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_14
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C8_12
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C8_A3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C8_2
import Batteries.Tactic.OpenPrivate

namespace JointTopology.Whitney
open SmoothManifolds FiniteRegularity InteriorInverse Filter Topology Set
  Control AmbientTubes
noncomputable section
universe u v t w z
set_option maxHeartbeats 800000
variable {n m : ℕ} {k l : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n k M} {X : Set M} {ι : Type v}
  {P : Type t} [TopologicalSpace P] {Q : Manifold m l P}
  {f : M → P}

namespace Localization

theorem family (D : Stratification S X ι) (hq : IsBoundaryless Q) (hf : IsSmooth S Q f)
    (hs : ∀ i, MapClassData.IsSubmersion (D.piece i).smooth Q (fun x => f x.val)) :
    SubmersiveFamily D Q (fun x => f x.val) :=
  ⟨hq,(continuous_iff_continuousAt.mpr (fun x => (hf x).1)).comp continuous_subtype_val,
    fun i => ⟨fun x => manifoldContDiffAt_comp (f := Subtype.val) S.smoothStructure.property.1.1
      ((D.piece i).embedded.1 x) (hf x.val),hs i⟩⟩

/-- Apply 8-A3 directly to the ambient map. Forget maximal tubes and restrict the identities to X for 8.12. -/
theorem finiteProduct (D : Stratification S X ι) [Finite ι] (hX : IsClosed X)
    (hw : IsWhitney D) (hq : IsBoundaryless Q) (hf : IsSmooth S Q f)
    (hs : ∀ i, MapClassData.IsSubmersion (D.piece i).smooth Q (fun x => f x.val))
    (hp : RestrictContracts.proper (fun x : X => f x.val))
    (p : P) (box : CoordinateBox Q p univ) :
    ∃ e, IsStratifiedProduct D Q (fun x => f x.val) p univ e ∧
      (IsEmpty (FiberAt (fun x : X => f x.val) p) →
        IsEmpty (OverSet (fun x : X => f x.val) univ)) := by
  obtain ⟨T,pres,proj,rad,inc,rank⟩ := targetTubes D hX hw Q hq f hf hs
  refine (controlledIsotopy D (toControl D T) Q (fun x => f x.val)
    ⟨hX,inferInstance,family D hq hf hs,?_,?_,?_⟩ hp).2.2 p box
  · intro i _ j ne x h
    have ij := inc i trivial j ne x h
    exact ⟨ij,rank i trivial j ij x h⟩
  · exact fun i _ x h => (pres i trivial x.val h).symm
  · exact fun i _ j _ ij x ha hb h =>
      ⟨proj i trivial j trivial ij x.val ha hb h,rad i trivial j trivial ij x.val ha hb h⟩

variable {N : Type w} [TopologicalSpace N] {R : Manifold n k N} {i : N → M}
  {Y : Type z} [TopologicalSpace Y] {T : Manifold m l Y} {j : Y → P} {g : N → Y}

/-- Charts from the larger manifold restrict along this open embedding, with the same coordinate functions. -/
structure Patch (R : Manifold n k N) (S : Manifold n k M) (i : N → M) : Prop where
  emb : IsOpenEmbedding i
  lift : ∀ x : N, ∀ c ∈ S.smoothStructure.val, i x ∈ c.source →
    ∃ d ∈ R.smoothStructure.val, x ∈ d.source ∧ (∀ y, d y = c (i y)) ∧ ∀ y, i y ∈ c.source → y ∈ d.source

theorem patch (S : Manifold n k M) (hi : IsOpenEmbedding i) :
    ∃ R : Manifold n k N, Patch R S i := by
  let := S.topologicalManifold.hausdorff
  let := S.topologicalManifold.secondCountable
  let e := hi.isEmbedding.toHomeomorph
  have h := openSubsetAtlas_isContDiffAtlas ⊤ _ S.smoothStructure.property.1 _ hi.isOpen_range
  have a := transportAtlas_isContDiffAtlas ⊤ _ e.symm h
  let R : Manifold n k N := {
    topologicalManifold := ⟨hi.isEmbedding.t2Space, hi.isEmbedding.secondCountableTopology, _, a.1⟩
    smoothStructure := ⟨_, maximalExtension_isMaximal a⟩ }
  refine ⟨R,hi,?_⟩
  intro x c hc hx
  let b := c.subtypeRestr (s := ⟨range i,hi.isOpen_range⟩) ⟨e x⟩
  refine ⟨e.toOpenPartialHomeomorph.trans b, subset_maximalExtension a
    ⟨b,⟨⟨e x⟩,c,hc,rfl⟩,rfl⟩,⟨trivial,?_⟩,fun _ => rfl,fun y hy => ⟨trivial,?_⟩⟩
  change e x ∈ b.source
  rw [show b.source = _ from OpenPartialHomeomorph.subtypeRestr_source _ _]; exact hx
  change e y ∈ b.source
  rw [show b.source = _ from OpenPartialHomeomorph.subtypeRestr_source _ _]; exact hy

theorem Patch.free (h : Patch R S i) (hs : IsBoundaryless S) : IsBoundaryless R := by
  apply eq_empty_of_forall_notMem
  rintro x ⟨d,hd,hx,face⟩
  obtain ⟨c,hc,hy⟩ := S.smoothStructure.property.1.1 (i x)
  obtain ⟨b,hb,hz,eq,_⟩ := h.lift x c hc hy
  have hf := (modelFace_chart_independent d b x hx hz
    (chartContDiffAt_of_compatible (R.smoothStructure.property.1.2 d hd b hb) hx hz)
    (chartContDiffAt_of_compatible (R.smoothStructure.property.1.2 b hb d hd) hz hx)).mp face
  rw [eq] at hf
  have hh : i x ∈ JointTopology.boundary S := ⟨c,hc,hy,hf⟩
  rw [hs] at hh
  exact hh

theorem Patch.smooth (a : Patch R S i) (b : Patch T Q j) (hf : IsSmooth S Q f)
    (eq : ∀ x, j (g x) = f (i x)) : IsSmooth R T g := by
  have ci := a.emb.continuous
  have cg : Continuous g := b.emb.isInducing.continuous_iff.mpr
    (show Continuous (j ∘ g) from
      ((continuous_iff_continuousAt.mpr (fun x => (hf x).1)).comp ci).congr
        (fun x => (eq x).symm))
  intro x
  obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 (i x)
  obtain ⟨d,hd,hy⟩ := Q.smoothStructure.property.1.1 (j (g x))
  obtain ⟨e,he,ex,ee,_⟩ := a.lift x c hc hx
  obtain ⟨r,hr,ry,er,_⟩ := b.lift (g x) d hd hy
  rw [eq] at hy
  apply (manifoldContDiffAt_iff_oneChart ⊤ _ _ R.smoothStructure.property.1
    T.smoothStructure.property.1 g x).mpr
  obtain ⟨U,oU,hU,F,hF,E⟩ := (hf (i x)).2 c hc d hd hx hy
  refine ⟨cg.continuousAt,e,he,r,hr,ex,ry,U,oU,by simpa only [ee] using hU,F,hF,?_⟩
  filter_upwards [ci.continuousAt.eventually E] with y h
  simpa only [ee,er,eq] using h

theorem deriv {c} (hc : c ∈ S.smoothStructure.val) {d} (hd : d ∈ Q.smoothStructure.val)
    {x : N} (hx : i x ∈ c.source) (hy : f (i x) ∈ d.source)
    {e : ModelChart n k N} {r : ModelChart m l Y} (ex : x ∈ e.source)
    (ee : ∀ y, e y = c (i y)) (er : ∀ y, r y = d (j y))
    (ci : Continuous i) (hf : IsSmooth S Q f) (eq : ∀ y, j (g y) = f (i y)) :
    chartDerivative e r g x = chartDerivative c d f (i x) := by
  obtain ⟨F,hF,E⟩ := chartDerivative_exists ⊤ le_top c d f (i x)
    ((hf (i x)).2 c hc d hd hx hy)
  refine coordinateDerivative_eq e _ x ex _ ⟨F,by rwa [ee],?_⟩
  filter_upwards [ci.continuousAt.eventually E] with y h
  simpa only [ee,er,eq] using h
open private localSub from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STargetStage

theorem Patch.sub (a : Patch R S i) (b : Patch T Q j) (hf : IsSmooth S Q f)
    (hs : MapClassData.IsSubmersion S Q f)
    (eq : ∀ x, j (g x) = f (i x)) : MapClassData.IsSubmersion R T g := by
  intro x
  obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 (i x)
  obtain ⟨d,hd,hy⟩ := Q.smoothStructure.property.1.1 (j (g x))
  obtain ⟨e,he,ex,ee,_⟩ := a.lift x c hc hx
  obtain ⟨r,hr,ry,er,_⟩ := b.lift (g x) d hd hy
  apply localSub (a.smooth b hf eq x) he hr ex ry
  rw [eq] at hy
  rw [deriv hc hd hx hy ex ee er a.emb.continuous hf eq]
  obtain ⟨_,F,G,L,hL,sur⟩ := hs (i x)
  let := F.group
  let := F.module
  let := G.group
  let := G.module
  intro v
  obtain ⟨w,rfl⟩ := (G.coordinates d hd hy).surjective v
  obtain ⟨z,rfl⟩ := sur w
  exact ⟨_,(hL c d hc hd hx hy z).symm⟩

theorem Patch.imm (a : Patch R S i) (b : Patch T Q j) (hf : IsSmooth S Q f)
    (hs : MapClassData.IsImmersion S Q f)
    (eq : ∀ x, j (g x) = f (i x)) : MapClassData.IsImmersion R T g := by
  intro x
  obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 (i x)
  obtain ⟨d,hd,hy⟩ := Q.smoothStructure.property.1.1 (j (g x))
  obtain ⟨e,he,ex,ee,_⟩ := a.lift x c hc hx
  obtain ⟨r,hr,ry,er,_⟩ := b.lift (g x) d hd hy
  rw [eq] at hy
  have inj : Function.Injective (chartDerivative e r g x) := by
    rw [deriv hc hd hx hy ex ee er a.emb.continuous hf eq]
    obtain ⟨_,F,G,L,hL,inj⟩ := hs (i x)
    let := F.group
    let := F.module
    let := G.group
    let := G.module
    intro v w
    obtain ⟨z,rfl⟩ := (F.coordinates c hc hx).surjective v
    obtain ⟨y,rfl⟩ := (F.coordinates c hc hx).surjective w
    rw [← hL c d hc hd hx hy,← hL c d hc hd hx hy]
    exact fun h => congrArg _ (inj ((G.coordinates d hd hy).injective h))
  obtain ⟨F⟩ := fiberModel_exists ⊤ le_top _ R.smoothStructure.property.1 x
  obtain ⟨G⟩ := fiberModel_exists ⊤ le_top _ T.smoothStructure.property.1 (g x)
  let := F.group
  let := F.module
  let := G.group
  let := G.module
  have sm := a.smooth b hf eq
  have h := manifoldContDiff_of_le ⊤ 1 _ _ _ le_top sm x
  obtain ⟨L,hL,_⟩ := coordinateDifferential_exists ⊤ le_top _ _
    R.smoothStructure.property.1 T.smoothStructure.property.1 g sm x F G
  refine ⟨h,F,G,L,hL,?_⟩
  intro v w hv
  apply (F.coordinates e he ex).injective
  apply inj
  rw [← hL e r he hr ex ry,← hL e r he hr ex ry,hv]

/-- The range in the ambient chart is independent of the chosen stratum chart. -/
theorem plane_chart (A : Stratum S) (x : A.carrier)
    {c} (hc : c ∈ S.smoothStructure.val) (hx : x.val ∈ c.source)
    {d} (hd : d ∈ A.smooth.smoothStructure.val) (hy : x ∈ d.source) :
    tangentPlane c A x = (LinearMap.range (chartDerivative d c Subtype.val x).toLinearMap).map
      (WithLp.linearEquiv 2 ℝ (Euclidean n)).symm.toLinearMap := by
  obtain ⟨_,F,G,L,hL,_⟩ := A.embedded.2.2.1 x
  let := F.group
  let := F.module
  let := G.group
  let := G.module
  have h {e} (he : e ∈ A.smooth.smoothStructure.val) (hz : x ∈ e.source) :
      LinearMap.range (chartDerivative e c Subtype.val x).toLinearMap =
        LinearMap.range ((G.coordinates c hc hx).toLinearMap.comp L) := by
    ext v
    constructor
    · rintro ⟨w,rfl⟩
      obtain ⟨u,rfl⟩ := (F.coordinates e he hz).surjective w
      exact ⟨u,hL e c he hc hz hx u⟩
    · rintro ⟨w,rfl⟩
      exact ⟨_,(hL e c he hc hz hx w).symm⟩
  have he := Classical.choose_spec (A.smooth.smoothStructure.property.1.1 x)
  unfold tangentPlane
  dsimp only
  rw [h he.1 he.2,h hd hy]

structure Piece (A : Stratum S) (B : Stratum R) (i : N → M) : Prop where
  carrier : B.carrier = i ⁻¹' A.carrier
  dim : B.dim = A.dim
  planes : ∀ x : B.carrier, ∀ y : A.carrier, i x.val = y.val →
    ∀ c ∈ S.smoothStructure.val, ∀ d ∈ R.smoothStructure.val,
    y.val ∈ c.source → x.val ∈ d.source → (∀ z, d z = c (i z)) →
    tangentPlane d B x = tangentPlane c A y

theorem piece (a : Patch R S i) (b : Patch T Q j) (hf : IsSmooth S Q f)
    (eq : ∀ x, j (g x) = f (i x)) (A : Stratum S)
    (hs : MapClassData.IsSubmersion A.smooth Q (fun x => f x.val))
    (hne : (i ⁻¹' A.carrier).Nonempty) :
    ∃ B : Stratum R, Piece A B i ∧ MapClassData.IsSubmersion B.smooth T (fun x => g x.val) := by
  let u := A.carrier.restrictPreimage i
  obtain ⟨W,hw⟩ := patch A.smooth (show IsOpenEmbedding u from
    Set.restrictPreimage_isOpenEmbedding _ a.emb)
  have sm := hw.smooth a A.embedded.1 (g := Subtype.val) (fun _ => rfl)
  have im := hw.imm a A.embedded.1 A.embedded.2.2.1 (g := Subtype.val) (fun _ => rfl)
  let B : Stratum R := ⟨i ⁻¹' A.carrier,hne,A.locallyClosed.preimage a.emb.continuous,A.dim,A.kind,W,
    hw.free A.noBoundary,sm,Subtype.val_injective,im,(IsEmbedding.subtypeVal).toHomeomorph,
    fun _ => rfl⟩
  refine ⟨B,⟨rfl,rfl,?_⟩,hw.sub b (f := fun x : A.carrier => f x.val) (g := fun x : B.carrier => g x.val)
    (fun x => manifoldContDiffAt_comp (f := Subtype.val) S.smoothStructure.property.1.1
      (A.embedded.1 x) (hf x.val)) hs (fun x => eq x.val)⟩
  intro x y hxy c hc d hd hy hx ed
  have h : y = u x := Subtype.ext hxy.symm
  subst y
  obtain ⟨e,he,ex⟩ := A.smooth.smoothStructure.property.1.1 (u x)
  obtain ⟨r,hr,rx,er,_⟩ := hw.lift x e he ex
  rw [plane_chart B x hd hx hr rx,plane_chart A (u x) hc hy he ex]
  have hh := deriv (g := (Subtype.val : B.carrier → N)) he hc ex hy rx er ed
    hw.emb.continuous A.embedded.1 (fun _ => rfl)
  change (LinearMap.range (chartDerivative r d Subtype.val x).toLinearMap).map
    (WithLp.linearEquiv 2 ℝ (Euclidean n)).symm.toLinearMap = _
  rw [hh]

variable {A B : Stratum S} {A' B' : Stratum R}

def Piece.map (h : Piece A A' i) (x : A'.carrier) : A.carrier :=
  ⟨i x.val, show x.val ∈ i ⁻¹' A.carrier by rw [← h.carrier]; exact x.property⟩

open private planeCongr from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C8_2

/-- Test Whitney conditions in a restricted chart, then use coordinate independence. Only a tail of the upper sequence has to lie in the chart. -/
theorem transfer (a : Patch R S i) (free : IsBoundaryless R)
    (ha : Piece A A' i) (hb : Piece B B' i)
    (hw : ∀ y : A.carrier, ∀ c ∈ S.smoothStructure.val, y.val ∈ c.source →
      ConditionA c A B y ∧ ConditionB c A B y)
    (x : A'.carrier) (e) (he : e ∈ R.smoothStructure.val) (hx : x.val ∈ e.source) :
    ConditionA e A' B' x ∧ ConditionB e A' B' x := by
  obtain ⟨c,hc,hcx⟩ := S.smoothStructure.property.1.1 (i x.val)
  obtain ⟨d,hd,hdx,ed,src⟩ := a.lift x.val c hc hcx
  obtain ⟨ca,cb⟩ := coordinateIndependence free A' B' x d e hd he hdx hx
  obtain ⟨ta,tb⟩ := hw (ha.map x) c hc hcx
  have lim (b : ℕ → B'.carrier) (τ) (h : TangentLimit d B' x.val b τ) :
      TangentLimit c B (i x.val) (hb.map ∘ b) τ := by
    refine ⟨(a.emb.continuous.tendsto _).comp h.1,planeCongr h.2 ?_⟩
    filter_upwards [h.1.eventually ((c.open_source.preimage a.emb.continuous).mem_nhds
      (show x.val ∈ i ⁻¹' c.source from hcx))] with k hk
    exact hb.planes (b k) (hb.map (b k)) rfl c hc d hd hk (src _ hk) ed
  refine ⟨ca.mp ?_,cb.mp ?_⟩
  · intro b τ h
    rw [ha.planes x (ha.map x) rfl c hc d hd hcx hdx ed]
    exact ta _ τ (lim b τ h)
  intro b τ h p hp L hL
  apply tb _ τ (lim b τ h) (ha.map ∘ p) ((a.emb.continuous.tendsto _).comp hp) L
  exact planeCongr hL (Eventually.of_forall fun k => by
    simp only [secant,coords,ed,Function.comp_apply,Piece.map])

abbrev Active (D : Stratification S X ι) (i : N → M) :=
  {r : ι // (i ⁻¹' (D.piece r).carrier).Nonempty}

theorem restrictStrata (D : Stratification S X ι) (hw : IsWhitney D)
    (a : Patch R S i) (b : Patch T Q j) (hf : IsSmooth S Q f)
    (eq : ∀ x, j (g x) = f (i x))
    (hs : ∀ r, MapClassData.IsSubmersion (D.piece r).smooth Q (fun x => f x.val))
    [Finite (Active D i)] :
    ∃ E : Stratification R (i ⁻¹' X) (Active D i), IsWhitney E ∧
      (∀ r, (E.piece r).carrier = i ⁻¹' (D.piece r.val).carrier) ∧
      ∀ r, MapClassData.IsSubmersion (E.piece r).smooth T (fun x => g x.val) := by
  choose C H using fun r : Active D i =>
    piece a b hf eq (D.piece r.val) (hs r.val) r.property
  have carr (r) := (H r).1.carrier
  have inc (r s) (h : Incident (i ⁻¹' X) (C r) (C s)) :
      Incident X (D.piece r.val) (D.piece s.val) := by
    obtain ⟨ne,x,hx,hX,hc⟩ := h
    rw [carr] at hx hc
    refine ⟨fun e => ne (by rw [carr,carr,e]),i x,hx,hX,?_⟩
    exact a.emb.continuous.closure_preimage_subset _ hc
  have free := a.free D.noBoundary
  let E : Stratification R (i ⁻¹' X) (Active D i) := {
    noBoundary := free
    locallyClosed := D.locallyClosed.preimage a.emb.continuous
    piece := C
    cover := by
      ext x
      simp only [mem_iUnion,carr,mem_preimage]
      constructor
      · rintro ⟨r,h⟩
        exact D.cover.le (mem_iUnion.mpr ⟨r.val,h⟩)
      intro h
      obtain ⟨r,hr⟩ := mem_iUnion.mp (D.cover.ge h)
      exact ⟨⟨r,x,hr⟩,hr⟩
    disjoint := by
      intro r s ne
      rw [carr,carr]
      exact (D.disjoint (fun h => ne (Subtype.ext h))).preimage i
    locallyFinite := locallyFinite_of_finite _
    frontier := by
      intro r s h
      obtain ⟨sub,lt⟩ := D.frontier _ _ (inc r s h)
      refine ⟨?_,by rw [(H r).1.dim,(H s).1.dim]; exact lt⟩
      rw [carr,carr]
      intro x hx
      obtain ⟨⟨hX,hc⟩,ne⟩ := sub hx
      exact ⟨⟨hX,a.emb.isOpenMap.preimage_closure_subset_closure_preimage hc⟩,ne⟩ }
  exact ⟨E,fun r s h => transfer a free (H r).1 (H s).1 (hw _ _ (inc r s h)),
    carr, fun r => (H r).2⟩

section BoxRestriction
variable {U : Set P} {p : P}

abbrev domain (f : M → P) (U : Set P) (X : Set M) : Set (f ⁻¹' U) :=
  Subtype.val ⁻¹' X

abbrev onSet (X : Set M) (f : M → P) : X → P := fun x => f x.val

abbrev cut (X : Set M) (f : M → P) (U : Set P) : domain f U X → U :=
  fun x => ⟨f x.val.val,x.val.property⟩

def down (X : Set M) (f : M → P) (U : Set P) :
    OverSet (onSet X f) U ≃ₜ domain f U X where
  toFun x := ⟨⟨x.val.val,x.property⟩,x.val.property⟩
  invFun y := ⟨⟨y.val.val,y.property⟩,y.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_val.subtype_mk _).subtype_mk _

def central (X : Set M) (f : M → P) (p : U) :
    FiberAt (onSet X f) p.val ≃ₜ FiberAt (cut X f U) p where
  toFun x := ⟨⟨⟨x.val.val,show onSet X f x.val ∈ U by rw [x.property]; exact p.property⟩,
    x.val.property⟩,Subtype.ext x.property⟩
  invFun y := ⟨⟨y.val.val.val,y.val.property⟩,congrArg Subtype.val y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_subtype_val.subtype_val.subtype_mk _).subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_val.subtype_val.subtype_mk _).subtype_mk _

def extend (p : U) (e : ProductHomeo (cut X f U) p univ) :
    ProductHomeo (onSet X f) p.val U :=
  ((central X f p).prodCongr (Homeomorph.Set.univ U).symm).trans
    (e.trans ((Homeomorph.Set.univ _).trans (down X f U).symm))

theorem pull {Z : Type*} [TopologicalSpace Z] {W : Type*} [TopologicalSpace W]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : Z} {u : W → E} {v : W → Euclidean n}
    {u' : Z → E} {v' : Z → Euclidean n}
    (a : Z → W) (ha : Continuous a) (hu : ∀ y, u (a y) = u' y)
    (hv : ∀ y, v (a y) = v' y) (h : JointExtension u v (a x)) :
    JointExtension u' v' x := by
  obtain ⟨O,o,hx,G,hG,eq⟩ := h
  refine ⟨O,o,hu x ▸ hx,G,hG,?_⟩
  filter_upwards [ha.continuousAt.eventually eq] with y hy
  simpa only [hu,hv] using hy

variable {R' : Manifold n k (f ⁻¹' U)} {T' : Manifold m l U}

theorem whole (b : Patch T' Q Subtype.val) (B : BoxFlow.Box Q p U) :
    CoordinateBox T' ⟨p,B.center⟩ univ := by
  obtain ⟨d,hd,_,ed,src⟩ := b.lift ⟨p,B.center⟩ B.c B.chart (B.sub B.center)
  refine ⟨b.free B.closedBoundary,trivial,isOpen_univ,d,hd,fun y _ => src y (B.sub y.property),
    B.I,B.intervals,?_⟩
  rw [← B.rect]
  ext z
  constructor
  · rintro ⟨y,_,rfl⟩
    exact ⟨y.val,y.property,congrArg Subtype.val (ed y).symm⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨⟨y,hy⟩,trivial,congrArg Subtype.val (ed _)⟩

/-- Pull back both directions of the chartwise smoothness test along the identifications of the slice and piece domains. -/
theorem extendSmooth (a : Patch R' S Subtype.val) (b : Patch T' Q Subtype.val)
    (q : U) (e : ProductHomeo (cut X f U) q univ) (A : Set M)
    (h : SmoothOnPiece R' T' e (Subtype.val ⁻¹' A)) :
    SmoothOnPiece S Q (extend q e) A := by
  let Z := SliceDomain (onSet X f) q.val U A
  let W := PieceDomain (onSet X f) U A
  let Z' := SliceDomain (cut X f U) q univ (Subtype.val ⁻¹' A)
  let W' := PieceDomain (cut X f U) univ (Subtype.val ⁻¹' A)
  let l := (central X f q).prodCongr (Homeomorph.Set.univ U).symm
  let r := (down X f U).trans (Homeomorph.Set.univ _).symm
  let s : Z → Z' := fun z => ⟨l z.val,z.property⟩
  let t : W → W' := fun y => ⟨r y.val,y.property⟩
  have cs : Continuous s := (l.continuous.comp continuous_subtype_val).subtype_mk _
  have ct : Continuous t := (r.continuous.comp continuous_subtype_val).subtype_mk _
  refine ⟨fun z => h.1 (l z),?_,?_⟩
  · intro z c hc u hu d hd hx hy hz
    obtain ⟨c',hc',hx',ec,_⟩ := a.lift (s z).val.1.val.val c hc hx
    obtain ⟨u',hu',hy',eu,_⟩ := b.lift (s z).val.2.val u hu hy
    obtain ⟨d',hd',hz',ed,_⟩ := a.lift (e (s z).val).val.val d hd hz
    have H := h.2.1 (s z) c' hc' u' hu' d' hd' hx' hy' hz'
    refine pull s cs ?_ ?_ H
    · intro y
      rw [ec,eu]
      rfl
    · intro y
      rw [ed]
      rfl
  intro y d hd hx
  obtain ⟨d',hd',hx',ed,_⟩ := a.lift (t y).val.val.val d hd hx
  obtain ⟨h1,h2⟩ := h.2.2 (t y) d' hd' hx'
  constructor
  · intro c hc hy
    obtain ⟨c',hc',hy',ec,_⟩ := a.lift (e.symm (t y).val).1.val.val c hc hy
    refine pull t ct ?_ ?_ (h1 c' hc' hy')
    · intro z
      exact congrArg Subtype.val (ed _)
    · intro z
      exact congrArg Subtype.val (ec _)
  · intro u hu hy
    obtain ⟨u',hu',hy',eu,_⟩ := b.lift (e.symm (t y).val).2.val u hu hy
    refine pull t ct ?_ ?_ (h2 u' hu' hy')
    · intro z
      exact congrArg Subtype.val (ed _)
    · intro z
      exact congrArg Subtype.val (eu _)

theorem extendProduct (D : Stratification S X ι)
    (fam : SubmersiveFamily D Q (onSet X f))
    (a : Patch R' S Subtype.val) (b : Patch T' Q Subtype.val)
    (B : BoxFlow.Box Q p U)
    (E : Stratification R' (domain f U X) (Active D (Subtype.val : (f ⁻¹' U) → M)))
    (carr : ∀ r, (E.piece r).carrier = Subtype.val ⁻¹' (D.piece r.val).carrier)
    (e : ProductHomeo (cut X f U) ⟨p,B.center⟩ univ)
    (he : IsStratifiedProduct E T' (cut X f U) ⟨p,B.center⟩ univ e) :
    IsStratifiedProduct D Q (onSet X f) p U (extend ⟨p,B.center⟩ e) := by
  let q : U := ⟨p,B.center⟩
  refine ⟨fam,⟨B.closedBoundary,B.center,B.opened,B.c,B.chart,B.sub,B.I,B.intervals,B.rect⟩,
    fun z => congrArg Subtype.val (he.2.2.1 (central X f q z.1,⟨z.2,trivial⟩)),?_⟩
  intro r
  apply extendSmooth a b
  by_cases h : ((Subtype.val : (f ⁻¹' U) → M) ⁻¹' (D.piece r).carrier).Nonempty
  · rw [← carr ⟨r,h⟩]
    exact he.2.2.2 _
  · exact ⟨fun z => ⟨fun hz => (h ⟨_,hz⟩).elim,fun hz => (h ⟨_,hz⟩).elim⟩,
      fun z => (h ⟨_,z.property⟩).elim,fun y => (h ⟨_,y.property⟩).elim⟩

/-- Restrict the ambient manifold and the base simultaneously. Properness over the box follows by identifying the two orders of restriction. -/
theorem boxProduct (D : Stratification S X ι) (hX : IsClosed X)
    (hw : IsWhitney D) (hq : IsBoundaryless Q) (hf : IsSmooth S Q f)
    (hs : ∀ i, MapClassData.IsSubmersion (D.piece i).smooth Q (fun x => f x.val))
    (hp : RestrictContracts.proper (onSet X f)) (B : BoxFlow.Box Q p U)
    [Finite (Active D (Subtype.val : (f ⁻¹' U) → M))] :
    ∃ e, IsStratifiedProduct D Q (onSet X f) p U e := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).1
  obtain ⟨R,a⟩ := patch S (B.opened.preimage cf).isOpenEmbedding_subtypeVal
  obtain ⟨T,b⟩ := patch Q B.opened.isOpenEmbedding_subtypeVal
  let g := U.restrictPreimage f
  have eq (x) : (g x).val = f x.val := rfl
  obtain ⟨E,wE,carr,sub⟩ := restrictStrata (g := g) D hw a b hf eq hs
  have fam := family D hq hf hs
  have pro := (SRestrict.base (onSet X f) U hX fam.2.1 B.opened).2.2.2.2 hp
  have proper : RestrictContracts.proper (cut X f U) := by
    intro K hK
    have h := (pro K hK).image (down X f U).continuous
    convert h using 1
    ext x
    constructor
    · intro hx
      exact ⟨(down X f U).symm x,hx,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact hy
  obtain ⟨e,he,_⟩ := finiteProduct E (hX.preimage continuous_subtype_val) wE (b.free hq)
    (a.smooth b hf eq) sub proper _ (whole b B)
  exact ⟨_,extendProduct D fam a b B E carr e he⟩

end BoxRestriction
end Localization

open JointTopology.Whitney.Localization in
/-- Thom’s first isotopy lemma and its whole-box version (TOP02-8.14). -/
theorem firstIsotopy : firstIsotopyType.{u,v,t} := by
  intro n m k l M _ P _ S X ι D hX hw Q hq f hf hs g hp
  have fam := family D hq hf hs
  have around (p : P) : ∃ U e, IsStratifiedProduct D Q g p U e ∧
      (IsEmpty (FiberAt g p) → IsEmpty (OverSet g U)) := by
    obtain ⟨U,B,K,hK,sub,_⟩ := existsCompactBox hq p
    let := Q.topologicalManifold.hausdorff
    have fin := SRestrict.finite D g U hp (hK.closure_of_subset sub)
    have active : {r | ((Subtype.val : (f ⁻¹' U) → M) ⁻¹' (D.piece r).carrier).Nonempty}.Finite := by
      apply fin.subset
      rintro r ⟨x,hx⟩
      have h : x.val ∈ X := D.cover.le (mem_iUnion.mpr ⟨r,hx⟩)
      exact ⟨x.val,(SRestrict.memAmbient g U ⟨x.val,h⟩).mpr x.property,hx⟩
    let : Finite (Active D (Subtype.val : (f ⁻¹' U) → M)) := active.to_subtype
    obtain ⟨e,he⟩ := boxProduct D hX hw hq hf hs hp B
    exact ⟨U,e,he,fun h => ⟨fun x => h.false (e.symm x).1⟩⟩
  refine ⟨⟨fam,fun p => ?_⟩,around,fun fin => finiteProduct D hX hw hq hf hs hp⟩
  obtain ⟨U,e,he,_⟩ := around p
  exact ⟨U,e,he⟩

end
end JointTopology.Whitney
