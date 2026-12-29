import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.LocalNormalization
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.CompareNormalization
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.NormalizationImage
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D02_NULLSTELLENSATZ
import Mathlib.Geometry.RingedSpace.Stalks
import Mathlib.Topology.Sheaves.SheafCondition.Sites
import Mathlib.Topology.LocalAtTarget
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D02_NORMALIZATION
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.LocalNormalization
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.SpaceCharts
import Mathlib.Topology.Compactness.SigmaCompact

open TopologicalSpace Topology Set
universe u
namespace FourVolumes.AN05.Normalization
variable {X Y Z : TopCat.{u}} {A : ComplexSpace X} {B : ComplexSpace Y} {C : ComplexSpace Z}

theorem secondCountable (f : HolomorphicMorphism B A) (hf : FiniteHolomorphic f)
    [SecondCountableTopology X] : SecondCountableTopology Y := by
  let := A.hausdorff
  let := SpaceCharts.compactCharts A
  let : SigmaCompactSpace Y :=
    ⟨⟨fun n => f.map ⁻¹' compactCovering X n,
      fun n => hf.1 _ (isCompact_compactCovering X n), by
        rw [← preimage_iUnion, iUnion_compactCovering, preimage_univ]⟩⟩
  choose n e he using B.cover
  obtain ⟨s,hs,hcov⟩ := countable_cover_nhds_of_sigmaCompact
    (f := fun y => ((e y).domain : Set Y)) fun y => (e y).domain.isOpen.mem_nhds (he y)
  let := hs.to_subtype
  let U : s → Set Y := fun y => (e y.val).domain
  let : ∀ y, SecondCountableTopology (U y) := fun y =>
    (e y.val).embedding.secondCountableTopology
  apply secondCountableTopology_of_countable_cover (U := U) (fun y => (e y.val).domain.isOpen)
  apply iUnion_eq_univ_iff.mpr
  intro y
  obtain ⟨z,hz,hy⟩ := mem_iUnion₂.mp (show y ∈ ⋃ x ∈ s, ((e x).domain : Set Y) by rw [hcov]; trivial)
  exact ⟨⟨z,hz⟩,hy⟩

theorem fiberEquiv (compare : Expected.compareNormalization.{u})
    (f : HolomorphicMorphism B A) (g : HolomorphicMorphism C A)
    (hf : IsNormalization f) (hg : IsNormalization g) (x : X) :
    Nonempty ({y : Y // f.map y = x} ≃ {z : Z // g.map z = x}) := by
  obtain ⟨h,⟨⟨w,_⟩,homeo,_⟩,_⟩ := compare f g hf hg
  refine ⟨Equiv.subtypeEquiv (Equiv.ofBijective h.map homeo.bijective) ?_⟩
  intro y
  change f.map y = x ↔ g.map (h.map y) = x
  rw [w]

/-- It suffices to compute all fibers on the particular space constructed by gluing. -/
theorem reduceToConstruction (compare : Expected.compareNormalization.{u})
    (imageIso : Expected.normalizationImage.{u})
    (construct : ∀ {X : TopCat.{u}} (A : ComplexSpace X), SpaceReduced A →
      ∃ (Y : TopCat.{u}) (B : ComplexSpace Y) (f : HolomorphicMorphism B A),
        IsNormalization f ∧ ∀ (x : X) (n : ℕ) (e : AnalyticChart A.toLocalComplexSheaf n)
          (hx : x ∈ e.domain), Nonempty ({y : Y // f.map y = x} ≃
            {T // GermBranch (ChartSetGerm e ⟨x,hx⟩) T})) :
    Expected.finiteNormalization.{u} := by
  refine ⟨?_,compare,imageIso,?_⟩
  · intro X A h
    obtain ⟨Y,B,f,hf,_⟩ := construct A h
    exact ⟨Y,B,f,hf,fun _ => secondCountable f hf.2.2.1⟩
  · intro X Y A B f hf x n e hx
    obtain ⟨Z,C,g,hg,counts⟩ := construct A hf.1
    obtain ⟨a⟩ := fiberEquiv compare f g hf hg x
    obtain ⟨b⟩ := counts x n e hx
    exact ⟨a.trans b⟩

open Opposite CategoryTheory

private lemma natural {F G : Rings X} (p : F ⟶ G) {V W : Opens X} (i : W ⟶ V)
    (s : Scalars F V) :
    p.hom.app (op W) (F.obj.map i.op s) = G.obj.map i.op (p.hom.app (op V) s) :=
  ConcreteCategory.congr_hom (p.hom.naturality i.op) s

/-- Local inverses to the pullback on sections agree on all pairwise intersections. -/
theorem bijectiveOfCover {F G : Rings X} (p : F ⟶ G) {ι : Type u}
    (U : ι → Opens X) (V : Opens X) (j : ∀ i, U i ⟶ V) (cover : V ≤ iSup U)
    (bij : ∀ i, ∀ W : Opens X, W ≤ U i → Function.Bijective (p.hom.app (op W))) :
    Function.Bijective (p.hom.app (op V)) := by
  constructor
  · intro s t h
    apply TopCat.Sheaf.eq_of_locally_eq' F U V j cover s t
    intro i
    apply (bij i _ le_rfl).1
    rw [natural, natural, h]
  · intro t
    choose s hs using fun i => (bij i _ le_rfl).2 (G.obj.map (j i).op t)
    have compat : TopCat.Presheaf.IsCompatible F.obj U s := by
      intro i k
      apply (bij i _ inf_le_left).1
      rw [natural, natural, hs, hs, ← ConcreteCategory.comp_apply,
        ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Functor.map_comp]
      rfl
    obtain ⟨a,ha,_⟩ := TopCat.Sheaf.existsUnique_gluing' F U V j cover s compat
    refine ⟨a,TopCat.Sheaf.eq_of_locally_eq' G U V j cover _ _ ?_⟩
    intro i
    rw [← natural, ha, hs]

theorem regularPullback (f : HolomorphicMorphism B A)
    (h : ∀ x : X, ∃ U : Opens X, x ∈ U ∧
      ∀ W : Opens X, W ≤ regPart A U → Function.Bijective (f.pull.hom.app (op W)))
    (V : Opens X) (hv : V ≤ regularLocus A) : Function.Bijective (f.pull.hom.app (op V)) := by
  choose U hu hb using h
  apply bijectiveOfCover f.pull (fun x => V ⊓ U x) V (fun x => Opens.infLELeft _ _)
  · intro x hx
    exact Opens.mem_iSup.mpr ⟨x,hx,hu x⟩
  · intro x W hw
    exact hb x W (le_inf (hw.trans inf_le_right) (hw.trans (inf_le_left.trans hv)))

/-- Properness can be checked using compact subsets of the base patches. -/
theorem finiteOfLocal (f : HolomorphicMorphism B A)
    (h : ∀ x : X, ∃ U : Opens X, x ∈ U ∧
      (∀ K : Set X, K ⊆ U → IsCompact K → IsCompact (f.map ⁻¹' K)) ∧
      Set.Finite {y : Y | f.map y = x}) : FiniteHolomorphic f := by
  let := A.hausdorff
  let := SpaceCharts.compactCharts A
  choose U hu hk hf using h
  have cover : IsOpenCover U :=
    IsOpenCover.mk (top_unique fun x _ => Opens.mem_iSup.mpr ⟨x,hu x⟩)
  have closed : IsClosedMap f.map := by
    apply cover.isClosedMap_iff_restrictPreimage.mpr
    intro i
    let := (U i).isOpen.locallyCompactSpace
    apply IsProperMap.isClosedMap
    refine isProperMap_iff_isCompact_preimage.mpr ⟨f.map.hom.continuous.restrictPreimage,?_⟩
    intro K hK
    rw [IsEmbedding.subtypeVal.isCompact_iff, image_val_preimage_restrictPreimage]
    exact hk i _ (fun _ ⟨y,_,e⟩ => e ▸ y.property) (hK.image continuous_subtype_val)
  have proper : IsProperMap f.map := isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨f.map.hom.continuous,closed,fun x => (hf x).isCompact⟩
  exact ⟨fun _ hc => proper.isCompact_preimage hc,hf⟩

theorem regularHomeomorph (f : HolomorphicMorphism B A) (hf : FiniteHolomorphic f)
    (h : ∀ x : X, RegularPoint A x → ∃! y : Y, f.map y = x) :
    IsHomeomorph (fun y : {y : Y // f.map y ∈ regularLocus A} =>
      (⟨f.map y.val,y.property⟩ : regularLocus A)) := by
  have closed := (SpaceCharts.properClosed B A f.map hf.1).1
  have cl := closed.restrictPreimage (regularLocus A : Set X)
  refine isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
    ⟨f.map.hom.continuous.restrictPreimage,cl,?_,?_⟩
  · intro y z he
    exact Subtype.ext ((h _ z.property).unique (congrArg Subtype.val he) rfl)
  · intro x
    obtain ⟨y,hy,_⟩ := h x.val x.property
    exact ⟨⟨y,hy.symm ▸ x.property⟩,Subtype.ext hy⟩

/-- Conditions on a map above U. No condition away from the inverse image
is needed, so a graph constructed over a larger neighborhood is allowed. -/
structure Patch (f : HolomorphicMorphism B A) (U : Opens X) : Prop where
  normal : ∀ y, f.map y ∈ U → NormalAt B y
  compact : ∀ K : Set X, K ⊆ U → IsCompact K → IsCompact (f.map ⁻¹' K)
  finite : ∀ x ∈ U, Set.Finite {y : Y | f.map y = x}
  onto : ∀ x ∈ U, ∃ y, f.map y = x
  singleton : ∀ x ∈ U, RegularPoint A x → ∃! y, f.map y = x
  sections : ∀ W : Opens X, W ≤ regPart A U → Function.Bijective (f.pull.hom.app (op W))
  dense : f.map ⁻¹' (U : Set X) ⊆ closure (f.map ⁻¹' (regPart A U : Set X))

theorem ofPatches (f : HolomorphicMorphism B A) (hA : SpaceReduced A)
    (h : ∀ x : X, ∃ U : Opens X, x ∈ U ∧ Patch f U) : IsNormalization f := by
  choose U hu p using h
  have normal : ∀ y, NormalAt B y := fun y => (p _).normal y (hu (f.map y))
  have finite := finiteOfLocal f fun x => ⟨U x,hu x,(p x).compact,(p x).finite x (hu x)⟩
  refine ⟨hA,⟨?_,normal⟩,finite,fun x => (p x).onto x (hu x),
    ⟨regularHomeomorph f finite (fun x => (p x).singleton x (hu x)),
      regularPullback f (fun x => ⟨U x,hu x,(p x).sections⟩)⟩,?_⟩
  · intro y
    let := (normal y).1
    exact (inferInstance : IsReduced (LocalAnalyticRing B y))
  · intro y
    exact closure_mono (fun _ hy => hy.2) ((p (f.map y)).dense (hu (f.map y)))

theorem irreduciblePatch (graphs : Expected.localNormalization.{u}) (A : ComplexSpace X)
    (ha : SpaceReduced A) (x : X)
    (hi : _root_.IsDomain (LocalAnalyticRing A x) ∨
      ∃ (n : ℕ) (e : AnalyticChart A.toLocalComplexSheaf n) (hx : x ∈ e.domain)
        (S : OriginGerm n), IrreducibleGerm S ∧
          RepresentsGerm S {z | z + e.coord ⟨x,hx⟩ ∈ Set.range e.coord}) :
    ∃ (Z : TopCat.{u}) (C : ComplexSpace Z) (f : HolomorphicMorphism C A)
      (V : Opens X), x ∈ V ∧ Patch f V ∧ ∃! y : Z, f.map y = x := by
  obtain ⟨U,hx,r,_,D,C,f,_,_,_,proj,fin,sur,one,dense,homeo,bij,V,hv,le,norm⟩ :=
    graphs A ha x hi
  have onto : ∀ a ∈ U, ∃ y : D, f.map y = a := by
    intro a h
    obtain ⟨w,hw⟩ := sur ⟨a,h⟩
    exact ⟨⟨_,hw⟩,proj _⟩
  have coord : ∀ (a : U) (y : D), f.map y = a.val → y.val.1 = a :=
    fun a y h => Subtype.ext ((proj y).symm.trans h)
  refine ⟨TopCat.of D,C,f,V,hv,⟨norm,?_,?_,fun a h => onto a (le h),?_,?_,?_⟩,?_⟩
  · intro K hK hc
    have hk : IsCompact ((Subtype.val : U → X) ⁻¹' K) :=
      (IsInducing.subtypeVal.isCompact_preimage_iff
        (fun a h => ⟨⟨a,le (hK h)⟩,rfl⟩)).mpr hc
    rw [Subtype.isCompact_iff]
    convert fin.1 _ hk using 1
    ext p
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,show y.val.1.val ∈ K from proj y ▸ (show f.map y ∈ K from hy)⟩
    · rintro ⟨hp,h⟩
      exact ⟨⟨p,hp⟩,show f.map ⟨p,hp⟩ ∈ K by rw [proj]; exact h,rfl⟩
  · intro a ha'
    let b : U := ⟨a,le ha'⟩
    apply (fin.2 b).of_injOn (f := fun y : D => y.val.2)
    · intro y hy
      change (b,y.val.2) ∈ D
      rw [← coord b y hy]
      exact y.property
    · intro y hy z hz eq
      exact Subtype.ext (Prod.ext ((coord b y hy).trans (coord b z hz).symm) eq)
  · intro a ha' hr
    obtain ⟨y,hy⟩ := onto a (le ha')
    refine ⟨y,hy,fun z hz => ?_⟩
    have reg : ∀ t : D, f.map t = a → RegularPoint A t.val.1.val :=
      fun t ht => ((proj t).symm.trans ht).symm ▸ hr
    exact congrArg Subtype.val (homeo.injective
      (a₁ := ⟨z,reg z hz⟩) (a₂ := ⟨y,reg y hy⟩)
      (Subtype.ext (((proj z).symm.trans hz).trans (hy.symm.trans (proj y)))))
  · exact fun W h => bij W (h.trans (inf_le_inf le le_rfl))
  · have hd : Dense (f.map ⁻¹' (regularLocus A : Set X)) := by
      apply dense.mono
      intro y hy
      change f.map y ∈ regularLocus A
      rw [proj]
      exact hy
    exact hd.open_subset_closure_inter (V.isOpen.preimage f.map.hom.continuous)
  · obtain ⟨w,hw,uniq⟩ := one
    refine ⟨⟨_,hw⟩,proj _,fun y hy => Subtype.ext (Prod.ext (coord ⟨x,hx⟩ y hy) ?_)⟩
    apply uniq
    rw [← coord ⟨x,hx⟩ y hy]
    exact y.property

/-- Models are already restricted to the designated opens. Transitions
are defined precisely where the base point lies in the second open. -/
structure Atlas (X : TopCat.{u}) where
  U : X → Opens X
  center : ∀ i, i ∈ U i
  D : X → TopCat.{u}
  haus : ∀ i, T2Space (D i)
  p : ∀ i, D i ⟶ X
  inside : ∀ i y, p i y ∈ U i
  changeChart : ∀ i j, {y : D i // p i y ∈ U j} → D j
  cont : ∀ i j, Continuous (changeChart i j)
  over : ∀ i j y, p j (changeChart i j y) = p i y.val
  self : ∀ i y, changeChart i i ⟨y,inside i y⟩ = y
  cocycle : ∀ i j k (y : {y : D i // p i y ∈ U j}) (h : p i y.val ∈ U k),
    changeChart j k ⟨changeChart i j y, by rw [over]; exact h⟩ = changeChart i k ⟨y.val,h⟩

namespace Atlas
variable (a : Atlas X)

def relation : Setoid (Σ i, a.D i) where
  r y z := ∃ h : a.p y.1 y.2 ∈ a.U z.1, a.changeChart y.1 z.1 ⟨y.2,h⟩ = z.2
  iseqv := by
    constructor
    · exact fun y => ⟨_,a.self _ _⟩
    · rintro ⟨i,y⟩ ⟨j,z⟩ ⟨h,e⟩
      dsimp only at h e ⊢
      subst z
      refine ⟨by rw [a.over]; exact a.inside i y,?_⟩
      exact (a.cocycle i j i ⟨y,h⟩ (a.inside i y)).trans (a.self i y)
    · rintro ⟨i,y⟩ ⟨j,z⟩ ⟨k,w⟩ ⟨h,e⟩ ⟨l,f⟩
      dsimp only at h e l f ⊢
      subst z
      rw [a.over] at l
      exact ⟨l,(a.cocycle i j k ⟨y,h⟩ l).symm.trans f⟩

abbrev Total := Quotient a.relation

def incl (i : X) (y : a.D i) : a.Total := Quotient.mk a.relation ⟨i,y⟩

def base : a.Total → X :=
  Quotient.lift (fun y => a.p y.1 y.2) (by
    rintro y z ⟨h,e⟩
    exact (a.over _ _ ⟨y.2,h⟩).symm.trans (congrArg (a.p z.1) e))

theorem baseContinuous : Continuous a.base := by
  apply continuous_quot_lift
  exact continuous_sigma fun i => (a.p i).hom.continuous

theorem rangeIncl (i : X) : range (a.incl i) = a.base ⁻¹' (a.U i : Set X) := by
  ext y
  constructor
  · rintro ⟨z,rfl⟩
    exact a.inside i z
  · induction y using Quotient.inductionOn with
    | _ y =>
      intro h
      exact ⟨a.changeChart _ i ⟨y.2,h⟩,Eq.symm (Quotient.sound ⟨h,rfl⟩)⟩

theorem embedding (i : X) : IsOpenEmbedding (a.incl i) := by
  apply isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
  refine ⟨continuous_coinduced_rng.comp continuous_sigmaMk,?_,?_⟩
  · intro y z h
    obtain ⟨_,e⟩ := Quotient.exact h
    exact (a.self i y).symm.trans e
  · intro S hS
    change IsOpen ((Quotient.mk a.relation) ⁻¹' (a.incl i '' S))
    apply isOpen_sigma_iff.mpr
    intro j
    have ho := (a.U i).isOpen.preimage (a.p j).hom.continuous
    convert ho.isOpenMap_subtype_val _ (hS.preimage (a.cont j i)) using 1
    ext y
    constructor
    · rintro ⟨z,hz,e⟩
      obtain ⟨h,f⟩ := Quotient.exact e.symm
      exact ⟨⟨y,h⟩,show a.changeChart j i ⟨y,h⟩ ∈ S from f.symm ▸ hz,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨a.changeChart j i z,hz,Eq.symm (Quotient.sound ⟨z.property,rfl⟩)⟩

theorem hausdorff [T2Space X] : T2Space a.Total := by
  constructor
  intro y z ne
  by_cases h : a.base y = a.base z
  · let i := a.base y
    have hy : y ∈ range (a.incl i) := by rw [a.rangeIncl]; exact a.center _
    have hz : z ∈ range (a.incl i) := by
      rw [a.rangeIncl]
      exact show a.base z ∈ a.U i by rw [← h]; exact a.center _
    obtain ⟨v,hv⟩ := hy
    obtain ⟨w,hw⟩ := hz
    let := a.haus i
    obtain ⟨S,T,hs,ht,vs,wt,d⟩ := t2_separation (show v ≠ w from
      fun e => ne (hv.symm.trans ((congrArg _ e).trans hw)))
    have emb := a.embedding i
    exact ⟨_,_,emb.isOpenMap S hs,emb.isOpenMap T ht,⟨_,vs,hv⟩,⟨_,wt,hw⟩,
      disjoint_image_of_injective emb.injective d⟩
  · obtain ⟨S,T,hs,ht,ys,zt,d⟩ := t2_separation h
    exact ⟨_,_,hs.preimage a.baseContinuous,ht.preimage a.baseContinuous,ys,zt,d.preimage _⟩

theorem fiber (x : X) : Nonempty ({y : a.D x // a.p x y = x} ≃
    {y : a.Total // a.base y = x}) := by
  let m : {y : a.D x // a.p x y = x} → {y : a.Total // a.base y = x} :=
    fun y => ⟨a.incl x y.val,y.property⟩
  refine ⟨Equiv.ofBijective m ⟨fun y z e =>
    Subtype.ext ((a.embedding x).injective (congrArg Subtype.val e)),?_⟩⟩
  intro y
  have hy : y.val ∈ range (a.incl x) := by
    rw [a.rangeIncl]
    change a.base y.val ∈ a.U x
    rw [y.property]
    exact a.center x
  obtain ⟨z,hz⟩ := hy
  exact ⟨⟨z,(congrArg a.base hz).trans y.property⟩,Subtype.ext hz⟩

private theorem agreeOver {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    [T2Space N] (p : M → X) (q : N → X) (R : Set X) (hd : Dense (p ⁻¹' R))
    (uniq : ∀ y z, q y ∈ R → q y = q z → y = z)
    {W : Set M} (ho : IsOpen W) (f g : W → N) (hf : Continuous f) (hg : Continuous g)
    (e : ∀ y, q (f y) = p y.val) (d : ∀ y, q (g y) = p y.val) : f = g := by
  have h := hd.preimage ho.isOpenMap_subtype_val
  have sub : Subtype.val ⁻¹' (p ⁻¹' R) ⊆ {y : W | f y = g y} :=
    fun y hy => uniq _ _ (by rw [e]; exact hy) ((e y).trans (d y).symm)
  funext y
  exact closure_minimal sub (isClosed_eq hf hg) (h y)

/-- Density and the singleton property force the transition identities
on the entire overlaps, even above singular points. -/
def ofTransitions (U : X → Opens X) (center : ∀ i, i ∈ U i)
    (D : X → TopCat.{u}) (haus : ∀ i, T2Space (D i))
    (p : ∀ i, D i ⟶ X) (inside : ∀ i y, p i y ∈ U i)
    (t : ∀ i j, {y : D i // p i y ∈ U j} → D j)
    (cont : ∀ i j, Continuous (t i j)) (over : ∀ i j y, p j (t i j y) = p i y.val)
    (R : Set X) (hd : ∀ i, Dense (p i ⁻¹' R))
    (uniq : ∀ i y z, p i y ∈ R → p i y = p i z → y = z) : Atlas X where
  U := U
  center := center
  D := D
  haus := haus
  p := p
  inside := inside
  changeChart := t
  cont := cont
  over := over
  self := by
    intro i y
    let := haus i
    exact congrFun (agreeOver (p i) (p i) R (hd i) (uniq i)
      ((U i).isOpen.preimage (p i).hom.continuous) (t i i) Subtype.val
      (cont i i) continuous_subtype_val (over i i) (fun _ => rfl)) ⟨y,inside i y⟩
  cocycle := by
    intro i j k y h
    let := haus k
    let W := (p i ⁻¹' (U j : Set X)) ∩ (p i ⁻¹' (U k : Set X))
    have ho : IsOpen W := ((U j).isOpen.preimage (p i).hom.continuous).inter
      ((U k).isOpen.preimage (p i).hom.continuous)
    let l : W → {z : D i // p i z ∈ U j} := fun z => ⟨z.val,z.property.1⟩
    let m : W → {z : D j // p j z ∈ U k} := fun z =>
      ⟨t i j (l z),by rw [over]; exact z.property.2⟩
    let r : W → {z : D i // p i z ∈ U k} := fun z => ⟨z.val,z.property.2⟩
    have cl : Continuous l := continuous_subtype_val.subtype_mk _
    have cm : Continuous m := ((cont i j).comp cl).subtype_mk _
    have cr : Continuous r := continuous_subtype_val.subtype_mk _
    refine congrFun (agreeOver (p i) (p k) R (hd i) (uniq k) ho
      (t j k ∘ m) (t i k ∘ r) ((cont j k).comp cm) ((cont i k).comp cr)
      (fun z => (over j k (m z)).trans (over i j (l z))) (fun z => over i k (r z)))
      (⟨y.val,y.property,h⟩ : W)

theorem preimage (i : X) (K : Set X) (h : K ⊆ a.U i) :
    a.base ⁻¹' K = a.incl i '' (a.p i ⁻¹' K) := by
  ext y
  constructor
  · intro hy
    have hm : y ∈ range (a.incl i) := by rw [a.rangeIncl]; exact h hy
    obtain ⟨z,rfl⟩ := hm
    exact ⟨z,hy,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    exact hz

/-- Once the analytic structure and pullback have descended, only normality
and the regular section maps need to be checked on the resulting space. -/
theorem normalization (A : ComplexSpace X) (ha : SpaceReduced A)
    (B : ∀ i, ComplexSpace (a.D i)) (f : ∀ i, HolomorphicMorphism (B i) A)
    (ep : ∀ i, (f i).map = a.p i) (patch : ∀ i, Patch (f i) (a.U i))
    (C : ComplexSpace (TopCat.of a.Total)) (g : HolomorphicMorphism C A)
    (eg : ∀ y, g.map y = a.base y)
    (hn : ∀ i y, NormalAt C (a.incl i y))
    (hs : ∀ i (W : Opens X), W ≤ regPart A (a.U i) →
      Function.Bijective (g.pull.hom.app (op W))) : IsNormalization g := by
  have eq (i : X) (z : a.D i) : g.map (a.incl i z) = (f i).map z := by
    rw [eg,ep]; rfl
  have pre (i : X) (K : Set X) (h : K ⊆ a.U i) :
      g.map ⁻¹' K = a.incl i '' ((f i).map ⁻¹' K) := by
    rw [ep,← a.preimage i K h]
    exact congrArg (fun p : a.Total → X => p ⁻¹' K) (funext eg)
  apply ofPatches g ha
  intro i
  have liftY (y : a.Total) (hy : g.map y ∈ a.U i) : ∃ z, a.incl i z = y := by
    change y ∈ range (a.incl i)
    rw [a.rangeIncl]
    exact show a.base y ∈ a.U i by rwa [← eg]
  refine ⟨a.U i,a.center i,⟨?_,?_,?_,?_,?_,hs i,?_⟩⟩
  · intro y hy
    obtain ⟨z,rfl⟩ := liftY y hy
    exact hn i z
  · intro K h hc
    rw [pre i K h]
    exact ((patch i).compact K h hc).image (a.embedding i).continuous
  · intro x hx
    change (g.map ⁻¹' {x}).Finite
    rw [pre i {x} (singleton_subset_iff.mpr hx)]
    exact ((patch i).finite x hx).image _
  · intro x hx
    obtain ⟨z,hz⟩ := (patch i).onto x hx
    exact ⟨_,(eq i z).trans hz⟩
  · intro x hx hr
    obtain ⟨z,hz,uniq⟩ := (patch i).singleton x hx hr
    refine ⟨_,(eq i z).trans hz,fun y hy => ?_⟩
    obtain ⟨w,rfl⟩ := liftY y (by rw [hy]; exact hx)
    exact congrArg _ (uniq w ((eq i w).symm.trans hy))
  · rw [pre i _ Subset.rfl,pre i _ (show (regPart A (a.U i) : Set X) ⊆ a.U i from
      fun _ h => h.1)]
    exact (image_mono (patch i).dense).trans
      (image_closure_subset_closure_image (a.embedding i).continuous)

end Atlas

namespace Restriction
noncomputable section
open AlgebraicGeometry TopCat.Presheaf
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
variable (A : ComplexSpace X) (U : Opens X)

abbrev incl : TopCat.of U ⟶ X := U.inclusion'
abbrev extend (W : Opens (TopCat.of U)) : Opens X := U.isOpenEmbedding.functor.obj W

def ring : Rings (TopCat.of U) :=
  ⟨U.isOpenEmbedding.functor.op ⋙ A.ring.obj,
    TopCat.Presheaf.isSheaf_of_isOpenEmbedding U.isOpenEmbedding A.ring.property⟩

abbrev ps : PresheafedSpace RingCat.{u} := ⟨X,A.ring.obj⟩

def stalk (x : U) : analyticStalk (ring A U) x ≃+* analyticStalk A.ring x.val :=
  ((ps A).restrictStalkIso (f := incl U) U.isOpenEmbedding x).ringCatIsoToRingEquiv

lemma stalk_germ (W : Opens (TopCat.of U)) (x : U) (h : x ∈ W)
    (s : Scalars (ring A U) W) :
    stalk A U x (germ (ring A U).obj W x h s) =
      germ A.ring.obj (extend U W) x.val ⟨x,h,rfl⟩ s :=
  ConcreteCategory.congr_hom (PresheafedSpace.restrictStalkIso_hom_eq_germ
    (ps A) (f := incl U) U.isOpenEmbedding W x h) s

def sheaf : LocalComplexSheaf (TopCat.of U) where
  ring := ring A U
  comm W := A.comm (extend U W)
  scalar W := A.scalar (extend U W)
  natural i := A.natural (U.isOpenEmbedding.functor.map i)
  localRing x := by
    let := A.localRing x.val
    let := (stalk A U x).toRingHom.domain_nontrivial
    exact IsLocalRing.of_surjective' (stalk A U x).symm.toRingHom (stalk A U x).symm.surjective

variable {A U} {n : ℕ}
abbrev dom (U : Opens X) (e : AnalyticChart A.toLocalComplexSheaf n) :=
  (Opens.map (incl U)).obj e.domain

abbrev into (U : Opens X) (e : AnalyticChart A.toLocalComplexSheaf n) (x : dom U e) :
    e.domain := ⟨x.val.val,x.property⟩

lemma ambientExists (U : Opens X) (e : AnalyticChart A.toLocalComplexSheaf n) :
    ∃ V : Opens (Cn n), V ≤ e.ambient ∧ ∀ y : e.domain, e.coord y ∈ V ↔ y.val ∈ U := by
  obtain ⟨S,o,eq⟩ := e.embedding.isInducing.isOpen_iff.mp
    (U.isOpen.preimage (continuous_subtype_val (p := fun x => x ∈ e.domain)))
  refine ⟨⟨S ∩ e.ambient,o.inter e.ambient.isOpen⟩,inter_subset_right,fun y => ?_⟩
  exact (and_iff_left (e.inside y)).trans (Set.ext_iff.mp eq y)

def back (U W : Opens X) : extend U ((Opens.map (incl U)).obj W) ⟶ W :=
  homOfLE (by rintro _ ⟨x,h,rfl⟩; exact h)

def chart (U : Opens X) (e : AnalyticChart A.toLocalComplexSheaf n) :
    AnalyticChart (sheaf A U) n where
  domain := dom U e
  coord := e.coord ∘ into U e
  embedding := e.embedding.comp
    ((IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).codRestrict _ _)
  ambient := (ambientExists U e).choose
  count := e.count
  eqn := e.eqn
  holo i := (holomorphicIff (ambientExists U e).choose.isOpen).mpr
    ((powerDifferentiable (e.holo i)).mono (ambientExists U e).choose_spec.1)
  inside y := ((ambientExists U e).choose_spec.2 _).mpr y.val.property
  image := by
    ext z
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨((ambientExists U e).choose_spec.2 (into U e y)).mpr y.val.property,
        (show e.coord (into U e y) ∈ {z | z ∈ e.ambient ∧ ∀ i, e.eqn i z = 0} by
          rw [← e.image]; exact ⟨_,rfl⟩).2⟩
    · rintro ⟨hz,h⟩
      have m : z ∈ range e.coord := by
        rw [e.image]
        exact ⟨(ambientExists U e).choose_spec.1 hz,h⟩
      obtain ⟨y,rfl⟩ := m
      exact ⟨⟨⟨y.val,((ambientExists U e).choose_spec.2 y).mp hz⟩,y.property⟩,rfl⟩
  proj y := (stalk A U y.val).symm.toRingHom.comp (e.proj (into U e y))
  onto y := (stalk A U y.val).symm.surjective.comp (e.onto (into U e y))
  kernel y g := by
    change (stalk A U y.val).symm (e.proj (into U e y) g) = 0 ↔ _
    rw [map_eq_zero_iff _ (stalk A U y.val).symm.injective]
    exact e.kernel _ _
  constants y c g h := by
    apply (stalk A U y.val).injective
    refine ((stalk A U y.val).apply_symm_apply _).trans ((e.constants _ c g h).trans ?_)
    refine Eq.trans ?_ (stalk_germ A U (dom U e) y.val y.property _).symm
    have eq := germ_res_apply A.ring.obj (back U e.domain) y.val.val
      ⟨y.val,y.property,rfl⟩ (A.scalar e.domain c)
    rw [A.natural] at eq
    exact eq.symm
  sections V f hf y h := by
    obtain ⟨W,l,s,m,t⟩ := e.sections V f hf (into U e y) h
    refine ⟨(Opens.map (incl U)).obj W,fun _ hy => l hy,
      A.ring.obj.map (back U W).op s,m,?_⟩
    intro z
    obtain ⟨hz,eq⟩ := t ⟨z.val.val,z.property⟩
    refine ⟨hz,?_⟩
    apply (stalk A U z.val).injective
    exact (stalk_germ A U _ z.val z.property _).trans
      ((germ_res_apply A.ring.obj (back U W) _ ⟨z.val,z.property,rfl⟩ s).trans
        (eq.trans ((stalk A U z.val).apply_symm_apply _).symm))

def space (A : ComplexSpace X) (U : Opens X) : ComplexSpace (TopCat.of U) where
  toLocalComplexSheaf := sheaf A U
  hausdorff := by
    let := A.hausdorff
    exact (inferInstance : T2Space U)
  cover x := by
    obtain ⟨n,e,h⟩ := A.cover x.val
    exact ⟨n,chart U e,h⟩

theorem reduced (h : SpaceReduced A) (U : Opens X) : SpaceReduced (space A U) := by
  intro x
  let := h x.val
  exact isReduced_of_injective (stalk A U x) (stalk A U x).injective

theorem normal (x : U) (h : NormalAt A x.val) : NormalAt (space A U) x := by
  let E : LocalAnalyticRing (space A U) x ≃+* LocalAnalyticRing A x.val := stalk A U x
  let := h.1
  let := h.2
  exact ⟨E.injective.isDomain E, IsIntegrallyClosed.of_equiv E.symm⟩

lemma extend_le (U : Opens X) (W : Opens (TopCat.of U)) : extend U W ≤ U := by
  rintro _ ⟨x,_,rfl⟩
  exact x.property

def liftPt (U : Opens X) (W : Opens (TopCat.of U)) (x : extend U W) : W :=
  ⟨⟨x.val,extend_le U W x.property⟩,by
    rcases x with ⟨_,z,h,rfl⟩
    exact h⟩

def identify (U : Opens X) (W : Opens (TopCat.of U)) : extend U W ≃ₜ W where
  toFun := liftPt U W
  invFun z := ⟨z.val.val,z.val,z.property,rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- Every chart of the open subspace also defines an ambient-space chart. -/
def push (A : ComplexSpace X) (U : Opens X) (e : AnalyticChart (sheaf A U) n) :
    AnalyticChart A.toLocalComplexSheaf n where
  domain := extend U e.domain
  coord := e.coord ∘ identify U e.domain
  embedding := e.embedding.comp (identify U e.domain).isEmbedding
  ambient := e.ambient
  count := e.count
  eqn := e.eqn
  holo := e.holo
  image := by rw [(identify U e.domain).surjective.range_comp, e.image]
  inside x := e.inside _
  proj x := (stalk A U (liftPt U e.domain x).val).toRingHom.comp (e.proj (liftPt U e.domain x))
  onto x := (stalk A U _).surjective.comp (e.onto (liftPt U e.domain x))
  kernel x g := by
    change stalk A U _ (e.proj (liftPt U e.domain x) g) = 0 ↔ _
    rw [map_eq_zero_iff _ (stalk A U _).injective]
    exact e.kernel _ _
  constants x c g h := by
    let y := liftPt U e.domain x
    exact (congrArg (stalk A U y.val) (e.constants y c g h)).trans
      (stalk_germ A U e.domain y.val y.property _)
  sections V f hf x hx := by
    let y := liftPt U e.domain x
    obtain ⟨W,l,s,m,t⟩ := e.sections V f hf y hx
    refine ⟨extend U W,(U.isOpenEmbedding.functor.map (homOfLE l)).le,s,⟨y.val,m,rfl⟩,?_⟩
    intro z
    let v := liftPt U W z
    obtain ⟨h,eq⟩ := t v
    exact ⟨h,(stalk_germ A U W v.val v.property s).symm.trans
      (congrArg (stalk A U v.val) eq)⟩

theorem regular (A : ComplexSpace X) (U : Opens X) (x : U) :
    RegularPoint (space A U) x ↔ RegularPoint A x.val := by
  constructor
  · rintro ⟨d,e,h,k⟩
    exact ⟨d,push A U e,⟨x,h,rfl⟩,k⟩
  · rintro ⟨d,e,h,k⟩
    exact ⟨d,chart U e,h,k⟩

lemma pull_germ (p : Y ⟶ X) (q : A.ring ⟶ directImage p B.ring)
    (W : Opens X) (y : Y) (h : p y ∈ W) (s : Scalars A.ring W) :
    analyticPullback B A p q y (germ A.ring.obj W (p y) h s) =
      germ B.ring.obj ((Opens.map p).obj W) y h (q.hom.app (op W) s) := by
  unfold analyticPullback
  erw [ConcreteCategory.comp_apply,stalkFunctor_map_germ_apply]
  exact ConcreteCategory.congr_hom (stalkPushforward_germ RingCat p B.ring.obj W y h) _

variable (f : HolomorphicMorphism B A) {V : Opens Y}
    (lands : ∀ y ∈ V, f.map y ∈ U)
def point (lands : ∀ y ∈ V, f.map y ∈ U) : TopCat.of V ⟶ TopCat.of U :=
  TopCat.ofHom ⟨fun y => ⟨f.map y.val,lands _ y.property⟩,
    (f.map.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

def cut (W : Opens (TopCat.of U)) :
    extend V ((Opens.map (point f lands)).obj W) ⟶ (Opens.map f.map).obj (extend U W) :=
  homOfLE (by
    rintro _ ⟨y,h,rfl⟩
    exact ⟨point f lands y,h,rfl⟩)

def pull : (space A U).ring ⟶ directImage (point f lands) (space B V).ring where
  hom := {
    app := fun W => f.pull.hom.app (op (extend U W.unop)) ≫ B.ring.obj.map (cut f lands W.unop).op
    naturality := by
      rintro W T i
      let j := U.isOpenEmbedding.functor.map i.unop
      let k := V.isOpenEmbedding.functor.map ((Opens.map (point f lands)).map i.unop)
      change A.ring.obj.map j.op ≫ f.pull.hom.app _ ≫ _ =
        (f.pull.hom.app _ ≫ _) ≫ B.ring.obj.map k.op
      rw [← Category.assoc, f.pull.hom.naturality,Category.assoc,Category.assoc]
      change _ ≫ B.ring.obj.map ((Opens.map f.map).map j).op ≫ _ = _
      erw [← Functor.map_comp, ← Functor.map_comp]
      rfl }

theorem pull_stalk (y : V) (b : analyticStalk (space A U).ring (point f lands y)) :
    stalk B V y (analyticPullback (space B V) (space A U) (point f lands) (pull f lands) y b) =
      analyticPullback B A f.map f.pull y.val (stalk A U (point f lands y) b) := by
  obtain ⟨W,h,s,rfl⟩ := exists_germ_eq (space A U).ring.obj b
  rw [pull_germ]
  refine (stalk_germ B V _ y h _).trans ?_
  have step := stalk_germ A U W (point f lands y) h s
  refine Eq.trans ?_ (congrArg (analyticPullback B A f.map f.pull y.val) step.symm)
  exact (germ_res_apply B.ring.obj (cut f lands W) y.val ⟨y,h,rfl⟩
    (f.pull.hom.app (op (extend U W)) s)).trans
    (pull_germ (A := A) (B := B) f.map f.pull (extend U W) y.val
      ⟨point f lands y,h,rfl⟩ s).symm

def morphism (lands : ∀ y ∈ V, f.map y ∈ U) : HolomorphicMorphism (space B V) (space A U) where
  map := point f lands
  pull := pull f lands
  scalar W c := by
    exact (congrArg (B.ring.obj.map (cut f lands W).op) (f.scalar (extend U W) c)).trans
      (B.natural (cut f lands W) c)
  localMap y b h := by
    have u := h.map (stalk B V y)
    erw [pull_stalk f lands y b] at u
    exact (congrArg IsUnit ((stalk A U (point f lands y)).symm_apply_apply b)).mp <| (f.localMap y.val _ u).map (stalk A U (point f lands y)).symm
  representative y := by
    obtain ⟨n,m,e,d,hy,S,F,hS,_,hf,_,rep⟩ := f.representative y.val
    let E := chart V e
    let D := chart U d
    let z : E.domain := ⟨y,hy⟩
    obtain ⟨h,eq,_⟩ := rep ⟨y.val,hy⟩ hS
    have mem : F (E.coord z) ∈ D.ambient := by
      change F (e.coord ⟨y.val,hy⟩) ∈ D.ambient
      rw [eq]
      exact D.inside ⟨point f lands y,h⟩
    let T := (S ∩ F ⁻¹' (D.ambient : Set (Cn m))) ∩ E.ambient
    have df := (holomorphicMapIff hf.1).mp hf
    have ot : IsOpen T :=
      (df.continuousOn.isOpen_inter_preimage hf.1 D.ambient.isOpen).inter E.ambient.isOpen
    refine ⟨n,m,E,D,hy,T,F,⟨⟨hS,mem⟩,E.inside z⟩,inter_subset_right,
      (holomorphicMapIff ot).mpr (df.mono fun _ ht => ht.1.1),fun _ ht => ht.1.2,?_⟩
    intro w hw
    obtain ⟨k,ke,rep'⟩ := rep (into V e w) hw.1.1
    refine ⟨k,ke,?_⟩
    intro g b hb
    obtain ⟨a,ha,ea⟩ := rep' g b hb
    refine ⟨a,ha,?_⟩
    apply (stalk B V w.val).injective
    refine ((stalk B V w.val).apply_symm_apply _).trans (ea.trans ?_)
    refine Eq.trans ?_ (pull_stalk f lands w.val _).symm
    exact congrArg (analyticPullback B A f.map f.pull w.val.val)
      ((stalk A U (point f lands w.val)).apply_symm_apply _).symm

abbrev above (U : Opens X) := (Opens.map f.map).obj U

def over (U : Opens X) : HolomorphicMorphism (space B (above f U)) (space A U) :=
  morphism f (fun _ h => h)

lemma resBijective {P Q : Opens Y} (i : P ⟶ Q) (h : Q ≤ P) :
    Function.Bijective (B.ring.obj.map i.op) := by
  have eq : P = Q := le_antisymm i.le h
  subst Q
  have e : i.op = 𝟙 (op P) := Subsingleton.elim _ _
  rw [e,B.ring.obj.map_id]
  exact Function.bijective_id

theorem over_sections {T : Opens X} (p : Patch f T) (l : U ≤ T)
    (W : Opens (TopCat.of U)) (h : W ≤ regularLocus (space A U)) :
    Function.Bijective ((over f U).pull.hom.app (op W)) := by
  have hw : extend U W ≤ regPart A T := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨l x.property,(regular A U x).mp (h hx)⟩
  let i := cut f (V := above f U) (U := U) (fun _ h => h) W
  have inv : (Opens.map f.map).obj (extend U W) ≤
      extend (above f U) ((Opens.map (over f U).map).obj W) := by
    intro y hy
    have m := extend_le U W hy
    refine ⟨⟨y,m⟩,?_,rfl⟩
    obtain ⟨x,hx,ex⟩ := hy
    change (over f U).map ⟨y,m⟩ ∈ W
    exact (show x = (over f U).map ⟨y,m⟩ from Subtype.ext ex) ▸ hx
  exact (resBijective (B := B) i inv).comp (p.sections _ hw)

theorem over_normalization (ha : SpaceReduced A) {T : Opens X} (p : Patch f T) (l : U ≤ T) :
    IsNormalization (over f U) := by
  apply ofPatches _ (reduced ha U)
  intro x
  refine ⟨⊤,trivial,⟨?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro y _
    exact normal y (p.normal _ (l y.property))
  · intro K _ hc
    rw [Subtype.isCompact_iff]
    change IsCompact (Subtype.val '' (U : Set X).restrictPreimage f.map ⁻¹' K)
    rw [image_val_preimage_restrictPreimage]
    exact p.compact _ (by rintro _ ⟨a,_,rfl⟩; exact l a.property)
      (hc.image continuous_subtype_val)
  · intro a _
    apply (p.finite _ (l a.property)).of_injOn (f := fun y : above f U => y.val)
    · intro y hy
      exact congrArg (fun z : U => z.val) (show (over f U).map y = a from hy)
    · exact Subtype.val_injective.injOn
  · intro a _
    obtain ⟨y,hy⟩ := p.onto _ (l a.property)
    exact ⟨⟨y,show f.map y ∈ U by rw [hy]; exact a.property⟩,Subtype.ext hy⟩
  · intro a _ hr
    obtain ⟨y,hy,k⟩ := p.singleton _ (l a.property) ((regular A U a).mp hr)
    exact ⟨⟨y,show f.map y ∈ U by rw [hy]; exact a.property⟩,Subtype.ext hy,
      fun z hz => Subtype.ext (k _ (congrArg Subtype.val hz))⟩
  · exact fun W h => over_sections f p l W (h.trans inf_le_right)
  · intro y _
    have hd := (above f U).isOpen.isOpenMap_subtype_val.preimage_closure_subset_closure_preimage
      (s := f.map ⁻¹' (regPart A T : Set X))
    refine closure_mono ?_ (hd (show y.val ∈ closure (f.map ⁻¹' (regPart A T : Set X)) from
      p.dense (l y.property)))
    intro z hz
    exact ⟨trivial,(regular A U ((over f U).map z)).mpr hz.2⟩

theorem compareOver (cmp : Expected.compareNormalization.{u})
    (g : HolomorphicMorphism C A) (ha : SpaceReduced A) {S T : Opens X}
    (hf : Patch f S) (hg : Patch g T) (l : U ≤ S) (r : U ≤ T) :
    ∃! h : HolomorphicMorphism (space B (above f U)) (space C (above g U)),
      NormalizationTriangle (over f U) (over g U) h ∧ IsHomeomorph h.map ∧
        ∀ W, Function.Bijective (h.pull.hom.app (op W)) :=
  cmp _ _ (over_normalization f ha hf l) (over_normalization g ha hg r)

def baseMap (V : Opens Y) : TopCat.of V ⟶ X := incl V ≫ f.map

def sourcePull (V : Opens Y) : A.ring ⟶ directImage (baseMap f V) (space B V).ring where
  hom := {
    app := fun W => f.pull.hom.app W ≫ B.ring.obj.map (back V (above f W.unop)).op
    naturality := by
      intro W T i
      let k := V.isOpenEmbedding.functor.map ((Opens.map (baseMap f V)).map i.unop)
      change A.ring.obj.map i ≫ f.pull.hom.app _ ≫ _ =
        (f.pull.hom.app _ ≫ _) ≫ B.ring.obj.map k.op
      rw [← Category.assoc, f.pull.hom.naturality,Category.assoc,Category.assoc]
      change _ ≫ B.ring.obj.map ((Opens.map f.map).map i.unop).op ≫ _ = _
      erw [← Functor.map_comp, ← Functor.map_comp]
      rfl }

theorem sourceStalk (y : V) (b : analyticStalk A.ring (f.map y.val)) :
    stalk B V y (analyticPullback (space B V) A (baseMap f V) (sourcePull f V) y b) =
      analyticPullback B A f.map f.pull y.val b := by
  obtain ⟨W,h,s,rfl⟩ := exists_germ_eq A.ring.obj b
  refine (congrArg (stalk B V y) (pull_germ (A := A) (B := space B V)
    (baseMap f V) (sourcePull f V) W y h s)).trans ?_
  refine (stalk_germ B V _ y h _).trans ?_
  exact (germ_res_apply B.ring.obj (back V (above f W)) y.val ⟨y,h,rfl⟩
    (f.pull.hom.app (op W) s)).trans
    (pull_germ (A := A) (B := B) f.map f.pull W y.val h s).symm

def source (V : Opens Y) : HolomorphicMorphism (space B V) A where
  map := baseMap f V
  pull := sourcePull f V
  scalar W c := (congrArg (B.ring.obj.map (back V (above f W)).op) (f.scalar W c)).trans
    (B.natural (back V (above f W)) c)
  localMap y b h := by
    have u := h.map (stalk B V y)
    erw [sourceStalk f y b] at u
    exact f.localMap y.val b u
  representative y := by
    obtain ⟨n,m,e,d,hy,S,F,hS,_,hf,im,rep⟩ := f.representative y.val
    let E := chart V e
    let T := S ∩ (E.ambient : Set (Cn n))
    have ot : IsOpen T := hf.1.inter E.ambient.isOpen
    refine ⟨n,m,E,d,hy,T,F,⟨hS,E.inside ⟨y,hy⟩⟩,inter_subset_right,
      (holomorphicMapIff ot).mpr (((holomorphicMapIff hf.1).mp hf).mono inter_subset_left),
      fun _ h => im h.1,?_⟩
    intro w hw
    obtain ⟨k,ke,rep'⟩ := rep (into V e w) hw.1
    refine ⟨k,ke,?_⟩
    intro g b hb
    obtain ⟨a,ha,ea⟩ := rep' g b hb
    refine ⟨a,ha,?_⟩
    apply (stalk B V w.val).injective
    exact ((stalk B V w.val).apply_symm_apply _).trans
      (ea.trans (sourceStalk f w.val _).symm)

theorem sourcePatch (h : Patch f U) : Patch (source f (above f U)) U := by
  refine ⟨fun y hy => normal y (h.normal _ hy),?_,?_,?_,?_,?_,?_⟩
  · intro K hk hc
    exact (IsInducing.subtypeVal.isCompact_preimage_iff
      (show f.map ⁻¹' K ⊆ range (Subtype.val : above f U → Y) from
        fun y hy => ⟨⟨y,hk hy⟩,rfl⟩)).mpr (h.compact K hk hc)
  · intro a ha
    apply (h.finite a ha).of_injOn (f := fun y : above f U => y.val)
    · exact fun _ hy => hy
    · exact Subtype.val_injective.injOn
  · intro a ha
    obtain ⟨y,hy⟩ := h.onto a ha
    exact ⟨⟨y,show f.map y ∈ U by rw [hy]; exact ha⟩,hy⟩
  · intro a ha hr
    obtain ⟨y,hy,k⟩ := h.singleton a ha hr
    exact ⟨⟨y,show f.map y ∈ U by rw [hy]; exact ha⟩,hy,
      fun z hz => Subtype.ext (k _ hz)⟩
  · intro W hw
    have inv : above f W ≤ extend (above f U) ((Opens.map (incl (above f U))).obj (above f W)) :=
      fun y hy => ⟨⟨y,(hw hy).1⟩,hy,rfl⟩
    exact (resBijective (B := B) (back (above f U) (above f W)) inv).comp (h.sections _ hw)
  · intro y hy
    exact (above f U).isOpen.isOpenMap_subtype_val.preimage_closure_subset_closure_preimage
      (s := f.map ⁻¹' (regPart A U : Set X)) (h.dense hy)

/-- Local models with their domains already cut down to the desired opens. -/
structure Models (A : ComplexSpace X) where
  U : X → Opens X
  center : ∀ i, i ∈ U i
  D : X → TopCat.{u}
  B : ∀ i, ComplexSpace (D i)
  maps : ∀ i, HolomorphicMorphism (B i) A
  inside : ∀ i y, (maps i).map y ∈ U i
  patch : ∀ i, Patch (maps i) (U i)

namespace Models
variable (m : Models A) (cmp : Expected.compareNormalization.{u}) (ha : SpaceReduced A)
abbrev overlap (i j : X) := m.U i ⊓ m.U j
abbrev piece (i j : X) := above (m.maps i) (m.overlap i j)

theorem comparisons (cmp : Expected.compareNormalization.{u}) (ha : SpaceReduced A) (i j : X) :
    ∃! h : HolomorphicMorphism (space (m.B i) (m.piece i j))
      (space (m.B j) (above (m.maps j) (m.overlap i j))),
      NormalizationTriangle (over (m.maps i) (m.overlap i j))
        (over (m.maps j) (m.overlap i j)) h ∧ IsHomeomorph h.map ∧
        ∀ W, Function.Bijective (h.pull.hom.app (op W)) :=
  compareOver _ cmp _ ha (m.patch i) (m.patch j) inf_le_left inf_le_right

def transition (cmp : Expected.compareNormalization.{u}) (ha : SpaceReduced A) (i j : X) :=
  (m.comparisons cmp ha i j).exists.choose

def enter (i j : X) (y : {y : m.D i // (m.maps i).map y ∈ m.U j}) : m.piece i j :=
  ⟨y.val,m.inside i y.val,y.property⟩

def atlas (cmp : Expected.compareNormalization.{u}) (ha : SpaceReduced A) : Atlas X :=
  Atlas.ofTransitions m.U m.center m.D (fun i => (m.B i).hausdorff)
    (fun i => (m.maps i).map) m.inside
    (fun i j y => ((m.transition cmp ha i j).map (m.enter i j y)).val)
    (fun i j => continuous_subtype_val.comp
      ((m.transition cmp ha i j).map.hom.continuous.comp (continuous_subtype_val.subtype_mk _)))
    (fun i j y => congrArg (fun x : m.overlap i j => x.val)
      ((m.comparisons cmp ha i j).exists.choose_spec.1.choose (m.enter i j y)))
    (regularLocus A : Set X)
    (fun i y => closure_mono (fun _ h => h.2) ((m.patch i).dense (m.inside i y)))
    (fun i y _z h eq => ((m.patch i).singleton _ (m.inside i y) h).unique rfl eq.symm)

end Models

/-- The direct image identifies a section over a saturated open by its
restriction above regular points. -/
theorem saturated_unique (img : Expected.normalizationImage.{u}) (hf : IsNormalization f)
    (W : Opens X) (s t : Scalars B.ring (above f W))
    (h : ∀ y (hy : y ∈ above f W), RegularPoint A (f.map y) →
      germ B.ring.obj _ y hy s = germ B.ring.obj _ y hy t) : s = t := by
  obtain ⟨e,he⟩ := img f hf
  let i : regPart A W ⟶ W := homOfLE inf_le_left
  have eq : B.ring.obj.map ((Opens.map f.map).map i).op s =
      B.ring.obj.map ((Opens.map f.map).map i).op t := by
    apply section_ext B.ring
    intro y hy
    rw [germ_res_apply,germ_res_apply]
    exact h y hy.1 hy.2
  let E := ((sheafToPresheaf _ _).mapIso e).app (op W)
  have right (v : Scalars B.ring (above f W)) : e.inv.hom.app (op W) (e.hom.hom.app (op W) v) = v :=
    ConcreteCategory.congr_hom E.hom_inv_id v
  have aux (v : Scalars B.ring (above f W)) :
      B.ring.obj.map ((Opens.map f.map).map i).op v =
      f.pull.hom.app (op (regPart A W)) (e.hom.hom.app (op W) v).val := by
    have k := he W (e.hom.hom.app (op W) v)
    erw [right v] at k
    exact k
  have same : e.hom.hom.app (op W) s = e.hom.hom.app (op W) t :=
    Subtype.ext ((hf.2.2.2.2.1.2 (regPart A W) inf_le_right).1
      ((aux s).symm.trans (eq.trans (aux t))))
  exact (right s).symm.trans ((congrArg (e.inv.hom.app (op W)) same).trans (right t))

/-- The same uniqueness on arbitrary opens. Extend a pair of representatives
at one point by zero near the rest of the finite fiber and shrink the base. -/
theorem section_unique (img : Expected.normalizationImage.{u}) (hf : IsNormalization f)
    (W : Opens Y) (s t : Scalars B.ring W)
    (h : ∀ y (hy : y ∈ W), RegularPoint A (f.map y) →
      germ B.ring.obj _ y hy s = germ B.ring.obj _ y hy t) : s = t := by
  let := B.hausdorff
  apply section_ext B.ring
  intro y hy
  let I := {z : Y // f.map z = f.map y}
  let i : I := ⟨y,rfl⟩
  obtain ⟨D,hd,disj⟩ := (hf.2.2.1.2 (f.map y)).t2_separation
  have pieces (j : I) : ∃ P : Opens Y, (P : Set Y) ⊆ D j.val ∧ j.val ∈ P ∧
      ∃ a b : Scalars B.ring P,
        (∀ z (hz : z ∈ P), RegularPoint A (f.map z) →
          germ B.ring.obj P z hz a = germ B.ring.obj P z hz b) ∧
        (j = i → ∀ m : y ∈ P, germ B.ring.obj P y m a = germ B.ring.obj W y hy s ∧
          germ B.ring.obj P y m b = germ B.ring.obj W y hy t) := by
    let L : Opens Y := ⟨D j.val,(hd _).2⟩
    by_cases eq : j = i
    · let k := Opens.infLERight L W
      refine ⟨L ⊓ W,inter_subset_left,⟨(hd _).1,by rw [eq]; exact hy⟩,
        B.ring.obj.map k.op s,B.ring.obj.map k.op t,?_,?_⟩
      · intro z hz hr
        rw [germ_res_apply,germ_res_apply]
        exact h z hz.2 hr
      · exact fun _ m => ⟨germ_res_apply _ k _ m _,germ_res_apply _ k _ m _⟩
    · exact ⟨L,Subset.rfl,(hd _).1,0,0,fun _ _ _ => rfl,fun e => (eq e).elim⟩
  choose P sub mem a b hab val using pieces
  have glue (u : ∀ j, Scalars B.ring (P j)) :
      ∃ v : Scalars B.ring (iSup P), ∀ j, B.ring.obj.map (Opens.leSupr P j).op v = u j := by
    apply ExistsUnique.exists
    apply TopCat.Sheaf.existsUnique_gluing B.ring P u
    intro j k
    by_cases e : j = k
    · subst k; rfl
    apply section_ext B.ring
    intro z hz
    exact (disjoint_left.mp (disj j.property k.property fun q => e (Subtype.ext q))
      (sub j hz.1) (sub k hz.2)).elim
  obtain ⟨v,hv⟩ := glue a
  obtain ⟨w,hw⟩ := glue b
  obtain ⟨S,hs,o,m⟩ := mem_nhds_iff.mp
    ((SpaceCharts.properClosed B A f.map hf.2.2.1.1).2 (f.map y) ((iSup P : Opens Y) : Set Y)
      (iSup P).isOpen (fun z hz => Opens.mem_iSup.mpr ⟨⟨z,hz⟩,mem _⟩))
  let L : Opens X := ⟨S,o⟩
  let k : above f L ⟶ iSup P := homOfLE (fun {z} hz => hs hz (show f.map z = f.map z from rfl))
  have e : B.ring.obj.map k.op v = B.ring.obj.map k.op w := by
    apply saturated_unique f img hf L
    intro z hz hr
    obtain ⟨j,hj⟩ := Opens.mem_iSup.mp (k.le hz)
    rw [germ_res_apply,germ_res_apply,← germ_res_apply _ (Opens.leSupr P j) z hj,
      ← germ_res_apply _ (Opens.leSupr P j) z hj w,hv,hw]
    exact hab j z hj hr
  have mid := germ_ext B.ring.obj (x := y) (hxU := (Opens.leSupr P i).le (mem i))
    (hxV := (Opens.leSupr P i).le (mem i)) (above f L) m k k e
  rw [← germ_res_apply _ (Opens.leSupr P i) y (mem i) v,
    ← germ_res_apply _ (Opens.leSupr P i) y (mem i) w,hv,hw] at mid
  exact (val i rfl (mem i)).1.symm.trans (mid.trans (val i rfl (mem i)).2)

theorem patch_unique (img : Expected.normalizationImage.{u}) (ha : SpaceReduced A)
    (p : Patch f U) (inside : ∀ y, f.map y ∈ U)
    (W : Opens Y) (s t : Scalars B.ring W)
    (h : ∀ y (hy : y ∈ W), RegularPoint A (f.map y) →
      germ B.ring.obj _ y hy s = germ B.ring.obj _ y hy t) : s = t := by
  let L := (Opens.map (incl (above f U))).obj W
  let k := back (above f U) W
  apply (resBijective (B := B) k (fun y hy => ⟨⟨y,inside y⟩,hy,rfl⟩)).1
  apply section_unique (over f U) img (over_normalization f ha p le_rfl) L
  intro y hy hr
  apply (stalk B (above f U) y).injective
  have m (a : Scalars B.ring W) :
      stalk B (above f U) y (germ (ring B (above f U)).obj L y hy (B.ring.obj.map k.op a)) =
        germ B.ring.obj W y.val hy a :=
    (stalk_germ B (above f U) L y hy _).trans (germ_res_apply _ k _ ⟨y,hy,rfl⟩ a)
  exact (m s).trans ((h y.val hy ((regular A U _).mp hr)).trans (m t).symm)

theorem shrink_regular (p : Patch f U) (y : Y) (hy : f.map y ∈ regPart A U)
    (L : Opens Y) (h : y ∈ L) :
    ∃ W : Opens X, f.map y ∈ W ∧ W ≤ regPart A U ∧ above f W ≤ L := by
  let g := over f U
  let z : above f U := ⟨y,hy.1⟩
  have fin : ∀ K : Set U, IsCompact K → IsCompact (g.map ⁻¹' K) := by
    intro K hc
    rw [Subtype.isCompact_iff]
    change IsCompact (Subtype.val '' (U : Set X).restrictPreimage f.map ⁻¹' K)
    rw [image_val_preimage_restrictPreimage]
    exact p.compact _ (by rintro _ ⟨a,_,rfl⟩; exact a.property)
      (hc.image continuous_subtype_val)
  have single := p.singleton _ hy.1 hy.2
  obtain ⟨S,hs,o,m⟩ := mem_nhds_iff.mp
    ((SpaceCharts.properClosed (space B (above f U)) (space A U) g.map fin).2 (g.map z)
      (Subtype.val ⁻¹' (L : Set Y)) (L.isOpen.preimage continuous_subtype_val) (by
        intro w hw
        have eq : w.val = y := single.unique (congrArg (fun v : U => v.val)
          (show g.map w = g.map z from hw)) rfl
        exact show w.val ∈ L by rw [eq]; exact h))
  refine ⟨extend U ⟨S,o⟩ ⊓ regPart A U,⟨⟨g.map z,m,rfl⟩,hy⟩,inf_le_right,?_⟩
  intro w hw
  obtain ⟨v,hv,e⟩ := hw.1
  exact hs hv (show g.map (⟨w,hw.2.1⟩ : above f U) = v from Subtype.ext e.symm)

theorem regularStalk (p : Patch f U) (y : Y) (hy : f.map y ∈ regPart A U) :
    Function.Bijective (analyticPullback B A f.map f.pull y) := by
  constructor
  · intro a b eq
    obtain ⟨S,hS,s,rfl⟩ := exists_germ_eq A.ring.obj a
    obtain ⟨T,hT,t,rfl⟩ := exists_germ_eq A.ring.obj b
    erw [pull_germ (A := A) (B := B) f.map f.pull S y hS s,
      pull_germ (A := A) (B := B) f.map f.pull T y hT t] at eq
    obtain ⟨L,m,i,j,e⟩ := germ_eq B.ring.obj y hS hT _ _ eq
    obtain ⟨W,hw,l,k⟩ := shrink_regular f p y hy L m
    let D := W ⊓ S ⊓ T
    let r : D ⟶ S := homOfLE (inf_le_left.trans inf_le_right)
    let q : D ⟶ T := homOfLE inf_le_right
    let d : above f D ⟶ L := homOfLE (fun _ h => k h.1.1)
    apply germ_ext A.ring.obj D ⟨⟨hw,hS⟩,hT⟩ r q
    apply (p.sections D (inf_le_left.trans (inf_le_left.trans l))).1
    rw [natural,natural]
    have b := congrArg (B.ring.obj.map d.op) e
    dsimp only at b
    rw [← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,
      ← Functor.map_comp,← Functor.map_comp] at b
    exact b
  · intro b
    obtain ⟨L,m,s,rfl⟩ := exists_germ_eq B.ring.obj b
    obtain ⟨W,hW,l,k⟩ := shrink_regular f p y hy L m
    obtain ⟨a,ha⟩ := (p.sections W l).2 (B.ring.obj.map (homOfLE k).op s)
    refine ⟨germ A.ring.obj W (f.map y) hW a,?_⟩
    exact (pull_germ (A := A) (B := B) f.map f.pull W y hW a).trans
      ((congrArg (germ B.ring.obj (above f W) y hW) ha).trans
        (germ_res_apply _ (homOfLE k) y hW s))


namespace Models
variable (m : Models A) (cmp : Expected.compareNormalization.{u}) (ha : SpaceReduced A)

abbrev total (cmp : Expected.compareNormalization.{u}) (ha : SpaceReduced A) :=
  TopCat.of (m.atlas cmp ha).Total

def inclusion (cmp : Expected.compareNormalization.{u}) (ha : SpaceReduced A) (i : X) :
    m.D i ⟶ m.total cmp ha :=
  TopCat.ofHom ⟨(m.atlas cmp ha).incl i,((m.atlas cmp ha).embedding i).continuous⟩

abbrev part (cmp : Expected.compareNormalization.{u}) (ha : SpaceReduced A)
    (W : Opens (m.total cmp ha)) (i : X) := (Opens.map (m.inclusion cmp ha i)).obj W

def atBase (i : X) (y : m.D i) (x : X) (e : (m.maps i).map y = x) (r : RegularPoint A x) :
    analyticStalk (m.B i).ring y ≃+* analyticStalk A.ring x := by
  subst x
  exact (RingEquiv.ofBijective (analyticPullback (m.B i) A (m.maps i).map
    (m.maps i).pull y).hom (regularStalk _ (m.patch i) y ⟨m.inside i y,r⟩)).symm

variable {cmp ha}
def families (W : Opens (m.total cmp ha)) :
    Subring (∀ i, Scalars (m.B i).ring (m.part cmp ha W i)) where
  carrier := {s | ∀ i j (y : m.D i) (z : m.D j)
      (hy : y ∈ m.part cmp ha W i) (hz : z ∈ m.part cmp ha W j),
      m.inclusion cmp ha i y = m.inclusion cmp ha j z →
      ∀ (x : X) (e : (m.maps i).map y = x) (d : (m.maps j).map z = x) (r : RegularPoint A x),
        m.atBase i y x e r (germ (m.B i).ring.obj _ y hy (s i)) =
        m.atBase j z x d r (germ (m.B j).ring.obj _ z hz (s j))}
  zero_mem' := by intros i j y z hy hz _ x e d r; simp
  one_mem' := by intros i j y z hy hz _ x e d r; simp
  neg_mem' := by
    intro s hs i j y z hy hz eq x e d r
    simp only [Pi.neg_apply,map_neg,hs i j y z hy hz eq x e d r]
  add_mem' := by
    intro s t hs ht i j y z hy hz eq x e d r
    simp only [Pi.add_apply,map_add,hs i j y z hy hz eq x e d r,ht i j y z hy hz eq x e d r]
  mul_mem' := by
    intro s t hs ht i j y z hy hz eq x e d r
    simp only [Pi.mul_apply,map_mul,hs i j y z hy hz eq x e d r,ht i j y z hy hz eq x e d r]

def res {W L : Opens (m.total cmp ha)} (l : L ⟶ W) :
    m.families W →+* m.families L where
  toFun s := ⟨fun i => (m.B i).ring.obj.map ((Opens.map (m.inclusion cmp ha i)).map l).op
    (s.val i),by
      intro i j y z hy hz eq x e d r
      rw [germ_res_apply,germ_res_apply]
      exact s.property i j y z (l.le hy) (l.le hz) eq x e d r⟩
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)
  map_mul' _ _ := Subtype.ext (funext fun _ => map_mul _ _ _)

variable (cmp ha)
def presheaf : (m.total cmp ha).Presheaf RingCat.{u} where
  obj W := RingCat.of (m.families W.unop)
  map l := RingCat.ofHom (m.res l.unop)
  map_id W := by
    apply RingCat.hom_ext
    apply RingHom.ext
    intro s
    exact Subtype.ext (funext fun i => ConcreteCategory.congr_hom
      ((m.B i).ring.obj.map_id (op (m.part cmp ha W.unop i))) (s.val i))
  map_comp {W L T} l k := by
    apply RingCat.hom_ext
    apply RingHom.ext
    intro s
    exact Subtype.ext (funext fun i => ConcreteCategory.congr_hom
      ((m.B i).ring.obj.map_comp ((Opens.map (m.inclusion cmp ha i)).map l.unop).op
        ((Opens.map (m.inclusion cmp ha i)).map k.unop).op) (s.val i))
end Models

namespace Models
variable (m : Models A) (cmp : Expected.compareNormalization.{u}) (ha : SpaceReduced A)

def glued : Rings (m.total cmp ha) := by
  refine ⟨m.presheaf cmp ha,(isSheaf_iff_isSheafUniqueGluing _).mpr ?_⟩
  intro ι W s h
  let P (i : X) := Opens.map (m.inclusion cmp ha i)
  let R (i : X) (k : ι) := (P i).obj (W k)
  let F (i : X) (k : ι) : Scalars (m.B i).ring (R i k) := (s k).val i
  have hc (i : X) : IsCompatible (m.B i).ring.obj (R i) (F i) := by
    intro k l
    exact congrArg (fun a : m.families (W k ⊓ W l) => a.val i) (h k l)
  have cover (i : X) : (P i).obj (iSup W) ≤ iSup (R i) := by
    intro y hy
    obtain ⟨k,hk⟩ := Opens.mem_iSup.mp (show m.inclusion cmp ha i y ∈ iSup W from hy)
    exact Opens.mem_iSup.mpr ⟨k,hk⟩
  choose a spec using fun i => (TopCat.Sheaf.existsUnique_gluing' (m.B i).ring (R i)
    ((P i).obj (iSup W)) (fun k => (P i).map (Opens.leSupr W k)) (cover i) (F i) (hc i)).exists
  have fam : a ∈ m.families (iSup W) := by
    intro i j y z hy hz eq x e d r
    obtain ⟨k,hk⟩ := Opens.mem_iSup.mp (show m.inclusion cmp ha i y ∈ iSup W from hy)
    have hl : m.inclusion cmp ha j z ∈ W k := eq ▸ hk
    have loc (t : X) (v : m.D t) (hv : m.inclusion cmp ha t v ∈ W k) :=
      germ_res_apply (m.B t).ring.obj ((P t).map (Opens.leSupr W k)) v hv (a t)
    have u := loc i y hk
    have v := loc j z hl
    rw [spec] at u v
    exact (congrArg (m.atBase i y x e r) u.symm).trans
      (((s k).property i j y z hk hl eq x e d r).trans (congrArg (m.atBase j z x d r) v))
  refine ⟨⟨a,fam⟩,fun k => Subtype.ext (funext fun i => spec i k),?_⟩
  intro b hb
  apply Subtype.ext
  funext i
  apply TopCat.Sheaf.eq_of_locally_eq' (m.B i).ring (R i) _
    (fun k => (P i).map (Opens.leSupr W k)) (cover i)
  intro k
  rw [spec]
  exact congrArg (fun v : m.families (W k) => v.val i) (hb k)
end Models

/-- On stalks, express the commutative triangle using a common base germ
and transport along the pointwise equality. -/
def move (A : ComplexSpace X) {x z : X} (e : x = z) :
    analyticStalk A.ring x ≃+* analyticStalk A.ring z := by
  subst z
  exact RingEquiv.refl _

lemma move_germ (A : ComplexSpace X) {x z : X} (e : x = z)
    (W : Opens X) (hx : x ∈ W) (hz : z ∈ W) (s : Scalars A.ring W) :
    move A e (germ A.ring.obj W x hx s) = germ A.ring.obj W z hz s := by
  subst z
  rfl

lemma triangle_germ (g : HolomorphicMorphism C A) (h : HolomorphicMorphism B C)
    (tri : NormalizationTriangle f g h) (y : Y) (e : g.map (h.map y) = f.map y)
    (b : analyticStalk A.ring (g.map (h.map y))) :
    analyticPullback B C h.map h.pull y (analyticPullback C A g.map g.pull (h.map y) b) =
      analyticPullback B A f.map f.pull y (move A e b) := by
  obtain ⟨w,t⟩ := tri
  obtain ⟨W,m,s,rfl⟩ := exists_germ_eq A.ring.obj b
  have k : f.map y ∈ W := e ▸ m
  erw [move_germ A e W m k s, pull_germ (A := A) (B := C) g.map g.pull W (h.map y) m s,
    pull_germ (A := C) (B := B) h.map h.pull (above g W) y m _,
    pull_germ (A := A) (B := B) f.map f.pull W y k s, t W s]
  exact germ_res_apply _ _ _ _ _

lemma move_trans (A : ComplexSpace X) {x y z : X} (e : x = y) (d : y = z) (k : x = z)
    (b : analyticStalk A.ring x) : move A d (move A e b) = move A k b := by
  subst z
  subst y
  rfl

lemma patchTop (h : IsNormalization f) : Patch f ⊤ := by
  obtain ⟨_,hn,hf,hs,⟨iso,bij⟩,hd⟩ := h
  refine ⟨fun y _ => hn.2 y,fun K _ => hf.1 K,fun x _ => hf.2 x,
    fun x _ => hs x,?_,fun W l => bij W (l.trans inf_le_right),?_⟩
  · intro x _ r
    obtain ⟨y,hy⟩ := hs x
    refine ⟨y,hy,fun z hz => ?_⟩
    have reg (w : Y) (e : f.map w = x) : f.map w ∈ regularLocus A := by rw [e]; exact r
    exact congrArg Subtype.val (iso.injective
      (a₁ := ⟨z,reg z hz⟩) (a₂ := ⟨y,reg y hy⟩) (Subtype.ext (hz.trans hy.symm)))
  · intro y _
    simpa only [regPart, top_inf_eq] using hd y

lemma move_stalk (A : ComplexSpace X) (U : Opens X) {x z : U} (e : x = z)
    (b : analyticStalk (space A U).ring x) :
    stalk A U z (move (space A U) e b) = move A (congrArg Subtype.val e) (stalk A U x b) := by
  subst z
  rfl

namespace Models
variable (m : Models A) {cmp : Expected.compareNormalization.{u}} {ha : SpaceReduced A}

lemma atBase_apply (i : X) (y : m.D i) (x : X) (e : (m.maps i).map y = x)
    (r : RegularPoint A x) (b : analyticStalk A.ring ((m.maps i).map y)) :
    m.atBase i y x e r (analyticPullback (m.B i) A (m.maps i).map (m.maps i).pull y b) =
      move A e b := by
  subst x
  exact (RingEquiv.ofBijective (analyticPullback (m.B i) A (m.maps i).map
    (m.maps i).pull y).hom (regularStalk _ (m.patch i) y ⟨m.inside i y,r⟩)).symm_apply_apply b

lemma atBase_transition (cmp : Expected.compareNormalization.{u}) (ha : SpaceReduced A)
    (i j : X) (y : m.piece i j) (x : X)
    (e : (m.maps i).map y.val = x)
    (d : (m.maps j).map ((m.transition cmp ha i j).map y).val = x)
    (r : RegularPoint A x)
    (b : analyticStalk (space (m.B j) (above (m.maps j) (m.overlap i j))).ring
      ((m.transition cmp ha i j).map y)) :
    let t := m.transition cmp ha i j
    m.atBase i y.val x e r (stalk (m.B i) (m.piece i j) y
      (analyticPullback (space (m.B i) (m.piece i j)) (space (m.B j) (above (m.maps j) (m.overlap i j))) t.map t.pull y b)) =
      m.atBase j (t.map y).val x d r
        (stalk (m.B j) (above (m.maps j) (m.overlap i j)) (t.map y) b) := by
  let L := m.overlap i j
  let t := m.transition cmp ha i j
  let g := over (m.maps j) L
  let q := over (m.maps i) L
  let z := t.map y
  have tri : NormalizationTriangle q g t := (m.comparisons cmp ha i j).exists.choose_spec.1
  have w := tri.choose y
  have reg : g.map z ∈ regPart (space A L) ⊤ :=
    ⟨trivial,(regular A L _).mpr (show RegularPoint A ((m.maps j).map z.val) by rw [d]; exact r)⟩
  have sur : Function.Surjective (analyticPullback (space (m.B j) (above (m.maps j) L)) (space A L) g.map g.pull z) := by
    exact (regularStalk g (by
      have H := over_normalization (m.maps j) ha (m.patch j) (show L ≤ m.U j from inf_le_right)
      exact patchTop g H) z reg).2
  obtain ⟨a,rfl⟩ := sur b
  dsimp only
  erw [triangle_germ q g t tri y w a,
    pull_stalk (m.maps i) (V := m.piece i j) (U := L) (fun _ h => h) y,
    pull_stalk (m.maps j) (V := above (m.maps j) L) (U := L) (fun _ h => h) z,
    m.atBase_apply,m.atBase_apply,move_stalk A L w]
  exact move_trans A (congrArg Subtype.val w) e d _
end Models

namespace Models
variable (m : Models A) {cmp : Expected.compareNormalization.{u}} {ha : SpaceReduced A}
    {W : Opens (m.total cmp ha)}

lemma sameBase {i j : X} {y : m.D i} {z : m.D j}
    (h : m.inclusion cmp ha i y = m.inclusion cmp ha j z) :
    (m.maps i).map y = (m.maps j).map z :=
  congrArg (m.atlas cmp ha).base h

lemma project_injective (img : Expected.normalizationImage.{u}) (j : X)
    (hw : (W : Set (m.total cmp ha)) ⊆ range (m.inclusion cmp ha j)) :
    Function.Injective (fun s : m.families W => s.val j) := by
  intro s t h
  apply Subtype.ext
  funext i
  apply patch_unique (m.maps i) img ha (m.patch i) (m.inside i)
  intro y hy r
  obtain ⟨z,e⟩ := hw hy
  have hz : m.inclusion cmp ha j z ∈ W := by rw [e]; exact hy
  apply (m.atBase i y _ rfl r).injective
  refine (s.property i j y z hy hz e.symm _ rfl (m.sameBase e) r).trans ?_
  refine Eq.trans ?_ (t.property i j y z hy hz e.symm _ rfl (m.sameBase e) r).symm
  exact congrArg (fun a => m.atBase j z _ (m.sameBase e) r
    (germ (m.B j).ring.obj _ z hz a)) h

lemma transfer (i j : X) (hw : (W : Set (m.total cmp ha)) ⊆ range (m.inclusion cmp ha j))
    (s : Scalars (m.B j).ring (m.part cmp ha W j)) :
    ∃ a : Scalars (m.B i).ring (m.part cmp ha W i),
    ∀ (y : m.D i) (z : m.D j) (hy : y ∈ m.part cmp ha W i) (hz : z ∈ m.part cmp ha W j),
      m.inclusion cmp ha i y = m.inclusion cmp ha j z →
      ∀ x (e : (m.maps i).map y = x) (d : (m.maps j).map z = x) (r : RegularPoint A x),
        m.atBase i y x e r (germ (m.B i).ring.obj _ y hy a) =
        m.atBase j z x d r (germ (m.B j).ring.obj _ z hz s) := by
  let P := m.piece i j
  let Q := above (m.maps j) (m.overlap i j)
  let t := m.transition cmp ha i j
  let S := m.part cmp ha W j
  let T := (Opens.map (incl Q)).obj S
  let R := (Opens.map t.map).obj T
  have matchPt (y : m.D i) (z : m.D j) (h : m.inclusion cmp ha i y = m.inclusion cmp ha j z) :
      ∃ hy : y ∈ P, (t.map ⟨y,hy⟩).val = z := by
    obtain ⟨k,e⟩ := Quotient.exact h
    exact ⟨⟨m.inside i y,k⟩,e⟩
  let l : m.part cmp ha W i ⟶ extend P R := homOfLE (by
    intro y hy
    obtain ⟨z,hz⟩ := hw hy
    obtain ⟨k,e⟩ := matchPt y z hz.symm
    refine ⟨⟨y,k⟩,?_,rfl⟩
    change m.inclusion cmp ha j (t.map ⟨y,k⟩).val ∈ W
    rw [e,hz]
    exact hy)
  let b : Scalars (ring (m.B j) Q) T := (m.B j).ring.obj.map (back Q S).op s
  let c : Scalars (ring (m.B i) P) R := t.pull.hom.app (op T) b
  refine ⟨(m.B i).ring.obj.map l.op c,?_⟩
  intro y z hy hz eq x e d r
  obtain ⟨k,ek⟩ := matchPt y z eq
  subst z
  let v : P := ⟨y,k⟩
  have g := m.atBase_transition cmp ha i j v x e d r
    (germ (ring (m.B j) Q).obj T (t.map v) hz b)
  dsimp only at g
  erw [pull_germ (A := space (m.B j) Q) (B := space (m.B i) P) t.map t.pull T v hz b] at g
  have gi := stalk_germ (m.B i) P R v hz c
  have gj := stalk_germ (m.B j) Q T (t.map v) hz b
  have si := germ_res_apply (m.B i).ring.obj l y hy c
  have sj := germ_res_apply (m.B j).ring.obj (back Q S) (t.map v).val ⟨t.map v,hz,rfl⟩ s
  exact (congrArg (m.atBase i y x e r) (si.trans gi.symm)).trans
    (g.trans (congrArg (m.atBase j _ x d r) (gj.trans sj)))
end Models

namespace Models
variable (m : Models A) {cmp : Expected.compareNormalization.{u}} {ha : SpaceReduced A}
    {W : Opens (m.total cmp ha)}

lemma project_surjective (j : X)
    (hw : (W : Set (m.total cmp ha)) ⊆ range (m.inclusion cmp ha j)) :
    Function.Surjective (fun s : m.families W => s.val j) := by
  intro s
  have aux (i : X) : ∃ a : Scalars (m.B i).ring (m.part cmp ha W i),
      (∀ (y : m.D i) (z : m.D j) (hy : y ∈ m.part cmp ha W i) (hz : z ∈ m.part cmp ha W j),
        m.inclusion cmp ha i y = m.inclusion cmp ha j z →
        ∀ x (e : (m.maps i).map y = x) (d : (m.maps j).map z = x) (r : RegularPoint A x),
          m.atBase i y x e r (germ (m.B i).ring.obj _ y hy a) =
          m.atBase j z x d r (germ (m.B j).ring.obj _ z hz s)) ∧
      (i = j → HEq a s) := by
    by_cases e : i = j
    · subst i
      refine ⟨s,?_,fun _ => HEq.rfl⟩
      intro y z hy hz eq x e d r
      have same : y = z := ((m.atlas cmp ha).embedding j).injective eq
      subst z
      rfl
    obtain ⟨a,h⟩ := m.transfer i j hw s
    exact ⟨a,h,fun q => (e q).elim⟩
  choose a h k using aux
  refine ⟨⟨a,?_⟩,eq_of_heq (k j rfl)⟩
  intro i l y z hy hz eq x e d r
  obtain ⟨v,hv⟩ := hw hy
  have mv : m.inclusion cmp ha j v ∈ W := by rw [hv]; exact hy
  have b := (m.sameBase hv).trans e
  exact (h i y v hy mv hv.symm x e b r).trans
    (h l z v hz mv (hv.trans eq).symm x d b r).symm
end Models

namespace Models
variable (m : Models A) (cmp : Expected.compareNormalization.{u}) (ha : SpaceReduced A)
    (img : Expected.normalizationImage.{u})

def region (i : X) (S : Opens (m.D i)) : Opens (m.total cmp ha) :=
  ⟨m.inclusion cmp ha i '' (S : Set (m.D i)),((m.atlas cmp ha).embedding i).isOpenMap _ S.isOpen⟩

lemma region_part (i : X) (S : Opens (m.D i)) :
    m.part cmp ha (m.region cmp ha i S) i = S :=
  SetLike.coe_injective (Set.preimage_image_eq _ ((m.atlas cmp ha).embedding i).injective)

def evaluate (i : X) (y : m.D i) (W : Opens (m.total cmp ha)) (h : m.inclusion cmp ha i y ∈ W) :
    Scalars (m.glued cmp ha) W →+* analyticStalk (m.B i).ring y :=
  (germ (m.B i).ring.obj (m.part cmp ha W i) y h).hom.comp
    ((Pi.evalRingHom _ i).comp (m.families W).subtype)

include img in
lemma presentation (i : X) (y : m.D i) :
    ∃ E : analyticStalk (m.glued cmp ha) (m.inclusion cmp ha i y) ≃+*
        analyticStalk (m.B i).ring y, ∀ W h s,
      E (germ (m.glued cmp ha).obj W _ h s) = m.evaluate cmp ha i y W h s := by
  apply SpaceCharts.stalkPresentation _ _ (m.evaluate cmp ha i y)
  · intro W L k h s
    exact germ_res_apply (m.B i).ring.obj ((Opens.map (m.inclusion cmp ha i)).map k)
      y h (s.val i)
  · intro W h s t e
    obtain ⟨S,hs,l,r,eq⟩ := germ_eq (m.B i).ring.obj y h h (s.val i) (t.val i) e
    let R := m.region cmp ha i S
    let k : R ⟶ W := homOfLE (by rintro _ ⟨z,hz,rfl⟩; exact l.le hz)
    apply germ_ext (m.glued cmp ha).obj R ⟨y,hs,rfl⟩ k k
    apply m.project_injective img i (W := R) (by rintro _ ⟨z,_,rfl⟩; exact ⟨z,rfl⟩)
    let j : m.part cmp ha R i ⟶ S := homOfLE (m.region_part cmp ha i S).le
    have u := congrArg ((m.B i).ring.obj.map j.op) eq
    dsimp only at u
    rw [← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,
      ← Functor.map_comp,← Functor.map_comp] at u
    exact u
  · intro b
    obtain ⟨S,hs,s,rfl⟩ := exists_germ_eq (m.B i).ring.obj b
    let R := m.region cmp ha i S
    let j : m.part cmp ha R i ⟶ S := homOfLE (m.region_part cmp ha i S).le
    obtain ⟨a,ea⟩ := m.project_surjective i (W := R) (by rintro _ ⟨z,_,rfl⟩; exact ⟨z,rfl⟩)
      ((m.B i).ring.obj.map j.op s)
    exact ⟨R,⟨y,hs,rfl⟩,a,(congrArg (germ (m.B i).ring.obj (m.part cmp ha R i) y ⟨y,hs,rfl⟩) ea).trans
      (germ_res_apply _ j _ _ _)⟩

def localEquiv (img : Expected.normalizationImage.{u}) (i : X) (y : m.D i) :=
  (m.presentation cmp ha img i y).choose

def projection : m.total cmp ha ⟶ X :=
  TopCat.ofHom ⟨(m.atlas cmp ha).base,(m.atlas cmp ha).baseContinuous⟩

def pullSections (U : Opens X) : Scalars A.ring U →+*
    Scalars (m.glued cmp ha) ((Opens.map (m.projection cmp ha)).obj U) where
  toFun s := ⟨fun i => (m.maps i).pull.hom.app (op U) s,by
    intro i j y z hy hz _ x e d r
    have k : x ∈ U := e ▸ (show (m.maps i).map y ∈ U from hy)
    erw [← pull_germ (A := A) (B := m.B i) (m.maps i).map (m.maps i).pull U y hy s,
      ← pull_germ (A := A) (B := m.B j) (m.maps j).map (m.maps j).pull U z hz s,
      m.atBase_apply,m.atBase_apply,move_germ A e U hy k s,move_germ A d U hz k s]⟩
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)
  map_mul' _ _ := Subtype.ext (funext fun _ => map_mul _ _ _)

def projectionPull : A.ring ⟶ directImage (m.projection cmp ha) (m.glued cmp ha) where
  hom := {
    app := fun W => RingCat.ofHom (m.pullSections cmp ha W.unop)
    naturality := by
      intro W L k
      apply RingCat.hom_ext
      apply RingHom.ext
      intro s
      exact Subtype.ext (funext fun i => ConcreteCategory.congr_hom
        ((m.maps i).pull.hom.naturality k) s) }
end Models

namespace Models
variable (m : Models A) (cmp : Expected.compareNormalization.{u}) (ha : SpaceReduced A)
    (img : Expected.normalizationImage.{u})

def constants (W : Opens (m.total cmp ha)) : ℂ →+* Scalars (m.glued cmp ha) W :=
  ((m.glued cmp ha).obj.map (homOfLE (show W ≤ (Opens.map (m.projection cmp ha)).obj ⊤
    from fun _ _ => trivial)).op).hom.comp
      ((m.pullSections cmp ha ⊤).comp (A.scalar ⊤))

lemma constants_apply (W : Opens (m.total cmp ha)) (c : ℂ) (i : X) :
    (m.constants cmp ha W c).val i = (m.B i).scalar (m.part cmp ha W i) c := by
  let k : m.part cmp ha W i ⟶ above (m.maps i) ⊤ := homOfLE (fun _ _ => trivial)
  exact (congrArg ((m.B i).ring.obj.map k.op) ((m.maps i).scalar ⊤ c)).trans
    ((m.B i).natural k c)

def localSheaf (img : Expected.normalizationImage.{u}) :
    LocalComplexSheaf (m.total cmp ha) where
  ring := m.glued cmp ha
  comm W s t := Subtype.ext (funext fun i => (m.B i).comm _ (s.val i) (t.val i))
  scalar := m.constants cmp ha
  natural := by
    intro W L k c
    apply Subtype.ext
    funext i
    let j := (Opens.map (m.inclusion cmp ha i)).map k
    exact (congrArg ((m.B i).ring.obj.map j.op) (m.constants_apply cmp ha W c i)).trans
      (((m.B i).natural j c).trans (m.constants_apply cmp ha L c i).symm)
  localRing := by
    intro z
    induction z using Quotient.inductionOn with
    | _ y =>
      let E := m.localEquiv cmp ha img y.1 y.2
      let := (m.B y.1).localRing y.2
      let := E.toRingHom.domain_nontrivial
      change IsLocalRing (analyticStalk (m.glued cmp ha) (m.inclusion cmp ha y.1 y.2))
      exact IsLocalRing.of_surjective' E.symm.toRingHom E.symm.surjective

def chartHomeo (i : X) (S : Opens (m.D i)) : S ≃ₜ m.region cmp ha i S :=
  ((m.atlas cmp ha).embedding i).isEmbedding.homeomorphImage (S : Set (m.D i))

lemma image_back (i : X) (S : Opens (m.D i)) (x : m.region cmp ha i S) :
    m.inclusion cmp ha i ((m.chartHomeo cmp ha i S).symm x).val = x.val :=
  congrArg Subtype.val ((m.chartHomeo cmp ha i S).apply_symm_apply x)

def equivAt (img : Expected.normalizationImage.{u}) (i : X) (y : m.D i)
    (x : m.total cmp ha) (e : m.inclusion cmp ha i y = x) :
    analyticStalk (m.glued cmp ha) x ≃+* analyticStalk (m.B i).ring y := by
  subst x
  exact m.localEquiv cmp ha img i y

lemma equivAt_germ (i : X) (y : m.D i) (x : m.total cmp ha)
    (e : m.inclusion cmp ha i y = x) (W : Opens (m.total cmp ha)) (h : x ∈ W)
    (k : y ∈ m.part cmp ha W i) (s : Scalars (m.glued cmp ha) W)
    (img : Expected.normalizationImage.{u}) :
    m.equivAt cmp ha img i y x e (germ (m.glued cmp ha).obj W x h s) =
      germ (m.B i).ring.obj _ y k (s.val i) := by
  subst x
  exact (m.presentation cmp ha img i y).choose_spec W h s
end Models

namespace Models
variable (m : Models A) (cmp : Expected.compareNormalization.{u}) (ha : SpaceReduced A)
    (img : Expected.normalizationImage.{u})

def liftChart (i : X) (e : AnalyticChart (m.B i).toLocalComplexSheaf n) :
    AnalyticChart (m.localSheaf cmp ha img) n where
  domain := m.region cmp ha i e.domain
  coord := e.coord ∘ (m.chartHomeo cmp ha i e.domain).symm
  embedding := e.embedding.comp (m.chartHomeo cmp ha i e.domain).symm.isEmbedding
  ambient := e.ambient
  count := e.count
  eqn := e.eqn
  holo := e.holo
  image := by rw [(m.chartHomeo cmp ha i e.domain).symm.surjective.range_comp,e.image]
  inside _ := e.inside _
  proj x := (m.equivAt cmp ha img i _ _ (m.image_back cmp ha i e.domain x)).symm.toRingHom.comp
    (e.proj ((m.chartHomeo cmp ha i e.domain).symm x))
  onto x := (m.equivAt cmp ha img i _ _ (m.image_back cmp ha i e.domain x)).symm.surjective.comp
    (e.onto ((m.chartHomeo cmp ha i e.domain).symm x))
  kernel x g := by
    let E := m.equivAt cmp ha img i _ _ (m.image_back cmp ha i e.domain x)
    let y := (m.chartHomeo cmp ha i e.domain).symm x
    change E.symm (e.proj y g) = 0 ↔ _
    rw [map_eq_zero_iff _ E.symm.injective]
    exact e.kernel y g
  constants x c g h := by
    let y := (m.chartHomeo cmp ha i e.domain).symm x
    let R := m.region cmp ha i e.domain
    let k : m.part cmp ha R i ⟶ e.domain := homOfLE (m.region_part cmp ha i e.domain).le
    have hy : y.val ∈ m.part cmp ha R i := ⟨y.val,y.property,rfl⟩
    let E := m.equivAt cmp ha img i _ _ (m.image_back cmp ha i e.domain x)
    apply E.injective
    refine (E.apply_symm_apply _).trans ((e.constants y c g h).trans ?_)
    refine Eq.trans ?_ (m.equivAt_germ cmp ha i y.val x.val (m.image_back cmp ha i e.domain x)
      R x.property hy (m.constants cmp ha R c) img).symm
    have eq := germ_res_apply (m.B i).ring.obj k y.val hy ((m.B i).scalar e.domain c)
    rw [(m.B i).natural] at eq
    exact eq.symm.trans (congrArg (germ (m.B i).ring.obj _ y.val hy)
      (m.constants_apply cmp ha R c i).symm)
  sections V f hf x hx := by
    let y := (m.chartHomeo cmp ha i e.domain).symm x
    obtain ⟨W,l,s,h,t⟩ := e.sections V f hf y hx
    let R := m.region cmp ha i W
    let k : m.part cmp ha R i ⟶ W := homOfLE (m.region_part cmp ha i W).le
    obtain ⟨a,ea⟩ := m.project_surjective i (W := R) (by rintro _ ⟨z,_,rfl⟩; exact ⟨z,rfl⟩)
      ((m.B i).ring.obj.map k.op s)
    have sub : R ≤ m.region cmp ha i e.domain := image_mono l
    refine ⟨R,sub,a,⟨y.val,h,m.image_back cmp ha i e.domain x⟩,?_⟩
    intro z
    let w : m.region cmp ha i e.domain := ⟨z.val,sub z.property⟩
    let v := (m.chartHomeo cmp ha i e.domain).symm w
    have hv : v.val ∈ m.part cmp ha R i := by
      change m.inclusion cmp ha i v.val ∈ R
      rw [show m.inclusion cmp ha i v.val = w.val from m.image_back cmp ha i e.domain w]
      exact z.property
    obtain ⟨mV,eq⟩ := t ⟨v.val,k.le hv⟩
    refine ⟨mV,?_⟩
    let E := m.equivAt cmp ha img i _ _ (m.image_back cmp ha i e.domain w)
    apply E.injective
    refine (m.equivAt_germ cmp ha i v.val w.val (m.image_back cmp ha i e.domain w)
      R z.property hv a img).trans ?_
    exact (congrArg (germ (m.B i).ring.obj _ v.val hv) ea).trans
      ((germ_res_apply _ k _ hv s).trans (eq.trans (E.apply_symm_apply _).symm))

def analytic : ComplexSpace (m.total cmp ha) where
  toLocalComplexSheaf := m.localSheaf cmp ha img
  hausdorff := by
    let := A.hausdorff
    exact (m.atlas cmp ha).hausdorff
  cover := by
    intro z
    induction z using Quotient.inductionOn with
    | _ y =>
      obtain ⟨n,e,h⟩ := (m.B y.1).cover y.2
      exact ⟨n,m.liftChart cmp ha img y.1 e,⟨y.2,h,rfl⟩⟩
end Models

namespace Models
variable (m : Models A) (cmp : Expected.compareNormalization.{u}) (ha : SpaceReduced A)
    (img : Expected.normalizationImage.{u})

lemma projection_stalk (i : X) (y : m.D i)
    (b : analyticStalk A.ring ((m.maps i).map y)) :
    m.localEquiv cmp ha img i y
      (analyticPullback (m.analytic cmp ha img) A (m.projection cmp ha) (m.projectionPull cmp ha)
        (m.inclusion cmp ha i y) b) =
      analyticPullback (m.B i) A (m.maps i).map (m.maps i).pull y b := by
  obtain ⟨W,h,s,rfl⟩ := exists_germ_eq A.ring.obj b
  refine (congrArg (m.localEquiv cmp ha img i y)
    (pull_germ (A := A) (B := m.analytic cmp ha img) (m.projection cmp ha)
      (m.projectionPull cmp ha) W (m.inclusion cmp ha i y) h s)).trans ?_
  exact ((m.presentation cmp ha img i y).choose_spec
    ((Opens.map (m.projection cmp ha)).obj W) h (m.pullSections cmp ha W s)).trans
      (pull_germ (A := A) (B := m.B i) (m.maps i).map (m.maps i).pull W y h s).symm

lemma represented {d : ℕ} (i : X) (e : AnalyticChart (m.B i).toLocalComplexSheaf n)
    (c : AnalyticChart A.toLocalComplexSheaf d) (x : e.domain)
    (h : LocallyRepresented (m.B i) A (m.maps i).map (m.maps i).pull e c x) :
    LocallyRepresented (m.analytic cmp ha img) A (m.projection cmp ha) (m.projectionPull cmp ha)
      (m.liftChart cmp ha img i e) c (m.chartHomeo cmp ha i e.domain x) := by
  obtain ⟨S,F,hx,l,hf,k,rep⟩ := h
  let H := m.chartHomeo cmp ha i e.domain
  refine ⟨S,F,?_,l,hf,k,?_⟩
  · change e.coord (H.symm (H x)) ∈ S
    rwa [H.symm_apply_apply]
  · have step (y : e.domain) (hy : e.coord y ∈ S)
        (z : m.total cmp ha) (eq : m.inclusion cmp ha i y.val = z) :
        ∃ h : m.projection cmp ha z ∈ c.domain,
          F (e.coord y) = c.coord ⟨m.projection cmp ha z,h⟩ ∧
          ∀ (g : Cn d → ℂ) (b : germRing (c.coord ⟨m.projection cmp ha z,h⟩)),
            b.val = (g : Filter.Germ (nhds (c.coord ⟨m.projection cmp ha z,h⟩)) ℂ) →
            ∃ a : germRing (e.coord y),
              a.val = (g ∘ F : Filter.Germ (nhds (e.coord y)) ℂ) ∧
              (m.equivAt cmp ha img i y.val z eq).symm (e.proj y a) =
                analyticPullback (m.analytic cmp ha img) A (m.projection cmp ha)
                  (m.projectionPull cmp ha) z (c.proj ⟨m.projection cmp ha z,h⟩ b) := by
      subst z
      obtain ⟨h,he,r⟩ := rep y hy
      refine ⟨h,he,?_⟩
      intro g b hb
      obtain ⟨a,ha',ea⟩ := r g b hb
      exact ⟨a,ha',(m.localEquiv cmp ha img i y.val).symm_apply_eq.mpr
        (ea.trans (m.projection_stalk cmp ha img i y.val _).symm)⟩
    intro w hw
    exact step (H.symm w) hw w.val (m.image_back cmp ha i e.domain w)

def holomorphic : HolomorphicMorphism (m.analytic cmp ha img) A where
  map := m.projection cmp ha
  pull := m.projectionPull cmp ha
  scalar U c := by
    apply Subtype.ext
    funext i
    exact ((m.maps i).scalar U c).trans
      (m.constants_apply cmp ha ((Opens.map (m.projection cmp ha)).obj U) c i).symm
  localMap := by
    intro z
    induction z using Quotient.inductionOn with
    | _ y =>
      intro b h
      have eq := m.projection_stalk cmp ha img y.1 y.2 b
      exact (m.maps y.1).localMap _ b
        ((congrArg IsUnit eq).mp (h.map (m.localEquiv cmp ha img y.1 y.2)))
  representative := by
    intro z
    induction z using Quotient.inductionOn with
    | _ y =>
      obtain ⟨n,d,e,c,h,r⟩ := (m.maps y.1).representative y.2
      exact ⟨n,d,m.liftChart cmp ha img y.1 e,c,⟨y.2,h,rfl⟩,
        m.represented cmp ha img y.1 e c ⟨y.2,h⟩ r⟩

theorem normalization : IsNormalization (m.holomorphic cmp ha img) := by
  apply (m.atlas cmp ha).normalization A ha m.B m.maps (fun _ => rfl) m.patch
    (m.analytic cmp ha img) _ (fun _ => rfl)
  · intro i y
    have h := (m.patch i).normal y (m.inside i y)
    let E : LocalAnalyticRing (m.analytic cmp ha img) (m.inclusion cmp ha i y) ≃+*
        LocalAnalyticRing (m.B i) y := m.localEquiv cmp ha img i y
    let := h.1
    let := h.2
    exact ⟨E.injective.isDomain E,IsIntegrallyClosed.of_equiv E.symm⟩
  · intro i W hw
    let L := (Opens.map (m.projection cmp ha)).obj W
    have sub : (L : Set (m.total cmp ha)) ⊆ range (m.inclusion cmp ha i) := by
      change _ ⊆ range ((m.atlas cmp ha).incl i)
      rw [Atlas.rangeIncl]
      exact fun _ h => (hw h).1
    have b := (m.patch i).sections W hw
    have inj := m.project_injective img i sub
    constructor
    · intro s t eq
      exact b.1 (congrArg (fun a : m.families L => a.val i) eq)
    · intro s
      obtain ⟨t,ht⟩ := b.2 (s.val i)
      exact ⟨t,inj ht⟩
end Models

/-- The construction still required locally. The source is allowed to
extend past the patch, as in the graph theorem. -/
def BranchPatches (A : ComplexSpace X) : Prop :=
  ∀ (x : X) (n : ℕ) (e : AnalyticChart A.toLocalComplexSheaf n) (hx : x ∈ e.domain),
    ∃ (Y : TopCat.{u}) (B : ComplexSpace Y) (f : HolomorphicMorphism B A)
      (U : Opens X), x ∈ U ∧ Patch f U ∧
      Nonempty ({y : Y // f.map y = x} ≃ {T // GermBranch (ChartSetGerm e ⟨x,hx⟩) T})

structure Centered (A : ComplexSpace X) (x : X) where
  Y : TopCat.{u}
  B : ComplexSpace Y
  f : HolomorphicMorphism B A
  U : Opens X
  center : x ∈ U
  patch : Patch f U

def Centered.models (c : ∀ x, Centered A x) : Models A where
  U x := (c x).U
  center x := (c x).center
  D x := TopCat.of (above (c x).f (c x).U)
  B x := space (c x).B (above (c x).f (c x).U)
  maps x := source (c x).f (above (c x).f (c x).U)
  inside _ y := y.property
  patch x := sourcePatch _ (c x).patch

lemma Centered.centralFiber (c : ∀ x, Centered A x) (x : X)
    (cmp : Expected.compareNormalization.{u}) (ha : SpaceReduced A)
    (img : Expected.normalizationImage.{u}) :
    Nonempty ({y : (Centered.models c).total cmp ha //
      ((Centered.models c).holomorphic cmp ha img).map y = x} ≃
      {y : (c x).Y // (c x).f.map y = x}) := by
  let m := Centered.models c
  obtain ⟨b⟩ := (m.atlas cmp ha).fiber x
  let k : {y : m.D x // (m.maps x).map y = x} → {y : (c x).Y // (c x).f.map y = x} :=
    fun y => ⟨y.val.val,y.property⟩
  refine ⟨b.symm.trans (Equiv.ofBijective k ⟨?_,?_⟩)⟩
  · intro y z h
    have eq : y.val.val = z.val.val := congrArg (fun w : {w : (c x).Y // (c x).f.map w = x} => w.val) h
    exact Subtype.ext (Subtype.ext eq)
  · intro y
    have h : (c x).f.map y.val ∈ (c x).U := by rw [y.property]; exact (c x).center
    exact ⟨⟨⟨y.val,h⟩,y.property⟩,rfl⟩

/-- Local existence with the branch count implies the entire global theorem.
For the count in a specified chart, use that chart at its center and compare
the resulting global map to the given normalization. -/
theorem globalize (cmp : Expected.compareNormalization.{u})
    (img : Expected.normalizationImage.{u})
    (patches : ∀ {X : TopCat.{u}} (A : ComplexSpace X), SpaceReduced A → BranchPatches A) :
    Expected.finiteNormalization.{u} := by
  classical
  apply reduceToConstruction cmp img
  intro X A ha
  have avail (x : X) : Nonempty (Centered A x) := by
    obtain ⟨n,e,h⟩ := A.cover x
    obtain ⟨Y,B,f,U,m,p,_⟩ := patches A ha x n e h
    exact ⟨⟨Y,B,f,U,m,p⟩⟩
  let c := fun x => (avail x).some
  let M := Centered.models c
  refine ⟨M.total cmp ha,M.analytic cmp ha img,M.holomorphic cmp ha img,
    M.normalization cmp ha img,?_⟩
  intro x n e h
  obtain ⟨Y,B,f,U,m,p,⟨b⟩⟩ := patches A ha x n e h
  let d := Function.update c x (⟨Y,B,f,U,m,p⟩ : Centered A x)
  let N := Centered.models d
  obtain ⟨a⟩ := fiberEquiv cmp _ _ (M.normalization cmp ha img) (N.normalization cmp ha img) x
  obtain ⟨k⟩ := Centered.centralFiber d x cmp ha img
  have count : Nonempty ({y : (d x).Y // (d x).f.map y = x} ≃
      {T // GermBranch (ChartSetGerm e ⟨x,h⟩) T}) := by
    unfold d
    rw [Function.update_self]
    exact ⟨b⟩
  exact ⟨a.trans (k.trans count.some)⟩


open Filter
namespace Shift
variable {a b : Cn n}

def tr (a b z : Cn n) := z - b + a

lemma diff (a b : Cn n) : Differentiable ℂ (tr a b) :=
  (differentiable_id.sub_const b).add_const a

lemma tend (a b : Cn n) : Tendsto (tr a b) (nhds b) (nhds a) := by
  simpa [tr] using (diff a b).continuous.continuousAt (x := b) |>.tendsto

lemma analytic (a b : Cn n) {U Z : Set (Cn n)} (h : IsAnalyticSubset U Z) :
    IsAnalyticSubset (tr a b ⁻¹' U) (tr a b ⁻¹' Z) := by
  have c := (diff a b).continuous
  refine ⟨h.1.preimage c,preimage_mono h.2.1,?_⟩
  intro x hx
  obtain ⟨V,o,m,l,k,f,hf,eq⟩ := h.2.2 _ hx
  exact ⟨_,o.preimage c,m,preimage_mono l,k,fun i => f i ∘ tr a b,fun i =>
    (holomorphicIff (o.preimage c)).mpr ((powerDifferentiable (hf i)).comp
      (diff a b).differentiableOn (fun _ q => q)),fun _ hz => eq _ hz⟩

def shift (b : Cn n) (S : AnalyticSetGerm a) : AnalyticSetGerm b :=
  ⟨S.val.compTendsto (tr a b) (tend a b),by
    obtain ⟨U,Z,h,H,e⟩ := S.property
    refine ⟨_,_,?_,analytic a b H,?_⟩
    · change b - b + a ∈ U
      simpa using h
    · rw [← e]; rfl⟩

lemma cancel (S : AnalyticSetGerm a) (b : Cn n) : shift a (shift b S) = S := by
  apply Subtype.ext
  obtain ⟨U,Z,h,H,e⟩ := S.property
  change (S.val.compTendsto _ (tend a b)).compTendsto _ (tend b a) = S.val
  rw [← e]
  exact Germ.coe_eq.mpr (Eventually.of_forall fun z => by
    change (tr a b (tr b a z) ∈ Z) = (z ∈ Z)
    simp [tr])

lemma mono (b : Cn n) {S T : AnalyticSetGerm a} (h : S ≤ T) : shift b S ≤ shift b T := by
  obtain ⟨_,_,_,_,s⟩ := S.property
  obtain ⟨_,_,_,_,t⟩ := T.property
  change S.val ≤ T.val at h
  change S.val.compTendsto _ (tend a b) ≤ T.val.compTendsto _ (tend a b)
  rw [← s,← t,Germ.coe_le] at h
  rw [← s,← t,Germ.coe_compTendsto,Germ.coe_compTendsto,Germ.coe_le]
  exact (tend a b).eventually h

def order (a b : Cn n) : AnalyticSetGerm a ≃o AnalyticSetGerm b where
  toFun := shift b
  invFun := shift a
  left_inv S := cancel S b
  right_inv T := cancel T a
  map_rel_iff' := by
    intro S T
    exact ⟨fun h => by simpa only [cancel] using mono a (S := shift b S) (T := shift b T) h,
      mono b⟩

lemma irreducible (b : Cn n) {S : AnalyticSetGerm a} (h : IrreducibleGerm S) :
    IrreducibleGerm (shift b S) := by
  constructor
  · intro k
    apply h.1
    rw [← cancel S b]
    change (shift b S).val.compTendsto _ (tend b a) = _
    rw [k]
    rfl
  intro T U ht hu e
  have lt {R : AnalyticSetGerm b} (l : R < shift b S) : shift a R < S := by
    have k : shift a R < shift a (shift b S) := (order b a).strictMono l
    rwa [cancel] at k
  apply h.2 _ _ (lt ht) (lt hu)
  have comp := congrArg (fun p : Germ (nhds b) Prop => p.compTendsto (tr b a) (tend b a)) e
  refine Eq.trans ?_ (comp.trans (congrArg Subtype.val (cancel S b)))
  obtain ⟨_,_,_,_,t⟩ := T.property
  obtain ⟨_,_,_,_,u⟩ := U.property
  unfold shift
  dsimp only
  rw [← t,← u]
  rfl

def branches (a b : Cn n) (S : AnalyticSetGerm a) :
    {T // GermBranch S T} ≃ {T // GermBranch (shift b S) T} := by
  have forward {u v : Cn n} {P Q : AnalyticSetGerm u} (h : GermBranch P Q) :
      GermBranch (shift v P) (shift v Q) := by
    refine ⟨irreducible _ h.1,mono _ h.2.1,?_⟩
    intro R hr l k
    have e := h.2.2 _ (irreducible u hr) (by simpa only [cancel] using mono u l)
      (by simpa only [cancel] using mono u k)
    simpa only [cancel] using congrArg (shift v) e
  apply Equiv.subtypeEquiv (order a b).toEquiv
  intro T
  change GermBranch S T ↔ GermBranch (shift b S) (shift b T)
  exact ⟨forward,fun h => by simpa only [cancel] using forward (v := a) h⟩
end Shift

def HasModel (A : ComplexSpace X) (x : X) (e : AnalyticChart A.toLocalComplexSheaf n)
    (hx : x ∈ e.domain) : Prop :=
  ∃ (Y : TopCat.{u}) (B : ComplexSpace Y) (f : HolomorphicMorphism B A)
    (U : Opens X), x ∈ U ∧ Patch f U ∧
    Nonempty ({y : Y // f.map y = x} ≃ {T // GermBranch (ChartSetGerm e ⟨x,hx⟩) T})

theorem modelOfIrreducible (graphs : Expected.localNormalization.{u}) (ha : SpaceReduced A)
    (x : X) (e : AnalyticChart A.toLocalComplexSheaf n) (hx : x ∈ e.domain)
    (h : IrreducibleGerm (ChartSetGerm e ⟨x,hx⟩)) : HasModel A x e hx := by
  let S := ChartSetGerm e ⟨x,hx⟩
  have rep : RepresentsGerm (Shift.shift 0 S)
      {z | z + e.coord ⟨x,hx⟩ ∈ range e.coord} := by
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun z => by
      change (z + e.coord ⟨x,hx⟩ ∈ range e.coord) =
        (Shift.tr (e.coord ⟨x,hx⟩) 0 z ∈ range e.coord)
      simp only [Shift.tr,sub_zero]
  obtain ⟨Y,B,f,U,m,p,y,hy,uniq⟩ := irreduciblePatch graphs A ha x
    (.inr ⟨n,e,hx,Shift.shift 0 S,Shift.irreducible 0 h,rep⟩)
  have self : GermBranch S S := ⟨h,le_rfl,fun _ _ l k => le_antisymm k l⟩
  exact ⟨Y,B,f,U,m,p,⟨{
    toFun := fun _ => ⟨S,self⟩
    invFun := fun _ => ⟨y,hy⟩
    left_inv := fun z => Subtype.ext (uniq z.val z.property).symm
    right_inv := fun T => Subtype.ext (T.property.2.2 S h T.property.2.1 le_rfl) }⟩⟩

theorem reduceToReducible (cmp : Expected.compareNormalization.{u})
    (graphs : Expected.localNormalization.{u}) (img : Expected.normalizationImage.{u})
    (multi : ∀ {X : TopCat.{u}} (A : ComplexSpace X), SpaceReduced A →
      ∀ (x : X) (n : ℕ) (e : AnalyticChart A.toLocalComplexSheaf n) (hx : x ∈ e.domain),
        ¬ IrreducibleGerm (ChartSetGerm e ⟨x,hx⟩) → HasModel A x e hx) :
    Expected.finiteNormalization.{u} := by
  apply globalize cmp img
  intro X A ha x n e hx
  by_cases h : IrreducibleGerm (ChartSetGerm e ⟨x,hx⟩)
  · exact modelOfIrreducible graphs ha x e hx h
  · exact multi A ha x n e hx h

/-- A family of branch maps. Unlike an atlas, its pieces are disjoint
even where their images in the base overlap. -/
structure BranchMaps (A : ComplexSpace X) (I : Type) where
  D : I → TopCat.{u}
  B : ∀ i, ComplexSpace (D i)
  maps : ∀ i, HolomorphicMorphism (B i) A

namespace BranchMaps
variable {I : Type} (m : BranchMaps A I)

abbrev total := TopCat.of (Σ i, m.D i)
def inclusion (i : I) : m.D i ⟶ m.total := TopCat.ofHom ⟨@Sigma.mk I (fun j => ↥(m.D j)) i,continuous_sigmaMk (σ := fun j => ↥(m.D j))⟩
lemma embedding (i : I) : IsOpenEmbedding (m.inclusion i) := IsOpenEmbedding.sigmaMk (σ := fun j => ↥(m.D j)) (i := i)
abbrev part (W : Opens m.total) (i : I) := (Opens.map (m.inclusion i)).obj W
def families (W : Opens m.total) : Subring (∀ i, Scalars (m.B i).ring (m.part W i)) := ⊤

def res {W L : Opens (m.total)} (l : L ⟶ W) :
    m.families W →+* m.families L where
  toFun s := ⟨fun i => (m.B i).ring.obj.map ((Opens.map (m.inclusion i)).map l).op
    (s.val i),by trivial⟩
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)
  map_mul' _ _ := Subtype.ext (funext fun _ => map_mul _ _ _)

def presheaf : (m.total).Presheaf RingCat.{u} where
  obj W := RingCat.of (m.families W.unop)
  map l := RingCat.ofHom (m.res l.unop)
  map_id W := by
    apply RingCat.hom_ext
    apply RingHom.ext
    intro s
    exact Subtype.ext (funext fun i => ConcreteCategory.congr_hom
      ((m.B i).ring.obj.map_id (op (m.part W.unop i))) (s.val i))
  map_comp {W L T} l k := by
    apply RingCat.hom_ext
    apply RingHom.ext
    intro s
    exact Subtype.ext (funext fun i => ConcreteCategory.congr_hom
      ((m.B i).ring.obj.map_comp ((Opens.map (m.inclusion i)).map l.unop).op
        ((Opens.map (m.inclusion i)).map k.unop).op) (s.val i))
def glued : Rings (m.total) := by
  refine ⟨m.presheaf,(isSheaf_iff_isSheafUniqueGluing _).mpr ?_⟩
  intro ι W s h
  let P (i : I) := Opens.map (m.inclusion i)
  let R (i : I) (k : ι) := (P i).obj (W k)
  let F (i : I) (k : ι) : Scalars (m.B i).ring (R i k) := (s k).val i
  have hc (i : I) : IsCompatible (m.B i).ring.obj (R i) (F i) := by
    intro k l
    exact congrArg (fun a : m.families (W k ⊓ W l) => a.val i) (h k l)
  have cover (i : I) : (P i).obj (iSup W) ≤ iSup (R i) := by
    intro y hy
    obtain ⟨k,hk⟩ := Opens.mem_iSup.mp (show m.inclusion i y ∈ iSup W from hy)
    exact Opens.mem_iSup.mpr ⟨k,hk⟩
  choose a spec using fun i => (TopCat.Sheaf.existsUnique_gluing' (m.B i).ring (R i)
    ((P i).obj (iSup W)) (fun k => (P i).map (Opens.leSupr W k)) (cover i) (F i) (hc i)).exists
  have fam : a ∈ m.families (iSup W) := by trivial
  refine ⟨⟨a,fam⟩,fun k => Subtype.ext (funext fun i => spec i k),?_⟩
  intro b hb
  apply Subtype.ext
  funext i
  apply TopCat.Sheaf.eq_of_locally_eq' (m.B i).ring (R i) _
    (fun k => (P i).map (Opens.leSupr W k)) (cover i)
  intro k
  rw [spec]
  exact congrArg (fun v : m.families (W k) => v.val i) (hb k)

lemma project_injective {W : Opens m.total} (j : I)
    (hw : (W : Set m.total) ⊆ range (m.inclusion j)) :
    Function.Injective (fun s : m.families W => s.val j) := by
  intro s t h
  apply Subtype.ext
  funext i
  by_cases e : i = j
  · subst i; exact h
  apply section_ext (m.B i).ring
  intro y hy
  obtain ⟨z,eq⟩ := hw hy
  exact (e (congrArg (fun v : Σ i, m.D i => v.fst) eq.symm)).elim

lemma project_surjective {W : Opens m.total} (j : I)
    (_hw : (W : Set m.total) ⊆ range (m.inclusion j)) :
    Function.Surjective (fun s : m.families W => s.val j) := by
  classical
  intro s
  let a : ∀ i, Scalars (m.B i).ring (m.part W i) := Function.update 0 j s
  exact ⟨⟨a,by trivial⟩,Function.update_self _ _ _⟩

def region (i : I) (S : Opens (m.D i)) : Opens (m.total) :=
  ⟨m.inclusion i '' (S : Set (m.D i)),(m.embedding i).isOpenMap _ S.isOpen⟩

lemma region_part (i : I) (S : Opens (m.D i)) :
    m.part (m.region i S) i = S :=
  SetLike.coe_injective (Set.preimage_image_eq _ (m.embedding i).injective)

def evaluate (i : I) (y : m.D i) (W : Opens (m.total)) (h : m.inclusion i y ∈ W) :
    Scalars (m.glued) W →+* analyticStalk (m.B i).ring y :=
  (germ (m.B i).ring.obj (m.part W i) y h).hom.comp
    ((Pi.evalRingHom _ i).comp (m.families W).subtype)

lemma presentation (i : I) (y : m.D i) :
    ∃ E : analyticStalk (m.glued) (m.inclusion i y) ≃+*
        analyticStalk (m.B i).ring y, ∀ W h s,
      E (germ (m.glued).obj W _ h s) = m.evaluate i y W h s := by
  apply SpaceCharts.stalkPresentation _ _ (m.evaluate i y)
  · intro W L k h s
    exact germ_res_apply (m.B i).ring.obj ((Opens.map (m.inclusion i)).map k)
      y h (s.val i)
  · intro W h s t e
    obtain ⟨S,hs,l,r,eq⟩ := germ_eq (m.B i).ring.obj y h h (s.val i) (t.val i) e
    let R := m.region i S
    let k : R ⟶ W := homOfLE (by rintro _ ⟨z,hz,rfl⟩; exact l.le hz)
    apply germ_ext (m.glued).obj R ⟨y,hs,rfl⟩ k k
    apply m.project_injective i (W := R) (by rintro _ ⟨z,_,rfl⟩; exact ⟨z,rfl⟩)
    let j : m.part R i ⟶ S := homOfLE (m.region_part i S).le
    have u := congrArg ((m.B i).ring.obj.map j.op) eq
    dsimp only at u
    rw [← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,
      ← Functor.map_comp,← Functor.map_comp] at u
    exact u
  · intro b
    obtain ⟨S,hs,s,rfl⟩ := exists_germ_eq (m.B i).ring.obj b
    let R := m.region i S
    let j : m.part R i ⟶ S := homOfLE (m.region_part i S).le
    obtain ⟨a,ea⟩ := m.project_surjective i (W := R) (by rintro _ ⟨z,_,rfl⟩; exact ⟨z,rfl⟩)
      ((m.B i).ring.obj.map j.op s)
    exact ⟨R,⟨y,hs,rfl⟩,a,(congrArg (germ (m.B i).ring.obj (m.part R i) y ⟨y,hs,rfl⟩) ea).trans
      (germ_res_apply _ j _ _ _)⟩

def localEquiv (i : I) (y : m.D i) :=
  (m.presentation i y).choose

def projection : m.total ⟶ X :=
  TopCat.ofHom ⟨fun y => (m.maps y.1).map y.2,continuous_sigma fun i => (m.maps i).map.hom.continuous⟩

def pullSections (U : Opens X) : Scalars A.ring U →+*
    Scalars (m.glued) ((Opens.map (m.projection)).obj U) where
  toFun s := ⟨fun i => (m.maps i).pull.hom.app (op U) s,by trivial⟩
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)
  map_mul' _ _ := Subtype.ext (funext fun _ => map_mul _ _ _)

def projectionPull : A.ring ⟶ directImage (m.projection) (m.glued) where
  hom := {
    app := fun W => RingCat.ofHom (m.pullSections W.unop)
    naturality := by
      intro W L k
      apply RingCat.hom_ext
      apply RingHom.ext
      intro s
      exact Subtype.ext (funext fun i => ConcreteCategory.congr_hom
        ((m.maps i).pull.hom.naturality k) s) }
def constants (W : Opens (m.total)) : ℂ →+* Scalars (m.glued) W :=
  ((m.glued).obj.map (homOfLE (show W ≤ (Opens.map (m.projection)).obj ⊤
    from fun _ _ => trivial)).op).hom.comp
      ((m.pullSections ⊤).comp (A.scalar ⊤))

lemma constants_apply (W : Opens (m.total)) (c : ℂ) (i : I) :
    (m.constants W c).val i = (m.B i).scalar (m.part W i) c := by
  let k : m.part W i ⟶ above (m.maps i) ⊤ := homOfLE (fun _ _ => trivial)
  exact (congrArg ((m.B i).ring.obj.map k.op) ((m.maps i).scalar ⊤ c)).trans
    ((m.B i).natural k c)

def localSheaf :
    LocalComplexSheaf (m.total) where
  ring := m.glued
  comm W s t := Subtype.ext (funext fun i => (m.B i).comm _ (s.val i) (t.val i))
  scalar := m.constants
  natural := by
    intro W L k c
    apply Subtype.ext
    funext i
    let j := (Opens.map (m.inclusion i)).map k
    exact (congrArg ((m.B i).ring.obj.map j.op) (m.constants_apply W c i)).trans
      (((m.B i).natural j c).trans (m.constants_apply L c i).symm)
  localRing := by
    intro y
    ·
      let E := m.localEquiv y.1 y.2
      let := (m.B y.1).localRing y.2
      let := E.toRingHom.domain_nontrivial
      change IsLocalRing (analyticStalk (m.glued) (m.inclusion y.1 y.2))
      exact IsLocalRing.of_surjective' E.symm.toRingHom E.symm.surjective

def chartHomeo (i : I) (S : Opens (m.D i)) : S ≃ₜ m.region i S :=
  (m.embedding i).isEmbedding.homeomorphImage (S : Set (m.D i))

lemma image_back (i : I) (S : Opens (m.D i)) (x : m.region i S) :
    m.inclusion i ((m.chartHomeo i S).symm x).val = x.val :=
  congrArg Subtype.val ((m.chartHomeo i S).apply_symm_apply x)

def equivAt (i : I) (y : m.D i)
    (x : m.total) (e : m.inclusion i y = x) :
    analyticStalk (m.glued) x ≃+* analyticStalk (m.B i).ring y := by
  subst x
  exact m.localEquiv i y

lemma equivAt_germ (i : I) (y : m.D i) (x : m.total)
    (e : m.inclusion i y = x) (W : Opens (m.total)) (h : x ∈ W)
    (k : y ∈ m.part W i) (s : Scalars (m.glued) W)
    :
    m.equivAt i y x e (germ (m.glued).obj W x h s) =
      germ (m.B i).ring.obj _ y k (s.val i) := by
  subst x
  exact (m.presentation i y).choose_spec W h s
def liftChart (i : I) (e : AnalyticChart (m.B i).toLocalComplexSheaf n) :
    AnalyticChart (m.localSheaf) n where
  domain := m.region i e.domain
  coord := e.coord ∘ (m.chartHomeo i e.domain).symm
  embedding := e.embedding.comp (m.chartHomeo i e.domain).symm.isEmbedding
  ambient := e.ambient
  count := e.count
  eqn := e.eqn
  holo := e.holo
  image := by rw [(m.chartHomeo i e.domain).symm.surjective.range_comp,e.image]
  inside _ := e.inside _
  proj x := (m.equivAt i _ _ (m.image_back i e.domain x)).symm.toRingHom.comp
    (e.proj ((m.chartHomeo i e.domain).symm x))
  onto x := (m.equivAt i _ _ (m.image_back i e.domain x)).symm.surjective.comp
    (e.onto ((m.chartHomeo i e.domain).symm x))
  kernel x g := by
    let E := m.equivAt i _ _ (m.image_back i e.domain x)
    let y := (m.chartHomeo i e.domain).symm x
    change E.symm (e.proj y g) = 0 ↔ _
    rw [map_eq_zero_iff _ E.symm.injective]
    exact e.kernel y g
  constants x c g h := by
    let y := (m.chartHomeo i e.domain).symm x
    let R := m.region i e.domain
    let k : m.part R i ⟶ e.domain := homOfLE (m.region_part i e.domain).le
    have hy : y.val ∈ m.part R i := ⟨y.val,y.property,rfl⟩
    let E := m.equivAt i _ _ (m.image_back i e.domain x)
    apply E.injective
    refine (E.apply_symm_apply _).trans ((e.constants y c g h).trans ?_)
    refine Eq.trans ?_ (m.equivAt_germ i y.val x.val (m.image_back i e.domain x)
      R x.property hy (m.constants R c)).symm
    have eq := germ_res_apply (m.B i).ring.obj k y.val hy ((m.B i).scalar e.domain c)
    rw [(m.B i).natural] at eq
    exact eq.symm.trans (congrArg (germ (m.B i).ring.obj _ y.val hy)
      (m.constants_apply R c i).symm)
  sections V f hf x hx := by
    let y := (m.chartHomeo i e.domain).symm x
    obtain ⟨W,l,s,h,t⟩ := e.sections V f hf y hx
    let R := m.region i W
    let k : m.part R i ⟶ W := homOfLE (m.region_part i W).le
    obtain ⟨a,ea⟩ := m.project_surjective i (W := R) (by rintro _ ⟨z,_,rfl⟩; exact ⟨z,rfl⟩)
      ((m.B i).ring.obj.map k.op s)
    have sub : R ≤ m.region i e.domain := image_mono l
    refine ⟨R,sub,a,⟨y.val,h,m.image_back i e.domain x⟩,?_⟩
    intro z
    let w : m.region i e.domain := ⟨z.val,sub z.property⟩
    let v := (m.chartHomeo i e.domain).symm w
    have hv : v.val ∈ m.part R i := by
      change m.inclusion i v.val ∈ R
      rw [show m.inclusion i v.val = w.val from m.image_back i e.domain w]
      exact z.property
    obtain ⟨mV,eq⟩ := t ⟨v.val,k.le hv⟩
    refine ⟨mV,?_⟩
    let E := m.equivAt i _ _ (m.image_back i e.domain w)
    apply E.injective
    refine (m.equivAt_germ i v.val w.val (m.image_back i e.domain w)
      R z.property hv a).trans ?_
    exact (congrArg (germ (m.B i).ring.obj _ v.val hv) ea).trans
      ((germ_res_apply _ k _ hv s).trans (eq.trans (E.apply_symm_apply _).symm))

def analytic : ComplexSpace (m.total) where
  toLocalComplexSheaf := m.localSheaf
  hausdorff := by
    let : ∀ i, T2Space (m.D i) := fun i => (m.B i).hausdorff
    exact (inferInstance : T2Space (Σ i, m.D i))
  cover := by
    intro y
    ·
      obtain ⟨n,e,h⟩ := (m.B y.1).cover y.2
      exact ⟨n,m.liftChart y.1 e,⟨y.2,h,rfl⟩⟩
lemma projection_stalk (i : I) (y : m.D i)
    (b : analyticStalk A.ring ((m.maps i).map y)) :
    m.localEquiv i y
      (analyticPullback (m.analytic) A (m.projection) (m.projectionPull)
        (m.inclusion i y) b) =
      analyticPullback (m.B i) A (m.maps i).map (m.maps i).pull y b := by
  obtain ⟨W,h,s,rfl⟩ := exists_germ_eq A.ring.obj b
  refine (congrArg (m.localEquiv i y)
    (pull_germ (A := A) (B := m.analytic) (m.projection)
      (m.projectionPull) W (m.inclusion i y) h s)).trans ?_
  exact ((m.presentation i y).choose_spec
    ((Opens.map (m.projection)).obj W) h (m.pullSections W s)).trans
      (pull_germ (A := A) (B := m.B i) (m.maps i).map (m.maps i).pull W y h s).symm

lemma represented {d : ℕ} (i : I) (e : AnalyticChart (m.B i).toLocalComplexSheaf n)
    (c : AnalyticChart A.toLocalComplexSheaf d) (x : e.domain)
    (h : LocallyRepresented (m.B i) A (m.maps i).map (m.maps i).pull e c x) :
    LocallyRepresented (m.analytic) A (m.projection) (m.projectionPull)
      (m.liftChart i e) c (m.chartHomeo i e.domain x) := by
  obtain ⟨S,F,hx,l,hf,k,rep⟩ := h
  let H := m.chartHomeo i e.domain
  refine ⟨S,F,?_,l,hf,k,?_⟩
  · change e.coord (H.symm (H x)) ∈ S
    rwa [H.symm_apply_apply]
  · have step (y : e.domain) (hy : e.coord y ∈ S)
        (z : m.total) (eq : m.inclusion i y.val = z) :
        ∃ h : m.projection z ∈ c.domain,
          F (e.coord y) = c.coord ⟨m.projection z,h⟩ ∧
          ∀ (g : Cn d → ℂ) (b : germRing (c.coord ⟨m.projection z,h⟩)),
            b.val = (g : Filter.Germ (nhds (c.coord ⟨m.projection z,h⟩)) ℂ) →
            ∃ a : germRing (e.coord y),
              a.val = (g ∘ F : Filter.Germ (nhds (e.coord y)) ℂ) ∧
              (m.equivAt i y.val z eq).symm (e.proj y a) =
                analyticPullback (m.analytic) A (m.projection)
                  (m.projectionPull) z (c.proj ⟨m.projection z,h⟩ b) := by
      subst z
      obtain ⟨h,he,r⟩ := rep y hy
      refine ⟨h,he,?_⟩
      intro g b hb
      obtain ⟨a,ha',ea⟩ := r g b hb
      exact ⟨a,ha',(m.localEquiv i y.val).symm_apply_eq.mpr
        (ea.trans (m.projection_stalk i y.val _).symm)⟩
    intro w hw
    exact step (H.symm w) hw w.val (m.image_back i e.domain w)

def holomorphic : HolomorphicMorphism (m.analytic) A where
  map := m.projection
  pull := m.projectionPull
  scalar U c := by
    apply Subtype.ext
    funext i
    exact ((m.maps i).scalar U c).trans
      (m.constants_apply ((Opens.map (m.projection)).obj U) c i).symm
  localMap := by
    intro y
    ·
      intro b h
      have eq := m.projection_stalk y.1 y.2 b
      exact (m.maps y.1).localMap _ b
        ((congrArg IsUnit eq).mp (h.map (m.localEquiv y.1 y.2)))
  representative := by
    intro y
    ·
      obtain ⟨n,d,e,c,h,r⟩ := (m.maps y.1).representative y.2
      exact ⟨n,d,m.liftChart y.1 e,c,⟨y.2,h,rfl⟩,
        m.represented y.1 e c ⟨y.2,h⟩ r⟩


end BranchMaps

namespace BranchMaps
variable {I : Type} (m : BranchMaps A I)

structure Data (x : X) (U : Opens X) : Prop where
  normal : ∀ i y, (m.maps i).map y ∈ U → NormalAt (m.B i) y
  compact : ∀ i (K : Set X), K ⊆ U → IsCompact K → IsCompact ((m.maps i).map ⁻¹' K)
  finite : ∀ i z, z ∈ U → Set.Finite {y | (m.maps i).map y = z}
  center : ∀ i, ∃! y, (m.maps i).map y = x
  onto : ∀ z ∈ U, ∃ i y, (m.maps i).map y = z
  regular : ∀ z ∈ regPart A U, ∃ (i : I) (W : Opens X), z ∈ W ∧
    (∀ j y, (m.maps j).map y ∈ W → j = i) ∧
    (∃! y, (m.maps i).map y = z) ∧
    ∀ L : Opens X, L ≤ W → Function.Bijective ((m.maps i).pull.hom.app (op L))
  dense : ∀ i, (m.maps i).map ⁻¹' (U : Set X) ⊆
    closure ((m.maps i).map ⁻¹' (regPart A U : Set X))

lemma preimage (K : Set X) : m.holomorphic.map ⁻¹' K =
    ⋃ i, m.inclusion i '' ((m.maps i).map ⁻¹' K) := by
  ext y
  constructor
  · intro hy
    exact mem_iUnion.mpr ⟨y.1,y.2,hy,rfl⟩
  · intro hy
    obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hy
    exact hz

variable {m} {x : X}
lemma Data.central (p : m.Data x U) :
    Nonempty ({y : m.total // m.holomorphic.map y = x} ≃ I) := by
  let k : {y : m.total // m.holomorphic.map y = x} → I := fun y => y.val.1
  refine ⟨Equiv.ofBijective k ⟨?_,?_⟩⟩
  · rintro ⟨⟨i,y⟩,hy⟩ ⟨⟨j,z⟩,hz⟩ eq
    change i = j at eq
    subst j
    exact Subtype.ext (congrArg (m.inclusion i) ((p.center i).unique hy hz))
  · intro i
    obtain ⟨y,h,_⟩ := p.center i
    exact ⟨⟨⟨i,y⟩,h⟩,rfl⟩

lemma Data.patch [Finite I] (p : m.Data x U) : Patch m.holomorphic U := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rintro ⟨i,y⟩ h
    let E : LocalAnalyticRing m.analytic (m.inclusion i y) ≃+*
        LocalAnalyticRing (m.B i) y := m.localEquiv i y
    let := (p.normal i y h).1
    let := (p.normal i y h).2
    exact ⟨E.injective.isDomain E,IsIntegrallyClosed.of_equiv E.symm⟩
  · intro K l h
    rw [m.preimage]
    exact isCompact_iUnion fun i => (p.compact i K l h).image (m.embedding i).continuous
  · intro z h
    change (m.holomorphic.map ⁻¹' {z}).Finite
    rw [m.preimage]
    exact finite_iUnion fun i => (p.finite i z h).image _
  · intro z h
    obtain ⟨i,y,hy⟩ := p.onto z h
    exact ⟨⟨i,y⟩,hy⟩
  · intro z h r
    obtain ⟨i,W,k,only,⟨y,hy,uniq⟩,_⟩ := p.regular z ⟨h,r⟩
    refine ⟨⟨i,y⟩,hy,?_⟩
    rintro ⟨j,w⟩ hw
    change (m.maps j).map w = z at hw
    have e := only j w (by rw [hw]; exact k)
    subst j
    exact congrArg (m.inclusion i) (uniq _ hw)
  · intro L l
    choose i W k only _ bij using fun z : L => p.regular z.val (l z.property)
    apply bijectiveOfCover m.holomorphic.pull (fun z : L => L ⊓ W z) L (fun _ => Opens.infLELeft _ _)
    · intro z hz
      exact Opens.mem_iSup.mpr ⟨⟨z,hz⟩,hz,k ⟨z,hz⟩⟩
    intro z S hs
    let R := (Opens.map m.projection).obj S
    have sub : (R : Set m.total) ⊆ range (m.inclusion (i z)) := by
      rintro ⟨j,y⟩ hy
      rw [← only z j y (hs hy).2]
      exact ⟨y,rfl⟩
    have b := bij z S (hs.trans inf_le_right)
    constructor
    · intro s t eq
      exact b.1 (congrArg (fun a : m.families R => a.val (i z)) eq)
    · intro s
      obtain ⟨t,ht⟩ := b.2 (s.val (i z))
      exact ⟨t,m.project_injective (i z) sub ht⟩
  · rintro ⟨i,y⟩ h
    exact closure_mono (show m.inclusion i '' ((m.maps i).map ⁻¹' (regPart A U : Set X)) ⊆
      m.holomorphic.map ⁻¹' (regPart A U : Set X) by rintro _ ⟨w,hw,rfl⟩; exact hw)
      (image_closure_subset_closure_image (m.embedding i).continuous ⟨y,p.dense i h,rfl⟩)
end BranchMaps

theorem assemble {I : Type} [Finite I] (m : BranchMaps A I) (x : X) (h : x ∈ U)
    (p : m.Data x U) (e : AnalyticChart A.toLocalComplexSheaf n) (hx : x ∈ e.domain)
    (count : I ≃ {T // GermBranch (ChartSetGerm e ⟨x,hx⟩) T}) : HasModel A x e hx :=
  ⟨m.total,m.analytic,m.holomorphic,U,h,p.patch,⟨p.central.some.trans count⟩⟩


namespace BranchGeometry
open Metric
variable {Z U : Set (Cn n)} {f : Cn n → ℂ} {x : Cn n} {d : ℕ}

def smooth (Z : Set (Cn n)) := {z | ∃ d, ReducedRegularAt Z z d}
def zeroNear (Z : Set (Cn n)) (f : Cn n → ℂ) :=
  interior {z | z ∈ Z → f z = 0}

/-- Vanishing on relative neighborhoods accumulating at a regular point
forces vanishing on a relative neighborhood of the point. -/
lemma propagateAt (reg : ReducedRegularAt Z x d) (ho : IsOpen U) (hx : x ∈ U)
    (hf : HolomorphicOn f U) (cl : x ∈ closure (Z ∩ zeroNear Z f)) :
    x ∈ zeroNear Z f := by
  obtain ⟨xz,S,T,p,q,m,hp,hq,a,b,c,_⟩ := reg
  have dq := (holomorphicMapIff hq.1).mp hq
  have dp := (holomorphicMapIff hp.1).mp hp
  have o := dq.continuousOn.isOpen_inter_preimage hq.1 ho
  obtain ⟨r,hr,l⟩ := isOpen_iff.mp o (p x) ⟨a ⟨m,xz⟩,show q (p x) ∈ U by
    rw [c ⟨m,xz⟩]; exact hx⟩
  let B := ball (p x) r
  have ob : IsOpen B := isOpen_ball
  have ob' := dp.continuousOn.isOpen_inter_preimage hp.1 ob
  obtain ⟨y,⟨ys,py⟩,yz,hy⟩ := mem_closure_iff.mp cl _ ob' ⟨m,mem_ball_self hr⟩
  have sub : B ⊆ T := fun _ h => (l h).1
  have H : HolomorphicOn (f ∘ q) B := (holomorphicIff ob).mpr
    ((powerDifferentiable hf).comp (dq.mono sub) fun _ h => (l h).2)
  have V := (dq.mono sub).continuousOn.isOpen_inter_preimage ob
    (show IsOpen (zeroNear Z f) from isOpen_interior)
  have h0 : q (p y) ∈ zeroNear Z f := by rw [c ⟨ys,yz⟩]; exact hy
  have all := identityOnDomain ob ((convex_ball (p x) r).isConnected ⟨_,mem_ball_self hr⟩)
    H ((holomorphicIff ob).mpr (differentiableOn_const (0 : ℂ))) V ⟨p y,py,h0⟩
    inter_subset_left (fun z hz => interior_subset hz.2 (b (sub hz.1)).2)
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [ob'.mem_nhds (show x ∈ S ∩ p ⁻¹' B from ⟨m,mem_ball_self hr⟩)] with z hz h
  have k : f (q (p z)) = 0 := all hz.2
  rwa [c ⟨hz.1,h⟩] at k

lemma identity (conn : IsConnected (smooth Z)) (dense : Z ⊆ closure (smooth Z))
    (ho : IsOpen U) (sub : Z ⊆ U) (hf : HolomorphicOn f U)
    (ne : (Z ∩ zeroNear Z f).Nonempty) : ∀ z ∈ Z, f z = 0 := by
  have inc : smooth Z ⊆ Z := by rintro z ⟨k,hk⟩; exact hk.1
  let V := zeroNear Z f
  have ov : IsOpen V := isOpen_interior
  obtain ⟨x,hx,hm⟩ := ne
  obtain ⟨w,hw,hr⟩ := mem_closure_iff.mp (dense hx) _ ov hm
  have full : smooth Z ⊆ V := by
    intro y hy
    by_contra hn
    let L := (closure (Z ∩ V))ᶜ
    have cover : smooth Z ⊆ V ∪ L := by
      rintro z ⟨k,hk⟩
      by_cases h : z ∈ closure (Z ∩ V)
      · exact Or.inl (propagateAt hk ho (sub hk.1) hf h)
      · exact Or.inr h
    obtain ⟨z,hz,v,t⟩ := conn.isPreconnected V L ov isClosed_closure.isOpen_compl
      cover ⟨w,hr,hw⟩ ⟨y,hy,(cover hy).resolve_left hn⟩
    exact t (subset_closure ⟨inc hz,v⟩)
  intro z hz
  by_contra h
  have op := (powerDifferentiable hf).continuousOn.isOpen_inter_preimage ho
    (isOpen_compl_singleton (x := (0 : ℂ)))
  obtain ⟨v,⟨_,hv⟩,r⟩ := mem_closure_iff.mp (dense hz) _ op ⟨sub hz,h⟩
  exact hv (interior_subset (full r) (inc r))

lemma containsOrigin {S : OriginGerm n} (h : IrreducibleGerm S)
    (a : IsAnalyticSubset U Z) (m : (0 : Cn n) ∈ U) (e : RepresentsGerm S Z) :
    (0 : Cn n) ∈ Z := by
  obtain ⟨V,o,v,_,k,g,hg,t⟩ := a.2.2 _ m
  apply (t _ v).mpr
  intro i
  by_contra hn
  have op := (powerDifferentiable (hg i)).continuousOn.isOpen_inter_preimage o
    (isOpen_compl_singleton (x := (0 : ℂ)))
  apply h.1
  unfold RepresentsGerm at e
  rw [← e]
  apply Germ.coe_eq.mpr
  filter_upwards [op.mem_nhds (show (0 : Cn n) ∈ V ∩ g i ⁻¹' ({0} : Set ℂ)ᶜ from ⟨v,hn⟩)]
    with z hz
  exact propext ⟨fun b => hz.2 ((t z hz.1).mp b i),False.elim⟩

abbrev Index (S : OriginGerm n) := {T // GermBranch S T}

lemma finite (S : OriginGerm n) : Finite (Index S) := (uniqueBranches S).1.1.to_subtype

structure Representatives (S : OriginGerm n) where
  ambient : Set (Cn n)
  opened : IsOpen ambient
  center : (0 : Cn n) ∈ ambient
  count : Index S → ℕ
  eqn : ∀ i, Fin (count i) → Cn n → ℂ
  holo : ∀ i j, HolomorphicOn (eqn i j) ambient
  rep : ∀ i, RepresentsGerm i.val (Sheets.locus (eqn i))
  V : Index S → Set (Cn n)
  Z : Index S → Set (Cn n)
  origin : ∀ i, (0 : Cn n) ∈ V i
  sub : ∀ i, V i ⊆ ambient
  analytic : ∀ i, IsAnalyticSubset (V i) (Z i)
  represents : ∀ i, RepresentsGerm i.val (Z i)
  connected : ∀ i, IsConnected (smooth (Z i))
  dense : ∀ i, Z i ⊆ closure (smooth (Z i))

theorem representatives (S : OriginGerm n) : Nonempty (Representatives S) := by
  let := finite S
  have eqs (i : Index S) : ∃ (U : Set (Cn n)) (k : ℕ) (g : Fin k → Cn n → ℂ),
      IsOpen U ∧ (0 : Cn n) ∈ U ∧ (∀ j, HolomorphicOn (g j) U) ∧
      RepresentsGerm i.val (Sheets.locus g) := by
    obtain ⟨W,Z,m,a,e⟩ := i.val.property
    obtain ⟨U,o,u,_,k,g,hg,t⟩ := a.2.2 _ m
    refine ⟨U,k,g,o,u,hg,?_⟩
    unfold RepresentsGerm
    rw [← e]
    exact Germ.coe_eq.mpr ((o.eventually_mem u).mono fun z h => propext (t z h).symm)
  choose U k g o m hg rep using eqs
  let W := ⋂ i, U i
  have ow : IsOpen W := isOpen_iInter_of_finite o
  have mw : (0 : Cn n) ∈ W := mem_iInter.mpr m
  have existsRep (i : Index S) :
      ∃ V Z, (0 : Cn n) ∈ V ∧ V ⊆ W ∧ IsAnalyticSubset V Z ∧ RepresentsGerm i.val Z ∧
        IsConnected (smooth Z) ∧ Z ⊆ closure (smooth Z) := by
    obtain ⟨d,_,_,h⟩ := connectedRegularRepresentatives i.val i.property.1
    obtain ⟨V,Z,u,l,a,e,c,t,_⟩ := h W (ow.mem_nhds mw)
    exact ⟨V,Z,u,l,a,e,c,t.trans (closure_mono (fun _ hz => ⟨d,hz⟩))⟩
  choose V Z u l a e c t using existsRep
  exact ⟨⟨W,ow,mw,k,g,fun i j => (holomorphicIff ow).mpr
    ((powerDifferentiable (hg i j)).mono (iInter_subset U i)),rep,V,Z,u,l,a,e,c,t⟩⟩
end BranchGeometry

namespace BranchGeometry
namespace Representatives
variable {S : OriginGerm n} (r : Representatives S)

lemma mem (i : Index S) : (0 : Cn n) ∈ r.Z i :=
  containsOrigin i.property.1 (r.analytic i) (r.origin i) (r.represents i)

lemma inside (i : Index S) : r.Z i ⊆ r.ambient := (r.analytic i).2.1.trans (r.sub i)

lemma avoid (i j : Index S) (ne : i ≠ j) {L : Set (Cn n)} (o : IsOpen L)
    (hn : (L ∩ r.Z i).Nonempty) : ∃ z ∈ L ∩ r.Z i, z ∉ Sheets.locus (r.eqn j) := by
  by_contra! h
  have sub : r.Z i ⊆ Sheets.locus (r.eqn j) := by
    intro z hz k
    obtain ⟨y,hy,m⟩ := hn
    exact identity (r.connected i) (r.dense i) r.opened (r.inside i) (r.holo j k)
      ⟨y,m,mem_interior_iff_mem_nhds.mpr (mem_of_superset (o.mem_nhds hy)
        fun t ht mt => h t ⟨ht,mt⟩ k)⟩ z hz
  have le : i.val ≤ j.val := by
    change i.val.val ≤ j.val.val
    have e := r.represents i
    have f := r.rep j
    unfold RepresentsGerm at e f
    rw [← e,← f]
    exact Eventually.of_forall fun _ hz => sub hz
  exact ne (Subtype.ext (i.property.2.2 _ j.property.1 le j.property.2.1).symm)

lemma outside (i : Index S) : IsOpen (r.ambient \ Sheets.locus (r.eqn i)) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro x ⟨m,h⟩
  obtain ⟨j,k⟩ := not_forall.mp h
  have o := (powerDifferentiable (r.holo i j)).continuousOn.isOpen_inter_preimage
    r.opened (isOpen_compl_singleton (x := (0 : ℂ)))
  exact ⟨_,fun y hy => ⟨hy.1,fun t => hy.2 (t j)⟩,o,m,k⟩

def free (i : Index S) := {z | z ∈ smooth (r.Z i) ∧
  ∀ j, z ∈ Sheets.locus (r.eqn j) → j = i}

lemma dense_free (i : Index S) : r.Z i ⊆ closure (r.free i) := by
  classical
  let := finite S
  have step (F : Finset (Index S)) (h : i ∉ F) (L : Set (Cn n)) (o : IsOpen L)
      (m : (L ∩ r.Z i).Nonempty) :
      ∃ z ∈ L ∩ smooth (r.Z i), ∀ j ∈ F, z ∉ Sheets.locus (r.eqn j) := by
    induction F using Finset.induction_on generalizing L with
    | empty =>
      obtain ⟨y,hy,k⟩ := m
      obtain ⟨w,hw,t⟩ := mem_closure_iff.mp (r.dense i k) L o hy
      exact ⟨w,⟨hw,t⟩,by simp⟩
    | @insert j F _ ih =>
      simp only [Finset.mem_insert,not_or] at h
      obtain ⟨z,⟨hz,k⟩,u⟩ := r.avoid i j h.1 o m
      obtain ⟨w,⟨⟨hw,b⟩,t⟩,q⟩ := ih h.2 _ (o.inter (r.outside j))
        ⟨z,⟨hz,r.inside i k,u⟩,k⟩
      refine ⟨w,⟨hw,t⟩,?_⟩
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | hl
      · exact b.2
      · exact q a hl
  intro z hz
  apply mem_closure_iff.mpr
  intro L o m
  let := Fintype.ofFinite (Index S)
  obtain ⟨w,⟨hw,t⟩,q⟩ := step (Finset.univ.erase i) (Finset.notMem_erase _ _) L o ⟨z,m,hz⟩
  exact ⟨w,hw,t,fun j hj => by_contra fun ne => q j (by simp [ne]) hj⟩
end Representatives
end BranchGeometry

namespace BranchGeometry
namespace Representatives
variable {S : OriginGerm n} (r : Representatives S) {Z W : Set (Cn n)}

structure Common (Z W : Set (Cn n)) : Prop where
  opened : IsOpen W
  center : (0 : Cn n) ∈ W
  sub : W ⊆ r.ambient
  cover : ∀ z ∈ W, z ∈ Z ↔ ∃ i, z ∈ r.Z i
  eqn : ∀ z ∈ W, ∀ i, z ∈ r.Z i ↔ z ∈ Sheets.locus (r.eqn i)

lemma common (h : RepresentsGerm S Z) : ∃ W, r.Common Z W := by
  classical
  let := finite S
  let R (T : OriginGerm n) := if t : GermBranch S T then r.Z ⟨T,t⟩ else ∅
  have rep : ∀ T ∈ {T | GermBranch S T}, RepresentsGerm T (R T) := by
    intro T hT
    simpa only [R,dite_eq_left (show GermBranch S T from hT)] using r.represents ⟨T,hT⟩
  have lub := (uniqueBranches S).1
  have un := (GermGeometry.lub_iff_union lub.1 R rep).mp lub.2.1
  have eq : ∀ᶠ z in 𝓝 (0 : Cn n), z ∈ Z ↔ ∃ i, z ∈ r.Z i := by
    unfold RepresentsGerm at h un
    filter_upwards [Germ.coe_eq.mp (h.trans un.symm)] with z hz
    rw [hz]
    constructor
    · intro hz'
      obtain ⟨T,hT,m⟩ := mem_iUnion₂.mp hz'
      exact ⟨⟨T,hT⟩,by simpa only [R,dite_eq_left (show GermBranch S T from hT)] using m⟩
    · rintro ⟨i,m⟩
      exact mem_iUnion₂.mpr ⟨i.val,i.property,by simpa only [R,dite_eq_left i.property] using m⟩
  have e : ∀ᶠ z in 𝓝 (0 : Cn n), ∀ i, z ∈ r.Z i ↔ z ∈ Sheets.locus (r.eqn i) := by
    apply eventually_all.mpr
    intro i
    have a := r.represents i
    have b := r.rep i
    unfold RepresentsGerm at a b
    exact (Germ.coe_eq.mp (a.trans b.symm)).mono fun _ h => iff_of_eq h
  obtain ⟨W,l,o,m⟩ := mem_nhds_iff.mp
    (inter_mem (r.opened.mem_nhds r.center) (inter_mem eq e))
  exact ⟨W,o,m,fun _ h => (l h).1,fun _ h => (l h).2.1,fun _ h => (l h).2.2⟩

variable {r}
lemma Common.isolate (a : r.Common Z W) {i : Index S} {z : Cn n} (hz : z ∈ W)
    (only : ∀ j, z ∈ r.Z j → j = i) :
    ∀ᶠ y in 𝓝 z, (y ∈ Z ↔ y ∈ r.Z i) ∧ ∀ j, y ∈ r.Z j → j = i := by
  let := finite S
  have ev : ∀ᶠ y in 𝓝 z, ∀ j, y ∈ r.Z j → j = i := by
    apply eventually_all.mpr
    intro j
    by_cases e : j = i
    · exact Eventually.of_forall fun _ _ => e
    have n : z ∈ r.ambient \ Sheets.locus (r.eqn j) :=
      ⟨a.sub hz,fun k => e (only _ ((a.eqn _ hz j).mpr k))⟩
    filter_upwards [(r.outside j).mem_nhds n,a.opened.mem_nhds hz] with y h m k
    exact (h.2 ((a.eqn y m j).mp k)).elim
  filter_upwards [ev,a.opened.mem_nhds hz] with y h m
  refine ⟨(a.cover y m).trans ⟨?_,fun k => ⟨i,k⟩⟩,h⟩
  rintro ⟨j,k⟩
  exact h j k ▸ k
end Representatives
end BranchGeometry

namespace BranchGeometry
namespace Representatives
variable {S : OriginGerm n} {r : Representatives S} {Z W : Set (Cn n)}

lemma Common.dominates (a : r.Common Z W) {i : Index S} {z : Cn n} (hz : z ∈ W)
    (m : z ∈ r.Z i) (reg : z ∈ smooth Z) :
    ∀ᶠ y in 𝓝 z, y ∈ Z → y ∈ r.Z i := by
  obtain ⟨d,h⟩ := reg
  have all (k : Fin (r.count i)) : z ∈ zeroNear Z (r.eqn i k) := by
    apply propagateAt h r.opened (a.sub hz) (r.holo i k)
    apply mem_closure_iff.mpr
    intro L o l
    obtain ⟨w,⟨wl,ww⟩,⟨_,hw⟩,only⟩ := mem_closure_iff.mp (r.dense_free i m) _
      (o.inter a.opened) ⟨l,hz⟩
    refine ⟨w,wl,(a.cover w ww).mpr ⟨i,hw.1⟩,mem_interior_iff_mem_nhds.mpr ?_⟩
    have near := a.isolate (i := i) ww (fun j hj => only j ((a.eqn w ww j).mp hj))
    filter_upwards [near,a.opened.mem_nhds ww] with y hy my u
    exact (a.eqn y my i).mp (hy.1.mp u) k
  have ev : ∀ᶠ y in 𝓝 z, ∀ k, y ∈ Z → r.eqn i k y = 0 :=
    eventually_all.mpr fun k => mem_interior_iff_mem_nhds.mp (all k)
  filter_upwards [ev,a.opened.mem_nhds hz] with y h m k
  exact (a.eqn y m i).mpr fun j => h j k

lemma Common.unique (a : r.Common Z W) {z : Cn n} (hz : z ∈ W) (reg : z ∈ smooth Z) :
    ∃! i, z ∈ r.Z i := by
  obtain ⟨d,h⟩ := reg
  obtain ⟨i,hi⟩ := (a.cover z hz).mp h.1
  refine ⟨i,hi,?_⟩
  intro j hj
  obtain ⟨V,l,o,m⟩ := mem_nhds_iff.mp (a.dominates hz hi ⟨d,h⟩)
  obtain ⟨w,⟨wv,ww⟩,⟨_,hw⟩,only⟩ := mem_closure_iff.mp (r.dense_free j hj) _
    (o.inter a.opened) ⟨m,hz⟩
  exact (only i ((a.eqn w ww i).mp (l wv ((a.cover w ww).mpr ⟨j,hw.1⟩)))).symm
end Representatives
end BranchGeometry

namespace BranchGeometry
variable {Z W : Set (Cn n)} {z : Cn n}

lemma smooth_local (h : z ∈ smooth Z) (eq : ∀ᶠ y in 𝓝 z, y ∈ Z ↔ y ∈ W) :
    z ∈ smooth W := by
  obtain ⟨d,hz,L,V,f,g,m,hf,hg,a,b,c,d'⟩ := h
  obtain ⟨M,k,o,t⟩ := mem_nhds_iff.mp eq
  have dg := (holomorphicMapIff hg.1).mp hg
  have ov := dg.continuousOn.isOpen_inter_preimage hg.1 o
  have ol := hf.1.inter o
  refine ⟨d,(k t).mp hz,L ∩ M,V ∩ g ⁻¹' M,f,g,⟨m,t⟩,
    (holomorphicMapIff ol).mpr (((holomorphicMapIff hf.1).mp hf).mono inter_subset_left),
    (holomorphicMapIff ov).mpr (dg.mono inter_subset_left),?_,?_,?_,fun _ h => d' h.1⟩
  · rintro y ⟨⟨u,v⟩,w⟩
    have p : y ∈ L ∩ Z := ⟨u,(k v).mpr w⟩
    exact ⟨a p,show g (f y) ∈ M by rw [c p]; exact v⟩
  · rintro y ⟨u,v⟩
    exact ⟨⟨(b u).1,v⟩,(k v).mp (b u).2⟩
  · rintro y ⟨⟨u,v⟩,w⟩
    exact c ⟨u,(k v).mpr w⟩

namespace Representatives
variable {S : OriginGerm n} {r : Representatives S}

lemma Common.free_smooth (a : r.Common Z W) {i : Index S}
    (hz : z ∈ W) (h : z ∈ r.free i) : z ∈ smooth Z := by
  have e := a.isolate (i := i) hz (fun j m => h.2 j ((a.eqn z hz j).mp m))
  exact smooth_local h.1 (e.mono fun _ t => t.1.symm)

lemma Common.dense (a : r.Common Z W) (i : Index S) :
    W ∩ r.Z i ⊆ closure (W ∩ r.Z i ∩ smooth Z) := by
  rintro z ⟨w,h⟩
  apply mem_closure_iff.mpr
  intro V o m
  obtain ⟨y,⟨hy,hw⟩,k⟩ := mem_closure_iff.mp (r.dense_free i h) _ (o.inter a.opened) ⟨m,w⟩
  obtain ⟨_,p⟩ := k.1
  exact ⟨y,hy,⟨hw,p.1⟩,a.free_smooth hw k⟩

lemma Common.smooth_branch (a : r.Common Z W) {i : Index S}
    (hz : z ∈ W) (reg : z ∈ smooth Z) (m : z ∈ r.Z i) :
    z ∈ smooth (r.Z i) := by
  have e := a.isolate (i := i) hz (fun _ h => (a.unique hz reg).unique h m)
  exact smooth_local reg (e.mono fun _ t => t.1)

lemma Common.branch_mem (a : r.Common Z W) {i : Index S} (hz : z ∈ W)
    (h : z ∈ r.Z i) : z ∈ Z := (a.cover z hz).mpr ⟨i,h⟩

end Representatives

def centered (e : AnalyticChart A.toLocalComplexSheaf n) (x : e.domain) : OriginGerm n :=
  Shift.shift 0 (ChartSetGerm e x)

def chartSet (e : AnalyticChart A.toLocalComplexSheaf n) (x : e.domain) : Set (Cn n) :=
  {z | z + e.coord x ∈ range e.coord}

lemma chartRep (e : AnalyticChart A.toLocalComplexSheaf n) (x : e.domain) :
    RepresentsGerm (centered e x) (chartSet e x) := by
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun z => by
    change (z + e.coord x ∈ range e.coord) = (Shift.tr (e.coord x) 0 z ∈ range e.coord)
    simp only [Shift.tr,sub_zero]

/-- The index set and the common representative may be fixed before building
the reduced branch spaces. The normalization maps may shrink the base further. -/
theorem reduceToBranchMaps (cmp : Expected.compareNormalization.{u})
    (graphs : Expected.localNormalization.{u}) (img : Expected.normalizationImage.{u})
    (build : ∀ {X : TopCat.{u}} (A : ComplexSpace X), SpaceReduced A →
      ∀ (n : ℕ) (e : AnalyticChart A.toLocalComplexSheaf n) (x : e.domain),
      ¬ IrreducibleGerm (ChartSetGerm e x) →
      ∀ (r : Representatives (centered e x)) (W : Set (Cn n)),
        r.Common (chartSet e x) W →
        ∃ (m : BranchMaps A (Index (centered e x))) (U : Opens X),
          x.val ∈ U ∧ m.Data x.val U) : Expected.finiteNormalization.{u} := by
  apply reduceToReducible cmp graphs img
  intro X A ha x n e h irr
  let y : e.domain := ⟨x,h⟩
  let := finite (centered e y)
  obtain ⟨r⟩ := representatives (centered e y)
  obtain ⟨W,a⟩ := r.common (chartRep e y)
  obtain ⟨m,U,k,data⟩ := build A ha n e y irr r W a
  exact assemble m x k data e h (Shift.branches _ 0 (ChartSetGerm e y)).symm
end BranchGeometry

/-- Density lifts to a patch when the dense subset is tested downstairs.
Over every regular point the fiber is a singleton, so properness supplies
arbitrarily small saturated neighborhoods there. -/
theorem patch_dense (p : Patch f U) {S : Set X} (h : (U : Set X) ⊆ closure S) :
    f.map ⁻¹' (U : Set X) ⊆ closure (f.map ⁻¹' S) := by
  refine p.dense.trans (closure_minimal ?_ isClosed_closure)
  intro y hy
  apply mem_closure_iff.mpr
  intro W o m
  obtain ⟨L,k,l,t⟩ := shrink_regular f p y hy ⟨W,o⟩ m
  obtain ⟨z,hz,hs⟩ := mem_closure_iff.mp (h hy.1) _ L.isOpen k
  obtain ⟨v,hv⟩ := p.onto _ (l hz).1
  exact ⟨v,t (show f.map v ∈ L by rw [hv]; exact hz),
    show f.map v ∈ S by rw [hv]; exact hs⟩

/-- Intrinsic properties required of the reduced representatives before
normalizing them. Images need only be closed over the chosen open V. -/
structure BranchSpaces (A : ComplexSpace X) (I : Type) (x : X) (V : Opens X) where
  D : I → TopCat.{u}
  B : ∀ i, ComplexSpace (D i)
  reduced : ∀ i, SpaceReduced (B i)
  inc : ∀ i, D i ⟶ X
  embed : ∀ i, IsEmbedding (inc i)
  center : ∀ i, D i
  image : ∀ i, inc i (center i) = x
  irreducible : ∀ i,
    _root_.IsDomain (LocalAnalyticRing (B i) (center i)) ∨
      ∃ (n : ℕ) (e : AnalyticChart (B i).toLocalComplexSheaf n) (h : center i ∈ e.domain)
        (S : OriginGerm n), IrreducibleGerm S ∧
          RepresentsGerm S {z | z + e.coord ⟨center i,h⟩ ∈ range e.coord}
  proper : ∀ i (K : Set X), K ⊆ V → IsCompact K → IsCompact (inc i ⁻¹' K)
  cover : ∀ z ∈ V, ∃ i y, inc i y = z
  separate : ∀ z ∈ regPart A V, ∃ (i : I) (W : Opens X), z ∈ W ∧ W ≤ regPart A V ∧
    (∀ j y, inc j y ∈ W → j = i)
  smooth : ∀ i y, inc i y ∈ regPart A V → RegularPoint (B i) y
  dense : ∀ i, inc i ⁻¹' (V : Set X) ⊆ closure (inc i ⁻¹' (regularLocus A : Set X))
  compose : ∀ i {Y : TopCat.{u}} (C : ComplexSpace Y) (g : HolomorphicMorphism C (B i)),
    AnalyticallyNormal C → ∃ k : HolomorphicMorphism C A, (∀ y, k.map y = inc i (g.map y)) ∧
      ∀ L : Opens X, L ≤ regPart A V → (∀ j y, inc j y ∈ L → j = i) →
        Function.Bijective (g.pull.hom.app (op ((Opens.map (inc i)).obj L))) →
        Function.Bijective (k.pull.hom.app (op L))

namespace BranchSpaces
variable {I : Type} {x : X} {V : Opens X} (b : BranchSpaces A I x V)

lemma shrink [Finite I] (hx : x ∈ V) (T : ∀ i, Opens (b.D i)) (m : ∀ i, b.center i ∈ T i) :
    ∃ U : Opens X, x ∈ U ∧ U ≤ V ∧ ∀ i, ∀ y, b.inc i y ∈ U → y ∈ T i := by
  choose W o eq using fun i => (b.embed i).isInducing.isOpen_iff.mp (T i).isOpen
  refine ⟨⟨(V : Set X) ∩ ⋂ i, W i,V.isOpen.inter (isOpen_iInter_of_finite o)⟩,
    ⟨hx,mem_iInter.mpr ?_⟩,inter_subset_left,?_⟩
  · intro i
    rw [← b.image i]
    exact (Set.ext_iff.mp (eq i) (b.center i)).mpr (m i)
  · intro i y hy
    exact (Set.ext_iff.mp (eq i) y).mp (mem_iInter.mp hy.2 i)

lemma construct [Finite I] (graphs : Expected.localNormalization.{u}) (hx : x ∈ V)
    (b : BranchSpaces A I x V) :
    ∃ (m : BranchMaps A I) (U : Opens X), x ∈ U ∧ m.Data x U := by
  have models (i : I) :
      ∃ (D : TopCat.{u}) (C : ComplexSpace D) (g : HolomorphicMorphism C (b.B i))
        (T : Opens (b.D i)), b.center i ∈ T ∧ Patch g T ∧
          (∃! y : D, g.map y = b.center i) ∧ AnalyticallyNormal C := by
    obtain ⟨Y,B,f,T,h,p,y,hy,uniq⟩ :=
      irreduciblePatch graphs (b.B i) (b.reduced i) (b.center i) (b.irreducible i)
    refine ⟨TopCat.of (above f T),space B _,source f (above f T),T,h,sourcePatch f p,?_,
      (over_normalization f (b.reduced i) p le_rfl).2.1⟩
    exact ⟨⟨y,show f.map y ∈ T by rw [hy]; exact h⟩,hy,fun z hz => Subtype.ext (uniq _ hz)⟩
  choose D C g T h p one norm using models
  choose k eq sections using fun i => b.compose i (C i) (g i) (norm i)
  obtain ⟨U,hu,l,small⟩ := b.shrink hx T h
  let m : BranchMaps A I := ⟨D,C,k⟩
  have aux (i : I) (y : D i) (hy : (k i).map y ∈ U) : (g i).map y ∈ T i :=
    small i _ (by rw [← eq]; exact hy)
  have sur (z : X) (hz : z ∈ U) : ∃ i y, (k i).map y = z := by
    obtain ⟨i,y,e⟩ := b.cover z (l hz)
    obtain ⟨w,hw⟩ := (p i).onto y (small i y (by rw [e]; exact hz))
    exact ⟨i,w,(eq i w).trans ((congrArg (b.inc i) hw).trans e)⟩
  refine ⟨m,U,hu,⟨fun i y hy => (p i).normal y (aux i y hy),?_,?_,?_,sur,?_,?_⟩⟩
  · intro i K sub hc
    have id : (k i).map ⁻¹' K = (g i).map ⁻¹' (b.inc i ⁻¹' K) := by
      ext y
      exact iff_of_eq (congrArg (· ∈ K) (eq i y))
    change IsCompact ((k i).map ⁻¹' K)
    rw [id]
    exact (p i).compact _ (fun y hy => small i y (sub hy))
      (b.proper i K (sub.trans l) hc)
  · intro i z hz
    by_cases e : ∃ y, b.inc i y = z
    · obtain ⟨y,rfl⟩ := e
      apply ((p i).finite _ (small i y hz)).subset
      intro v hv
      exact (b.embed i).injective ((eq i v).symm.trans hv)
    · exact (Set.finite_empty.subset fun y hy => (e ⟨_,(eq i y).symm.trans hy⟩).elim)
  · intro i
    obtain ⟨y,hy,uniq⟩ := one i
    refine ⟨y,(eq i y).trans ((congrArg (b.inc i) hy).trans (b.image i)),fun z hz => ?_⟩
    exact uniq z ((b.embed i).injective ((eq i z).symm.trans (hz.trans (b.image i).symm)))
  · intro z hz
    obtain ⟨i,W,hw,sub,only⟩ := b.separate z ⟨l hz.1,hz.2⟩
    have uniq (j : I) (y : D j) (hy : (k j).map y ∈ W) : j = i :=
      only j _ (by rw [← eq]; exact hy)
    refine ⟨i,W ⊓ U,⟨hw,hz.1⟩,fun j y hy => uniq j y hy.1,?_,?_⟩
    · obtain ⟨j,y,hy⟩ := sur z hz.1
      have ji := uniq j y (by rw [hy]; exact hw)
      subst j
      have hr := b.smooth i ((g i).map y) (by rw [← eq,hy]; exact sub hw)
      have u := (p i).singleton _ (aux i y (by rw [hy]; exact hz.1)) hr
      exact ⟨y,hy,fun w e => u.unique ((b.embed i).injective
        ((eq i w).symm.trans (e.trans (hy.symm.trans (eq i y))))) rfl⟩
    · intro L hL
      apply sections i L (hL.trans (inf_le_left.trans sub)) (fun j y hy => only j y (hL hy).1)
      exact (p i).sections _ (fun y hy => ⟨small i y (hL hy).2,b.smooth i y (sub (hL hy).1)⟩)
  · intro i y hy
    let L := (Opens.map (b.inc i)).obj U
    have lp : L ≤ T i := fun z hz => small i z hz
    have patch : Patch (g i) L := by
      refine ⟨fun z hz => (p i).normal _ (lp hz),
        fun K s => (p i).compact K (s.trans lp),
        fun z hz => (p i).finite z (lp hz),fun z hz => (p i).onto z (lp hz),
        fun z hz => (p i).singleton z (lp hz),
        fun W a => (p i).sections W (a.trans (inf_le_inf lp le_rfl)),?_⟩
      intro z hz
      have t := (L.isOpen.preimage (g i).map.hom.continuous).inter_closure
        (show z ∈ (g i).map ⁻¹' (L : Set (b.D i)) ∩
          closure ((g i).map ⁻¹' (regPart (b.B i) (T i) : Set (b.D i))) from
            ⟨hz,(p i).dense (lp hz)⟩)
      refine closure_mono ?_ t
      intro w hw
      exact ⟨hw.1,hw.2.2⟩
    have d := patch_dense (g i) patch (S := b.inc i ⁻¹' (regularLocus A : Set X))
      (fun z hz => b.dense i (l hz))
    have yL : (g i).map y ∈ L := by
      change b.inc i ((g i).map y) ∈ U
      rw [← eq]; exact hy
    have t := (U.isOpen.preimage (k i).map.hom.continuous).inter_closure
      (show y ∈ (k i).map ⁻¹' (U : Set X) ∩
        closure ((g i).map ⁻¹' (b.inc i ⁻¹' (regularLocus A : Set X))) from ⟨hy,d yL⟩)
    refine closure_mono ?_ t
    intro z hz
    refine ⟨hz.1,?_⟩
    change (k i).map z ∈ regularLocus A
    rw [eq]; exact hz.2
end BranchSpaces

open BranchGeometry in
theorem reduceToBranchSpaces (cmp : Expected.compareNormalization.{u})
    (graphs : Expected.localNormalization.{u}) (img : Expected.normalizationImage.{u})
    (build : ∀ {X : TopCat.{u}} (A : ComplexSpace X), SpaceReduced A →
      ∀ (n : ℕ) (e : AnalyticChart A.toLocalComplexSheaf n) (x : e.domain),
      ¬ IrreducibleGerm (ChartSetGerm e x) →
      ∀ (r : Representatives (centered e x)) (W : Set (Cn n)),
        r.Common (chartSet e x) W →
        ∃ V : Opens X, x.val ∈ V ∧ Nonempty (BranchSpaces A (Index (centered e x)) x.val V)) :
    Expected.finiteNormalization.{u} := by
  apply reduceToBranchMaps cmp graphs img
  intro X A ha n e x irr r W com
  let := finite (centered e x)
  obtain ⟨V,hV,⟨b⟩⟩ := build A ha n e x irr r W com
  exact BranchSpaces.construct graphs hV b

end
end Restriction
end FourVolumes.AN05.Normalization

namespace FourVolumes.AN05.Normalization.Restriction
noncomputable section
open CategoryTheory Opposite TopologicalSpace Topology Set Filter
open BranchGeometry GraphModel.ReducedGraph
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
variable {X Y Z : TopCat.{u}} {A : ComplexSpace X} {B : ComplexSpace Y} {C : ComplexSpace Z}
  {n : ℕ}

open NormalizationComparison in
lemma composeNormal (f : HolomorphicMorphism B A) (g : HolomorphicMorphism C B)
    (hc : AnalyticallyNormal C) :
    ∃ k : HolomorphicMorphism C A, (∀ z, k.map z = f.map (g.map z)) ∧
      ∀ L : Opens X, Function.Bijective (f.pull.hom.app (op L)) →
        Function.Bijective (g.pull.hom.app (op ((Opens.map f.map).obj L))) →
        Function.Bijective (k.pull.hom.app (op L)) := by
  let h := g.map ≫ f.map
  let q : A.ring ⟶ directImage h C.ring := ⟨{
    app := fun U => f.pull.hom.app U ≫ g.pull.hom.app (op ((Opens.map f.map).obj U.unop))
    naturality := by
      intro U V i
      rw [← Category.assoc, f.pull.hom.naturality,Category.assoc,Category.assoc]
      exact congrArg (f.pull.hom.app U ≫ ·)
        (g.pull.hom.naturality ((Opens.map f.map).map i.unop).op) }⟩
  have r : Respects C A h q := fun U s z =>
    (eval_pull g _ (f.pull.hom.app (op U) s) z).trans
      (eval_pull f U s ⟨g.map z.val,z.property⟩)
  refine ⟨⟨h,q,respects_scalar integralWeak hc r,respects_local r,?_⟩,
    fun _ => rfl,fun L b d => d.comp b⟩
  intro z
  obtain ⟨n,e,m⟩ := C.cover z
  obtain ⟨k,d,l⟩ := A.cover (h z)
  exact ⟨n,k,e,d,m,represented integralWeak hc r e d ⟨z,m⟩ l⟩

lemma branchSections (f : HolomorphicMorphism B A) (ha : SpaceReduced A)
    (hb : SpaceReduced B) (emb : IsEmbedding f.map)
    (e : AnalyticChart A.toLocalComplexSheaf n) (a : Cn n)
    (mem : ∀ y, f.map y ∈ e.domain)
    (ch : ∀ y, ∃ d : AnalyticChart B.toLocalComplexSheaf n, y ∈ d.domain ∧
      ∀ w : d.domain, d.coord w = e.coord ⟨f.map w.val,mem w.val⟩ - a)
    (L : Opens X) (sur : (L : Set X) ⊆ range f.map) :
    Function.Bijective (f.pull.hom.app (op L)) := by
  classical
  constructor
  · intro s t h
    apply reducedExt integralWeak ha
    intro x hx
    obtain ⟨y,rfl⟩ := sur hx.1
    exact (val_pull f s y hx.1).symm.trans ((congrArg
      (fun b : Scalars B.ring (pre f L) => val B b y) h).trans (val_pull f t y hx.1))
  intro t
  let v := Function.extend f.map (val B (U := pre f L) t) (fun _ => 0)
  have ev (y : Y) : v (f.map y) = val B (U := pre f L) t y :=
    emb.injective.extend_apply _ _ _
  suffices loc : ∀ x ∈ L, ∃ W : Opens X, x ∈ W ∧ W ≤ L ∧ ∃ s : Scalars A.ring W,
      ∀ z ∈ W, z ∈ (univ : Set X) → val A s z = v z by
    obtain ⟨s,hs⟩ := glueDense integralWeak ha L dense_univ v loc
    refine ⟨s,reducedExt integralWeak hb (U := pre f L) _ _ ?_⟩
    intro y hy
    exact (val_pull f s y hy.1).trans ((hs _ hy.1 trivial).trans (ev y))
  intro x hx
  obtain ⟨y,rfl⟩ := sur hx
  obtain ⟨d,yd,eq⟩ := ch y
  obtain ⟨T,F,hF,U,j,_,yu,H⟩ := SpaceCharts.sectionExtension d ⟨y,yd⟩ (pre f L) hx t
  obtain ⟨O,o,ho⟩ := emb.isInducing.isOpen_iff.mp U.isOpen
  have yo : f.map y ∈ O := (Set.ext_iff.mp ho y).mpr yu
  let p : Cn n → Cn n := fun z => z - a
  have dp : Differentiable ℂ p := differentiable_id.sub_const a
  let R : Opens (Cn n) := ⟨p ⁻¹' T,T.isOpen.preimage dp.continuous⟩
  have hf : HolomorphicOn (F ∘ p) R := (holomorphicIff R.isOpen).mpr
    ((powerDifferentiable hF).comp dp.differentiableOn (mapsTo_preimage _ _))
  have m : e.coord ⟨f.map y,mem y⟩ ∈ R := by
    change e.coord ⟨f.map y,mem y⟩ - a ∈ T
    rw [← eq ⟨y,yd⟩]
    exact (H ⟨y,yu⟩).choose
  obtain ⟨P,k,s,yp,hs⟩ := e.sections R _ hf _ m
  let W : Opens X := P ⊓ L ⊓ ⟨O,o⟩
  let l : W ⟶ P := homOfLE (inf_le_left.trans inf_le_left)
  refine ⟨W,⟨⟨yp,hx⟩,yo⟩,inf_le_left.trans inf_le_right,A.ring.obj.map l.op s,?_⟩
  intro z hz _
  obtain ⟨w,rfl⟩ := sur hz.1.2
  have wu := (Set.ext_iff.mp ho w).mp hz.2
  obtain ⟨_,hw⟩ := H ⟨w,wu⟩
  obtain ⟨_,hp⟩ := hs ⟨f.map w,hz.1.1⟩
  refine (val_res l s _ hz).trans ((val_chart e ⟨f.map w,mem w⟩ s hz.1.1 _ hp).trans
    (Eq.trans ?_ ((val_chart d ⟨w,j wu⟩ (U := pre f L) t hz.1.2 _ hw).symm.trans (ev w).symm)))
  exact congrArg F (eq ⟨w,j wu⟩).symm

lemma chartRangeNear {c : Y → Cn n} (hc : IsEmbedding c)
    {d : AnalyticChart B.toLocalComplexSheaf n} (eq : ∀ w : d.domain, d.coord w = c w.val)
    (y : d.domain) : ∀ᶠ z in 𝓝 (c y.val), z ∈ range d.coord ↔ z ∈ range c := by
  obtain ⟨O,o,h⟩ := hc.isInducing.isOpen_iff.mp d.domain.isOpen
  filter_upwards [o.eventually_mem (show c y.val ∈ O from (Set.ext_iff.mp h _).mpr y.property)]
    with z hz
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨w.val,(eq w).symm⟩
  · rintro ⟨w,rfl⟩
    exact ⟨⟨w,(Set.ext_iff.mp h w).mp hz⟩,eq _⟩

lemma shiftedSmooth (ha : SpaceReduced A) (e : AnalyticChart A.toLocalComplexSheaf n)
    (x y : e.domain) :
    RegularPoint A y.val ↔ e.coord y - e.coord x ∈ smooth (chartSet e x) := by
  let E := Homeomorph.addRight (e.coord x)
  have d : Differentiable ℂ E := differentiable_id.add_const _
  have b : Differentiable ℂ E.symm := differentiable_id.sub_const _
  rw [(spaceSingularLocus A ha).2.2 e y]
  change _ ↔ ∃ k, ReducedRegularAt (E ⁻¹' range e.coord) (E.symm (e.coord y)) k
  apply exists_congr
  intro k
  constructor
  · intro l
    exact Singular.regPull E d b (by simpa using l)
  intro l
  simpa [show E.symm ⁻¹' (E ⁻¹' range e.coord) = range e.coord by ext; simp] using
    Singular.regPull E.symm b d (x := e.coord y) l

lemma modelBranch (ha : SpaceReduced A) (e : AnalyticChart A.toLocalComplexSheaf n)
    (x : e.domain) (π : Y ⟶ X) (emb : IsEmbedding π) (m : ∀ y, π y ∈ e.domain)
    (c : Y → Cn n) (hc : IsEmbedding c)
    (eq : ∀ y, c y = e.coord ⟨π y,m y⟩ - e.coord x)
    {W : Set (Cn n)} (an : IsAnalyticSubset W (range c))
    (p : Y) (cp : c p = 0) (S : OriginGerm n) (rep : RepresentsGerm S (range c)) :
    ∃ B : ComplexSpace Y, SpaceReduced B ∧
      (∃ (d : AnalyticChart B.toLocalComplexSheaf n) (h : p ∈ d.domain),
        RepresentsGerm S {z | z + d.coord ⟨p,h⟩ ∈ range d.coord}) ∧
      (∀ y, c y ∈ smooth (range c) → RegularPoint B y) ∧
      ∃ f : HolomorphicMorphism B A, f.map = π ∧ ∀ L : Opens X, (L : Set X) ⊆ range π →
        Function.Bijective (f.pull.hom.app (op L)) := by
  let B := graphSpace hc reducedGenerators an
  have red : SpaceReduced B := GraphModel.ReducedGraph.reduced hc
  have ch (y : Y) : ∃ d : AnalyticChart B.toLocalComplexSheaf n, y ∈ d.domain ∧
      ∀ w : d.domain, d.coord w = c w.val := by
    obtain ⟨d,h,k⟩ := charts hc reducedGenerators an y
    exact ⟨d,h,fun w => (k w).1⟩
  refine ⟨B,red,?_,?_,?_⟩
  · obtain ⟨d,h,k⟩ := ch p
    refine ⟨d,h,?_⟩
    rw [k,cp]
    have ne := chartRangeNear (B := B) (d := d) hc k ⟨p,h⟩
    rw [cp] at ne
    unfold RepresentsGerm at *
    exact (Germ.coe_eq.mpr (ne.mono fun z hz => propext (by simpa using hz))).trans rep
  · intro y hy
    obtain ⟨d,h,k⟩ := ch y
    apply ((spaceSingularLocus B red).2.2 d ⟨y,h⟩).mpr
    rw [k]
    exact smooth_local hy ((chartRangeNear (B := B) (d := d) hc k ⟨y,h⟩).mono fun _ l => l.symm)
  · let M : MapData c A n := ⟨π,e,m,fun z => z + e.coord x,differentiable_id.add_const _,
      fun y => by rw [eq,sub_add_cancel]⟩
    let f : HolomorphicMorphism B A := MapData.morphism hc M reducedGenerators an
    refine ⟨f,rfl,branchSections f ha red emb e (e.coord x) m ?_⟩
    intro y
    obtain ⟨d,h,k⟩ := ch y
    exact ⟨d,h,fun w => (k w).trans (eq w.val)⟩

lemma build (ha : SpaceReduced A) (e : AnalyticChart A.toLocalComplexSheaf n)
    (x : e.domain) (r : Representatives (centered e x)) {W : Set (Cn n)}
    (a : r.Common (chartSet e x) W) :
    ∃ V : Opens X, x.val ∈ V ∧ Nonempty (BranchSpaces A (Index (centered e x)) x.val V) := by
  classical
  let I := Index (centered e x)
  let b : e.domain → Cn n := fun y => e.coord y - e.coord x
  have eb : IsEmbedding b := (Homeomorph.addRight (e.coord x)).symm.isEmbedding.comp e.embedding
  have bx : b x = 0 := sub_self _
  have op (O : Set (Cn n)) (o : IsOpen O) :
      IsOpen (Subtype.val '' (b ⁻¹' O)) :=
    e.domain.isOpen.isOpenMap_subtype_val _ (o.preimage eb.continuous)
  let V : Opens X := ⟨Subtype.val '' (b ⁻¹' W),op W a.opened⟩
  let D : I → TopCat.{u} := fun i => TopCat.of {y : e.domain // b y ∈ W ∩ r.Z i}
  let π : ∀ i, D i ⟶ X := fun i =>
    TopCat.ofHom ⟨fun y => y.val.val,continuous_subtype_val.comp continuous_subtype_val⟩
  have emb (i : I) : IsEmbedding (π i) := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  let c : ∀ i, D i → Cn n := fun i y => b y.val
  have hc (i : I) : IsEmbedding (c i) := eb.comp IsEmbedding.subtypeVal
  let p : ∀ i, D i := fun i => ⟨x,by rw [bx]; exact ⟨a.center,r.mem i⟩⟩
  have ran (i : I) : range (c i) = W ∩ r.Z i := by
    ext z
    constructor
    · rintro ⟨y,rfl⟩
      exact y.property
    intro h
    obtain ⟨y,hy⟩ := a.branch_mem h.1 h.2
    have hy' : b y = z := by unfold b; rw [hy,add_sub_cancel_right]
    exact ⟨⟨y,by rw [hy']; exact h⟩,hy'⟩
  have an (i : I) : IsAnalyticSubset W (range (c i)) := by
    rw [ran]
    refine ⟨a.opened,inter_subset_left,fun z hz =>
      ⟨W,a.opened,hz,Subset.rfl,r.count i,r.eqn i,fun j =>
        (holomorphicIff a.opened).mpr ((powerDifferentiable (r.holo i j)).mono a.sub),
        fun w hw => ?_⟩⟩
    exact (and_iff_right hw).trans (a.eqn w hw i)
  have rep (i : I) : RepresentsGerm i.val (range (c i)) := by
    rw [ran]
    unfold RepresentsGerm
    refine Eq.trans ?_ (r.represents i)
    exact Germ.coe_eq.mpr ((a.opened.eventually_mem a.center).mono fun _ h =>
      propext (and_iff_right h))
  choose B red irr reg f mapEq bij using fun i : I =>
    modelBranch ha e x (π i) (emb i) (fun y => y.val.property) (c i) (hc i)
      (fun _ => rfl) (an i) (p i) bx i.val (rep i)
  have cover : ∀ z ∈ V, ∃ i y, π i y = z := by
    rintro _ ⟨y,hy,rfl⟩
    have m : b y ∈ chartSet e x := ⟨y,(sub_add_cancel _ _).symm⟩
    obtain ⟨i,hi⟩ := (a.cover _ hy).mp m
    exact ⟨i,⟨y,hy,hi⟩,rfl⟩
  refine ⟨V,⟨x,show b x ∈ W by rw [bx]; exact a.center,rfl⟩,
    ⟨⟨D,B,red,π,emb,p,fun _ => rfl,?_,?_,cover,?_,?_,?_,?_⟩⟩⟩
  · intro i
    obtain ⟨d,h,t⟩ := irr i
    exact Or.inr ⟨n,d,h,i.val,i.property.1,t⟩
  · intro i K sub hk
    have k : IsCompact ((Subtype.val : e.domain → X) ⁻¹' K) := by
      apply (IsInducing.subtypeVal.isCompact_preimage_iff ?_).mpr hk
      intro z hz
      obtain ⟨y,_,hy⟩ := sub hz
      exact ⟨y,hy⟩
    have win (y : e.domain) (h : y.val ∈ K) : b y ∈ W := by
      obtain ⟨z,hz,eq⟩ := sub h
      exact (Subtype.ext eq : z = y) ▸ hz
    rw [Subtype.isCompact_iff]
    convert k.diff ((r.outside i).preimage eb.continuous) using 1
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨hz,fun h => h.2 ((a.eqn _ z.property.1 i).mp z.property.2)⟩
    rintro ⟨hy,h⟩
    have w := win y hy
    have t : b y ∈ r.Z i := (a.eqn _ w i).mpr (by
      by_contra l
      exact h ⟨a.sub w,l⟩)
    exact ⟨⟨y,w,t⟩,hy,rfl⟩
  · rintro z ⟨⟨y,hy,rfl⟩,hr⟩
    obtain ⟨i,_,only⟩ := a.unique hy ((shiftedSmooth ha e x y).mp hr)
    obtain ⟨O,l,o,m⟩ := mem_nhds_iff.mp (a.isolate hy only)
    refine ⟨i,regPart A V ⊓ ⟨_,op O o⟩,⟨⟨⟨y,hy,rfl⟩,hr⟩,y,m,rfl⟩,inf_le_left,?_⟩
    intro j w hw
    obtain ⟨u,hu,eq⟩ := hw.2
    have t : u = w.val := Subtype.ext eq
    subst u
    exact (l hu).2 j w.property.2
  · intro i y hy
    apply reg i
    rw [ran]
    have s := a.smooth_branch y.property.1 ((shiftedSmooth ha e x y.val).mp hy.2) y.property.2
    exact smooth_local s ((a.opened.eventually_mem y.property.1).mono fun _ l =>
      (and_iff_right l).symm)
  · intro i y _
    rw [(hc i).closure_eq_preimage_closure_image]
    apply closure_mono _ (a.dense i y.property)
    rintro z ⟨hz,regz⟩
    obtain ⟨w,rfl⟩ := (show z ∈ range (c i) by rw [ran]; exact hz)
    exact ⟨w,(shiftedSmooth ha e x w.val).mpr regz,rfl⟩
  · intro i Y C g hC
    obtain ⟨k,eq,comp⟩ := composeNormal (f i) g hC
    rw [mapEq] at eq
    refine ⟨k,eq,?_⟩
    intro L l only hg
    have sur : (L : Set X) ⊆ range (π i) := by
      intro z hz
      obtain ⟨j,w,hw⟩ := cover z (l hz).1
      have ji := only j w (by rw [hw]; exact hz)
      subst j
      exact ⟨w,hw⟩
    apply comp L (bij i L sur)
    rw [mapEq]
    exact hg

end
end FourVolumes.AN05.Normalization.Restriction

namespace FourVolumes.AN05
theorem finiteNormalization : Expected.finiteNormalization.{u} := by
  apply Normalization.Restriction.reduceToBranchSpaces compareNormalization localNormalization
    normalizationImage
  intro X A ha n e x _ r W a
  exact Normalization.Restriction.build ha e x r a
end FourVolumes.AN05
