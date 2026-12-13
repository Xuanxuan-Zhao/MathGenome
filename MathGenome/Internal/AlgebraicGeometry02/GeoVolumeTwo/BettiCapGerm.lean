import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiCapGerm
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiCap
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiFundamental

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open CategoryTheory HomologicalComplex Topology Set
open P202Specs P202Specs.RelativeSingularChains P202Specs.SingularChains
open P202Specs.LocalOrientation
namespace GeoVolumeTwo.Betti.Cap.Germ
open Fundamental

lemma support_bij {P Q : Pair.{0}} (g : P ⟶ Q) (hg : IsOpenEmbedding g.map)
    (K : Set Q.space) (hk : IsClosed K) (hr : K ⊆ range g.map)
    (hp : ∀ y, g.map y ∉ K ↔ y ∈ P.subspace) (hq : Q.subspace = Kᶜ)
    (j : ℤ) : Function.Bijective (push g j) := by
  let d : Excision.Data := {
    pair := Q
    removed := (range g.map)ᶜ
    subset := by rw [hq]; exact compl_subset_compl.mpr hr
    closure_subset := by
      rw [hq,hg.isOpen_range.isClosed_compl.closure_eq,hk.isOpen_compl.interior_eq]
      exact compl_subset_compl.mpr hr }
  let e := hg.toIsEmbedding.toHomeomorph.trans (Homeomorph.setCongr
    (compl_compl (range g.map)).symm)
  let i := Duality.pairIso P d.excised e (by
    intro x
    change g.map x ∈ Q.subspace ↔ _
    rw [hq]
    exact hp x)
  have := (excisionThm d).1
  have : IsIso ((relativeHomologyFunctor ℚ ℚ j).map d.inclusion) :=
    inferInstanceAs (IsIso (homologyMap (relativeMap (ordinaryFunctor ℚ ℚ) d.inclusion) j))
  have he : g = i.hom ≫ d.inclusion := PairMap.ext _ _ rfl
  rw [he]
  unfold push
  rw [Functor.map_comp]
  exact ConcreteCategory.bijective_of_isIso _

lemma local_bij {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (f : X → Y) (hf : IsOpenEmbedding f) (x : X) (j : ℤ) :
    Function.Bijective (push (localMap f hf x) j) :=
  support_bij (localMap f hf x) hf {f x} (show IsClosed ({f x} : Set Y) from isClosed_singleton) (singleton_subset_iff.mpr (mem_range_self x))
    (fun _ => not_congr hf.injective.eq_iff) rfl j

variable {D : Data} {T : Type} [TopologicalSpace T] {F : Set T} {x : F}

/-- The fibre over x is cut off in a compact neighborhood. Only on U
do we need the retraction and the exact fibre description. -/
structure Cut (x : F) where
  K : Set T
  compact : IsCompact K
  meet : ∀ y : F, y.val ∈ K → y = x
  U : Set T
  opened : IsOpen U
  center : x.val ∈ U
  r : U → F
  cont : Continuous r
  fixes : ∀ (y : F) (h : y.val ∈ U), r ⟨y.val,h⟩ = y
  fibre : ∀ y : U, y.val ∈ K ↔ r y = x

lemma cut_exists (h : Good D) (A : Chart D F) (x : F) : Nonempty (Cut x) := by
  have := h.1
  have := h.2.1
  have := A.emb.locallyCompactSpace
  have := A.emb.toIsEmbedding.t2Space
  have hp : Polyhedral D.leftPair := by
    obtain ⟨m,K,L,R,e,hl,_⟩ := h.2.2.2.2
    exact ⟨m,K,L,e,hl⟩
  obtain ⟨V,hV,hs,f,hf,_,hend,hfix⟩ :=
    Boundary.deformation D.leftPair hp ⟨_,(A.onF x).property⟩
  let g : V → D.left := fun y => ⟨f (1,y),hend y⟩
  have hg : Continuous g := (hf.comp (continuous_const.prodMk continuous_id)).subtype_mk _
  let O := g ⁻¹' range A.onF
  have ho : IsOpen O := A.onF_open.isOpen_range.preimage hg
  let W := A.f ⁻¹' (Subtype.val '' O)
  have hw : IsOpen W := (hV.isOpenMap_subtype_val _ ho).preimage A.emb.continuous
  have hx : x.val ∈ W := by
    let y : V := ⟨_,hs (A.onF x).property⟩
    exact ⟨y,⟨x,Subtype.ext (hfix 1 y (A.onF x).property).symm⟩,rfl⟩
  obtain ⟨B,hB,hxB,hBW⟩ := exists_compact_subset hw hx
  let i : B → V := fun y => ⟨A.f y.val,by
    obtain ⟨v,_,e⟩ := hBW y.property
    exact e ▸ v.property⟩
  have hi : Continuous i := (A.emb.continuous.comp continuous_subtype_val).subtype_mk _
  have io (y : B) : g (i y) ∈ range A.onF := by
    obtain ⟨v,hv,e⟩ := hBW y.property
    exact (show v = i y from Subtype.ext e) ▸ (show g v ∈ range A.onF from hv)
  let e := A.onF_open.toIsEmbedding.toHomeomorph
  let r : B → F := fun y => e.symm ⟨g (i y),io y⟩
  have hr : Continuous r := e.symm.continuous.comp ((hg.comp hi).subtype_mk _)
  have fix (y : F) (hy : y.val ∈ B) : r ⟨y.val,hy⟩ = y := by
    apply e.symm_apply_eq.mpr
    exact Subtype.ext (Subtype.ext (hfix 1 (i ⟨y.val,hy⟩) (A.onF y).property))
  have : CompactSpace B := isCompact_iff_compactSpace.mp hB
  refine ⟨⟨Subtype.val '' (r ⁻¹' {x}), (isClosed_singleton.preimage hr).isCompact.image
    continuous_subtype_val,?_,interior B,isOpen_interior,hxB,r ∘ inclusion interior_subset,
    hr.comp (continuous_inclusion _),fun y hy => fix y (interior_subset hy),?_⟩⟩
  · intro y hy
    obtain ⟨z,hz,he⟩ := hy
    have hyB : y.val ∈ B := he ▸ z.property
    have eq : z = (⟨y.val,hyB⟩ : B) := Subtype.ext he
    exact (fix y hyB).symm.trans ((congrArg r eq.symm).trans hz)
  · intro y
    constructor
    · rintro ⟨z,hz,he⟩
      exact (congrArg r (show inclusion interior_subset y = z from Subtype.ext he.symm)).trans hz
    · exact fun hy => ⟨inclusion interior_subset y,hy,rfl⟩

namespace Cut
variable (C : Cut x) (A : Chart D F)

abbrev tri : Data := ⟨TopCat.of C.U,Subtype.val ⁻¹' Fᶜ,Subtype.val ⁻¹' C.Kᶜ⟩
def base : C.U := ⟨x.val,C.center⟩
def project : C.tri.rightPair ⟶ localPair F x :=
  ⟨TopCat.ofHom ⟨C.r,C.cont⟩,fun y h e => h ((C.fibre y).mpr e)⟩
def sourceMap : C.tri.leftPair ⟶ (⟨TopCat.of T,Fᶜ⟩ : Pair) :=
  ⟨TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩,fun _ h => h⟩
def puncture : localPair C.U C.base ⟶ C.tri.unionPair :=
  ⟨𝟙 _,by
    intro y hy
    by_cases h : y.val ∈ F
    · exact Or.inr (fun k => hy (Subtype.ext (congrArg (fun z : F => z.val) (C.meet ⟨_,h⟩ k))))
    · exact Or.inl h⟩

lemma meet_image {y : D.space} (hy : y ∈ D.left) (hk : y ∈ A.f '' C.K) :
    y = A.f x.val := by
  obtain ⟨t,ht,rfl⟩ := hk
  exact congrArg A.f (congrArg Subtype.val (C.meet ⟨t,(A.support t).mpr hy⟩ ht))

def window (h : Good D) : Window D where
  U := A.f '' C.U ∪ (A.f '' C.K)ᶜ
  V := (A.f '' C.K)ᶜ
  inside := by
    have := h.2.1
    rw [((A.emb.isOpenMap _ C.opened).union
      (C.compact.image A.emb.continuous).isClosed.isOpen_compl).interior_eq]
    intro y hy
    exact or_iff_not_imp_right.mpr fun hn =>
      ⟨_,C.center,(C.meet_image A hy (not_not.mp hn)).symm⟩
  boundary := by
    rintro _ hy ⟨t,_,rfl⟩
    exact A.away t hy
  opened := by
    have := h.2.1
    exact (C.compact.image A.emb.continuous).isClosed.isOpen_compl

variable (h : Good D)
def lift (y : C.U) : (C.window A h).U := ⟨A.f y.val,Or.inl ⟨_,y.property,rfl⟩⟩
lemma lift_open : IsOpenEmbedding (C.lift A h) := by
  have ho : IsOpen (C.window A h).U :=
    (A.emb.isOpenMap _ C.opened).union (C.window A h).opened
  exact ho.isOpenEmbedding_subtypeVal.of_comp _ (A.emb.comp C.opened.isOpenEmbedding_subtypeVal)

def compare : C.tri.Map (localData (C.window A h)) :=
  ⟨TopCat.ofHom ⟨C.lift A h,(C.lift_open A h).continuous⟩,
    fun y hy k => hy ((A.support _).mpr k),by
      rintro y hy ⟨t,ht,e⟩
      exact hy (show y.val ∈ C.K from A.emb.injective e ▸ ht)⟩

lemma compare_inj (j : ℤ) : Function.Injective (push (C.compare A h).rightMap j) := by
  let K : Set (C.window A h).U := Subtype.val ⁻¹' (A.f '' C.K)
  have hk : IsClosed K := by
    have := h.2.1
    exact (C.compact.image A.emb.continuous).isClosed.preimage continuous_subtype_val
  refine (support_bij (C.compare A h).rightMap (C.lift_open A h) K hk ?_ ?_ rfl j).1
  · rintro ⟨y,hy⟩ k
    obtain ⟨t,ht,e⟩ := hy.resolve_right (fun hn => hn k)
    exact ⟨⟨t,ht⟩,Subtype.ext e⟩
  · intro y
    exact ⟨fun hn k => hn ⟨_,k,rfl⟩,fun hy => (C.compare A h).rightMap.mapsTo hy⟩

def test : localPair D.left (A.onF x) ⟶ (localData (C.window A h)).rightPair :=
  ⟨(inc (C.window A h)).map,fun y hy k => hy (Subtype.ext (C.meet_image A y.property k))⟩

def enlarge : localPair D.space (A.f x.val) ⟶ large (C.window A h) :=
  ⟨𝟙 _,by
    intro y hy
    by_cases l : y ∈ D.left
    · exact Or.inr (fun k => hy (C.meet_image A l k))
    · exact Or.inl l⟩

abbrev small := (Subtype.val ⁻¹' C.U : Set F)
def centerF : C.small := ⟨x,C.center⟩
def toF : localPair C.small C.centerF ⟶ localPair F x :=
  localMap Subtype.val (C.opened.preimage continuous_subtype_val).isOpenEmbedding_subtypeVal C.centerF
def sectionMap : localPair C.small C.centerF ⟶ C.tri.rightPair :=
  ⟨TopCat.ofHom ⟨fun y => ⟨y.val.val,y.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩,
    fun y hy k => hy (Subtype.ext (C.meet y.val k))⟩

lemma section_project : C.sectionMap ≫ C.project = C.toF := by
  apply PairMap.ext
  ext y
  exact C.fixes y.val y.property

/-- Compare in the window, then excise to the common open set before
applying the retraction. -/
lemma recover (q : ℤ) (v : H C.tri.rightPair q) (u : H (localPair D.left (A.onF x)) q)
    (eq : push (C.compare A h).rightMap q v = push (C.test A h) q u) :
    push (localMap A.onF A.onF_open x) q (push C.project q v) = u := by
  have := h.2.1
  have := A.emb.toIsEmbedding.t2Space
  obtain ⟨b,rfl⟩ := (local_bij _ A.onF_open x q).2 u
  obtain ⟨a,ha⟩ := (local_bij Subtype.val
    (C.opened.preimage continuous_subtype_val).isOpenEmbedding_subtypeVal C.centerF q).2 b
  change push C.toF q a = b at ha
  subst b
  have sq : C.toF ≫ localMap A.onF A.onF_open x ≫ C.test A h =
      C.sectionMap ≫ (C.compare A h).rightMap := PairMap.ext _ _ rfl
  rw [push_comp (localMap A.onF A.onF_open x),push_comp C.toF,sq,← push_comp] at eq
  rw [(C.compare_inj A h q) eq,push_comp C.sectionMap,C.section_project]

def toT : localPair C.U C.base ⟶ localPair T x.val :=
  localMap Subtype.val C.opened.isOpenEmbedding_subtypeVal C.base

lemma compute (M : Mixed.{0}) (c : Operation) (hc : formula M c) (e : Excisive C.tri)
    (p : ℕ) (j : ℤ) (a : HC (co D) p) (z : H D.rightPair j)
    (w : H (localPair C.U C.base) j)
    (hw : push (localMap A.f A.emb x.val) j (push C.toT j w) =
      push (point D.rightPair _ (A.away x.val)) j z) :
    push (localMap A.onF A.onF_open x) (j-p)
      (push C.project (j-p) (M.cap C.tri e p j (pull C.sourceMap p (pull A.back p a))
        (push C.puncture j w))) =
      push (point (out D) (A.onF x) (A.away x.val)) (j-p) (c D h p j a z) := by
  let W := C.window A h
  let g := C.compare A h
  have sq : g.leftMap ≫ restrict W = C.sourceMap ≫ A.back := PairMap.ext _ _ rfl
  have inp : push (exc W) j (push g.unionMap j (push C.puncture j w)) =
      push (expand W) j z := by
    have eq := congrArg (push (C.enlarge A h) j) hw
    rw [push_comp,push_comp,push_comp] at eq
    rw [push_comp,push_comp]
    exact eq
  have ho := (hc D h W).1
  have capEq := ((hc D h W).2 j).2 ho p a z _ inp
  apply C.recover A h
  rw [pull_comp,← sq,← pull_comp,M.natural e ho g,← capEq,push_comp]
  rfl

end Cut

theorem localityThm : locality := by
  intro M c hc D E h k T inst F A B x p j a b z v w hab hz hv
  have := h.2.1
  have := A.emb.toIsEmbedding.t2Space
  obtain ⟨C⟩ := cut_exists h A x
  have hf : IsClosed F := by
    have eq : F = A.f ⁻¹' D.left := Set.ext A.support
    rw [eq]
    exact h.2.2.1.preimage A.emb.continuous
  have e : Excisive C.tri := openComparisonThm _
    ⟨hf.isOpen_compl.preimage continuous_subtype_val,
     C.compact.isClosed.isOpen_compl.preimage continuous_subtype_val⟩
  obtain ⟨w',hw⟩ := (local_bij Subtype.val C.opened.isOpenEmbedding_subtypeVal C.base j).2 w
  change push C.toT j w' = w at hw
  subst w
  refine ⟨_,C.compute A h M c hc e p j a z w' hz,?_⟩
  rw [hab]
  exact C.compute B k M c hc e p j b v w' hv

end GeoVolumeTwo.Betti.Cap.Germ
