import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMapping
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCategoriesQuasi
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingEnriched
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Rank
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
import Mathlib.AlgebraicTopology.SimplicialSet.NerveCodiscrete
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSegalDiagrams
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingCore
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite SSet
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotCategoriesComparison
open Mot MotCategoriesQuasi MotMappingCore.Pointwise SSet.HomotopyCategory
variable {C A : SSet.{u}}
open MonoidalClosed

def familyAt {n : ℕ} (x : (Mapping A C) _⦋n⦌) : Family ⦋n⦌ A C :=
  (β_ _ _).hom ≫ uncurry (SSet.yonedaEquiv.symm x)

lemma evaluated {n : ℕ} (x : (Mapping A C) _⦋n⦌) (a : ⦋1⦌ ⟶ ⦋n⦌) (j : Vertex A) :
    (MappingCore.evaluate C j).app _ ((Mapping A C).map a.op x) =
      (familyAt x).app _ (stdSimplex.objEquiv.symm a,A.σ 0 j) := by
  rw [NatTrans.naturality_apply]
  have e := Prism.evaluate_un x j
  have w := congrArg (fun p : Δ[n] ⟶ C => p.app _ (stdSimplex.objEquiv.symm a)) e
  refine w.trans ?_
  have eq : (SSet.const (X := Δ[n]) j).app _ (stdSimplex.objEquiv.symm a) = A.σ 0 j :=
    congrArg (fun b : ⦋1⦌ ⟶ ⦋0⦌ => A.map b.op j) (Subsingleton.elim _ _)
  rw [← eq]
  rfl

lemma coreFamily_iff [C.Quasicategory] {n : ℕ} (x : (Mapping A C) _⦋n⦌) :
    x ∈ (core (Mapping A C)).obj (op ⦋n⦌) ↔ CoreFamily (familyAt x) := by
  constructor
  · intro h a j
    change Good ((familyAt x).app _ (stdSimplex.objEquiv.symm a,A.σ 0 j))
    rw [← evaluated]
    exact good_map _ (h a)
  · intro h a
    apply detect
    intro j
    rw [evaluated]
    exact h a j

def mapCore {B : SSet.{u}} (f : A ⟶ B) : (core A).toSSet ⟶ (core B).toSSet :=
  toCore ((core A).ι ≫ f) (fun x => good_map f (coreEdge x))

/-- A trivial fibration reflects equivalences. First lift a right inverse,
then use its image to lift a second right inverse. -/
lemma good_of_trivial [C.Quasicategory] (p : A ⟶ C) (hp : Mot.Kan.Trivial p)
    (x : A _⦋1⦌) (h : Good (p.app _ x)) : Good x := by
  obtain ⟨t,w,k⟩ := trivialDetects p hp x h
  obtain ⟨d,hd⟩ := splitTriangle (Edge.mk' x) t w k
  let F := mapHomotopyCategory p
  have : IsIso (F.map (homMk (Edge.mk' x))) := by
    rw [show F = mapHomotopyCategory p from rfl,mapHomotopyCategory_map_homMk]
    exact (good_iff _).mp h
  have u : Good (p.app _ d.edge) := by
    apply (good_iff (d.map p)).mpr
    rw [← mapHomotopyCategory_map_homMk]
    have eq : F.map (homMk d) = inv (F.map (homMk (Edge.mk' x))) := by
      rw [← cancel_epi (F.map (homMk (Edge.mk' x))),← F.map_comp,hd,F.map_id,IsIso.hom_inv_id]
    change IsIso (F.map (homMk d))
    rw [eq]
    infer_instance
  obtain ⟨b,l,r⟩ := trivialDetects p hp _ u
  rw [d.src_eq] at r
  obtain ⟨a,ha⟩ := splitTriangle d b l r
  have ea : homMk (Edge.mk' x) = homMk a := by
    rw [← Category.comp_id (homMk (Edge.mk' x)),← ha,← Category.assoc,hd,Category.id_comp]
  exact ⟨homMk d,hd,by rw [ea,ha]⟩

lemma coreTrivial [C.Quasicategory] (p : A ⟶ C) (hp : Mot.Kan.Trivial p) :
    Mot.Kan.Trivial (mapCore p) := by
  intro X Y i hi
  have : HasLiftingProperty i p := hp i hi
  constructor
  intro a b sq
  have w : CommSq (a ≫ (core A).ι) i p (b ≫ (core C).ι) := by
    constructor
    rw [Category.assoc,← Category.assoc i,← sq.w,Category.assoc]
    rfl
  have h (y : Y _⦋1⦌) : Good (w.lift.app _ y) := by
    apply good_of_trivial p hp
    change Good ((w.lift ≫ p).app _ y)
    rw [w.fac_right]
    exact coreEdge (b.app _ y)
  refine ⟨⟨toCore w.lift h,?_,?_⟩⟩
  · apply (cancel_mono (core A).ι).mp
    rw [Category.assoc]
    exact w.fac_left
  · apply (cancel_mono (core C).ι).mp
    exact w.fac_right

/-- The core-valued mapping construction sends inner anodyne maps
to trivial Kan fibrations. -/
theorem restriction {B : SSet.{u}} (C : SSet.{u}) [C.Quasicategory] (i : A ⟶ B)
    (hi : innerAnodyneExtensions i) :
    Mot.Kan.Trivial (mapCore ((pre i).app C)) ∧
    Mot.WeakEquivalence (mapCore ((pre i).app C)) := by
  have : (core (Mapping B C)).toSSet.KanComplex := coreKan
  have : (core (Mapping A C)).toSSet.KanComplex := coreKan
  have h := coreTrivial _ (trivialPre (C := C) i hi)
  exact ⟨h,((MotKan.equivalence _).mp h).2⟩

theorem innerHornTest (C : SSet.{u}) [C.Quasicategory] {n : ℕ} (i : Fin (n+1))
    (l : 0 < i) (r : i < Fin.last n) :
    Mot.WeakEquivalence (mapCore ((pre Λ[n,i].ι).app C)) :=
  (restriction C _ (innerAnodyneExtensions.horn_ι l r)).2


section Walking
open HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

def walkContract : coherentIso.{u} ⊗ Δ[1] ⟶ coherentIso.{u} where
  app n := ↾fun z => Codiscrete.equivFun.symm fun k =>
    if (stdSimplex.objEquiv z.2).toOrderHom k = 0 then ULift.up false
    else Codiscrete.equivFun z.1 k
  naturality := by
    intro n m f
    ext z
    rfl


lemma walkZero : MotKan.endpoint _ 0 ≫ walkContract.{u} =
    toUnit _ ≫ endpointInclusion := by
  ext n z
  rfl

lemma walkOne : MotKan.endpoint _ 1 ≫ walkContract.{u} = 𝟙 _ := by
  ext n z
  rfl

lemma walkFixed : (endpointInclusion.{u} ▷ Δ[1]) ≫ walkContract =
    fst _ _ ≫ endpointInclusion := by
  ext n z k
  change (if (stdSimplex.objEquiv z.2).toOrderHom k = 0 then ULift.up.{u} false else ULift.up false).down = false
  split <;> rfl

lemma walkAnodyne : anodyneExtensions endpointInclusion.{u} := by
  let j := endpointInclusion.{u}
  have : Mono j := by
    constructor
    intro Z f g _
    exact SemiCartesianMonoidalCategory.toUnit_unique _ _
  let D := Subcomplex.range j
  let e : (𝟙_ SSet.{u}) ≅ D.toSSet := asIso (Subcomplex.toRange j)
  intro E S p hp
  have : Fibration p := (HomotopicalAlgebra.fibration_iff _).mpr hp
  constructor
  intro a b sq
  have h : (D.ι ▷ Δ[1]) ≫ walkContract = fst _ _ ≫ D.ι := by
    apply (cancel_epi (e.hom ▷ Δ[1])).mp
    rw [← Category.assoc,← comp_whiskerRight,
      show e.hom ≫ D.ι = j from rfl,walkFixed]
    rfl
  obtain ⟨H,_,k,l⟩ := MotKan.prism D p 0 (toUnit _ ≫ a)
    (toUnit _ ≫ a) (walkContract ≫ b)
    (by rw [Category.assoc,sq.w,← Category.assoc (MotKan.endpoint _ 0),walkZero,Category.assoc])
    (by
      rw [Category.assoc,sq.w,← Category.assoc (D.ι ▷ _),h]
      have v : D.ι = toUnit _ ≫ j := by
        apply (cancel_epi e.hom).mp
        rw [← Category.assoc, SemiCartesianMonoidalCategory.toUnit_unique (e.hom ≫ toUnit _) (𝟙 _),
          Category.id_comp]
        rfl
      rw [v,← Category.assoc,← Category.assoc]
      simp [j])
    (by rw [← Category.assoc,← Category.assoc,
      SemiCartesianMonoidalCategory.toUnit_unique (MotKan.endpoint _ 0 ≫ toUnit _) (D.ι ≫ toUnit _)])
  refine ⟨⟨MotKan.endpoint _ 1 ≫ H,?_,?_⟩⟩
  · change (e.hom ≫ D.ι) ≫ _ = _
    have eq : D.ι ≫ MotKan.endpoint _ 1 = MotKan.endpoint _ 1 ≫ (D.ι ▷ Δ[1]) := rfl
    rw [Category.assoc,← Category.assoc D.ι,eq,Category.assoc _ _ H,k,
      ← Category.assoc,← Category.assoc,
      SemiCartesianMonoidalCategory.toUnit_unique ((e.hom ≫ MotKan.endpoint _ 1) ≫ toUnit _) (𝟙 (𝟙_ SSet)),Category.id_comp]
  · rw [Category.assoc,l,← Category.assoc,walkOne,Category.id_comp]

lemma walkGood : AllGood coherentIso.{u} := by
  apply all_of_split
  intro x
  refine ⟨Codiscrete.equivFun.symm ![(x.obj 0).as,(x.obj 1).as,(x.obj 0).as],?_,?_⟩
  all_goals
    apply Codiscrete.equivFun.injective
    funext i
    fin_cases i <;> rfl

lemma productGood {B : SSet.{u}} (a : AllGood A) (b : AllGood B) :
    AllGood (A ⊗ B) := by
  rintro ⟨x,y⟩
  let t : (A ⊗ B) _⦋2⦌ := (A.σ 1 x, B.σ 0 y)
  have e : (A ⊗ B).δ 1 t = (x,y) :=
    Prod.ext (δ_comp_σ_self_apply 1 x) (δ_comp_σ_succ_apply 0 y)
  rw [← e]
  apply goodComposite
  · have h := good_map (CartesianMonoidalCategory.lift (𝟙 A) (SSet.const (B.δ 1 y))) (a x)
    have d : (A ⊗ B).δ 2 t =
        (CartesianMonoidalCategory.lift (𝟙 A) (SSet.const (B.δ 1 y))).app _ x := by
      refine Prod.ext (δ_comp_σ_succ_apply 1 x) ?_
      exact (δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) y).trans
        (congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => B.map f.op (B.δ 1 y)) (Subsingleton.elim _ _))
    rwa [d]
  · have h := good_map (CartesianMonoidalCategory.lift (SSet.const (A.δ 0 x)) (𝟙 B)) (b y)
    have d : (A ⊗ B).δ 0 t =
        (CartesianMonoidalCategory.lift (SSet.const (A.δ 0 x)) (𝟙 B)).app _ y := by
      refine Prod.ext ?_ (δ_comp_σ_self_apply 0 y)
      exact (δ_comp_σ_of_le_apply (i := 0) (j := 0) (by decide) x).trans
        (congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => A.map f.op (A.δ 0 x)) (Subsingleton.elim _ _))
    rwa [d]

variable [C.Quasicategory]

def toCoreMaps (a : AllGood A) :
    (core (Mapping A C)).toSSet ⟶ Mapping A (core C).toSSet :=
  curry (toCore (uncurry (core (Mapping A C)).ι)
    (fun x => good_map _ (productGood a coreAllGood x)))

lemma toCoreMaps_fac (a : AllGood A) :
    toCoreMaps a ≫ (ihom A).map (core C).ι = (core (Mapping A C)).ι := by
  apply uncurry_injective
  rw [uncurry_natural_right,toCoreMaps,uncurry_curry]
  rfl

def fromCoreMaps (A C : SSet.{u}) [C.Quasicategory] :
    Mapping A (core C).toSSet ⟶ (core (Mapping A C)).toSSet := by
  have : (core C).toSSet.KanComplex := coreKan
  exact toCore ((ihom A).map (core C).ι) (fun x => good_map _ (Comparison.kanGood _ x))

lemma coreMapMono (A C : SSet.{u}) : Mono ((ihom A).map (core C).ι) := by
  constructor
  intro X f g h
  apply uncurry_injective
  apply (cancel_mono (core C).ι).mp
  rw [← uncurry_natural_right,← uncurry_natural_right,h]

open Limits
lemma walkPreTrivial :
    Mot.Kan.Trivial ((pre endpointInclusion).app (core C).toSSet) := by
  have : (core C).toSSet.KanComplex := coreKan
  have : Mono endpointInclusion.{u} := by
    constructor
    intro Z f g _
    exact SemiCartesianMonoidalCategory.toUnit_unique _ _
  let q := Functor.PullbackObjObj.ofIsTerminal MonoidalClosed.internalHom endpointInclusion
    (terminal.from (core C).toSSet) terminalIsTerminal
  exact (MotKan.restriction _ _ q).2 (.inl walkAnodyne)


def coreMapsIso (a : AllGood A) :
    (core (Mapping A C)).toSSet ≅ Mapping A (core C).toSSet where
  hom := toCoreMaps a
  inv := fromCoreMaps A C
  hom_inv_id := by
    apply (cancel_mono (core (Mapping A C)).ι).mp
    rw [Category.assoc,Category.id_comp]
    exact toCoreMaps_fac a
  inv_hom_id := by
    have := coreMapMono A C
    apply (cancel_mono ((ihom A).map (core C).ι)).mp
    rw [Category.assoc,toCoreMaps_fac,Category.id_comp]
    rfl

lemma coreMapsIso_naturality {B : SSet.{u}} (a : AllGood A) (b : AllGood B)
    (i : A ⟶ B) :
    mapCore ((pre i).app C) ≫ (coreMapsIso a).hom =
      (coreMapsIso b).hom ≫ (pre i).app (core C).toSSet := by
  have := coreMapMono A C
  apply (cancel_mono ((ihom A).map (core C).ι)).mp
  change (mapCore _ ≫ toCoreMaps a) ≫ _ = (toCoreMaps b ≫ _) ≫ _
  rw [Category.assoc,toCoreMaps_fac,Category.assoc,pre_comm_ihom_map,
    ← Category.assoc,toCoreMaps_fac]
  rfl

/-- Restriction from the walking equivalence to its zero endpoint. -/
theorem walkingEndpoint (C : SSet.{u}) [C.Quasicategory] :
    Mot.Kan.Trivial (mapCore ((pre endpointInclusion).app C)) ∧
    Mot.WeakEquivalence (mapCore ((pre endpointInclusion).app C)) := by
  have : (core (Mapping coherentIso C)).toSSet.KanComplex := coreKan
  have : (core (Mapping (𝟙_ SSet) C)).toSSet.KanComplex := coreKan
  suffices h : Mot.Kan.Trivial (mapCore ((pre endpointInclusion).app C)) from
    ⟨h,((MotKan.equivalence _).mp h).2⟩
  have := unitKan.{u}
  let a := Comparison.kanGood (𝟙_ SSet.{u})
  let e : Arrow.mk (mapCore ((pre endpointInclusion).app C)) ≅
      Arrow.mk ((pre endpointInclusion).app (core C).toSSet) :=
    Arrow.isoMk (coreMapsIso walkGood) (coreMapsIso a)
      (coreMapsIso_naturality a walkGood endpointInclusion)
  intro X Y i hi
  rw [HasLiftingProperty.iff_of_arrow_iso_right i e]
  exact walkPreTrivial (C := C) i hi

end Walking

/-- Recovering the horizontal simplicial set is natural in all functors. -/
def recoverIso : gamma.{u} ⋙ zeroRow ≅ 𝟭 SSet.{u} :=
  NatIso.ofComponents recover (by
    intro X Y f
    ext n x
    rfl)

namespace Spine
open SSet.stdSimplex
variable {n d : ℕ}

def verts (x : (Δ[n] : SSet.{u}).S) : Finset (Fin (n+1)) :=
  Finset.univ.image (objEquiv x.simplex).toOrderHom

lemma mem {x : (Δ[n] : SSet.{u}).S} {a : Fin (n+1)} :
    a ∈ verts x ↔ ∃ i, x.simplex i = a := by
  simp only [verts, Finset.mem_image, Finset.mem_univ, true_and]
  rfl

lemma face_eq (x : (Δ[n] : SSet.{u}).N) :
    face.{u} (verts x.toS) = x.subcomplex :=
  face_nonDegenerateEquiv' ⟨_, x.nonDegenerate⟩

lemma extN (x y : (Δ[n] : SSet.{u}).N) (e : verts x.toS = verts y.toS) :
    x.toS = y.toS := by
  apply (SSet.N.ext_iff _ _).mp
  apply SSet.N.subcomplex_injective
  rw [← face_eq, ← face_eq, e]

structure Gap (n : ℕ) where
  s : Finset (Fin (n+1))
  a : Fin (n+1)
  ha : a ∈ s
  low : ∀ b ∈ s, a ≤ b
  far : ∃ b ∈ s, a.val + 1 < b.val
  miss : ∀ b ∈ s, b.val ≠ a.val + 1

namespace Gap
variable (g : Gap n)
def pivot : Fin (n+1) := ⟨g.a.val + 1, by obtain ⟨b,_,h⟩ := g.far; omega⟩
lemma absent : g.pivot ∉ g.s := fun h => g.miss _ h rfl
def big := insert g.pivot g.s
lemma lowBig : ∀ b ∈ g.big, g.a ≤ b := by
  intro b h
  rcases Finset.mem_insert.mp h with rfl|hb
  · exact Fin.le_def.mpr (Nat.le_succ _)
  exact g.low _ hb

lemma ext {g h : Gap n} (e : g.s = h.s) : g = h := by
  have : g.a = h.a := le_antisymm (g.low _ (e.symm ▸ h.ha)) (h.low _ (e ▸ g.ha))
  cases g; cases h; congr

lemma extBig {g h : Gap n} (e : g.big = h.big) : g = h := by
  have ha : g.a = h.a := le_antisymm
    (g.lowBig _ (e.symm ▸ Finset.mem_insert_of_mem h.ha))
    (h.lowBig _ (e ▸ Finset.mem_insert_of_mem g.ha))
  have hp : g.pivot = h.pivot := Fin.ext (by simp [pivot,ha])
  apply ext
  have w := congrArg (fun s : Finset (Fin (n+1)) => s.erase g.pivot) e
  dsimp only [big] at w
  rwa [Finset.erase_insert g.absent,hp,Finset.erase_insert h.absent] at w

def dim := g.s.card - 1
lemma card : g.s.card = g.dim + 1 := by
  have := Finset.card_pos.mpr (show g.s.Nonempty from ⟨_,g.ha⟩)
  unfold dim
  omega

def topSimplex : (Δ[n] : SSet.{u}).nonDegenerate (g.dim+1) :=
  nonDegenerateEquiv'.symm ⟨g.big, by simp only [Set.mem_ofPred_eq]; rw [big,Finset.card_insert_of_notMem g.absent,g.card]⟩
lemma topVerts : verts (S.mk g.topSimplex.{u}.val) = g.big :=
  congrArg Subtype.val (Equiv.apply_symm_apply nonDegenerateEquiv'.{u}
    (⟨g.big, by rw [big,Finset.card_insert_of_notMem g.absent,g.card]⟩ :
      {S : Finset (Fin (n+1)) // S.card = g.dim+1+1}))

lemma topMem {b : Fin (n+1)} (hb : b ∈ g.big) : ∃ i, g.topSimplex.{u}.val i = b :=
  (mem (x := S.mk g.topSimplex.val)).mp (by rw [topVerts]; exact hb)

def idx := (topMem.{u} g (Finset.mem_insert_self _ _)).choose
lemma idx_eq : g.topSimplex.{u}.val (idx.{u} g) = g.pivot :=
  (topMem.{u} g (Finset.mem_insert_self _ _)).choose_spec

lemma strict : StrictMono g.topSimplex.{u}.val :=
  (mem_nonDegenerate_iff_strictMono _).mp g.topSimplex.property

lemma idx_zero : idx.{u} g ≠ 0 := by
  obtain ⟨i,hi⟩ := topMem.{u} g (Finset.mem_insert_of_mem g.ha)
  have h : i < idx.{u} g := (strict.{u} g).lt_iff_lt.mp (by
    rw [hi,idx_eq]; exact Fin.lt_def.mpr (Nat.lt_succ_self _))
  exact ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) h)

lemma idx_last : idx.{u} g ≠ Fin.last _ := by
  obtain ⟨b,hb,l⟩ := g.far
  obtain ⟨i,hi⟩ := topMem.{u} g (Finset.mem_insert_of_mem hb)
  have h : idx.{u} g < i := (strict.{u} g).lt_iff_lt.mp (by
    rw [hi,idx_eq]; exact Fin.lt_def.mpr l)
  exact ne_of_lt (lt_of_lt_of_le h (Fin.le_last _))

def lower : (Δ[n] : SSet.{u}) _⦋g.dim⦌ := Δ[n].δ (idx.{u} g) g.topSimplex.val

lemma lower_nd : g.lower.{u} ∈ Δ[n].nonDegenerate _ :=
  (mem_nonDegenerate_iff_strictMono _).mpr ((strict.{u} g).comp (Fin.strictMono_succAbove _))

lemma lowerVerts : verts (S.mk g.lower.{u}) = g.s := by
  ext b
  rw [mem]
  change (∃ i, g.topSimplex.{u}.val ((idx.{u} g).succAbove i) = b) ↔ _
  constructor
  · rintro ⟨i,rfl⟩
    have h : g.topSimplex.{u}.val ((idx.{u} g).succAbove i) ∈ g.big := by
      rw [← topVerts.{u}]
      exact mem.mpr ⟨_,rfl⟩
    rcases Finset.mem_insert.mp h with e|h
    · rw [← idx_eq.{u} g] at e
      exact False.elim (Fin.succAbove_ne _ _ ((strict.{u} g).injective e))
    exact h
  · intro hb
    obtain ⟨i,hi⟩ := topMem.{u} g (Finset.mem_insert_of_mem hb)
    have ne : i ≠ idx.{u} g := by
      rintro rfl
      rw [idx_eq] at hi
      exact g.absent (hi.symm ▸ hb)
    obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq ne
    exact ⟨j,by rw [hj,hi]⟩

lemma outside (x : (Δ[n] : SSet.{u}).S) (h : g.s ⊆ verts x) :
    x.simplex ∉ (chain n).obj _ := by
  obtain ⟨b,hb,l⟩ := g.far
  obtain ⟨i,hi⟩ := mem.mp (h hb)
  obtain ⟨j,hj⟩ := mem.mp (h g.ha)
  intro hx
  apply Nat.not_le.mpr l
  rw [← hi,← hj]
  exact hx i j

lemma distinct (h : Gap n) : g.big ≠ h.s := by
  intro e
  have ha : g.a = h.a := le_antisymm
    (g.lowBig _ (e.symm ▸ h.ha))
    (h.low _ (e ▸ Finset.mem_insert_of_mem g.ha))
  exact h.miss g.pivot (e ▸ Finset.mem_insert_self _ _) (by simp [pivot,ha])
end Gap

lemma decompose (x : (chain.{u} n).N) :
    ∃ g : Gap n, verts x.toS = g.big ∨ verts x.toS = g.s := by
  let S := verts x.toS
  let a := x.simplex 0
  have ha : a ∈ S := mem.mpr ⟨0,rfl⟩
  have low : ∀ b ∈ S, a ≤ b := by
    intro b hb
    obtain ⟨i,rfl⟩ := mem.mp hb
    exact monotone_apply _ (Fin.zero_le _)
  have far : ∃ b ∈ S, a.val + 1 < b.val := by
    by_contra! bad
    apply x.notMem
    intro i j
    exact le_trans (bad (x.simplex i) (mem.mpr ⟨i,rfl⟩))
      (Nat.add_le_add_right (Fin.le_def.mp (low (x.simplex j) (mem.mpr ⟨j,rfl⟩))) 1)
  obtain ⟨b,hb,l⟩ := far
  let p : Fin (n+1) := ⟨a.val + 1, by omega⟩
  have hp : p.val = a.val + 1 := rfl
  let g : Gap n := {
    s := S.erase p
    a := a
    ha := Finset.mem_erase.mpr ⟨by omega,ha⟩
    low := fun c hc => low c (Finset.mem_erase.mp hc).2
    far := ⟨b,Finset.mem_erase.mpr ⟨by omega,hb⟩,l⟩
    miss := fun c hc e => (Finset.mem_erase.mp hc).1 (Fin.ext e) }
  refine ⟨g,?_⟩
  change S = insert p (S.erase p) ∨ S = S.erase p
  by_cases h : p ∈ S
  · exact Or.inl (Finset.insert_erase h).symm
  exact Or.inr (Finset.erase_eq_of_notMem h).symm

def pairs (n : ℕ) : (chain.{u} n).PairingCore where
  ι := Gap n
  dim := Gap.dim
  simplex g := g.topSimplex.val
  index := Gap.idx.{u}
  nonDegenerate₁ g := g.topSimplex.property
  nonDegenerate₂ g := g.lower_nd
  notMem₁ g := g.outside (S.mk g.topSimplex.val) (by
    rw [Gap.topVerts]; exact Finset.subset_insert _ _)
  notMem₂ g := g.outside (S.mk g.lower) (by rw [Gap.lowerVerts])
  injective_type₁' {g h} e := Gap.extBig (by
    rw [← Gap.topVerts.{u},e,Gap.topVerts])
  injective_type₂' {g h} e := Gap.ext (by
    change S.mk g.lower.{u} = S.mk h.lower.{u} at e
    rw [← Gap.lowerVerts.{u},e,Gap.lowerVerts])
  type₁_ne_type₂' g h e := g.distinct h (by
    change S.mk g.topSimplex.{u}.val = S.mk h.lower.{u} at e
    rw [← Gap.topVerts.{u},e,Gap.lowerVerts])
  surjective' x := by
    obtain ⟨g,h|h⟩ := decompose x
    · exact ⟨g,Or.inl (extN x.toN (N.mk _ g.topSimplex.property)
        (h.trans g.topVerts.symm))⟩
    exact ⟨g,Or.inr (extN x.toN (N.mk _ g.lower_nd) (h.trans g.lowerVerts.symm))⟩

instance : (pairs.{u} n).IsInner where
  ne_zero := Gap.idx_zero.{u}
  ne_last := Gap.idx_last.{u}

def rank (n : ℕ) : (pairs.{u} n).WeakRankFunction ℕ where
  rank g := n - (Gap.a g).val
  lt {x y} h e := by
    have le := SSet.N.le_iff.mp h.2.le
    rw [← face_eq,← face_eq] at le
    have sub := (face_le_face_iff _ _).mp le
    change Gap n at x y
    change verts (S.mk x.lower.{u}) ⊆ verts (S.mk y.topSimplex.{u}.val) at sub
    rw [Gap.lowerVerts,Gap.topVerts] at sub
    have l := y.lowBig _ (sub x.ha)
    have ne : x.a ≠ y.a := by
      intro a
      apply h.1
      apply Gap.ext
      apply Finset.eq_of_subset_of_card_le _ (by
        change x.dim = y.dim at e
        rw [x.card,y.card,e])
      intro b hb
      rcases Finset.mem_insert.mp (sub hb) with rfl|k
      · exact False.elim (x.miss _ hb (by simp [Gap.pivot,a]))
      exact k
    change n - x.a.val < n - y.a.val
    omega

theorem inclusion (n : ℕ) : innerAnodyneExtensions (chain.{u} n).ι := by
  have := (rank.{u} n).isRegular
  exact (pairs n).pairing.innerAnodyneExtensions

end Spine

/-- Restriction to a chain of consecutive edges, in every dimension. -/
theorem spineTest (C : SSet.{u}) [C.Quasicategory] (n : ℕ) :
    Mot.Kan.Trivial (mapCore ((pre (Spine.chain n).ι).app C)) ∧
    Mot.WeakEquivalence (mapCore ((pre (Spine.chain n).ι).app C)) :=
  restriction C _ (Spine.inclusion n)

namespace Weighted
variable {A C T B : SSet.{u}}

abbrev maps (A C : SSet.{u}) := (core (Mapping A C)).toSSet

def restrictAlong (C : SSet.{u}) (f : A ⟶ B) : maps B C ⟶ maps A C :=
  mapCore ((pre f).app C)

lemma restrict_comp {D : SSet.{u}} (f : A ⟶ B) (g : B ⟶ D) :
    restrictAlong C (f ≫ g) = restrictAlong C g ≫ restrictAlong C f := by
  unfold restrictAlong
  rw [pre_map]
  rfl

def cone (f : T ⟶ maps A C) : Cone A C T where
  component x := f ≫ restrictAlong C x
  natural a x := by rw [restrict_comp]; rfl

def transpose (f : T ⟶ Mapping A C) : A ⟶ Mapping T C :=
  curry ((β_ _ _).hom ≫ uncurry f)

lemma involution (f : T ⟶ Mapping A C) : transpose (transpose f) = f := by
  unfold transpose
  rw [uncurry_curry,← Category.assoc, SymmetricCategory.symmetry,Category.id_comp,curry_uncurry]

lemma transpose_pre (f : T ⟶ Mapping A C) (i : B ⟶ A) :
    transpose (f ≫ (pre i).app C) = i ≫ transpose f := by
  apply uncurry_injective
  rw [transpose,transpose,uncurry_curry,uncurry_pre_app,uncurry_natural_left,uncurry_curry]
  rfl

variable (p : Cone A C T)
def localMap {n : SimplexCategory} (x : stdSimplex.obj n ⟶ A) :
    stdSimplex.obj n ⟶ Mapping T C :=
  transpose (p.component x ≫ (core _).ι)

lemma local_nat {m n : SimplexCategory} (a : m ⟶ n) (x : stdSimplex.obj n ⟶ A) :
    localMap p (stdSimplex.map a ≫ x) = stdSimplex.map a ≫ localMap p x := by
  rw [localMap,p.natural,localMap,← transpose_pre]
  rfl

def glue : A ⟶ Mapping T C where
  app n := ↾fun x => SSet.yonedaEquiv (localMap p (SSet.yonedaEquiv.symm x))
  naturality := by
    intro n m a
    ext x
    change SSet.yonedaEquiv (localMap p (SSet.yonedaEquiv.symm (A.map a.unop.op x))) =
      (Mapping T C).map a.unop.op (SSet.yonedaEquiv (localMap p (SSet.yonedaEquiv.symm x)))
    rw [← SSet.yonedaEquiv_symm_naturality_left,local_nat,SSet.yonedaEquiv_naturality]

lemma glue_fac {n : SimplexCategory} (x : stdSimplex.obj n ⟶ A) :
    x ≫ glue p = localMap p x := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  change SSet.yonedaEquiv (localMap p (SSet.yonedaEquiv.symm (SSet.yonedaEquiv x))) = _
  rw [Equiv.symm_apply_apply]

lemma transpose_fac {n : SimplexCategory} (x : stdSimplex.obj n ⟶ A) :
    transpose (glue p) ≫ (pre x).app C = p.component x ≫ (core _).ι := by
  rw [← involution (transpose _ ≫ _),transpose_pre,involution,glue_fac,localMap,involution]
  rfl

lemma eval_pre (i : B ⟶ A) (x : Vertex B) :
    (pre i).app C ≫ MappingCore.evaluate C x = MappingCore.evaluate C (i.app _ x) := by
  ext n y
  apply SSet.yonedaEquiv.symm.injective
  change SSet.yonedaEquiv.symm ((MappingCore.evaluate C x).app _ (((pre i).app C).app _ y)) = _
  erw [Prism.evaluate_un,Prism.evaluate_un,Prism.un,Prism.un,← SSet.yonedaEquiv_symm_comp,
    uncurry_pre_app,← Category.assoc]
  congr 1
  rw [← SSet.const_comp x i]
  rfl

variable [C.Quasicategory]

lemma good (e : T _⦋1⦌) : Good ((transpose (glue p)).app _ e) := by
  apply detect
  intro a
  let x := SSet.yonedaEquiv.symm a
  let j := SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))
  have eq : x.app _ j = a := SSet.yonedaEquiv_symm_app_id a
  change Good ((transpose (glue p) ≫ MappingCore.evaluate C a).app _ e)
  rw [← eq,← eval_pre,← Category.assoc,transpose_fac]
  exact good_map (MappingCore.evaluate C j) (coreEdge (p.component x |>.app _ <| e))

def assemble : T ⟶ maps A C := toCore (transpose (glue p)) (good p)

lemma assemble_fac {n : SimplexCategory} (x : stdSimplex.obj n ⟶ A) :
    assemble p ≫ restrictAlong C x = p.component x := by
  apply (cancel_mono (core (Mapping (stdSimplex.obj n) C)).ι).mp
  exact transpose_fac p x

lemma cone_assemble : cone (assemble p) = p := by
  apply Cone.ext
  funext n x
  exact assemble_fac p x

lemma assemble_cone (f : T ⟶ maps A C) : assemble (cone f) = f := by
  apply (cancel_mono (core (Mapping A C)).ι).mp
  change transpose (glue (cone f)) = _
  suffices h : glue (cone f) = transpose (f ≫ (core _).ι) by rw [h,involution]
  ext n z
  let x := SSet.yonedaEquiv.symm z
  have h : x ≫ glue (cone f) = x ≫ transpose (f ≫ (core _).ι) := by
    rw [glue_fac,← transpose_pre]
    rfl
  have e := congrArg SSet.yonedaEquiv h
  rwa [SSet.yonedaEquiv_comp,SSet.yonedaEquiv_comp,show SSet.yonedaEquiv x = z from
    Equiv.apply_symm_apply _ _] at e

def equiv : (T ⟶ maps A C) ≃ Cone A C T :=
  ⟨cone,fun q => assemble q,fun f => assemble_cone f,fun q => cone_assemble q⟩


lemma equiv_pull (f : T ⟶ maps A C) (i : B ⟶ A) :
    equiv (f ≫ restrictAlong C i) = pull (equiv f) i := by
  apply Cone.ext
  funext n x
  change (f ≫ restrictAlong C i) ≫ restrictAlong C x = f ≫ restrictAlong C (x ≫ i)
  rw [Category.assoc,restrict_comp]

lemma equiv_reparam {U : SSet.{u}} (f : T ⟶ maps A C) (k : U ⟶ T) :
    equiv (k ≫ f) = reparam (equiv f) k := by
  apply Cone.ext
  funext n x
  exact Category.assoc _ _ _

def comparison : maps A C ≅ sections A C :=
  NatIso.ofComponents (fun n => ((SSet.yonedaEquiv (X := maps A C)
    (n := n.unop)).symm.trans equiv).toIso) (by
    intro n m a
    ext x
    change equiv (SSet.yonedaEquiv.symm ((maps A C).map a.unop.op x)) =
      reparam (equiv (SSet.yonedaEquiv.symm x)) (stdSimplex.map a.unop)
    rw [← SSet.yonedaEquiv_symm_naturality_left,equiv_reparam])

def comparisonArrow (C : SSet.{u}) [C.Quasicategory] (i : B ⟶ A) :
    Arrow.mk (restrictAlong C i) ≅ Arrow.mk (restrictionMap C i) :=
  Arrow.isoMk comparison comparison (by
    ext n x
    change equiv (SSet.yonedaEquiv.symm ((restrictAlong C i).app n x)) =
      pull (equiv (SSet.yonedaEquiv.symm x)) i
    erw [← SSet.yonedaEquiv_symm_comp,equiv_pull])

lemma transfer (i : B ⟶ A) (h : Mot.Kan.Trivial (restrictAlong C i)) :
    Mot.Kan.Trivial (restrictionMap C i) := by
  intro X Y j hj
  rw [← HasLiftingProperty.iff_of_arrow_iso_right j (comparisonArrow C i)]
  exact h j hj

theorem segal (C : SSet.{u}) [C.Quasicategory] (n : ℕ) :
    Mot.Kan.Trivial (restrictionMap C (Spine.chain n).ι) :=
  transfer _ (spineTest C n).1

theorem complete (C : SSet.{u}) [C.Quasicategory] :
    Mot.Kan.Trivial (restrictionMap C endpointInclusion) :=
  transfer _ (walkingEndpoint C).1


lemma sectionsKan (A C : SSet.{u}) [C.Quasicategory] : (sections A C).KanComplex := by
  have : (maps A C).KanComplex := coreKan
  apply MotMappingCore.kanOfExtensions
  intro X Y i hi f
  obtain ⟨g,h⟩ := MotMappingCore.extendKan i hi (f ≫ comparison.inv)
  exact ⟨g ≫ comparison.hom,by rw [← Category.assoc,h,Category.assoc,Iso.inv_hom_id,Category.comp_id]⟩

lemma weak (i : B ⟶ A) (h : Mot.Kan.Trivial (restrictionMap C i)) :
    Mot.WeakEquivalence (restrictionMap C i) := by
  have := sectionsKan A C
  have := sectionsKan B C
  exact ((MotKan.equivalence _).mp h).2

theorem tests (C : SSet.{u}) [C.Quasicategory] :
    (∀ n, Mot.WeakEquivalence (restrictionMap C (Spine.chain n).ι)) ∧
    Mot.WeakEquivalence (restrictionMap C endpointInclusion) :=
  ⟨fun n => weak _ (segal C n),weak _ (complete C)⟩

end Weighted
namespace Strict
attribute [local instance] uliftCategory
variable {n k : SimplexCategory}

def gammaPoint (C : SSet.{u}) [C.Quasicategory] : Vertex simplicialSpaces.{u} :=
  Named (realize (gamma.obj C) (fun i => coreKan (C := Mapping (stdSimplex.obj i.unop) C)))

def inc (X : Type u) : disc X ⟶ nerve (Discrete X) where
  app m := ↾fun x => (CategoryTheory.Functor.const (Index m.unop)).obj (Discrete.mk x)
  naturality := by intros; rfl

def proj (X : Type u) : nerve (Discrete X) ⟶ disc X where
  app _ := ↾fun x => (x.obj 0).as
  naturality := by
    intro m l f
    ext x
    exact (Discrete.eq_of_hom (x.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0))))).symm

lemma discKan (X : Type u) : (disc X).KanComplex := by
  have : (nerve (Discrete X)).KanComplex := by
    apply kanOfGood
    intro x
    have e : x = (nerve (Discrete X)).σ 0 ((nerve (Discrete X)).δ 1 x) := by
      refine CategoryTheory.Functor.ext (fun i => ?_) (by intros; exact Subsingleton.elim _ _)
      apply Discrete.ext
      fin_cases i
      · rfl
      exact (Discrete.eq_of_hom (x.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))).symm
    rw [e]
    exact goodConstant _ _
  apply MotMappingCore.kanOfExtensions
  intro A B i hi p
  obtain ⟨q,h⟩ := MotMappingCore.extendKan i hi (p ≫ inc X)
  exact ⟨q ≫ proj X,by rw [← Category.assoc,h]; rfl⟩

def shapeArrow {A B : SSet.{u}} (i : A ⟶ B) : Relations.Arrow simplicialSpaces.{u} :=
  SSet.yonedaEquiv (curry (cylinder (ComposableArrows.mk₁ (weightMap i)) (by
    intro t j
    fin_cases t <;> exact discKan _)))

def relations : Option ℕ → Relations.Arrow simplicialSpaces.{u}
  | none => shapeArrow endpointInclusion
  | some n => shapeArrow (Spine.chain n).ι

lemma endDiagram (F : Fin 2 ⥤ SimplexCategoryᵒᵖ ⥤ SSet.{u})
    (J : Index n ⥤ SimplexCategoryᵒᵖ) (i : Fin 2) :
    ((CategoryTheory.Functor.const (Index n)).obj i).prod' J ⋙ Functor.uncurry.obj F =
      J ⋙ F.obj i := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro a b f
  change (F.map (𝟙 i)).app (J.obj a) ≫ (F.obj i).map (J.map f) =
    eqToHom (Eq.refl _) ≫ (F.obj i).map (J.map f) ≫ eqToHom (Eq.refl _)
  simp

lemma cylinderFace (F : Fin 2 ⥤ SimplexCategoryᵒᵖ ⥤ SSet.{u})
    (h : ∀ i j, ((F.obj i).obj j).KanComplex) (j : Fin 2) :
    simplicialSpaces.δ j (SSet.yonedaEquiv (curry (cylinder F h))) =
      Named (realize (F.obj ((SimplexCategory.δ j).toOrderHom 0)) (h _)) := by
  let t := (SimplexCategory.δ j).toOrderHom 0
  have w : stdSimplex.δ j ≫ curry (cylinder F h) =
      toUnit _ ≫ name (realize (F.obj t) (h t)) := by
    apply uncurry_injective
    rw [uncurry_natural_left,uncurry_curry,uncurry_natural_left,name,uncurry_curry]
    ext m x
    change fromDiagram (n := m.unop)
      (((stdSimplex.objEquiv ((stdSimplex.δ j).app m x.2)).toOrderHom.toFunctor).prod'
        (indices x.1) ⋙ Functor.uncurry.obj F) (fun _ => h _ _) =
      fromDiagram (n := m.unop) (indices x.1 ⋙ F.obj t) (fun _ => h _ _)
    congr 1
    have e : (stdSimplex.objEquiv ((stdSimplex.δ j).app m x.2)).toOrderHom.toFunctor =
        (CategoryTheory.Functor.const (Index m.unop)).obj t := by
      refine CategoryTheory.Functor.ext (fun i => ?_) (by intros; exact Subsingleton.elim _ _)
      exact congrArg (SimplexCategory.δ j).toOrderHom (Fin.eq_zero _)
    rw [e,endDiagram]
  change simplicialSpaces.map (SimplexCategory.δ j).op _ = _
  erw [SSet.yonedaEquiv_naturality,w]
  rfl

def shapePoint (A : SSet.{u}) : Vertex simplicialSpaces.{u} :=
  Named (realize (weight A) (fun _ => discKan _))

theorem source {A B : SSet.{u}} (i : A ⟶ B) :
    simplicialSpaces.δ 1 (shapeArrow i) = shapePoint A :=
  cylinderFace (ComposableArrows.mk₁ (weightMap i)) (by
    intro t j; fin_cases t <;> exact discKan _) 1

theorem target {A B : SSet.{u}} (i : A ⟶ B) :
    simplicialSpaces.δ 0 (shapeArrow i) = shapePoint B :=
  cylinderFace (ComposableArrows.mk₁ (weightMap i)) (by
    intro t j; fin_cases t <;> exact discKan _) 0
end Strict

namespace Coherent
open Weighted
variable {A B C D : SSet.{u}} {m n l : SimplexCategory}

def read (x : (maps A C).obj (op m)) : Family m A C := familyAt x.val

lemma read_inj : Function.Injective (read (A := A) (C := C) (m := m)) := by
  intro x y e
  apply Subtype.ext
  apply SSet.yonedaEquiv.symm.injective
  apply uncurry_injective
  exact (cancel_epi (β_ _ _).hom).mp e

lemma read_nat (x : (maps A C).obj (op m)) (a : l ⟶ m) :
    read ((maps A C).map a.op x) = (stdSimplex.map a ▷ A) ≫ read x := by
  change (β_ _ _).hom ≫ uncurry (SSet.yonedaEquiv.symm ((Mapping A C).map a.op x.val)) = _
  rw [← SSet.yonedaEquiv_symm_naturality_left,uncurry_natural_left]
  rfl

def pack [C.Quasicategory] (f : Family m A C) (h : CoreFamily f) :
    (maps A C).obj (op m) :=
  ⟨SSet.yonedaEquiv (curry ((β_ _ _).hom ≫ f)), by
    apply (coreFamily_iff _).mpr
    unfold familyAt
    erw [Equiv.symm_apply_apply,uncurry_curry,← Category.assoc,SymmetricCategory.symmetry,Category.id_comp]
    exact h⟩

lemma read_pack [C.Quasicategory] (f : Family m A C) (h : CoreFamily f) :
    read (pack f h) = f := by
  unfold read pack familyAt
  dsimp only
  erw [Equiv.symm_apply_apply,uncurry_curry,← Category.assoc,SymmetricCategory.symmetry,Category.id_comp]

lemma mixed (f : Family m B D) (hf : CoreFamily f) (a : ⦋1⦌ ⟶ m) (b : B _⦋1⦌) (hb : Good b) :
    Good (f.app _ (stdSimplex.objEquiv.symm a,b)) := by
  let X := stdSimplex.{u}.obj m
  let y : X _⦋1⦌ := stdSimplex.objEquiv.symm a
  let s : (X ⊗ B) _⦋2⦌ := (X.σ 1 y,B.σ 0 b)
  have eq : (X ⊗ B).δ 1 s = (y,b) :=
    Prod.ext (δ_comp_σ_self_apply 1 y) (δ_comp_σ_succ_apply 0 b)
  change Good (f.app _ (y,b))
  rw [← eq,δ_naturality_apply]
  apply goodComposite
  · rw [← δ_naturality_apply]
    have h : (X ⊗ B).δ 2 s = (y,B.σ 0 (B.δ 1 b)) :=
      Prod.ext (δ_comp_σ_succ_apply 1 y) (δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) b)
    rw [h]
    exact hf a _
  · rw [← δ_naturality_apply]
    let k : B ⟶ X ⊗ B := CartesianMonoidalCategory.lift (SSet.const (X.δ 0 y)) (𝟙 _)
    have h : (X ⊗ B).δ 0 s = k.app _ b := by
      refine Prod.ext ?_ (δ_comp_σ_self_apply 0 b)
      exact (δ_comp_σ_of_le_apply (i := 0) (j := 0) (by decide) y).trans
        (congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => X.map f.op (X.δ 0 y)) (Subsingleton.elim _ _))
    rw [h]
    exact good_map (k ≫ f) hb

def applyFamily [C.Quasicategory] [D.Quasicategory] (i : B ⟶ A)
    (f : Family m C D) (h : CoreFamily f) (x : (maps A C).obj (op m)) :
    (maps B D).obj (op m) :=
  pack (CartesianMonoidalCategory.lift (fst _ _) ((stdSimplex.obj m ◁ i) ≫ read x) ≫ f) (by
    intro a b
    refine mixed f h a ((read x).app _ (stdSimplex.objEquiv.symm a,i.app _ (B.σ 0 b))) ?_
    rw [σ_naturality_apply]
    exact (coreFamily_iff _).mp x.property a _)

lemma apply_nat [C.Quasicategory] [D.Quasicategory] (i : B ⟶ A)
    (f : Family m C D) (h : CoreFamily f) (x : (maps A C).obj (op m)) (a : l ⟶ m) :
    applyFamily i ((stdSimplex.map a ▷ C) ≫ f) (fun e y => h (e ≫ a) y) ((maps A C).map a.op x) =
      (maps B D).map a.op (applyFamily i f h x) := by
  apply read_inj
  rw [read_nat]
  unfold applyFamily
  erw [read_pack (C := D) (m := l),read_pack (C := D) (m := m),read_nat x a]
  ext k y
  rfl

def action [C.Quasicategory] [D.Quasicategory] (i : B ⟶ A)
    (f : Family m C D) (h : CoreFamily f) : Family m (maps A C) (maps B D) where
  app k := ↾fun z => applyFamily i ((stdSimplex.map (stdSimplex.objEquiv z.1) ▷ C) ≫ f)
    (fun e y => h (e ≫ stdSimplex.objEquiv z.1) y) z.2
  naturality := by
    intro k j a
    ext z
    exact apply_nat i ((stdSimplex.map (stdSimplex.objEquiv z.1) ▷ C) ≫ f) (fun e y => h (e ≫ stdSimplex.objEquiv z.1) y) z.2 a.unop

lemma action_nat [C.Quasicategory] [D.Quasicategory] (i : B ⟶ A)
    (f : Family m C D) (h : CoreFamily f) (a : l ⟶ m) :
    action i ((stdSimplex.map a ▷ C) ≫ f) (fun e y => h (e ≫ a) y) =
    (stdSimplex.map a ▷ _) ≫ action i f h := by
  ext k y
  rfl

lemma read_run [C.Quasicategory] [D.Quasicategory] (i : B ⟶ A)
    (f : Family m C D) (h : CoreFamily f) (x : (maps A C).obj (op m)) :
    read (run (action i f h) x) =
      CartesianMonoidalCategory.lift (fst _ _) ((stdSimplex.obj m ◁ i) ≫ read x) ≫ f := by
  change read (applyFamily i ((stdSimplex.map (𝟙 m) ▷ C) ≫ f) (fun e y => h (e ≫ 𝟙 _) y) x) = _
  unfold applyFamily
  erw [read_pack (C := D) (m := m)]
  rw [CategoryTheory.Functor.map_id,id_whiskerRight,Category.id_comp]

variable {a b c : Index n} {s t r : Flag n m}

lemma piece (X : CoherentSimplex Quasicategory.{u} true n)
    (h : Admissible a b s) (α : l ⟶ m) (x : (X.ob a).val.obj (op l)) :
    (X.act a b m s h).app _ (stdSimplex.objEquiv.symm α,x) =
      run (X.act a b l (s ∘ α.toOrderHom) ⟨h.1.comp α.toOrderHom.monotone,fun _ => h.2 _⟩) x := by
  erw [X.natural _ _ _ _ h _ α]
  unfold run
  change _ = (X.act a b m s h).app _ (stdSimplex.objEquiv.symm (𝟙 _ ≫ α),x)
  rw [Category.id_comp]

def component (X : CoherentSimplex Quasicategory.{u} true n)
    (i : B ⟶ A) (h : Admissible a b s) :
    Family m (maps A (X.ob a).val) (maps B (X.ob b).val) :=
  @action A B (X.ob a).val (X.ob b).val m (X.ob a).property (X.ob b).property
    i (X.act a b m s h) (X.inv _ _ _ _ h rfl)

lemma unit (X : CoherentSimplex Quasicategory.{u} true n) (h : Admissible a a s)
    (e : ∀ t, s t = {a}) (x : (maps A (X.ob a).val).obj (op m)) :
    run (component X (𝟙 A) h) x = x := by
  apply read_inj
  unfold component
  have := (X.ob a).property
  erw [read_run]
  ext k y
  change (X.act _ _ _ _ h).app _ (stdSimplex.objEquiv.symm (stdSimplex.objEquiv y.1),
    (read x).app k y) = _
  rw [piece]
  exact X.unit _ _ _ _ (fun j => e _) _

lemma comp (X : CoherentSimplex Quasicategory.{u} true n)
    (i : B ⟶ A) (j : D ⟶ B) (h : Admissible a b s) (g : Admissible b c t)
    (d : Admissible a c r) (e : ∀ q, r q = s q ∪ t q)
    (x : (maps A (X.ob a).val).obj (op m)) :
    run (component X (j ≫ i) d) x =
      run (component X j g) (run (component X i h) x) := by
  have := (X.ob a).property
  have := (X.ob b).property
  have := (X.ob c).property
  apply read_inj
  unfold component
  simp only [read_run]
  ext k y
  let α := stdSimplex.objEquiv y.1
  let z := (read x).app k (y.1,i.app k (j.app k y.2))
  change (X.act _ _ _ _ d).app _ (stdSimplex.objEquiv.symm α,z) =
    (X.act _ _ _ _ g).app _ (stdSimplex.objEquiv.symm α,
      (X.act _ _ _ _ h).app _ (stdSimplex.objEquiv.symm α,z))
  rw [piece,piece,piece]
  exact X.comp _ _ _ _ _ _ _ _ _ _ (fun q => e _) _

def arrow (J : Index n ⥤ SimplexCategoryᵒᵖ) (h : Admissible a b s) :
    stdSimplex.{u}.obj (J.obj b).unop ⟶ stdSimplex.obj (J.obj a).unop :=
  stdSimplex.map (J.map (homOfLE ((h.2 0).2.2 (h.2 0).1).2)).unop

lemma arrow_id (J : Index n ⥤ SimplexCategoryᵒᵖ) (h : Admissible a a s) :
    arrow.{u} J h = 𝟙 _ := by
  change stdSimplex.map (J.map (𝟙 a)).unop = _
  rw [J.map_id,unop_id,CategoryTheory.Functor.map_id]

lemma arrow_comp (J : Index n ⥤ SimplexCategoryᵒᵖ) (h : Admissible a b s)
    (g : Admissible b c t) (d : Admissible a c r) :
    arrow.{u} J d = arrow J g ≫ arrow J h := by
  let i := homOfLE ((h.2 0).2.2 (h.2 0).1).2
  let j := homOfLE ((g.2 0).2.2 (g.2 0).1).2
  change stdSimplex.map (J.map (i ≫ j)).unop = _
  rw [J.map_comp,unop_comp,CategoryTheory.Functor.map_comp]
  rfl

def diagram (J : Index n ⥤ SimplexCategoryᵒᵖ)
    (X : CoherentSimplex Quasicategory.{u} true n) : CoherentSimplex KanComplex false n where
  ob a := ⟨maps (stdSimplex.obj (J.obj a).unop) (X.ob a).val, by
    have := (X.ob a).property
    exact coreKan⟩
  act _ _ _ _ h := component X (arrow J h) h
  inv _ _ _ _ _ e := by contradiction
  natural a b m s h l α k := by
    have := (X.ob a).property
    have := (X.ob b).property
    unfold component
    refine Eq.trans ?_ (action_nat (arrow J h) _ (X.inv _ _ _ _ h rfl) α)
    congr 1
    exact X.natural _ _ _ _ h _ α k
  unit a m s h e x := by
    rw [arrow_id]
    exact unit X h e x
  comp a b c m s t r h g d e x := by
    rw [arrow_comp J h g d]
    exact comp X _ _ h g d e x

lemma diagram_nat (J : Index n ⥤ SimplexCategoryᵒᵖ)
    (X : CoherentSimplex Quasicategory.{u} true n) (α : l ⟶ n) :
    CoherentSimplex.restrict α (diagram J X) =
      diagram (α.toOrderHom.toFunctor ⋙ J) (X.restrict α) := rfl

open Strict
def evaluation : simplexIndex.{u}.op ⊗ Categories.{u} ⟶ Spaces.{u} where
  app k := ↾fun z => diagram (n := k.unop) (indices z.1) z.2
  naturality := by
    intro k j α
    ext z
    change diagram (n := j.unop) (indices (simplexIndex.op.map α.unop.op z.1))
      (CoherentSimplex.restrict α.unop z.2) =
      CoherentSimplex.restrict α.unop (diagram (n := k.unop) (indices z.1) z.2)
    rw [indices_nat]
    rfl

def nerveMap : Categories.{u} ⟶ simplicialSpaces.{u} := curry evaluation

lemma read_pre (i : B ⟶ A) (x : (maps A C).obj (op m)) :
    read ((restrictAlong C i).app _ x) = (stdSimplex.obj m ◁ i) ≫ read x := by
  change (β_ _ _).hom ≫ uncurry (SSet.yonedaEquiv.symm
    (((pre i).app C).app _ x.val)) = _
  erw [← SSet.yonedaEquiv_symm_comp,uncurry_pre_app]
  rfl

lemma action_snd [C.Quasicategory] (i : B ⟶ A)
    (h : CoreFamily (snd (stdSimplex.obj m) C)) :
    action i (snd _ _) h = snd _ _ ≫ restrictAlong C i := by
  ext k z
  apply read_inj
  change read (applyFamily i ((stdSimplex.map (stdSimplex.objEquiv z.1) ▷ C) ≫ snd _ _)
    (fun e y => h (e ≫ stdSimplex.objEquiv z.1) y) z.2) =
    read ((restrictAlong C i).app _ z.2)
  unfold applyFamily
  erw [read_pack (C := C) (m := k.unop)]

def point (C : SSet.{u}) [C.Quasicategory] : Vertex Categories.{u} where
  ob _ := ⟨C,inferInstance⟩
  act _ _ _ _ _ := snd _ _
  inv _ _ _ _ _ _ _ x := goodConstant C x
  natural _ _ _ _ _ _ _ _ := rfl
  unit _ _ _ _ _ _ := rfl
  comp _ _ _ _ _ _ _ _ _ _ _ _ := rfl

lemma flat (x : Vertex Categories.{u}) :
    x = @point (underlying x) (x.ob 0).property := by
  have obs : x.ob = (@point (underlying x) (x.ob 0).property).ob := by
    funext i
    rw [show i = 0 from Subsingleton.elim (α := Fin 1) _ _]
    rfl
  apply CoherentSimplex.ext_act obs
  have aux (F G : Index ⦋0⦌ → InfinityCategory.{u}) (e : F = G)
      (f : ∀ i j m (s : Flag ⦋0⦌ m), Admissible i j s → Family m (F i).val (F j).val)
      (g : ∀ i j m (s : Flag ⦋0⦌ m), Admissible i j s → Family m (G i).val (G j).val)
      (h : ∀ i j m s w, HEq (f i j m s w) (g i j m s w)) : HEq f g := by
    subst G
    apply heq_of_eq
    funext i j m s w
    exact eq_of_heq (h _ _ _ _ _)
  apply aux _ _ obs
  intro i j m s w
  have ji : j = i := Subsingleton.elim (α := Fin 1) _ _
  subst j
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  apply heq_of_eq
  change x.act _ _ _ _ w = snd _ _
  ext k y
  change (x.act _ _ _ _ w).app _ (stdSimplex.objEquiv.symm (stdSimplex.objEquiv y.1),y.2) = _
  refine (piece x w (stdSimplex.objEquiv y.1) y.2).trans ?_
  exact x.unit _ _ _ _ (fun j => MotMappingCore.LongHom.singletonFlag w _) _

lemma point_map (C : SSet.{u}) [C.Quasicategory] :
    nerveMap.app _ (point C) = gammaPoint C := by
  let G := realize (gamma.obj C) (fun i => coreKan (C := Mapping (stdSimplex.obj i.unop) C))
  have w : SSet.const (X := 𝟙_ SSet) (point C) ≫ nerveMap = name G := by
    apply uncurry_injective
    rw [uncurry_natural_left,nerveMap,uncurry_curry,name,uncurry_curry]
    ext k z
    apply CoherentSimplex.ext_act
    · rfl
    apply heq_of_eq
    funext a b m s h
    exact action_snd (C := C) (m := m) (arrow (indices z.1) h)
      (fun _ x => goodConstant C x)
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app w (op ⦋0⦌)) PUnit.unit
  change nerveMap.app _ (Categories.map _ (point C)) = _ at e
  rw [show (⦋0⦌.const ⦋0⦌ 0) = 𝟙 _ from Subsingleton.elim _ _,op_id,Categories.map_id] at e
  exact e

lemma vertex (x : Vertex Categories.{u}) :
    nerveMap.app _ x = @gammaPoint (underlying x) (x.ob 0).property := by
  exact (congrArg (fun v => nerveMap.app _ v) (flat x)).trans
    (@point_map _ (x.ob 0).property)
end Coherent

namespace Tests
open MotMappingCore Mot.MappingCore MotMappingCore.Pointwise.Comparison
variable {C T : SSet.{u}}

lemma namedEnd (a : Relations.Arrow C) (i : Fin 2) :
    SSet.const (X := T) (Named (SSet.yonedaEquiv.symm a)) ≫ evalAt C 1 i.rev =
      SSet.const (C.δ i a) := by
  rw [← end_uncurry,constName,uncurry_natural_left,name,uncurry_curry]
  ext m z
  change C.map (m.unop.const ⦋1⦌ i.rev).op a =
    C.map (m.unop.const ⦋0⦌ 0).op (C.map (SimplexCategory.δ i).op a)
  rw [← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp]
  fin_cases i <;> rfl

lemma endpoints (x y : Vertex C) :
    forgetEndpoints x y ≫ src C = SSet.const x ∧
    forgetEndpoints x y ≫ tgt C = SSet.const y := by
  have h := condition (f := SSet.const (X := 𝟙_ SSet) x) (g := SSet.const y) (𝟙 _)
  rw [end_uncurry,end_uncurry] at h
  exact ⟨h.1.trans (SSet.comp_const _ _),h.2.trans (SSet.comp_const _ _)⟩

lemma restriction [C.Quasicategory] (a : Relations.Arrow C) (z : Vertex C) :
    ∃ p, Relations.Restriction a z p := by
  let b := SSet.const (X := mappingSpace (C.δ 0 a) z) (Named (SSet.yonedaEquiv.symm a))
  obtain ⟨t,e,g⟩ := compose b (forgetEndpoints (C.δ 0 a) z)
    ((namedEnd a 0).trans (endpoints _ _).1.symm)
  obtain ⟨s,d,_⟩ := faceEnds t
  rw [e] at s
  rw [g,(endpoints _ _).2] at d
  have q : toUnit _ ≫ ends (SSet.const (X := 𝟙_ SSet) (C.δ 1 a)) (SSet.const z) =
      (t ≫ edgeRestriction C 1) ≫ ends (src C) (tgt C) := by
    apply end_condition.mpr
    rw [end_uncurry,end_uncurry,SSet.comp_const,SSet.comp_const]
    exact ⟨s.trans (namedEnd a 1),d⟩
  exact ⟨pairOver _ _ q,t,e,g,rfl⟩

theorem presheafQuasi : simplicialSpaces.{u}.Quasicategory := by
  have : Spaces.{u}.Quasicategory := MotMappingCore.spaces.1
  exact MotMappingCore.exponentials.2 _ _

open Strict Coherent

def pull (a : Relations.Arrow simplicialSpaces.{u}) (z : Vertex simplicialSpaces.{u}) :
    mappingSpace (simplicialSpaces.δ 0 a) z ⟶ mappingSpace (simplicialSpaces.δ 1 a) z :=
  @Exists.choose _ _ (@restriction _ presheafQuasi a z)

lemma pull_spec (a : Relations.Arrow simplicialSpaces.{u}) (z : Vertex simplicialSpaces.{u}) :
    Relations.Restriction a z (pull a z) :=
  (@restriction _ presheafQuasi a z).choose_spec

theorem local_of_pull (C : SSet.{u}) [C.Quasicategory]
    (spines : ∀ n, Mot.WeakEquivalence (pull (shapeArrow (Spine.chain n).ι) (gammaPoint C)))
    (walk : Mot.WeakEquivalence (pull (shapeArrow endpointInclusion) (gammaPoint C))) :
    Relations.Local (Set.range relations) (gammaPoint C) := by
  rintro _ ⟨n,rfl⟩
  refine ⟨_,pull_spec _ _,?_⟩
  cases n with
  | none => exact walk
  | some n => exact spines n

theorem factor_iff {D : SSet.{u+1}} (i : D ⟶ simplicialSpaces.{u})
    (hi : Relations.LocalImage (Set.range relations) i) :
    (∃! e : Categories.{u} ⟶ D, e ≫ i = nerveMap) ↔
      ∀ (C : SSet.{u}) [C.Quasicategory],
        Relations.Local (Set.range relations) (gammaPoint C) := by
  constructor
  · rintro ⟨e,he,_⟩ C h
    rw [← point_map,← he]
    exact hi.1 _
  · intro h
    apply hi.2
    intro x
    rw [vertex]
    exact @h _ (x.ob 0).property

end Tests

namespace LocalModel
open Strict Coherent
variable {P D E : SSet.{u}} {S : Set (Relations.Arrow P)}
    {i : D ⟶ P} {j : E ⟶ P}

lemma cancel (hi : Relations.LocalImage S i) {T : SSet.{u}} (f g : T ⟶ D)
    (e : f ≫ i = g ≫ i) : f = g :=
  (hi.2 T (g ≫ i) (fun _ => hi.1 _)).unique e rfl

def uniqueIso (hi : Relations.LocalImage S i) (hj : Relations.LocalImage S j) : D ≅ E where
  hom := (hj.2 D i hi.1).choose
  inv := (hi.2 E j hj.1).choose
  hom_inv_id := by
    apply cancel hi
    rw [Category.assoc,(hi.2 E j hj.1).choose_spec.1,(hj.2 D i hi.1).choose_spec.1,Category.id_comp]
  inv_hom_id := by
    apply cancel hj
    rw [Category.assoc,(hj.2 D i hi.1).choose_spec.1,(hi.2 E j hj.1).choose_spec.1,Category.id_comp]

def full (S : Set (Relations.Arrow P)) : P.Subcomplex where
  obj n := {x | ∀ a : ⦋0⦌ ⟶ n.unop, Relations.Local S (P.map a.op x)}
  map := by
    intro n m f x hx a
    rw [← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp]
    exact hx (a ≫ f.unop)

lemma image (S : Set (Relations.Arrow P)) : Relations.LocalImage S (full S).ι := by
  constructor
  · intro x
    have h := x.property (𝟙 _)
    rw [op_id,P.map_id] at h
    exact h
  · intro T f h
    let g : T ⟶ (full S).toSSet :=
      { app := fun n => ↾fun x => ⟨f.app n x,by
          intro a
          rw [← NatTrans.naturality_apply]
          exact h _⟩
        naturality := by
          intro n m a
          ext x
          apply Subtype.ext
          change f.app m (T.map a x) = P.map a (f.app n x)
          exact NatTrans.naturality_apply f a x }
    exact ⟨g,rfl,fun _ e => (cancel_mono (full S).ι).mp e⟩

lemma quasi [P.Quasicategory] (S : Set (Relations.Arrow P)) : (full S).toSSet.Quasicategory where
  hornFilling' n i H hi hl := by
    obtain ⟨f,w⟩ := Quasicategory.hornFilling hi hl (H ≫ (full S).ι)
    have loc (x : Vertex Δ[n+2]) : Relations.Local S (f.app _ x) := by
      let y : Vertex (Λ[n+2,i] : SSet.{u}) := ⟨x,by rw [horn_obj_zero]; trivial⟩
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app w _) y
      change (full S).ι.app _ (H.app _ y) = f.app _ x at h
      rw [← h]
      exact (image S).1 _
    obtain ⟨g,hg,_⟩ := (image S).2 _ f loc
    refine ⟨g,(cancel_mono (full S).ι).mp ?_⟩
    rw [Category.assoc,hg,w]

variable {U V W Z : SSet.{u}}
lemma postEq (f : U ⟶ V) (p : V ⟶ W) :
    ((ihom U).map p).app _ (Named f) = Named (f ≫ p) := by
  have w : name f ≫ (ihom U).map p = name (f ≫ p) := by
    apply uncurry_injective
    rw [uncurry_natural_right,name,name,uncurry_curry,uncurry_curry,Category.assoc]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app w _) PUnit.unit

lemma preEq (f : U ⟶ V) (p : V ⟶ W) :
    ((pre f).app W).app _ (Named p) = Named (f ≫ p) := by
  have w : name p ≫ (pre f).app W = name (f ≫ p) := by
    rw [name,curry_pre_app]
    rfl
  exact ConcreteCategory.congr_hom (NatTrans.congr_app w _) PUnit.unit

lemma carry {x y : Vertex U} (p : U ⟶ V) (h : Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y)) :
    Nonempty (HomotopyCategory.mk (p.app _ x) ≅ HomotopyCategory.mk (p.app _ y)) :=
  ⟨(mapHomotopyCategory p).mapIso h.some⟩

lemma postRel (p : V ⟶ W) {f g : U ⟶ V} (h : NaturallyEquivalent f g) :
    NaturallyEquivalent (f ≫ p) (g ≫ p) := by
  unfold NaturallyEquivalent
  rw [← postEq,← postEq]
  exact carry ((ihom U).map p) h

lemma preRel (p : Z ⟶ U) {f g : U ⟶ V} (h : NaturallyEquivalent f g) :
    NaturallyEquivalent (p ≫ f) (p ≫ g) := by
  unfold NaturallyEquivalent
  rw [← preEq,← preEq]
  exact carry ((pre p).app V) h

theorem transport (F : U ⟶ D) (h : CategoricalEquivalence F) (k : D ≅ E) :
    CategoricalEquivalence (F ≫ k.hom) := by
  obtain ⟨G,hG,hF⟩ := h
  refine ⟨k.inv ≫ G,by simpa using hG,?_⟩
  simpa using postRel k.hom (preRel k.inv hF)

abbrev model := (full (Set.range relations.{u})).toSSet

theorem modelQuasi : model.{u}.Quasicategory := by
  have := Tests.presheafQuasi.{u}
  exact quasi _

end LocalModel

namespace Bridge
open Weighted Strict
variable {A B C D : SSet.{u}}

lemma liftTrivial (p : A ⟶ B) (hp : Mot.Kan.Trivial p) :
    Mot.Kan.Trivial (SSet.uliftFunctor.{u+1,u}.map p) := by
  apply (MotKan.boundary _).mp
  intro n
  constructor
  intro a b sq
  let a' : (∂Δ[n] : SSet.{u}) ⟶ A :=
    { app m := ↾fun z => (a.app m ⟨⟨z.val.down⟩,z.property⟩).down
      naturality := by
        intro m l f
        ext z
        exact congrArg ULift.down (NatTrans.naturality_apply a f ⟨⟨z.val.down⟩,z.property⟩) }
  let b' : Δ[n] ⟶ B :=
    { app m := ↾fun z => (b.app m ⟨z.down⟩).down
      naturality := by
        intro m l f
        ext z
        exact congrArg ULift.down (NatTrans.naturality_apply b f ⟨z.down⟩) }
  have q : CommSq a' (∂Δ[n]).ι p b' := by
    constructor
    ext m z
    exact congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w m)
      ⟨⟨z.val.down⟩,z.property⟩)
  have := (MotKan.boundary p).mpr hp n
  let r : Δ[n] ⟶ SSet.uliftFunctor.{u+1,u}.obj A :=
    { app m := ↾fun z => ⟨q.lift.app m ⟨z.down⟩⟩
      naturality := by
        intro m l f
        ext z
        exact congrArg ULift.up (NatTrans.naturality_apply q.lift f ⟨z.down⟩) }
  refine ⟨⟨r,?_,?_⟩⟩
  · ext m z
    exact congrArg ULift.up (ConcreteCategory.congr_hom (NatTrans.congr_app q.fac_left m)
      ⟨⟨z.val.down⟩,z.property⟩)
  · ext m z
    exact congrArg ULift.up (ConcreteCategory.congr_hom (NatTrans.congr_app q.fac_right m) ⟨z.down⟩)

lemma square [A.KanComplex] [B.KanComplex] [C.KanComplex] [D.KanComplex]
    (p : A ⟶ B) (q : C ⟶ D) (f : A ⟶ C) (g : B ⟶ D)
    (hf : Mot.WeakEquivalence f) (hg : Mot.WeakEquivalence g)
    (e : p ≫ g = f ≫ q) (hq : Mot.Kan.Trivial q) : Mot.WeakEquivalence p := by
  have h := ((MotKan.weakIso f).mp hf).comp (MotKan.trivialIso q hq)
  rw [← e] at h
  have k := (MotKan.weakIso g).mp hg
  apply (MotKan.weakIso p).mpr
  constructor
  · have t := h.1
    rwa [MotKan.compZero,Function.Bijective.of_comp_iff' k.1] at t
  · intro n x
    have t := h.2 n x
    rwa [MotKan.groupComp,Function.Bijective.of_comp_iff' (k.2 _ _)] at t

/-- Compatibility with a triangle in the coherent presheaf category.
The comparison maps go from coherent mapping spaces to strict sections. -/
def Compatible (C : SSet.{u}) [C.Quasicategory] (i : A ⟶ B) : Prop :=
  let a := shapeArrow i
  let z := gammaPoint C
  ∃ (p : mappingSpace (simplicialSpaces.δ 0 a) z ⟶ mappingSpace (simplicialSpaces.δ 1 a) z)
    (f : mappingSpace (simplicialSpaces.δ 0 a) z ⟶ SSet.uliftFunctor.{u+1,u}.obj (sections B C))
    (g : mappingSpace (simplicialSpaces.δ 1 a) z ⟶ SSet.uliftFunctor.{u+1,u}.obj (sections A C)),
    Relations.Restriction a z p ∧ Mot.WeakEquivalence f ∧ Mot.WeakEquivalence g ∧
    p ≫ g = f ≫ SSet.uliftFunctor.map (restrictionMap C i)

lemma orthogonal [C.Quasicategory] (i : A ⟶ B) (h : Compatible C i)
    (ht : Mot.Kan.Trivial (restrictionMap C i)) :
    Relations.Orthogonal (shapeArrow i) (gammaPoint C) := by
  obtain ⟨p,f,g,hp,hf,hg,e⟩ := h
  have := Tests.presheafQuasi.{u}
  have := mappingKan (simplicialSpaces.δ 0 (shapeArrow i)) (gammaPoint C)
  have := mappingKan (simplicialSpaces.δ 1 (shapeArrow i)) (gammaPoint C)
  have := sectionsKan A C
  have := sectionsKan B C
  have := MotMappingEnriched.liftKan (sections A C)
  have := MotMappingEnriched.liftKan (sections B C)
  exact ⟨p,hp,square p _ f g hf hg e (liftTrivial _ ht)⟩

theorem factor
    (sp : ∀ (X : SSet.{u}) [X.Quasicategory] (n : ℕ), Compatible X (Spine.chain n).ι)
    (ep : ∀ (X : SSet.{u}) [X.Quasicategory], Compatible X endpointInclusion) :
    ∃! F : Categories.{u} ⟶ LocalModel.model.{u},
      F ≫ (LocalModel.full (Set.range relations)).ι = Coherent.nerveMap := by
  apply (Tests.factor_iff _ (LocalModel.image _)).mpr
  intro X h a ha
  obtain ⟨n,rfl⟩ := ha
  cases n with
  | none => exact orthogonal _ (ep X) (Weighted.complete X)
  | some n => exact orthogonal _ (sp X n) (Weighted.segal X n)

end Bridge

namespace Hom
open MotMappingCore Mot.MappingCore
variable {P D T : SSet.{u}} {x y : Vertex D}

def panel (f : T ⟶ mappingSpace x y) : Δ[1] ⊗ T ⟶ D :=
  uncurry (f ≫ forgetEndpoints x y)

lemma sides (f : T ⟶ mappingSpace x y) :
    atEnd 0 T ≫ panel f = SSet.const x ∧ atEnd 1 T ≫ panel f = SSet.const y := by
  have h := condition f
  exact ⟨h.1.trans (SSet.comp_const _ _),h.2.trans (SSet.comp_const _ _)⟩

lemma ext {f g : T ⟶ mappingSpace x y} (h : panel f = panel g) : f = g := by
  apply over_ext
  · apply SemiCartesianMonoidalCategory.toUnit_unique
  exact uncurry_injective h

def wrap (p : Δ[1] ⊗ T ⟶ D) (a : atEnd 0 T ≫ p = SSet.const x)
    (b : atEnd 1 T ≫ p = SSet.const y) : T ⟶ mappingSpace x y :=
  makePath (toUnit T) p ⟨a.trans (SSet.comp_const _ _).symm,b.trans (SSet.comp_const _ _).symm⟩

lemma unwrap (p : Δ[1] ⊗ T ⟶ D) (a : atEnd 0 T ≫ p = SSet.const x)
    (b : atEnd 1 T ≫ p = SSet.const y) : panel (wrap p a b) = p := uncurry_curry p

lemma panel_pre {U : SSet.{u}} (f : T ⟶ mappingSpace x y) (k : U ⟶ T) :
    panel (k ≫ f) = (Δ[1] ◁ k) ≫ panel f := by
  rw [panel,Category.assoc,uncurry_natural_left,panel]

def post (i : D ⟶ P) (x y : Vertex D) :
    mappingSpace x y ⟶ mappingSpace (i.app _ x) (i.app _ y) :=
  wrap (panel (𝟙 (mappingSpace x y)) ≫ i)
    (by rw [← Category.assoc,(sides _).1,SSet.const_comp])
    (by rw [← Category.assoc,(sides _).2,SSet.const_comp])

lemma post_panel (i : D ⟶ P) (f : T ⟶ mappingSpace x y) :
    panel (f ≫ post i x y) = panel f ≫ i := by
  rw [panel_pre,post,unwrap,← Category.assoc,← panel_pre,Category.comp_id]

lemma iso {i : D ⟶ P} {S : Set (Relations.Arrow P)} (hi : Relations.LocalImage S i)
    (x y : Vertex D) : IsIso (post i x y) := by
  let U := mappingSpace (i.app _ x) (i.app _ y)
  let p := panel (𝟙 U)
  have loc (z : Vertex (Δ[1] ⊗ U)) : Relations.Local S (p.app _ z) := by
    obtain ⟨a,b⟩ := z
    let j := (stdSimplex.objEquiv a).toOrderHom 0
    have e : a = ((atEnd j U).app _ b).1 := by
      apply stdSimplex.ext
      intro k
      rw [Fin.eq_zero k]
      rfl
    have w : (a,b) = (atEnd j U).app _ b := Prod.ext e rfl
    rw [w]
    change Relations.Local S (((atEnd j U) ≫ panel (𝟙 U)).app _ b)
    have l (v : Vertex D) : Relations.Local S ((SSet.const (X := U) (i.app _ v)).app _ b) := by
      rw [← SSet.const_comp]
      exact hi.1 _
    have h := sides (𝟙 U)
    rcases (show j = 0 ∨ j = 1 from (by decide : ∀ z : Fin 2, z = 0 ∨ z = 1) j) with hj|hj
    · rw [hj,h.1]; exact l _
    · rw [hj,h.2]; exact l _
  obtain ⟨q,hq,_⟩ := hi.2 _ p loc
  have h := sides (𝟙 U)
  let g : U ⟶ mappingSpace x y := wrap q
    (LocalModel.cancel hi _ _ (by rw [Category.assoc,hq,SSet.const_comp]; exact h.1))
    (LocalModel.cancel hi _ _ (by rw [Category.assoc,hq,SSet.const_comp]; exact h.2))
  have e : panel g = q := unwrap _ _ _
  refine ⟨⟨g,?_,?_⟩⟩
  · apply ext
    apply LocalModel.cancel hi
    rw [panel_pre,e,Category.assoc,hq]
    unfold p
    rw [← panel_pre,Category.comp_id,← Category.id_comp (post i x y),post_panel]
  · apply ext
    rw [post_panel,e]
    exact hq

theorem kan (x y : Vertex Categories.{u}) :
    (mappingSpace x y).KanComplex ∧
      (mappingSpace (Coherent.nerveMap.app _ x) (Coherent.nerveMap.app _ y)).KanComplex := by
  have := MotCategoriesQuasi.quasi.{u}
  have := Tests.presheafQuasi.{u}
  exact ⟨mappingKan _ _,mappingKan _ _⟩

end Hom

/-! A strict family gives a coherent transformation. A crossing flag
samples the parameter at its last lower vertex. For a restriction
triangle the two lower levels form the strict shape arrow. -/
namespace Param
open MotMappingEnriched (ordered lastLower last_spec last_image last_union)
open Weighted Strict
variable {n m l : SimplexCategory} {a b c : Index n} {s t r : Flag n m}

structure Change (n : SimplexCategory) where
  F : Index n ⥤ SSet.{u}
  G : Index n ⥤ SSet.{u}
  left : ∀ i, (F.obj i).KanComplex
  right : ∀ i, (G.obj i).KanComplex
  z : ∀ i, Family n (F.obj i) (G.obj i)
  nat : ∀ i j (f : i ⟶ j), (stdSimplex.obj n ◁ F.map f) ≫ z j = z i ≫ G.map f

namespace Change
variable (Z : Change.{u} n) (p : n ⟶ ⦋1⦌)

def side (i : Index n) : Fin 2 → Space.{u}
  | 0 => ⟨Z.F.obj i,Z.left i⟩
  | 1 => ⟨Z.G.obj i,Z.right i⟩

abbrev Cross {n : SimplexCategory} (i j : Fin 2) (m : SimplexCategory) := i = 0 → j = 1 → (m ⟶ n)

def select (f : a ⟶ b) (i j : Fin 2) (h : i ≤ j) (w : Cross (n := n) i j m) :
    Family m (Z.side a i).val (Z.side b j).val :=
  match i,j with
  | 0,0 => snd _ _ ≫ Z.F.map f
  | 0,1 => (stdSimplex.map (w rfl rfl) ▷ _) ≫ Z.z a ≫ Z.G.map f
  | 1,0 => False.elim (by revert h; decide)
  | 1,1 => snd _ _ ≫ Z.G.map f

lemma select_unit (i : Fin 2) (d : i ≤ i) (w : Cross (n := n) i i m) :
    ∀ x, run (Z.select (𝟙 a) i i d w) x = x := by
  fin_cases i <;> intro x
  · change (Z.F.map (𝟙 a)).app _ x = x
    rw [Z.F.map_id]; rfl
  · change (Z.G.map (𝟙 a)).app _ x = x
    rw [Z.G.map_id]; rfl

lemma select_nat (f : a ⟶ b) {i j : Fin 2} (d : i ≤ j)
    (w : Cross (n := n) i j m) (v : Cross (n := n) i j l) (α : l ⟶ m)
    (e : ∀ h k, v h k = α ≫ w h k) :
    Z.select f i j d v = (stdSimplex.map α ▷ _) ≫ Z.select f i j d w := by
  fin_cases i <;> fin_cases j <;> try first | rfl | contradiction
  change (stdSimplex.map (v rfl rfl) ▷ _) ≫ Z.z a ≫ Z.G.map f = _
  rw [e,CategoryTheory.Functor.map_comp,comp_whiskerRight,Category.assoc]
  rfl

lemma select_comp (f : a ⟶ b) (g : b ⟶ c) {i j k : Fin 2}
    (h : i ≤ j) (q : j ≤ k) (d : i ≤ k)
    (v : Cross (n := n) i j m) (w : Cross (n := n) j k m) (u : Cross (n := n) i k m)
    (e : ∀ e l r, u e r = v e l) (o : ∀ e l r, u e r = w l r) :
    ∀ x, run (Z.select (f ≫ g) i k d u) x =
      run (Z.select g j k q w) (run (Z.select f i j h v) x) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> intro x <;> try contradiction
  · change (Z.F.map (f ≫ g)).app _ x = _
    rw [Z.F.map_comp]; rfl
  · change (Z.G.map (f ≫ g)).app _ ((Z.z a).app _ (stdSimplex.objEquiv.symm (𝟙 m ≫ u rfl rfl),x)) = _
    rw [o rfl rfl rfl,Z.G.map_comp]
    exact congrArg (fun z => (Z.G.map g).app _ z)
      (congrArg (fun p : Family n (Z.F.obj a) (Z.G.obj b) => p.app (op m)
        (stdSimplex.objEquiv.symm (𝟙 m ≫ w rfl rfl),x)) (Z.nat _ _ f).symm)
  · change (Z.G.map (f ≫ g)).app _ ((Z.z a).app _ (stdSimplex.objEquiv.symm (𝟙 m ≫ u rfl rfl),x)) = _
    rw [e rfl rfl rfl,Z.G.map_comp]
    rfl
  · change (Z.G.map (f ≫ g)).app _ x = _
    rw [Z.G.map_comp]; rfl

def arrow (h : Admissible a b s) : a ⟶ b := homOfLE ((h.2 0).2.2 (h.2 0).1).2

def diagram : CoherentSimplex KanComplex.{u} false n where
  ob i := Z.side i (p.toOrderHom i)
  act _ _ _ _ h := Z.select (arrow h) _ _ (ordered p h) (fun e _ => lastLower p h e)
  inv _ _ _ _ _ e := by contradiction
  natural i j m s h l α k := by
    apply select_nat
    intro e v
    ext t : 3
    exact (last_spec p k e t).unique (last_spec p h e _)
  unit i m s h _ := Z.select_unit _ _ _
  comp i j k m s t r h g d u := by
    apply Z.select_comp (arrow h) (arrow g)
    · intro e v _
      exact (last_union p h g d u e).2 v
    · intro e v _
      exact (last_union p h g d u e).1 v

def reindex (α : l ⟶ n) : Change.{u} l where
  F := α.toOrderHom.toFunctor ⋙ Z.F
  G := α.toOrderHom.toFunctor ⋙ Z.G
  left _ := Z.left _
  right _ := Z.right _
  z i := (stdSimplex.map α ▷ _) ≫ Z.z (α.toOrderHom i)
  nat i j f := by
    rw [← Category.assoc,whisker_exchange,Category.assoc]
    change _ ≫ (stdSimplex.obj n ◁ Z.F.map (α.toOrderHom.toFunctor.map f)) ≫ Z.z _ = _
    rw [Z.nat,Category.assoc]
    rfl

lemma restrict (α : l ⟶ n) : CoherentSimplex.restrict α (Z.diagram p) =
    (Z.reindex α).diagram (α ≫ p) := by
  apply CoherentSimplex.ext_act
  · rfl
  apply heq_of_eq
  funext i j m s h
  let f := arrow (admissible_image α h)
  have aux {u v : Fin 2} (d : u ≤ v) (w : Cross (n := l) u v m) :
      Z.select f u v d (fun e r => w e r ≫ α) = (Z.reindex α).select (arrow h) u v d w := by
    fin_cases u <;> fin_cases v <;> rfl
  change Z.select f _ _ (ordered (α ≫ p) h)
    (fun e _ => lastLower p (admissible_image α h) e) = _
  simp_rw [last_image p α h]
  exact aux _ _

lemma zero : Z.diagram (n.const ⦋1⦌ 0) = fromDiagram Z.F Z.left := rfl
lemma one : Z.diagram (n.const ⦋1⦌ 1) = fromDiagram Z.G Z.right := rfl
end Change

variable {A B C : SSet.{u}}
def slot (z : Cone B C (stdSimplex.obj n)) (j : SimplexCategoryᵒᵖ) :
    Family n ((weight B).obj j) ((gamma.obj C).obj j) where
  app k := ↾fun x => (z.component (n := j.unop) (SSet.yonedaEquiv.symm x.2)).app k x.1
  naturality := by
    intro k l f
    ext x
    exact NatTrans.naturality_apply (z.component (n := j.unop) (SSet.yonedaEquiv.symm x.2)) f x.1

lemma slot_nat (z : Cone B C (stdSimplex.obj n)) {j k : SimplexCategoryᵒᵖ} (f : j ⟶ k) :
    (stdSimplex.obj n ◁ (weight B).map f) ≫ slot z k = slot z j ≫ (gamma.obj C).map f := by
  ext r x
  change (z.component (SSet.yonedaEquiv.symm (B.map f.unop.op x.2))).app r x.1 =
    (z.component (SSet.yonedaEquiv.symm x.2) ≫ (gamma.obj C).map f).app r x.1
  erw [← SSet.yonedaEquiv_symm_naturality_left,z.natural]
  rfl

lemma slot_pull (z : Cone B C (stdSimplex.obj n)) (i : A ⟶ B) (j : SimplexCategoryᵒᵖ) :
    slot (pull z i) j = (stdSimplex.obj n ◁ (weightMap i).app j) ≫ slot z j := by
  ext r x
  change (z.component ((SSet.yonedaEquiv (X := A) (n := j.unop)).symm x.2 ≫ i)).app r x.1 =
    (z.component (SSet.yonedaEquiv.symm (i.app j x.2))).app r x.1
  erw [← SSet.yonedaEquiv_symm_comp]

variable [C.Quasicategory]

def display (J : Index n ⥤ SimplexCategoryᵒᵖ)
    (L : Index n ⥤ SSet.{u}) (h : ∀ i, (L.obj i).KanComplex)
    (τ : L ⟶ J ⋙ weight B) (z : Cone B C (stdSimplex.obj n)) : Change.{u} n where
  F := L
  G := J ⋙ gamma.obj C
  left := h
  right i := coreKan (C := Mapping (stdSimplex.obj (J.obj i).unop) C)
  z i := (stdSimplex.obj n ◁ τ.app i) ≫ slot z (J.obj i)
  nat i j f := by
    rw [← Category.assoc,← MonoidalCategory.whiskerLeft_comp,τ.naturality,
      MonoidalCategory.whiskerLeft_comp,Category.assoc,Category.assoc]
    exact congrArg ((stdSimplex.obj n ◁ τ.app i) ≫ ·) (slot_nat z (J.map f))

lemma display_nat (J : Index n ⥤ SimplexCategoryᵒᵖ)
    (L : Index n ⥤ SSet.{u}) (h : ∀ i, (L.obj i).KanComplex)
    (τ : L ⟶ J ⋙ weight B) (z : Cone B C (stdSimplex.obj n)) (α : l ⟶ n) :
    (display J L h τ z).reindex α =
      display (α.toOrderHom.toFunctor ⋙ J) (α.toOrderHom.toFunctor ⋙ L)
        (fun _ => h _) (Functor.whiskerLeft α.toOrderHom.toFunctor τ)
          (reparam z (stdSimplex.map α)) := rfl

abbrev up (B C : SSet.{u}) := SSet.uliftFunctor.{u+1,u}.obj (sections B C)

def basic (J : Index n ⥤ SimplexCategoryᵒᵖ) (z : Cone B C (stdSimplex.obj n)) :
    Change.{u} n := display J (J ⋙ weight B) (fun _ => discKan _) (𝟙 _) z

def panel (B C : SSet.{u}) [C.Quasicategory] :
    simplexIndex.{u}.op ⊗ (Δ[1] ⊗ up B C) ⟶ Spaces.{u} where
  app k := ↾fun x => (basic (n := k.unop) (C := C) (B := B) (indices x.1) x.2.2.down).diagram
    (stdSimplex.objEquiv x.2.1)
  naturality := by
    intro k j f
    ext x
    change (basic (n := j.unop) (indices (simplexIndex.op.map f.unop.op x.1))
      (reparam (C := C) (A := B) x.2.2.down (stdSimplex.map f.unop))).diagram
      (f.unop ≫ stdSimplex.objEquiv x.2.1) =
      CoherentSimplex.restrict f.unop ((basic (n := k.unop) (C := C) (B := B)
        (indices x.1) x.2.2.down).diagram (stdSimplex.objEquiv x.2.1))
    rw [indices_nat,Change.restrict]
    rfl

open MotMappingCore Mot.MappingCore

lemma panel_zero (B C : SSet.{u}) [C.Quasicategory] :
    atEnd 0 (up B C) ≫ curry (panel B C) = SSet.const (shapePoint B) := by
  unfold shapePoint
  rw [constName]
  apply uncurry_injective
  rw [uncurry_natural_left,uncurry_natural_left,name,uncurry_curry,uncurry_curry]
  rfl

lemma panel_one (B C : SSet.{u}) [C.Quasicategory] :
    atEnd 1 (up B C) ≫ curry (panel B C) = SSet.const (gammaPoint C) := by
  unfold gammaPoint
  rw [constName]
  apply uncurry_injective
  rw [uncurry_natural_left,uncurry_natural_left,name,uncurry_curry,uncurry_curry]
  rfl

def into (B C : SSet.{u}) [C.Quasicategory] :
    up B C ⟶ mappingSpace (shapePoint B) (gammaPoint C) :=
  Hom.wrap (curry (panel B C)) (panel_zero B C) (panel_one B C)

lemma into_eq (B C : SSet.{u}) [C.Quasicategory] :
    Hom.panel (into B C) = curry (panel B C) := Hom.unwrap _ _ _

def before (i : A ⟶ B) := ComposableArrows.mk₁ (weightMap i)

def legs (i : A ⟶ B) (q : n ⟶ ⦋1⦌) (J : Index n ⥤ SimplexCategoryᵒᵖ) :
    Index n ⥤ SSet.{u} :=
  q.toOrderHom.toFunctor.prod' J ⋙ Functor.uncurry.obj (before i)

def toLast (i : A ⟶ B) (q : n ⟶ ⦋1⦌) (J : Index n ⥤ SimplexCategoryᵒᵖ) :
    legs i q J ⟶ J ⋙ weight B where
  app j := ((before i).map (homOfLE (Fin.le_last (q.toOrderHom j)))).app (J.obj j)
  naturality := by
    intro j k f
    let v := q.toOrderHom.toFunctor.map f
    let w := homOfLE (Fin.le_last (q.toOrderHom k))
    change ((before i).map v).app (J.obj j) ≫ ((before i).obj _).map (J.map f) ≫
      ((before i).map w).app (J.obj k) =
      ((before i).map (v ≫ w)).app (J.obj j) ≫ ((before i).obj _).map (J.map f)
    rw [NatTrans.naturality,(before i).map_comp,NatTrans.comp_app,Category.assoc]

def two (i : A ⟶ B) (q : n ⟶ ⦋1⦌) (J : Index n ⥤ SimplexCategoryᵒᵖ)
    (z : Cone B C (stdSimplex.obj n)) : Change.{u} n :=
  display J (legs i q J) (by
    intro j
    change (((before i).obj (q.toOrderHom j)).obj (J.obj j)).KanComplex
    generalize q.toOrderHom j = t
    fin_cases t <;> exact discKan _) (toLast i q J) z

def triangle (i : A ⟶ B) (C : SSet.{u}) [C.Quasicategory] :
    simplexIndex.{u}.op ⊗ (Δ[2] ⊗ up B C) ⟶ Spaces.{u} where
  app k := ↾fun x =>
    (two (n := k.unop) (C := C) i (stdSimplex.objEquiv x.2.1 ≫ SimplexCategory.σ 1)
      (indices x.1) x.2.2.down).diagram (stdSimplex.objEquiv x.2.1 ≫ SimplexCategory.σ 0)
  naturality := by
    intro k j f
    ext x
    let q := stdSimplex.objEquiv x.2.1 ≫ SimplexCategory.σ 1
    let p := stdSimplex.objEquiv x.2.1 ≫ SimplexCategory.σ 0
    change (two (n := j.unop) i (f.unop ≫ q) (indices (simplexIndex.op.map f.unop.op x.1))
      (reparam (C := C) (A := B) x.2.2.down (stdSimplex.map f.unop))).diagram
      (f.unop ≫ p) =
      CoherentSimplex.restrict f.unop ((two (n := k.unop) (C := C) i q
        (indices x.1) x.2.2.down).diagram p)
    rw [indices_nat,Change.restrict]
    rfl

lemma change_ext (X Y : Change.{u} n) (e : X.F = Y.F) (f : X.G = Y.G)
    (h : ∀ j, HEq (X.z j) (Y.z j)) : X = Y := by
  cases X
  cases Y
  simp only at e f h
  subst_vars
  congr 1
  exact funext fun j => eq_of_heq (h j)

lemma two_zero (i : A ⟶ B) (J : Index n ⥤ SimplexCategoryᵒᵖ)
    (z : Cone B C (stdSimplex.obj n)) :
    two i (n.const ⦋1⦌ 0) J z = basic J (pull z i) := by
  apply change_ext
  · exact endDiagram (before i) J 0
  · rfl
  intro j
  apply heq_of_eq
  change (stdSimplex.obj n ◁ (weightMap i).app (J.obj j)) ≫ slot z _ =
    (stdSimplex.obj n ◁ 𝟙 _) ≫ slot (pull z i) (J.obj j)
  rw [slot_pull,whiskerLeft_id,Category.id_comp]

lemma two_one (i : A ⟶ B) (J : Index n ⥤ SimplexCategoryᵒᵖ)
    (z : Cone B C (stdSimplex.obj n)) :
    two i (n.const ⦋1⦌ 1) J z = basic J z := by
  apply change_ext
  · exact endDiagram (before i) J 1
  · rfl
  intro j
  rfl

def diag (i : A ⟶ B) (C : SSet.{u}) [C.Quasicategory] :
    up B C ⟶ Mapping Δ[2] simplicialSpaces.{u} := curry (curry (triangle i C))

lemma diag_face (i : A ⟶ B) (C : SSet.{u}) [C.Quasicategory] (j : Fin 3) :
    uncurry (uncurry (diag i C ≫ edgeRestriction _ j)) =
      (simplexIndex.op ◁ (stdSimplex.δ j ▷ up B C)) ≫ triangle i C := by
  unfold diag edgeRestriction
  rw [uncurry_pre_app,uncurry_curry,uncurry_natural_left,uncurry_curry]
  rfl

lemma face_two (i : A ⟶ B) (C : SSet.{u}) [C.Quasicategory] :
    diag i C ≫ edgeRestriction _ 2 =
      SSet.const (Named (SSet.yonedaEquiv.symm (shapeArrow i))) := by
  unfold shapeArrow
  rw [Equiv.symm_apply_apply,constName]
  apply uncurry_injective
  apply uncurry_injective
  rw [diag_face,uncurry_natural_left,name,uncurry_curry,← Category.assoc,
    uncurry_natural_left,uncurry_curry]
  ext k x
  let f := stdSimplex.objEquiv x.2.1
  change (two (n := k.unop) (C := C) i (f ≫ SimplexCategory.δ 2 ≫ SimplexCategory.σ 1)
    (indices x.1) x.2.2.down).diagram (f ≫ SimplexCategory.δ 2 ≫ SimplexCategory.σ 0) = _
  have d : (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ 0) = ⦋1⦌.const ⦋1⦌ 0 := by
    ext j : 3; fin_cases j <;> rfl
  have e : (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ 1) = 𝟙 ⦋1⦌ := by
    ext j : 3; fin_cases j <;> rfl
  rw [d,e,Category.comp_id]
  rfl

lemma face_zero (i : A ⟶ B) (C : SSet.{u}) [C.Quasicategory] :
    diag i C ≫ edgeRestriction _ 0 = into B C ≫ forgetEndpoints _ _ := by
  apply uncurry_injective
  change _ = Hom.panel (into B C)
  rw [into_eq]
  apply uncurry_injective
  rw [diag_face,uncurry_curry]
  ext k x
  let f := stdSimplex.objEquiv x.2.1
  change (two (n := k.unop) (C := C) i (f ≫ SimplexCategory.δ 0 ≫ SimplexCategory.σ 1)
    (indices x.1) x.2.2.down).diagram (f ≫ SimplexCategory.δ 0 ≫ SimplexCategory.σ 0) = _
  have d : (SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ 1) = ⦋1⦌.const ⦋1⦌ 1 := by
    ext j : 3; fin_cases j <;> rfl
  have e : (SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ 0) = 𝟙 ⦋1⦌ := by
    ext j : 3; fin_cases j <;> rfl
  rw [d,e,Category.comp_id]
  erw [two_one i (n := k.unop)]
  rfl

lemma agree_select (X Y : Change.{u} n) (a b : Index n) (f : a ⟶ b)
    (i j : Fin 2) (d : i ≤ j) (w : Change.Cross (n := n) i j m)
    (lo : i = 0 → j = 0 → HEq (X.F.map f) (Y.F.map f))
    (hi : HEq (X.G.map f) (Y.G.map f))
    (cr : i = 0 → HEq (X.z a) (Y.z a))
    (e : X.G = Y.G)
    (l : i = 0 → X.F.obj a = Y.F.obj a)
    (r : j = 0 → X.F.obj b = Y.F.obj b) :
    HEq (X.select f i j d w) (Y.select f i j d w) := by
  have h₁ {U V U' V' : SSet.{u}} (u : U ⟶ V) (v : U' ⟶ V')
      (h : U = U') (k : V = V') (p : HEq u v) :
      HEq (snd (stdSimplex.obj m) U ≫ u) (snd (stdSimplex.obj m) U' ≫ v) := by
    subst_vars; rfl
  have h₂ {U V W U' V' W' : SSet.{u}} (u : Family n U V) (v : Family n U' V')
      (g : V ⟶ W) (g' : V' ⟶ W') (α : m ⟶ n)
      (h : U = U') (k : V = V') (t : W = W') (p : HEq u v) (q : HEq g g') :
      HEq ((stdSimplex.map α ▷ U) ≫ u ≫ g) ((stdSimplex.map α ▷ U') ≫ v ≫ g') := by
    subst_vars; rfl
  have ea := congrArg (fun F => F.obj a) e
  have eb := congrArg (fun F => F.obj b) e
  fin_cases i <;> fin_cases j
  · exact h₁ _ _ (l rfl) (r rfl) (lo rfl rfl)
  · exact h₂ _ _ _ _ (w rfl rfl) (l rfl) ea eb (cr rfl) hi
  · contradiction
  · exact h₁ _ _ ea eb hi

lemma diagram_ext (X Y : CoherentSimplex KanComplex.{u} false n) (e : X.ob = Y.ob)
    (h : ∀ i j m s u, HEq (X.act i j m s u) (Y.act i j m s u)) : X = Y := by
  cases X
  cases Y
  simp only at e h
  subst_vars
  congr 1
  funext i j m s u
  exact eq_of_heq (h i j m s u)

lemma diagonal (i : A ⟶ B) (J : Index n ⥤ SimplexCategoryᵒᵖ)
    (z : Cone B C (stdSimplex.obj n)) (p : n ⟶ ⦋1⦌) :
    (two i p J z).diagram p = (basic J (pull z i)).diagram p := by
  rw [← two_zero]
  let q := n.const ⦋1⦌ 0
  have obj (a : Index n) (e : p.toOrderHom a = 0) :
      (two i p J z).F.obj a = (two i q J z).F.obj a := by
    change (((before i).obj (p.toOrderHom a)).obj (J.obj a)) = _
    rw [e]; rfl
  apply diagram_ext
  · funext a
    change (two i p J z).side a (p.toOrderHom a) = (two i q J z).side a (p.toOrderHom a)
    generalize h : p.toOrderHom a = t
    fin_cases t
    · exact Subtype.ext (obj a h)
    · rfl
  intro a b m s h
  apply agree_select (two i p J z) (two i q J z) a b (Change.arrow h)
    _ _ (ordered p h) (fun e _ => lastLower p h e) _ (HEq.rfl) _ rfl (obj a) (obj b)
  · intro e k
    have aux (x y : Fin 2) (f : x ⟶ y) (ex : x = 0) (ey : y = 0) :
        HEq ((Functor.uncurry.obj (before i)).map (CategoryTheory.Prod.mkHom f (J.map (Change.arrow h))))
          ((two i q J z).F.map (Change.arrow h)) := by
      subst x y
      rw [Subsingleton.elim f (𝟙 _)]
      rfl
    exact aux _ _ (p.toOrderHom.toFunctor.map (Change.arrow h)) e k
  · intro e
    have aux (x : Fin 2) (f : x ⟶ (1 : Fin 2)) (ex : x = 0) :
        HEq ((stdSimplex.obj n ◁ ((before i).map f).app (J.obj a)) ≫ slot z (J.obj a))
          ((two i q J z).z a) := by
      subst x
      rw [Subsingleton.elim f (homOfLE (by decide))]
      rfl
    exact aux _ (homOfLE (Fin.le_last (p.toOrderHom a))) e
lemma face_one (i : A ⟶ B) (C : SSet.{u}) [C.Quasicategory] :
    diag i C ≫ edgeRestriction _ 1 =
      SSet.uliftFunctor.map (restrictionMap C i) ≫ into A C ≫ forgetEndpoints _ _ := by
  apply uncurry_injective
  conv_rhs => rw [uncurry_natural_left]
  change _ = (Δ[1] ◁ SSet.uliftFunctor.{u+1,u}.map (restrictionMap C i)) ≫ Hom.panel (into A C)
  rw [into_eq]
  apply uncurry_injective
  rw [diag_face,uncurry_natural_left,uncurry_curry]
  ext k x
  let f := stdSimplex.objEquiv x.2.1
  change (two (n := k.unop) (C := C) i (f ≫ SimplexCategory.δ 1 ≫ SimplexCategory.σ 1)
    (indices x.1) x.2.2.down).diagram (f ≫ SimplexCategory.δ 1 ≫ SimplexCategory.σ 0) = _
  have d : (SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ 1) = 𝟙 ⦋1⦌ := by
    ext j : 3; fin_cases j <;> rfl
  have e : (SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ 0) = 𝟙 ⦋1⦌ := by
    ext j : 3; fin_cases j <;> rfl
  rw [d,e,Category.comp_id]
  erw [diagonal i (n := k.unop)]
  rfl
end Param

namespace Param
open Weighted Strict MotMappingCore.Pointwise.Comparison
open MotMappingCopowers (Rel compareTriangles inverse moveIso preRel post)
open MotKan (SphereIso weakIso)

variable {A B C D : SSet.{u}}

lemma cancel_pre [A.KanComplex] [B.KanComplex] [C.KanComplex]
    (f : A ⟶ B) (g : B ⟶ C) (hf : Mot.WeakEquivalence f)
    (h : SphereIso (f ≫ g)) : Mot.WeakEquivalence g := by
  obtain ⟨r,e,d⟩ := inverse f hf
  have hr : SphereIso r := by
    have v := (moveIso (Relation.EqvGen.rel _ _ e)).mp
      (MotKan.anodyneIso _ (anodyneExtensions.of_isIso _))
    have w := (weakIso _).mp hf
    constructor
    · have k := v.1
      rwa [MotKan.compZero,Function.Bijective.of_comp_iff' w.1] at k
    · intro n x
      have k := v.2 n x
      rwa [MotKan.groupComp,Function.Bijective.of_comp_iff' (w.2 _ _)] at k
  have k := post (Relation.EqvGen.rel _ _ e) g
  rw [Category.id_comp,Category.assoc] at k
  exact (weakIso _).mpr ((moveIso k).mpr (hr.comp h))

lemma orthogonal_of_triangle [D.Quasicategory] [A.KanComplex] [B.KanComplex]
    (a : Relations.Arrow D) (z x y : Vertex D) (hx : D.δ 1 a = x) (hy : D.δ 0 a = y)
    (q : B ⟶ A) (hq : Mot.WeakEquivalence q)
    (u : B ⟶ Tri D) (h₂ : u ≫ edgeRestriction D 2 =
      SSet.const (Named (SSet.yonedaEquiv.symm a)))
    (f : B ⟶ mappingSpace y z) (g : A ⟶ mappingSpace x z)
    (hf : Mot.WeakEquivalence f) (hg : Mot.WeakEquivalence g)
    (h₀ : u ≫ edgeRestriction D 0 = f ≫ forgetEndpoints _ _)
    (h₁ : u ≫ edgeRestriction D 1 = q ≫ g ≫ forgetEndpoints _ _) :
    Relations.Orthogonal a z := by
  subst x y
  obtain ⟨p,t,e₂,e₀,e₁⟩ := Tests.restriction a z
  have := mappingKan (D.δ 1 a) z
  have := mappingKan (D.δ 0 a) z
  have r : Rel (q ≫ g) (f ≫ p) := by
    refine compareTriangles u (f ≫ t) ?_ ?_ ?_ (fst _ _ ≫ u ≫ edgeRestriction D 2) ?_ ?_ ?_ ?_
    · rw [Category.assoc,h₁]
    · rw [Category.assoc,e₁,Category.assoc]
    · rw [Category.assoc,e₀,h₀]
    · rw [← Category.assoc]
      rfl
    · rw [h₂,comp_const,comp_const,Category.assoc,e₂,comp_const]
    · rw [h₂,comp_const]
      exact Tests.namedEnd a 1
    · rw [Category.assoc,(faceEnds u).2.2,Category.assoc]
  exact ⟨p,⟨t,e₂,e₀,e₁⟩,cancel_pre f p hf ((moveIso r).mp
    (((weakIso _).mp hq).comp ((weakIso _).mp hg)))⟩

theorem orthogonal (C : SSet.{u}) [C.Quasicategory] (i : A ⟶ B)
    (h : Mot.Kan.Trivial (restrictionMap C i))
    (hA : Mot.WeakEquivalence (into A C)) (hB : Mot.WeakEquivalence (into B C)) :
    Relations.Orthogonal (shapeArrow i) (gammaPoint C) := by
  have := Tests.presheafQuasi.{u}
  have := sectionsKan A C
  have := sectionsKan B C
  have := MotMappingEnriched.liftKan (sections A C)
  have := MotMappingEnriched.liftKan (sections B C)
  exact orthogonal_of_triangle (shapeArrow i) (gammaPoint C) _ _ (source i) (target i)
    _ (((MotKan.equivalence _).mp (Bridge.liftTrivial _ h)).2)
    (diag i C) (face_two i C) _ _ hB hA (face_zero i C) (face_one i C)

theorem factor
    (h : ∀ (A C : SSet.{u}) [C.Quasicategory], Mot.WeakEquivalence (into A C)) :
    ∃! F : Categories.{u} ⟶ LocalModel.model.{u},
      F ≫ (LocalModel.full (Set.range relations)).ι = Coherent.nerveMap := by
  apply (Tests.factor_iff _ (LocalModel.image _)).mpr
  intro X hX a ha
  obtain ⟨n,rfl⟩ := ha
  cases n with
  | none => exact orthogonal X _ (Weighted.complete X) (h _ _) (h _ _)
  | some n => exact orthogonal X _ (Weighted.segal X n) (h _ _) (h _ _)

end Param

namespace Param
open Weighted Strict
open MotMappingEnriched (cut collapse cut_start cut_end stair_ok act_heq lastLower)
variable {A C : SSet.{u}} [C.Quasicategory] {n m : SimplexCategory}

attribute [local instance] uliftCategory
def index (n : SimplexCategory) (j : SimplexCategoryᵒᵖ) : simplexIndex.{u}.op.obj (op n) :=
  opObjEquiv.symm ((CategoryTheory.Functor.const (Index n)).obj (ULift.up j.unop))

lemma index_eq (n : SimplexCategory) (j : SimplexCategoryᵒᵖ) :
    indices (index.{u} n j) = (CategoryTheory.Functor.const (Index n)).obj j := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro i k f
  change 𝟙 j = eqToHom (Eq.refl _) ≫ 𝟙 j ≫ eqToHom (Eq.refl _)
  simp

def single (j : SimplexCategoryᵒᵖ) (z : Cone A C (stdSimplex.obj n)) : Change.{u} n :=
  basic ((CategoryTheory.Functor.const _).obj j) z

lemma cross_eq (j : SimplexCategoryᵒᵖ) (z w : Cone A C (stdSimplex.obj n))
    {a b : Index n} (f : a ⟶ b) (i k : Fin 2) (h : i ≤ k)
    (r : Change.Cross (n := n) i k m) (e : i = 0) (v : k = 1)
    (t : HEq ((single j z).select f i k h r) ((single j w).select f i k h r)) :
    (stdSimplex.map (r e v) ▷ _) ≫ slot z j =
      (stdSimplex.map (r e v) ▷ _) ≫ slot w j := by
  subst i k
  have eq := eq_of_heq t
  change (stdSimplex.map (r rfl rfl) ▷ _) ≫ (stdSimplex.obj n ◁ 𝟙 _) ≫ slot z j ≫
    (gamma.obj C).map (𝟙 j) = (stdSimplex.map (r rfl rfl) ▷ _) ≫
      (stdSimplex.obj n ◁ 𝟙 _) ≫ slot w j ≫ (gamma.obj C).map (𝟙 j) at eq
  simpa only [CategoryTheory.Functor.map_id,whiskerLeft_id,Category.id_comp,Category.comp_id] using eq

omit [C.Quasicategory] in
lemma slot_reparam (z : Cone A C (stdSimplex.obj n)) (j : SimplexCategoryᵒᵖ)
    (f : m ⟶ n) :
    slot (reparam z (stdSimplex.map f)) j = (stdSimplex.map f ▷ _) ≫ slot z j := rfl

lemma stair (j : SimplexCategoryᵒᵖ) (d : ℕ) (z w : Cone A C (stdSimplex.obj ⦋d⦌))
    (e : (single j (reparam z (stdSimplex.map (collapse d)))).diagram (cut d) =
      (single j (reparam w (stdSimplex.map (collapse d)))).diagram (cut d)) :
    slot z j = slot w j := by
  have h := cross_eq j (reparam z (stdSimplex.map (collapse d)))
    (reparam w (stdSimplex.map (collapse d))) (Change.arrow (stair_ok d)) _ _
    (MotMappingEnriched.ordered (cut d) (stair_ok d))
    (fun u _ => lastLower (cut d) (stair_ok d) u)
    (cut_start d) (cut_end d) (act_heq e (stair_ok d))
  rw [slot_reparam,slot_reparam,← Category.assoc,← Category.assoc,← comp_whiskerRight,
    ← CategoryTheory.Functor.map_comp,MotMappingEnriched.recover,
    CategoryTheory.Functor.map_id,id_whiskerRight,Category.id_comp,Category.id_comp] at h
  exact h

omit [C.Quasicategory] in
lemma slot_detect (z w : Cone A C (stdSimplex.obj n)) (h : ∀ j, slot z j = slot w j) : z = w := by
  apply Cone.ext
  funext k x
  ext l t
  have e := congrArg (fun f : Family n ((weight A).obj (op k)) ((gamma.obj C).obj (op k)) =>
    f.app l (t,(SSet.yonedaEquiv (X := A) (n := k)) x)) (h (op k))
  change (z.component (SSet.yonedaEquiv.symm (SSet.yonedaEquiv x))).app l t =
    (w.component (SSet.yonedaEquiv.symm (SSet.yonedaEquiv x))).app l t at e
  rwa [Equiv.symm_apply_apply] at e

lemma mono (A C : SSet.{u}) [C.Quasicategory] : Mono (into A C) := by
  rw [NatTrans.mono_iff_mono_app]
  intro k
  rw [mono_iff_injective]
  intro z w h
  have e : SSet.yonedaEquiv.symm z ≫ into A C = SSet.yonedaEquiv.symm w ≫ into A C := by
    apply SSet.yonedaEquiv.injective
    simpa only [SSet.yonedaEquiv_comp,Equiv.apply_symm_apply] using h
  have q := congrArg (fun f => uncurry (Hom.panel f)) e
  rw [Hom.panel_pre,Hom.panel_pre,into_eq,uncurry_natural_left,uncurry_curry,
    uncurry_natural_left,uncurry_curry] at q
  apply ULift.ext
  apply slot_detect (n := k.unop) (A := A) (C := C)
  intro j
  let d := k.unop.len
  let v := index.{u} ⦋d+1⦌ j
  have t := congrArg (fun f : simplexIndex.{u}.op ⊗ (Δ[1] ⊗ stdSimplex.obj k.unop) ⟶ Spaces =>
    f.app (op ⦋d+1⦌) (v,stdSimplex.objEquiv.symm (cut d),stdSimplex.objEquiv.symm (collapse d))) q
  change (basic (n := ⦋d+1⦌) (indices v) (reparam (C := C) (A := A) z.down
    (stdSimplex.map (collapse d)))).diagram (cut d) =
    (basic (n := ⦋d+1⦌) (indices v) (reparam (C := C) (A := A) w.down
    (stdSimplex.map (collapse d)))).diagram (cut d) at t
  rw [show indices v = _ from index_eq _ _] at t
  exact stair j d z.down w.down t
end Param

namespace Recognition
open MotMappingCore Mot.MappingUniversal MotMappingPointwise
open MotMappingCore.Pointwise.Comparison
variable {A C T : SSet.{u}} {a b x : Vertex C}

def left (e : Vertex (Arr C)) (b x : Vertex C) :
    mappingSpace b x ⟶ Arr C ⊗ Arr C :=
  ends (SSet.const e) (forgetEndpoints _ _)

def right (C : SSet.{u}) := ends (edgeRestriction C 2) (edgeRestriction C 0)

abbrev Cells (e : Vertex (Arr C)) (b x : Vertex C) := fiberProduct (left e b x) (right C)
abbrev side (e : Vertex (Arr C)) (b x : Vertex C) : Cells e b x ⟶ mappingSpace b x := first _ _
abbrev tile (e : Vertex (Arr C)) (b x : Vertex C) : Cells e b x ⟶ Tri C := second _ _

variable {e : Vertex (Arr C)}

lemma edges (e : Vertex (Arr C)) (b x : Vertex C) :
    tile e b x ≫ edgeRestriction C 2 = SSet.const e ∧
    tile e b x ≫ edgeRestriction C 0 = side e b x ≫ forgetEndpoints _ _ := by
  have h := (fiberProductSquare (left e b x) (right C)).w
  have l : side e b x ≫ SSet.const e = tile e b x ≫ edgeRestriction C 2 :=
    congrArg (· ≫ fst _ _) h
  rw [comp_const] at l
  exact ⟨l.symm,congrArg (· ≫ snd _ _) h.symm⟩

def cell (p : T ⟶ mappingSpace b x) (t : T ⟶ Tri C)
    (l : t ≫ edgeRestriction C 2 = SSet.const e)
    (r : t ≫ edgeRestriction C 0 = p ≫ forgetEndpoints _ _) : T ⟶ Cells e b x :=
  pairOver p t (CartesianMonoidalCategory.hom_ext _ _ ((comp_const p e).trans l.symm) r.symm)

def Starts (e : Vertex (Arr C)) (a : Vertex C) :=
  SSet.const (X := pt) e ≫ src C = SSet.const a

def Stops (e : Vertex (Arr C)) (b : Vertex C) :=
  SSet.const (X := pt) e ≫ tgt C = SSet.const b

lemma wide {i : Fin 2} (h : SSet.const (X := pt) e ≫ evalAt C 1 i = SSet.const a) (T : SSet.{u}) :
    SSet.const (X := T) e ≫ evalAt C 1 i = SSet.const a := by
  rw [← comp_const (toUnit T) e,Category.assoc,h,comp_const]

def diag (h : Starts e a) (b x : Vertex C) : Cells e b x ⟶ mappingSpace a x :=
  restrictTo (tile e b x ≫ edgeRestriction C 1)
    (by rw [(faceEnds _).1,(edges _ _ _).1]; exact wide h _)
    (by rw [(faceEnds _).2.1,(edges _ _ _).2,(mem _).2])

lemma trivial_side [C.Quasicategory] (k : Stops e b) (x : Vertex C) :
    Mot.Kan.Trivial (side e b x) := by
  intro U V j hj
  have : Mono j := hj
  constructor
  intro p q sq
  obtain ⟨t,l,r,m⟩ := liftSpine j (SSet.const e) (q ≫ forgetEndpoints _ _) (p ≫ tile e b x)
    ((wide k _).trans (mem q).1.symm)
    (by rw [Category.assoc,(edges _ _ _).1,comp_const,comp_const])
    (by rw [Category.assoc,(edges _ _ _).2,← Category.assoc,sq.w,Category.assoc])
  exact ⟨⟨cell q t l r,over_ext sq.w.symm m,rfl⟩⟩

lemma trivial_diag [C.Quasicategory] (h : Starts e a) (k : Stops e b)
    (g : Good (readSimplex (SSet.const (X := pt) e))) (x : Vertex C) :
    Mot.Kan.Trivial (diag h b x) := by
  intro U V j hj
  have : Mono j := hj
  constructor
  intro p q sq
  have u := readGood (SSet.const e) g V
  rw [comp_const] at u
  obtain ⟨t,l,r,m⟩ := liftLeft j (SSet.const e) (q ≫ forgetEndpoints _ _) (p ≫ tile e b x)
    ((wide h _).trans (mem q).1.symm) u
    (by rw [Category.assoc,(edges _ _ _).1,comp_const,comp_const])
    (by rw [← Category.assoc,← sq.w,Category.assoc,Category.assoc]; rfl)
  let v := restrictTo (x := b) (y := x) (t ≫ edgeRestriction C 0)
    (by rw [← (faceEnds _).2.2,l]; exact wide k _)
    (by rw [← (faceEnds _).2.1,r,(mem _).2])
  have jv : j ≫ v = p ≫ side e b x := by
    apply mapExt
    rw [Category.assoc,Category.assoc p,← (edges _ _ _).2,← Category.assoc p,← m,Category.assoc]
    rfl
  refine ⟨⟨cell v t l rfl,over_ext jv m,mapExt ?_⟩⟩
  rw [Category.assoc]
  exact r

lemma precomp [C.Quasicategory] (h : Starts e a) (k : Stops e b)
    (g : Good (readSimplex (SSet.const (X := pt) e))) (x : Vertex C) :
    ∃ (p : mappingSpace b x ⟶ mappingSpace a x) (t : mappingSpace b x ⟶ Tri C),
      Mot.WeakEquivalence p ∧ t ≫ edgeRestriction C 2 = SSet.const e ∧
      t ≫ edgeRestriction C 0 = forgetEndpoints _ _ ∧
      t ≫ edgeRestriction C 1 = p ≫ forgetEndpoints _ _ := by
  obtain ⟨t,l,r⟩ := Comparison.compose (SSet.const e) (forgetEndpoints b x)
    ((wide k _).trans (Tests.endpoints b x).1.symm)
  let s := cell (𝟙 _) t l (r.trans (Category.id_comp _).symm)
  have := mappingKan b x
  have := mappingKan a x
  exact ⟨s ≫ diag h b x,t,(MotKan.weakIso _).mpr
    ((MotKan.sectionIso _ (trivial_side k x) s rfl).comp
      (MotKan.trivialIso _ (trivial_diag h k g x))),l,r,rfl⟩

def FF (F : A ⟶ C) : Prop :=
  ∀ x y, Mot.WeakEquivalence (Hom.post F x y)

def valid {F : A ⟶ C} (v : Vertex (Frame 0 F)) :=
  Good (readSimplex (SSet.const (X := pt) (Frame.line.app _ v)))

lemma post_eq (F : A ⟶ C) (u v : Vertex A) :
    Hom.post F u v ≫ forgetEndpoints _ _ = forgetEndpoints _ _ ≫ act F := by
  apply uncurry_injective
  rw [act,uncurry_natural_right]
  have w := Hom.post_panel F (𝟙 (mappingSpace u v))
  rw [Category.id_comp,Hom.panel,Hom.panel,Category.id_comp] at w
  exact w

variable [A.Quasicategory] [C.Quasicategory] {F : A ⟶ C}

lemma universal (hf : FF F) (v : Vertex (Frame 0 F)) (hv : valid v) :
    Universal 0 (Frame.pin v) := by
  let y := Frame.proj.app _ v
  let c : Vertex (paths (SSet.const y) F) := Frame.pin v
  apply MotMappingExistence.initialOfComparison y F c
  intro z
  have k := barEnds c pt
  rw [comp_const,const_comp (g := F)] at k
  obtain ⟨p,t,hp,l,r,d⟩ := precomp (a := y) (b := F.app _ (foot c)) (e := bar c)
    k.1 k.2 hv (F.app _ z)
  have := mappingKan (foot c) z
  have := mappingKan (F.app _ (foot c)) (F.app _ z)
  have := mappingKan y (F.app _ z)
  let q := Hom.post F (foot c) z
  unfold inc fiberAt
  rw [constVertex]
  refine ⟨q ≫ p,q ≫ t,(MotKan.weakIso _).mpr
    (((MotKan.weakIso _).mp (hf _ _)).comp ((MotKan.weakIso _).mp hp)),?_,?_,?_⟩
  · rw [Category.assoc,l,comp_const]
  · rw [Category.assoc,r]; exact post_eq _ _ _
  · rw [Category.assoc,d,Category.assoc]

open MotMappingPointwise.Border

lemma localPair (hf : FF F) {v w : Vertex (Frame 0 F)} (h : valid v) :
    Local Frame.proj v w :=
  Frame.localOfUniversal _ _ (universal hf v h)

def ES (F : A ⟶ C) : Prop :=
  ∀ y : Vertex C, ∃ x : Vertex A, Nonempty (HomotopyCategory.mk y ≅
    HomotopyCategory.mk (F.app _ x))

omit [A.Quasicategory] in
lemma chooseFrame (hs : ES F) (y : Vertex C) :
    ∃ v : Vertex (Frame 0 F), Frame.proj.app _ v = y ∧ valid v := by
  obtain ⟨x,⟨k⟩⟩ := hs y
  obtain ⟨a,h⟩ := representative k.hom
  have g : Good a.edge := (good_iff a).mpr (by rw [h]; exact ⟨k.inv,k.hom_inv_id,k.inv_hom_id⟩)
  let u := Named (SSet.yonedaEquiv.symm a.edge)
  have l : SSet.const (X := pt) u ≫ src C = SSet.const y :=
    (Tests.namedEnd a.edge 1).trans (congrArg _ a.src_eq)
  have r : SSet.const (X := pt) u ≫ tgt C = SSet.const x ≫ F := by
    rw [const_comp (g := F)]
    exact (Tests.namedEnd a.edge 0).trans (congrArg _ a.tgt_eq)
  obtain ⟨t,e,_,w⟩ := Frame.make 0 F _ _ _ l r
  let v : Vertex (Frame 0 F) := t.app _ PUnit.unit
  have m {D : SSet.{u}} (f : Frame 0 F ⟶ D) (d : Vertex D) (hd : t ≫ f = SSet.const d) :
      f.app _ v = d := by
    have b := ConcreteCategory.congr_hom (NatTrans.congr_app hd (op ⦋0⦌)) PUnit.unit
    rw [constVertex] at b
    exact b
  refine ⟨v,m _ _ e,?_⟩
  unfold valid
  rw [m _ _ w]
  unfold u readSimplex
  rw [constName,uncurry_natural_left,name,uncurry_curry,
    show toUnit pt = 𝟙 _ from SemiCartesianMonoidalCategory.toUnit_unique _ _,
    whiskerLeft_id,Category.id_comp,Iso.inv_hom_id_assoc,Equiv.apply_symm_apply]
  exact g

lemma nat_of_good {f g : T ⟶ C} (z : T ⟶ Arr C)
    (s : z ≫ src C = f) (t : z ≫ tgt C = g)
    (w : ∀ j : Vertex T, Good (readSimplex (SSet.const (X := pt) (z.app _ j)))) :
    NaturallyEquivalent f g := by
  let d := (Pointwise.flip T C 1).symm z
  have h : Good d := by
    apply detect
    intro j
    unfold d
    rw [eval_flip]
    exact w j
  have ends (i : Fin 2) : (Mapping T C).δ i d = Named (z ≫ evalAt C 1 i.rev) := by
    apply (Pointwise.flip T C 0).injective
    unfold d
    rw [flip_ends]
    rw [Pointwise.flip_def,SSet.yonedaEquiv_symm_zero,constName,name,uncurry_natural_left,uncurry_curry]
    apply uncurry_injective
    rw [uncurry_curry,diagonal,uncurry_natural_left,uncurry_natural_left,uncurry_curry]
    rfl
  have a : (Mapping T C).δ 1 d = Named f := (ends 1).trans (congrArg Named s)
  have b : (Mapping T C).δ 0 d = Named g := (ends 0).trans (congrArg Named t)
  let e := Edge.mk d a b
  have : IsIso (HomotopyCategory.homMk e) := (good_iff e).mp h
  exact ⟨asIso (HomotopyCategory.homMk e)⟩

def pick {E : SSet.{u}} (f g : T ⟶ E) (b : Bool) := if b then g else f
abbrev cyl (T : SSet.{u}) := T ⊗ coherentIso.{u}
def branch {m} (x : (cyl T).obj m) : Bool := (x.2.obj 0).as.down
def bases (T : SSet.{u}) : (cyl T).Subcomplex where
  obj m := {x | ∀ j, (x.2.obj j).as.down = (x.2.obj 0).as.down}
  map := by
    intro n m α x hx j
    exact (hx (α.unop.toOrderHom j)).trans (hx (α.unop.toOrderHom 0)).symm

def endsMap {E : SSet.{u}} (f g : T ⟶ E) : (bases T).toSSet ⟶ E where
  app m := ↾fun x => (pick f g (branch (T := T) x.val)).app m x.val.1
  naturality := by
    intro m n α
    ext x
    change (pick f g (branch (T := T) ((cyl T).map α x.val))).app n (T.map α x.val.1) =
      E.map α ((pick f g (branch (T := T) x.val)).app m x.val.1)
    rw [show branch (T := T) ((cyl T).map α x.val) = branch (T := T) x.val from
      x.property (α.unop.toOrderHom 0),NatTrans.naturality_apply]

lemma along {E : SSet.{u}} {f g : T ⟶ E} {z : cyl T ⟶ E}
    (h : (bases T).ι ≫ z = endsMap f g) (i : Vertex coherentIso.{u}) :
    (curry z).app _ i = Named (pick f g ((i.obj 0).as.down)) := by
  have q : SSet.const (X := pt) i ≫ curry z = name (pick f g ((i.obj 0).as.down)) := by
    apply uncurry_injective
    rw [uncurry_natural_left,uncurry_curry,name,uncurry_curry]
    ext m x
    let y : (bases T).toSSet.obj m :=
      ⟨(x.1,(SSet.const (X := pt) i).app m x.2),fun _ => rfl⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h m) y
  rw [const_comp] at q
  have k := ConcreteCategory.congr_hom (NatTrans.congr_app q (op ⦋0⦌)) PUnit.unit
  rw [constVertex] at k
  exact k

lemma equiv_of_local {E : SSet.{u}} [E.Quasicategory] (p : E ⟶ C) [InnerFibration p]
    (f g : T ⟶ E) (eq : f ≫ p = g ≫ p)
    (hl : ∀ (t : Bool) (x : Vertex T) (y : Vertex E), Local p ((pick f g t).app _ x) y) :
    NaturallyEquivalent f g := by
  let b := fst T coherentIso ≫ f ≫ p
  let v (x : Vertex (cyl T)) := (pick f g (branch (T := T) x)).app _ x.1
  have k (t : Bool) : pick f g t ≫ p = f ≫ p := by cases t; rfl; exact eq.symm
  have ha : endsMap f g ≫ p = (bases T).ι ≫ b := by
    ext m x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (k (branch (T := T) x.val)) m) x.val.1
  obtain ⟨z,_,h,_⟩ := relativeLift p b _ _ ha v
    (fun x => ConcreteCategory.congr_hom (NatTrans.congr_app (k (branch (T := T) x)) _) x.1)
    (fun _ => rfl) (fun _ _ _ => hl _ _ _)
  let e := coherentIso.hom.map (curry z)
  have : IsIso (HomotopyCategory.homMk e) :=
    (good_iff e).mp (good_map (curry z) (walkGood coherentIso.hom.edge))
  have w := asIso (HomotopyCategory.homMk e)
  rw [along h,along h] at w
  exact ⟨w⟩

theorem equivalence (hf : FF F) (hs : ES F) : CategoricalEquivalence F := by
  have := Frame.inner 0 F
  choose v hv hg using chooseFrame hs
  obtain ⟨s,k,l⟩ := sectionOfLocal (Frame.proj (i := 0) (g := F)) (𝟙 C) v hv
    (fun x _ => localPair hf (hg x))
  have sv (x : Vertex C) : valid (s.app _ x) := by rw [l]; exact hg x
  refine ⟨s ≫ Frame.tip,?_,?_⟩
  · obtain ⟨r,b,t,d⟩ := Frame.make 0 F F (𝟙 A) (still F) (stillEnd F 0)
      (by rw [Category.id_comp]; exact stillEnd F 1)
    have rv (x : Vertex A) : valid (r.app _ x) := by
      change Good (readSimplex (SSet.const (X := pt) ((r ≫ Frame.line).app _ x)))
      rw [d,← SSet.const_comp,stillPre,SSet.const_comp]
      rw [show still (SSet.const (X := pt) (F.app _ x)) = ident (F.app _ x) from by
        unfold still ident; rw [SSet.comp_const],readIdent]
      exact goodConstant _ _
    have a := equiv_of_local Frame.proj (F ≫ s) r
      (by rw [Category.assoc,k,b,Category.comp_id]) (by
        intro i x y
        apply localPair hf
        cases i
        · exact sv _
        · exact rv _)
    simpa only [Category.assoc,t] using LocalModel.postRel Frame.tip a
  · have a := nat_of_good (s ≫ Frame.line) ((Frame.sides s).1.trans k) (Frame.sides s).2 sv
    exact ⟨a.some.symm⟩

open LocalModel SSet.HomotopyCategory
variable {P : SSet.{u}} {S : Set (Relations.Arrow P)}

lemma edgeLift {x y : Vertex (full S).toSSet} (a : Edge x.val y.val) :
    ∃ b : Edge x y, b.edge.val = a.edge := by
  have l : a.edge ∈ (full S).obj _ := by
    intro α
    let j := α.toOrderHom 0
    have e : α = SimplexCategory.δ j.rev := by
      ext i : 3
      rw [Fin.eq_zero i]
      change j = _
      generalize j = r; fin_cases r <;> rfl
    rw [e]
    change Relations.Local S (P.δ j.rev a.edge)
    generalize j = r; fin_cases r
    · change Relations.Local S (P.δ 1 a.edge); rw [a.src_eq]; exact (image S).1 x
    · change Relations.Local S (P.δ 0 a.edge); rw [a.tgt_eq]; exact (image S).1 y
  exact ⟨Edge.mk ⟨a.edge,l⟩ (Subtype.ext a.src_eq) (Subtype.ext a.tgt_eq),rfl⟩

lemma triangleLift [P.Quasicategory] {x y : Vertex (full S).toSSet}
    (a : Edge x y) (b : Edge y x)
    (h : homMk (a.map (full S).ι) ≫ homMk (b.map (full S).ι) = 𝟙 _) :
    homMk a ≫ homMk b = 𝟙 _ := by
  obtain ⟨t⟩ := triangle (a.map (full S).ι) (b.map (full S).ι) (.id _)
    (by rw [h,homMk_id])
  have l : t.simplex ∈ (full S).obj _ := by
    intro α
    let j := α.toOrderHom 0
    have e : α = (⦋0⦌.const ⦋2⦌ j) := by ext i : 3; rw [Fin.eq_zero i]; rfl
    rw [e]
    have k (i : Fin 2) : Relations.Local S
        (P.map (⦋0⦌.const ⦋1⦌ i ≫ SimplexCategory.δ 2).op t.simplex) := by
      rw [op_comp,Functor.map_comp,ConcreteCategory.comp_apply]
      change Relations.Local S (P.map _ (P.δ 2 t.simplex))
      rw [t.d₂]
      exact a.edge.property _
    have q : Relations.Local S
        (P.map (⦋0⦌.const ⦋1⦌ 1 ≫ SimplexCategory.δ 0).op t.simplex) := by
      rw [op_comp,Functor.map_comp,ConcreteCategory.comp_apply]
      change Relations.Local S (P.map _ (P.δ 0 t.simplex))
      rw [t.d₀]
      exact b.edge.property _
    generalize j = r; fin_cases r
    · exact k 0
    · exact k 1
    · exact q
  rw [← homMk_id]
  exact homMk_comp_homMk (Edge.CompStruct.mk ⟨t.simplex,l⟩
    (Subtype.ext t.d₂) (Subtype.ext t.d₀) (Subtype.ext t.d₁))

lemma isoLift [P.Quasicategory] {x y : Vertex (full S).toSSet}
    (h : Nonempty (mk x.val ≅ mk y.val)) : Nonempty (mk x ≅ mk y) := by
  obtain ⟨i⟩ := h
  obtain ⟨a,ha⟩ := representative i.hom
  obtain ⟨b,hb⟩ := representative i.inv
  obtain ⟨f,hf⟩ := edgeLift (x := x) (y := y) a
  obtain ⟨g,hg⟩ := edgeLift (x := y) (y := x) b
  have u : f.map (full S).ι = a := by ext; exact hf
  have v : g.map (full S).ι = b := by ext; exact hg
  exact ⟨⟨homMk f,homMk g,triangleLift f g (by erw [u,v,ha,hb,i.hom_inv_id]; rfl),
    triangleLift g f (by erw [v,u,hb,ha,i.inv_hom_id]; rfl)⟩⟩

lemma descend [P.Quasicategory] (G : A ⟶ (full S).toSSet)
    (hf : FF (G ≫ (full S).ι)) : FF G := by
  have := LocalModel.quasi S
  intro x y
  have e : Hom.post (G ≫ (full S).ι) x y =
      Hom.post G x y ≫ Hom.post (full S).ι (G.app _ x) (G.app _ y) := by
    apply Hom.ext
    rw [Hom.post_panel,← Category.id_comp (Hom.post (G ≫ (full S).ι) x y),
      Hom.post_panel,← Category.id_comp (Hom.post G x y),Hom.post_panel,Category.assoc]
  have := Hom.iso (image S) (G.app _ x) (G.app _ y)
  have := mappingKan x y
  have := mappingKan (G.app _ x) (G.app _ y)
  have := mappingKan ((full S).ι.app _ (G.app _ x)) ((full S).ι.app _ (G.app _ y))
  have := mappingKan ((G ≫ (full S).ι).app _ x) ((G ≫ (full S).ι).app _ y)
  have h := hf x y
  rw [e] at h
  apply (MotKan.weakIso _).mpr
  have w := ((MotKan.weakIso _).mp h).comp
    (MotKan.anodyneIso (inv (Hom.post (full S).ι (G.app _ x) (G.app _ y)))
      (anodyneExtensions.of_isIso _))
  rwa [Category.assoc,IsIso.hom_inv_id,Category.comp_id] at w

end Recognition
end GeoVolumeTwo.MotCategoriesComparison

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite SSet MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen
namespace GeoVolumeTwo.MotCategoriesComparison.Reedy
open Mot MotMappingCore.Pointwise SSet.HomotopyCategory HomotopicalAlgebra
variable {C D A B : SSet.{u}}

def Forward (p : C ⟶ D) := ∀ (e : D _⦋1⦌) (x : Vertex C), p.app _ x = D.δ 1 e →
  ∃ f : C _⦋1⦌, C.δ 1 f = x ∧ p.app _ f = e

lemma bothDirections [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) [InnerFibration p]
    (h : AllGood C) (k : AllGood D) (l : Forward p)
    (e : D _⦋1⦌) (i : Fin 2) (x : Vertex C) (a : p.app _ x = D.δ i e) :
    ∃ f : C _⦋1⦌, C.δ i f = x ∧ p.app _ f = e := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · let b := Edge.mk' e
    have : IsIso (homMk b) := k e
    obtain ⟨c,hc⟩ := representative (inv (homMk b))
    obtain ⟨t⟩ := triangle c b (.id _) (by erw [hc,IsIso.inv_hom_id,homMk_id])
    obtain ⟨g,hg,v⟩ := l c.edge x (a.trans c.src_eq.symm)
    obtain ⟨w,_,hw,r⟩ := relativeTwo p g (C.σ 0 x) (h _) (by rw [hg]; exact δ_comp_σ_succ_apply 0 x)
      t.simplex (t.d₂.trans v.symm) (by rw [t.d₁,σ_naturality_apply,a]; rfl)
    exact ⟨C.δ 0 w,by rw [← show C.δ 0 (C.δ 1 w) = C.δ 0 (C.δ 0 w) from δ_comp_δ_apply (i := 0) (j := 0) (by decide) w,hw]; exact δ_comp_σ_self_apply 0 x,
      by rw [δ_naturality_apply,r]; exact t.d₀⟩
  · exact l e x a

lemma oneHorn (p : C ⟶ D) (i : Fin 2)
    (h : ∀ (e : D _⦋1⦌) (x : Vertex C), p.app _ x = D.δ i.rev e →
      ∃ f : C _⦋1⦌, C.δ i.rev f = x ∧ p.app _ f = e) :
    HasLiftingProperty Λ[1,i].ι p := by
  refine ⟨fun {a b} sq => ?_⟩
  let q := horn.ι i i.rev (by fin_cases i <;> decide)
  obtain ⟨f,s,t⟩ := h (SSet.yonedaEquiv b) (SSet.yonedaEquiv (q ≫ a)) (by
    rw [← SSet.yonedaEquiv_comp,Category.assoc,sq.w,← Category.assoc,
      show q ≫ Λ[1,i].ι = stdSimplex.δ i.rev from horn.ι_ι _ _ _,stdSimplex.yonedaEquiv_δ_comp])
  refine ⟨⟨SSet.yonedaEquiv.symm f,?_,by rw [SSet.yonedaEquiv_symm_comp,t,Equiv.symm_apply_apply]⟩⟩
  have : Epi q := by
    rw [NatTrans.epi_iff_epi_app]
    intro m
    rw [epi_iff_surjective]
    intro x
    refine ⟨stdSimplex.const 0 0 m,Subtype.ext ?_⟩
    exact (MotKan.horn_val i _).trans (MotKan.horn_val i x).symm
  apply (cancel_epi q).mp
  rw [← Category.assoc,show q ≫ Λ[1,i].ι = stdSimplex.δ i.rev from horn.ι_ι _ _ _,
    stdSimplex.δ_comp_yonedaEquiv_symm,s,Equiv.symm_apply_apply]

lemma kanOfForward [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) [InnerFibration p]
    (h : AllGood C) (k : AllGood D) (l : Forward p) : Fibration p := by
  rw [modelCategoryQuillen.fibration_iff]
  intro X Y j hj
  rw [modelCategoryQuillen.J,MorphismProperty.iSup_iff] at hj
  obtain ⟨n,⟨i⟩⟩ := hj
  cases n with
  | zero => exact oneHorn p i (fun e => bothDirections p h k l e i.rev)
  | succ n => exact Dec.hlp (allHorns p h i)

open MotCategoriesQuasi MotMappingCore MotMappingPointwise
open MotMappingPointwise.Border MotMappingCore.Pointwise.Comparison Recognition

lemma coreInner (p : C ⟶ D) [InnerFibration p] : InnerFibration (mapCore p) := by
  constructor
  rintro _ _ _ ⟨i,l,r⟩
  rename_i n
  refine ⟨fun {a b} sq => ?_⟩
  have : HasLiftingProperty Λ[n+2,i].ι p := mem_innerFibrations p _ ⟨i,l,r⟩
  have s : CommSq (a ≫ (core C).ι) Λ[n+2,i].ι p (b ≫ (core D).ι) := by
    constructor
    rw [← Category.assoc,← sq.w,Category.assoc,Category.assoc]
    rfl
  suffices h : ∀ z : Δ[n+2] _⦋1⦌, Good (s.lift.app _ z) by
    refine ⟨⟨toCore s.lift h,?_,?_⟩⟩
    · apply (cancel_mono (core C).ι).mp
      rw [Category.assoc]
      exact s.fac_left
    · apply (cancel_mono (core D).ι).mp
      exact s.fac_right
  have q := s.fac_left.symm
  generalize s.lift = f at q ⊢
  cases n with
  | zero =>
    have hi : i = 1 := by revert l r; fin_cases i <;> decide
    subst i
    let t := SSet.yonedaEquiv f
    have face (j : Fin 3) (hj : j ≠ 1) : Good (C.δ j t) := by
      have e : stdSimplex.δ j ≫ f = horn.ι 1 j hj ≫ a ≫ (core C).ι := by
        rw [q,← Category.assoc,horn.ι_ι]
      unfold t
      rw [← stdSimplex.yonedaEquiv_δ_comp,e,← Category.assoc,SSet.yonedaEquiv_comp]
      exact coreEdge _
    have h := triangleCore t (fun j => by
      by_cases e : j = 1
      · subst j; exact goodComposite _ (face 2 (by decide)) (face 0 (by decide))
      exact face j e)
    intro z
    have k := h (stdSimplex.objEquiv z)
    unfold t at k
    change Good ((SSet.yonedaEquiv.symm (SSet.yonedaEquiv f)).app _ z) at k
    rw [Equiv.symm_apply_apply] at k
    exact k
  | succ n =>
    intro z
    let a' := stdSimplex.asOrderHom z
    let w := horn.edge₃.{u} (n+3) i (a' 0) (a' 1) (a'.monotone (by decide)) (by omega)
    have e : z = w.val := by
      apply stdSimplex.ext
      intro j
      fin_cases j <;> rfl
    rw [e]
    exact hornGood a f q w

lemma idFF (C : SSet.{u}) [C.Quasicategory] : FF (𝟙 C) := by
  intro x y
  have : Hom.post (𝟙 C) x y = 𝟙 (mappingSpace x y) := by
    apply Hom.ext
    rw [← Category.id_comp (Hom.post _ _ _),Hom.post_panel,Category.comp_id]
  rw [this]
  have := mappingKan x y
  exact (MotKan.weakIso (𝟙 (mappingSpace x y))).mpr (MotKan.anodyneIso _ (anodyneExtensions.of_isIso _))

def ArrowGood (z : A ⟶ Arr C) :=
  ∀ j : Vertex A, Good (readSimplex (SSet.const (X := pt) (z.app _ j)))

lemma extendArrow [C.Quasicategory] (S : B.Subcomplex) (f : B ⟶ C)
    (z : S.toSSet ⟶ Arr C) (s : z ≫ src C = S.ι ≫ f) (h : ArrowGood z) :
    ∃ t : B ⟶ Arr C, t ≫ src C = f ∧ S.ι ≫ t = z ∧ ArrowGood t := by
  classical
  have := Frame.inner 0 (𝟙 C)
  obtain ⟨a,k,_,e⟩ := Frame.make 0 (𝟙 C) _ (z ≫ tgt C) z s (by rw [Category.comp_id]; rfl)
  obtain ⟨r,b,_,d⟩ := Frame.make 0 (𝟙 C) f f (still f) (stillEnd f 0)
    (by rw [Category.comp_id]; exact stillEnd f 1)
  let v (x : Vertex B) := if hx : x ∈ S.obj _ then a.app _ ⟨x,hx⟩ else r.app _ x
  have hv (x : Vertex B) : Frame.proj.app _ (v x) = f.app _ x := by
    unfold v
    split
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app k _) ⟨x,by assumption⟩
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app b _) x
  have good (x : Vertex B) : valid (v x) := by
    unfold v
    split
    · rename_i hx
      change Good (readSimplex (SSet.const (X := pt) ((a ≫ Frame.line).app _ ⟨x,hx⟩)))
      rw [e]
      exact h _
    · change Good (readSimplex (SSet.const (X := pt) ((r ≫ Frame.line).app _ x)))
      rw [d,← SSet.const_comp,stillPre,SSet.const_comp]
      rw [show still (SSet.const (X := pt) (f.app _ x)) = ident (f.app _ x) from by
        unfold still ident; rw [SSet.comp_const],readIdent]
      exact goodConstant _ _
  obtain ⟨p,u,w,j⟩ := relativeLift Frame.proj f S a k v hv
    (fun x => by simp only [v,dite_eq_left x.property]; rfl)
    (fun _ _ _ => localPair (idFF C) (good _))
  refine ⟨p ≫ Frame.line,(Frame.sides p).1.trans u,by rw [← Category.assoc,w,e],?_⟩
  intro x
  have l := good x
  rw [← j] at l
  exact l

open Mot.MappingUniversal

def unname (x : Vertex (Mapping A C)) : A ⟶ C :=
  (ρ_ A).inv ≫ uncurry (SSet.const (X := pt) x)

lemma unname_named (f : A ⟶ C) : unname (Named f) = f := by
  rw [unname,constName,name,uncurry_natural_left,uncurry_curry,
    show toUnit pt = 𝟙 _ from SemiCartesianMonoidalCategory.toUnit_unique _ _,
    whiskerLeft_id,Category.id_comp,Iso.inv_hom_id_assoc]

lemma named_unname (x : Vertex (Mapping A C)) : Named (unname x) = x := by
  have h : name (unname x) = SSet.const x := by
    rw [name,unname,Iso.hom_inv_id_assoc,curry_uncurry]
  unfold Named
  rw [h,constVertex]

lemma firstVertex (e : A ⟶ Arr C) :
    (Mapping A C).δ 1 ((Pointwise.flip A C 1).symm e) = Named (e ≫ src C) := by
  apply (Pointwise.flip A C 0).injective
  rw [flip_ends,Pointwise.flip_def,SSet.yonedaEquiv_symm_zero,constName,name,uncurry_natural_left,uncurry_curry]
  apply uncurry_injective
  rw [uncurry_curry,diagonal,uncurry_natural_left,uncurry_natural_left,uncurry_curry]
  rfl

lemma forwardPre [C.Quasicategory] (S : B.Subcomplex) :
    Forward (Weighted.restrictAlong C S.ι) := by
  intro e x eq
  let z := Pointwise.flip S.toSSet C 1 e.val
  have hz : ArrowGood z := by
    intro j
    have g := good_map (MappingCore.evaluate C j) (coreEdge e)
    rw [← Equiv.symm_apply_apply (Pointwise.flip _ _ 1) e.val,eval_flip] at g
    exact g
  have s : z ≫ src C = S.ι ≫ unname x.val := by
    have a : ((pre S.ι).app C).app _ x.val = (Mapping _ C).δ 1 e.val := congrArg Subtype.val eq
    have w := firstVertex z
    unfold z at w
    rw [Equiv.symm_apply_apply,← a,← named_unname x.val,LocalModel.preEq] at w
    exact (unname_named _).symm.trans (congrArg unname w.symm |>.trans (unname_named _))
  obtain ⟨t,d,w,h⟩ := extendArrow S _ _ s hz
  let y := (Pointwise.flip B C 1).symm t
  have hy : Good y := by
    apply detect
    intro j
    unfold y
    rw [eval_flip]
    exact h j
  have m : y ∈ (core (Mapping B C)).obj _ := by
    intro a
    by_cases r : a.toOrderHom 0 = a.toOrderHom 1
    · have k : a = SimplexCategory.σ 0 ≫ ⦋0⦌.const ⦋1⦌ (a.toOrderHom 0) := by
        ext i : 3; fin_cases i; rfl; exact r.symm
      rw [k,op_comp,Functor.map_comp,ConcreteCategory.comp_apply]
      exact goodConstant _ _
    · have k : a = 𝟙 _ := by
        have aux : ∀ i j : Fin 2, i ≤ j → i ≠ j → i = 0 ∧ j = 1 := by decide
        have H := aux _ _ (a.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)) r
        ext i : 3; fin_cases i
        · exact H.1
        · exact H.2
      rw [k,op_id,CategoryTheory.Functor.map_id]
      exact hy
  refine ⟨⟨y,m⟩,Subtype.ext ?_,Subtype.ext ?_⟩
  · change (Mapping B C).δ 1 y = x.val
    rw [firstVertex,d,named_unname]
  · change ((pre S.ι).app C).app _ y = e.val
    rw [pre_flip,w,Equiv.symm_apply_apply]

lemma subcomplex [C.Quasicategory] (S : B.Subcomplex) :
    Fibration (Weighted.restrictAlong C S.ι) := by
  have := coreQuasi (C := Mapping B C)
  have := coreQuasi (C := Mapping S.toSSet C)
  have : InnerFibration (Weighted.restrictAlong C S.ι) := coreInner _
  exact kanOfForward _ coreAllGood coreAllGood (forwardPre S)

open Weighted

theorem sections [C.Quasicategory] (S : B.Subcomplex) :
    Fibration (restrictionMap C S.ι) := by
  rw [modelCategoryQuillen.fibration_iff]
  intro X Y j hj
  rw [← HasLiftingProperty.iff_of_arrow_iso_right j (comparisonArrow C S.ι)]
  exact (modelCategoryQuillen.fibration_iff _).mp (subcomplex S) _ hj

theorem matching (C : SSet.{u}) [C.Quasicategory] (n : ℕ) :
    Fibration (restrictionMap C ∂Δ[n].ι) := sections _

variable {m n : SimplexCategory}

def fromRow (f : A ⟶ row C m) : Cone A C (stdSimplex.obj m) where
  component x := SSet.yonedaEquiv.symm (f.app _ (SSet.yonedaEquiv x))
  natural a x := by
    rw [← SSet.yonedaEquiv_naturality,NatTrans.naturality_apply,SSet.yonedaEquiv_symm_comp]
    rfl

def toRow (q : Cone A C (stdSimplex.obj m)) : A ⟶ row C m where
  app k := ↾fun x => SSet.yonedaEquiv (X := (gamma.obj C).obj k) (n := m) (q.component (SSet.yonedaEquiv.symm x))
  naturality := by
    intro k l a
    ext x
    change SSet.yonedaEquiv (n := m) (X := (gamma.obj C).obj l) (q.component (SSet.yonedaEquiv.symm (A.map a.unop.op x))) = _
    rw [← SSet.yonedaEquiv_symm_naturality_left,q.natural,SSet.yonedaEquiv_comp]
    rfl

def rows : (A ⟶ row C m) ≃ Cone A C (stdSimplex.obj m) where
  toFun := fromRow
  invFun := toRow
  left_inv f := by
    ext k x
    change SSet.yonedaEquiv (X := (gamma.obj C).obj k) (n := m) (SSet.yonedaEquiv.symm (f.app k
      (SSet.yonedaEquiv (SSet.yonedaEquiv.symm x)))) = _
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    rfl
  right_inv q := by
    apply Cone.ext
    funext k x
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (q.component
      (SSet.yonedaEquiv.symm (SSet.yonedaEquiv x)))) = _
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]

variable [C.Quasicategory]
def dual : (A ⟶ row C m) ≃ (stdSimplex.obj m ⟶ maps A C) :=
  rows.trans Weighted.equiv.symm

lemma dual_pre (i : B ⟶ A) (f : A ⟶ row C m) :
    dual (i ≫ f) = dual f ≫ restrictAlong C i := by
  apply Weighted.equiv.injective
  rw [equiv_pull,dual,dual,Equiv.trans_apply,Equiv.trans_apply,Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  apply Cone.ext
  funext k x
  change (SSet.yonedaEquiv (n := m) (X := (gamma.obj C).obj (op k))).symm (f.app _ (i.app _ (SSet.yonedaEquiv x))) =
    (SSet.yonedaEquiv (n := m) (X := (gamma.obj C).obj (op k))).symm (f.app _ (SSet.yonedaEquiv (x ≫ i)))
  rw [SSet.yonedaEquiv_comp]

lemma dual_post (a : m ⟶ n) (f : A ⟶ row C n) :
    dual (f ≫ restrict C a) = stdSimplex.map a ≫ dual f := by
  apply Weighted.equiv.injective
  rw [equiv_reparam,dual,dual,Equiv.trans_apply,Equiv.trans_apply,Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  apply Cone.ext
  funext k x
  change SSet.yonedaEquiv.symm (((gamma.obj C).obj (op k)).map a.op
    (f.app _ (SSet.yonedaEquiv x))) = _
  rw [← SSet.yonedaEquiv_symm_naturality_left]
  rfl

theorem restrictionTrivial (C : SSet.{u}) [C.Quasicategory] (a : m ⟶ n)
    (ha : anodyneExtensions (stdSimplex.{u}.map a)) : Mot.Kan.Trivial (restrict C a) := by
  apply (MotKan.boundary _).mp
  intro k
  refine ⟨fun {f g} s => ?_⟩
  have : HasLiftingProperty (stdSimplex.map a) (restrictAlong C ∂Δ[k].ι) :=
    ha _ ((HomotopicalAlgebra.fibration_iff _).mp (subcomplex _))
  have t : CommSq (dual g) (stdSimplex.map a) (restrictAlong C ∂Δ[k].ι) (dual f) :=
    ⟨by rw [← dual_pre,← dual_post,s.w]⟩
  refine ⟨⟨dual.symm t.lift,dual.injective ?_,dual.injective ?_⟩⟩
  · rw [dual_pre,Equiv.apply_symm_apply,t.fac_right]
  · rw [dual_post,Equiv.apply_symm_apply,t.fac_left]

lemma parallel (p : A ⟶ B) (hp : Mot.Kan.Trivial p) {T : SSet.{u}}
    (f g : T ⟶ A) (eq : f ≫ p = g ≫ p) : NaturallyEquivalent f g := by
  have : HasLiftingProperty (bases T).ι p := hp _ (show Mono _ from inferInstance)
  have sq : CommSq (endsMap f g) (bases T).ι p (fst T coherentIso ≫ f ≫ p) := by
    constructor
    have k (t : Bool) : pick f g t ≫ p = f ≫ p := by cases t; rfl; exact eq.symm
    ext m x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (k (branch (T := T) x.val)) m) x.val.1
  let e := coherentIso.hom.map (curry sq.lift)
  have : IsIso (homMk e) :=
    (good_iff e).mp (good_map (curry sq.lift) (walkGood coherentIso.hom.edge))
  have w := asIso (homMk e)
  rw [along sq.fac_left,along sq.fac_left] at w
  exact ⟨w⟩

def atFirst (C : SSet.{u}) (n : SimplexCategory) : row C n ⟶ row C ⦋0⦌ :=
  restrict C (⦋0⦌.const n 0)

lemma firstTrivial (C : SSet.{u}) [C.Quasicategory] (n : SimplexCategory) :
    Mot.Kan.Trivial (atFirst C n) := by
  apply restrictionTrivial
  have e : stdSimplex.{u}.map (⦋0⦌.const n 0) =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
    ext k x
    apply stdSimplex.ext
    intro j
    rfl
  rw [e]
  exact MotMappingEnriched.Contraction.simplex _

lemma repeat_first (C : SSet.{u}) (n : SimplexCategory) :
    repeatRow C n ≫ atFirst C n = 𝟙 _ := by
  ext j x
  change ((gamma.obj C).obj j).map (⦋0⦌.const n 0).op
    (((gamma.obj C).obj j).map (n.const ⦋0⦌ 0).op x) = x
  rw [← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp,← op_comp,
    Subsingleton.elim (⦋0⦌.const n 0 ≫ n.const ⦋0⦌ 0) (𝟙 _),op_id,CategoryTheory.Functor.map_id]
  rfl

open Strict

lemma unit_row (C : SSet.{u}) (n : SimplexCategory) :
    Functor.whiskerRight (unit C) ((evaluation _ _).obj (op n)) = insert C n := by
  ext k x
  rfl

theorem rowEquivalence (C : SSet.{u}) [C.Quasicategory] (n : SimplexCategory) :
    CategoricalEquivalence (insert C n) := by
  refine ⟨atFirst C n ≫ (zeroIso C).hom,?_,?_⟩
  · rw [insert,Category.assoc,← Category.assoc (repeatRow C n),repeat_first,
      Category.id_comp,Iso.inv_hom_id]
    exact ⟨Iso.refl _⟩
  · rw [insert,Category.assoc,← Category.assoc (zeroIso C).hom,Iso.hom_inv_id,Category.id_comp]
    apply parallel _ (firstTrivial C n)
    rw [Category.assoc,repeat_first,Category.comp_id,Category.id_comp]
end GeoVolumeTwo.MotCategoriesComparison.Reedy

namespace GeoVolumeTwo.MotCategoriesComparison
open Mot MotCategoriesQuasi Strict

lemma isShapeArrow {A B : SSet.{u}} (i : A ⟶ B) : IsShape i (shapeArrow i) :=
  ⟨by intro t j; fin_cases t <;> exact discKan _, rfl⟩

lemma shape_unique {A B : SSet.{u}} {i : A ⟶ B} {e : Relations.Arrow simplicialSpaces.{u}}
    (h : IsShape i e) : e = shapeArrow i := by
  obtain ⟨_,rfl⟩ := h
  rfl

lemma relations_tests : IsTests relations.{u} :=
  ⟨isShapeArrow _, fun _ => isShapeArrow _⟩

lemma tests_eq {s : Option ℕ → Relations.Arrow simplicialSpaces.{u}} (h : IsTests s) :
    s = relations := by
  funext j
  cases j with
  | none => exact shape_unique h.1
  | some n => exact shape_unique (h.2 n)

lemma gammaPoint_spec (C : SSet.{u}) [C.Quasicategory] : IsGamma C (gammaPoint C) :=
  ⟨fun i => coreKan (C := Mapping (stdSimplex.obj i.unop) C), rfl⟩

lemma gamma_eq {C : SSet.{u}} [C.Quasicategory] {y : Vertex simplicialSpaces.{u}}
    (h : IsGamma C y) : y = gammaPoint C := by
  obtain ⟨_,rfl⟩ := h
  rfl

end GeoVolumeTwo.MotCategoriesComparison

namespace GeoVolumeTwo.MotSegalDiagrams
open Mot MotCategoriesComparison Strict

theorem tests_conditional : Mot.SegalDiagrams.Expected.tests.{u} :=
  ⟨relations, relations_tests, fun _ h => tests_eq h⟩

theorem realization_conditional : Mot.SegalDiagrams.Expected.realization.{u} :=
  fun C _ => ⟨gammaPoint C, gammaPoint_spec C, fun _ h => gamma_eq h⟩

theorem restrictions_conditional : Mot.SegalDiagrams.Expected.restrictions.{u} :=
  fun C _ => ⟨Weighted.complete C, Weighted.segal C⟩

theorem matching_conditional : Mot.SegalDiagrams.Expected.matching.{u} :=
  fun C _ => Reedy.matching C

theorem insertion_conditional : Mot.SegalDiagrams.Expected.insertion.{u} := by
  intro C _ n
  rw [Reedy.unit_row]
  exact Reedy.rowEquivalence C n

end GeoVolumeTwo.MotSegalDiagrams

theorem _root_.«GeoVolumeTwo».«MotSegalDiagrams».«insertion» : _root_.«GeoVolumeTwo».«Mot».«SegalDiagrams».«Expected».«insertion» :=
  @_root_.«GeoVolumeTwo».«MotSegalDiagrams».«insertion_conditional»
theorem _root_.«GeoVolumeTwo».«MotSegalDiagrams».«matching» : _root_.«GeoVolumeTwo».«Mot».«SegalDiagrams».«Expected».«matching» :=
  @_root_.«GeoVolumeTwo».«MotSegalDiagrams».«matching_conditional»
theorem _root_.«GeoVolumeTwo».«MotSegalDiagrams».«realization» : _root_.«GeoVolumeTwo».«Mot».«SegalDiagrams».«Expected».«realization» :=
  @_root_.«GeoVolumeTwo».«MotSegalDiagrams».«realization_conditional»
theorem _root_.«GeoVolumeTwo».«MotSegalDiagrams».«restrictions» : _root_.«GeoVolumeTwo».«Mot».«SegalDiagrams».«Expected».«restrictions» :=
  @_root_.«GeoVolumeTwo».«MotSegalDiagrams».«restrictions_conditional»
theorem _root_.«GeoVolumeTwo».«MotSegalDiagrams».«tests» : _root_.«GeoVolumeTwo».«Mot».«SegalDiagrams».«Expected».«tests» :=
  @_root_.«GeoVolumeTwo».«MotSegalDiagrams».«tests_conditional»
