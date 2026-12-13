import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayRelativePairs
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayExtensionModels
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayStrongTransitions

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u v

namespace GeoVolumeTwo.MotDay.Restriction.Relative
open Mot Mot.Day MotYonedaFree.Transport SSet Transitions
variable {F G E : SymmetricMonoidal.{v}} {T : SSet.{v+1}}
  {j : Vertex (strong F G)} {b : T ⟶ strong F E}
  {h a : T ⟶ Mapping Δ[2] Monoidal.Ambient.{v}}

def atOne (h : T ⟶ Mapping Δ[2] Monoidal.Ambient.{v}) (x : Vertex T) :=
  SSet.yonedaEquiv (unname (h.app _ x) ≫ Monoidal.ev)

lemma face (h : T ⟶ Mapping Δ[2] Monoidal.Ambient.{v}) (x : Vertex T) (i : Fin 3) :
    Categories.δ i (atOne h x) =
      SSet.yonedaEquiv (unname ((h ≫ edgeRestriction _ i).app _ x) ≫ Monoidal.ev) := by
  apply SSet.yonedaEquiv.symm.injective
  rw [← stdSimplex.δ_comp_yonedaEquiv_symm, atOne, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, NatTrans.comp_app, ConcreteCategory.comp_apply,
    unname, unname, ← SSet.const_comp _ (edgeRestriction _ i), edgeRestriction, uncurry_pre_app]
  rfl

lemma readFamily (H : Family.{u,v} j b h) (x : Vertex T)
    {f : value F.val 1 ⟶ value G.val 1} (hj : component (F := F) (G := G) j f)
    {d : value F.val 1 ⟶ value E.val 1}
    (hd : component (F := F) (G := E) (b.app _ x) d) :
    ∃ (c : Vertex (strong G E)) (g : value G.val 1 ⟶ value E.val 1),
      (forgetEndpoints _ _).app _ c = (h ≫ edgeRestriction _ 0).app _ x ∧
      component (F := G) (G := E) c g ∧ Relations.Preserves.{v,u} g ∧
      NaturallyEquivalent d (f ≫ g) := by
  obtain ⟨c,g,e,hc,hg⟩ := H.2.2 x
  refine ⟨c,g,e,hc,hg,triangleRealizes (atOne h x) ?_ ?_ ?_⟩
  · rw [face,H.1]
    change Monoidal.Realizes (SSet.yonedaEquiv (unname ((Mapping Δ[1] Monoidal.Ambient).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op ((forgetEndpoints _ _).app _ j)) ≫ Monoidal.ev)) f
    rw [show (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 _ from Subsingleton.elim _ _,CategoryTheory.Functor.map_id]
    exact hj
  · rw [face,← e]
    exact hc
  · rw [face,H.2.1]
    exact hd


/-- Both triangles give the same comparison model at each vertex, including
the transitions that send some inputs to the basepoint. -/
lemma compareAt (H : Family.{u,v} j b h) (A : Family.{u,v} j b a)
    {f : value F.val 1 ⟶ value G.val 1} (hj : component (F := F) (G := G) j f)
    (hf : Yoneda.free.{u,v} f) (he : Presentable.{v,u} (value E.val 1)) (x : Vertex T) :
    ∃ (c r : Vertex (strong G E)) (g p : value G.val 1 ⟶ value E.val 1),
      (forgetEndpoints _ _).app _ c = (h ≫ edgeRestriction _ 0).app _ x ∧
      (forgetEndpoints _ _).app _ r = (a ≫ edgeRestriction _ 0).app _ x ∧
      component (F := G) (G := E) c g ∧ component (F := G) (G := E) r p ∧
      Relations.Preserves.{v,u} g ∧ Relations.Preserves.{v,u} p ∧
      NaturallyEquivalent p g ∧
      ∀ {n k : ℕ} (φ : Fin n → Option (Fin k)), ∃ d e : value G.val n ⟶ value E.val k,
        Monoidal.Realizes (diagonal (F := G) (G := E) c φ) d ∧
        Monoidal.Realizes (diagonal (F := G) (G := E) r φ) e ∧
        NaturallyEquivalent e d := by
  obtain ⟨d,hd⟩ := Unary.component_exists (F := F) (E := E) (b.app _ x)
  obtain ⟨c,g,l,hc,hg,s⟩ := readFamily H x hj hd
  obtain ⟨r,p,m,hr,hp,t⟩ := readFamily A x hj hd
  have w := Unary.uniqueExtension (F := F) (G := G) (E := E) f hf he hp hg
    (chain (rev t) s)
  refine ⟨c,r,g,p,l,m,hc,hr,hg,hp,w,?_⟩
  intro n k φ
  obtain ⟨d',hd',wd⟩ := Unary.compareExisting (G := G) (E := E) c hc
    (show NaturallyEquivalent g g from ⟨Iso.refl _⟩) φ
  obtain ⟨e,he',we⟩ := Unary.compareExisting (G := G) (E := E) r hr w φ
  exact ⟨d',e,hd',he',chain we (rev wd)⟩

open Mot.MappingUniversal MotMappingCore MotMappingCore.Pointwise.Comparison
lemma idReal {A : SSet.{v}} (x : Vertex Categories.{v}) (e : underlying x = A) :
    Monoidal.Realizes (Categories.σ 0 x) (𝟙 A) := by
  subst A
  exact ⟨rfl,rfl, by erw [Transitions.degenerate,eqToHom_refl,Category.id_comp,Category.id_comp]⟩

namespace Slots
open MotMappingCore MotMappingCore.Pointwise.Comparison Invariance Operations
variable {X P D U : SSet.{v}} {m k : ℕ}

abbrev choices (y : X ⟶ P) (D : SSet.{v}) (φ : Fin m → Option (Fin k)) (o : Fin k) :=
  fiberProduct (Mixed.onSlot.{u,v} y D φ o) (src _)

/-- Two coherent lists of operations, each paired with a path comparing its
restriction to the same data, can be joined over those data. Both the
operations and the comparison paths stay fixed on the prescribed subcomplex. -/
theorem join [D.Quasicategory] (y : X ⟶ P)
    (hy : ∀ n, CategoricalEquivalence (restriction.{u,v} y D n))
    (φ : Fin m → Option (Fin k)) (S : U.Subcomplex)
    (a b : ∀ o, U ⟶ choices.{u,v} y D φ o)
    (w : ∀ o, a o ≫ endpoint (Mixed.onSlot y D φ o) =
      b o ≫ endpoint (Mixed.onSlot y D φ o))
    (e : ∀ o, S.ι ≫ a o = S.ι ≫ b o) :
    ∃ H : ∀ o, U ⊗ Δ[1] ⟶ choices.{u,v} y D φ o,
      (∀ o, ι₀ ≫ H o = a o) ∧ (∀ o, ι₁ ≫ H o = b o) ∧
      (∀ o, (S.ι ▷ _) ≫ H o = fst _ _ ≫ S.ι ≫ a o) ∧
      ∀ o, H o ≫ endpoint (Mixed.onSlot y D φ o) =
        fst _ _ ≫ a o ≫ endpoint (Mixed.onSlot y D φ o) := by
  let R := Subcomplex.unionProd.pushoutObjObj S ∂Δ[1]
  have aux (o : Fin k) :
      ∃ H : U ⊗ Δ[1] ⟶ choices.{u,v} y D φ o,
        ι₀ ≫ H = a o ∧ ι₁ ≫ H = b o ∧ (S.ι ▷ _) ≫ H = fst _ _ ≫ S.ι ≫ a o ∧
        H ≫ endpoint (Mixed.onSlot y D φ o) =
          fst _ _ ≫ a o ≫ endpoint (Mixed.onSlot y D φ o) := by
    let n := Core.arity φ o
    have : (Mapping (power X n) D).Quasicategory := MotMappingCore.exponentials.2 _ _
    have : (Mapping (power P n) D).Quasicategory := MotMappingCore.exponentials.2 _ _
    have : (operations.{u,v} P D n).toSSet.Quasicategory := MotYonedaFree.fullQuasi _
    have : (source.{u,v} P D n).KanComplex := Invariance.coreKan
    have : (target X D n).KanComplex := Invariance.coreKan
    let p := Mixed.onSlot.{u,v} y D φ o
    have tr := pathTrivial p ((MotKan.homotopyTest p).mpr (coreWeak (hy n)))
    have : Mono R.ι := by
      unfold R
      rw [Subcomplex.unionProd.pushoutObjObj_ι]
      exact inferInstanceAs (Mono (Subcomplex.ι (S.unionProd ∂Δ[1])))
    have : HasLiftingProperty R.ι (endpoint p) :=
      tr _ (MorphismProperty.monomorphisms.infer_property _)
    exact MotKan.relativePath S.ι (endpoint p) R (a o) (b o) (S.ι ≫ a o)
      (fst _ _ ≫ a o ≫ endpoint p) rfl (e o).symm rfl (w o) rfl
  choose H l r f g using aux
  exact ⟨H,l,r,f,g⟩
end Slots
end GeoVolumeTwo.MotDay.Restriction.Relative

namespace GeoVolumeTwo.MotDay.Restriction.Relative.Long
open Opposite
open Mot SSet MotMappingCore MotMappingCore.Pointwise MotMappingCore.Pointwise.Comparison
open HomotopicalAlgebra

section Path
variable {A B U : SSet.{v}}

lemma directTrivial [A.KanComplex] [B.KanComplex] (p : A ⟶ B)
    (hp : Mot.WeakEquivalence p) : Mot.Kan.Trivial (direct p) := by
  have proj : Mot.Kan.Trivial (first p (tgt B)) := by
    have h : Mot.Kan.Trivial (tgt B) := endTrivial B 1
    unfold Mot.Kan.Trivial at * 
    exact MorphismProperty.of_isPullback (fiberProductSquare p (tgt B)).flip h
  have : Fibration (first p (tgt B)) := MotKan.trivialFib _ proj
  have : (proposals p).KanComplex := isFibrant_of_fibration (first p (tgt B))
  apply (MotKan.equivalence _).mpr
  constructor
  · rw [modelCategoryQuillen.fibration_iff]
    intro X Y i hi
    simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
    obtain ⟨n, ⟨j⟩⟩ := hi
    have hi := anodyneExtensions.horn_ι j
    constructor
    intro a b w
    obtain ⟨d,hd⟩ := extendKan _ hi (a ≫ first _ _)
    obtain ⟨k,hk,l,r⟩ := pathExtension _ hi b (d ≫ p) (a ≫ second _ _)
      (by rw [end_uncurry]; exact (Category.assoc ..).trans w.w)
      (by rw [end_uncurry,← Category.assoc (horn _ j).ι,hd,Category.assoc,Category.assoc,
        (fiberProductSquare p (tgt B)).w])
    rw [end_uncurry] at l r
    exact ⟨⟨pairOver d k r.symm,over_ext hd hk,l⟩⟩
  · apply (MotKan.weakIso _).mpr
    have move : MotMappingCopowers.Rel (direct p) (first p (tgt B) ≫ p) := by
      refine .rel _ _ ⟨(β_ _ _).hom ≫ uncurry (second p (tgt B)),?_,?_⟩
      · exact end_uncurry _ 0
      · rw [(fiberProductSquare p (tgt B)).w]
        exact end_uncurry _ 1
    exact (MotMappingCopowers.moveIso move).mpr
      ((MotKan.trivialIso _ proj).comp ((MotKan.weakIso _).mp hp))

lemma join [A.KanComplex] [B.KanComplex] (p : A ⟶ B)
    (hp : Mot.WeakEquivalence p) (S : U.Subcomplex)
    (a b : U ⟶ proposals p) (w : a ≫ direct p = b ≫ direct p)
    (e : S.ι ≫ a = S.ι ≫ b) :
    ∃ H : U ⊗ Δ[1] ⟶ proposals p,
      ι₀ ≫ H = a ∧ ι₁ ≫ H = b ∧
      (S.ι ▷ _) ≫ H = fst _ _ ≫ S.ι ≫ a ∧ H ≫ direct p = fst _ _ ≫ a ≫ direct p := by
  let R := Subcomplex.unionProd.pushoutObjObj S ∂Δ[1]
  have : Mono R.ι := by
    unfold R
    rw [Subcomplex.unionProd.pushoutObjObj_ι]
    exact inferInstanceAs (Mono (Subcomplex.ι (S.unionProd ∂Δ[1])))
  have : HasLiftingProperty R.ι (direct p) :=
    directTrivial p hp _ (MorphismProperty.monomorphisms.infer_property _)
  exact MotKan.relativePath S.ι (direct p) R a b (S.ι ≫ a)
    (fst _ _ ≫ a ≫ direct p) rfl e.symm rfl w rfl
end Path
end GeoVolumeTwo.MotDay.Restriction.Relative.Long

namespace GeoVolumeTwo.MotDay.Restriction.Relative.Long
open Opposite
open Mot SSet MotMappingCore MotMappingCore.Pointwise MotMappingCore.Pointwise.Comparison
open HomotopicalAlgebra


open Core Transitions
variable {n l m : SimplexCategory} {i j k : Index n}


def short (p : i ≤ j) : Vertex (flags.{v} i j) :=
  ULift.up ⟨fun _ => {i,j},monotone_const,fun _ => ⟨by simp, by simp, by
    intro x h
    rcases (show x = i ∨ x = j by simpa using h) with rfl|rfl ; exact ⟨le_rfl,p⟩; exact ⟨p,le_rfl⟩⟩⟩

def sweep (i k : Index n) (s : Flag n m) (t : Index m →o Fin 2) : Flag n m :=
  fun b => if t b = 0 then {i,k} else insert i (s b)

lemma sweepOk (p : i ≤ j) (q : j ≤ k) {s : Flag n m} (h : Admissible j k s)
    (t : Index m →o Fin 2) : Admissible i k (sweep i k s t) := by
  constructor
  · intro a b e
    have ht := t.monotone e
    unfold sweep
    split_ifs with ha hb hb
    · exact le_rfl
    · exact Set.insert_subset (by simp) (Set.singleton_subset_iff.mpr (by exact Or.inr (h.2 b).2.1))
    · omega
    · exact Set.insert_subset_insert (h.1 e)
  · intro a
    unfold sweep
    split
    · exact ⟨by simp,by simp,by
        intro x hx
        rcases (show x = i ∨ x = k by simpa using hx) with rfl|rfl ; exact ⟨le_rfl,p.trans q⟩; exact ⟨p.trans q,le_rfl⟩⟩
    · refine ⟨by simp,Or.inr (h.2 a).2.1,?_⟩
      rintro x (rfl|hx)
      · exact ⟨le_rfl,p.trans q⟩
      · exact ⟨p.trans ((h.2 a).2.2 hx).1,((h.2 a).2.2 hx).2⟩

/-- Vary all the cuts of a flag at once, from the direct action to the
composite of the first edge with the entire remaining flag. -/
def fan (p : i ≤ j) (q : j ≤ k) : flags.{v} j k ⊗ Δ[1] ⟶ flags i k where
  app _ := ↾fun x => ULift.up ⟨_,sweepOk p q x.1.down.property (stdSimplex.asOrderHom x.2)⟩
  naturality _ _ _ := rfl

lemma fanZero (p : i ≤ j) (q : j ≤ k) :
    ι₀ ≫ fan.{v} p q = SSet.const (short (p.trans q)) := rfl

def onFlags (α : n ⟶ l) (i j : Index n) :
    flags.{v} i j ⟶ flags (α.toOrderHom i) (α.toOrderHom j) where
  app _ := ↾fun x => ULift.up ⟨_,admissible_image α x.down.property⟩
  naturality _ _ _ := rfl

lemma fanNatural (p : i ≤ j) (q : j ≤ k) (α : n ⟶ l) :
    fan.{v} p q ≫ onFlags α i k =
      (onFlags α j k ▷ _) ≫ fan (α.toOrderHom.monotone p) (α.toOrderHom.monotone q) := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro x
  apply ULift.ext
  apply Subtype.ext
  funext a
  change α.toOrderHom '' sweep i k x.1.down.val (stdSimplex.asOrderHom x.2) a =
    sweep _ _ (imageFlag α x.1.down.val) (stdSimplex.asOrderHom x.2) a
  unfold sweep imageFlag
  split <;> simp

def arrow (X : cell.{v} n) (p : i ≤ j) :=
  read (X.act i j _ _ (short.{v} p).down.property)

lemma finishAct (X : cell.{v} n) (p : i ≤ j) (q : j ≤ k)
    (s : Flag n m) (h : Admissible j k s) :
    X.act i k m _ (sweepOk p q h (OrderHom.const _ 1)) =
      (stdSimplex.obj m ◁ arrow X p) ≫ X.act j k m s h := by
  apply NatTrans.ext
  funext l
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨y,z⟩ := x
  obtain ⟨α,rfl⟩ := stdSimplex.objEquiv.symm.surjective y
  let a := sweepOk p q h (OrderHom.const _ 1)
  let b := (short.{v} p).down.property
  let r := l.unop.const ⦋0⦌ 0
  have u : Admissible i j ((short.{v} p).down.val ∘ r.toOrderHom) :=
    ⟨b.1.comp r.toOrderHom.monotone,fun _ => b.2 _⟩
  have w : Admissible j k (s ∘ α.toOrderHom) :=
    ⟨h.1.comp α.toOrderHom.monotone,fun _ => h.2 _⟩
  have d : Admissible i k (sweep i k s (OrderHom.const _ 1) ∘ α.toOrderHom) :=
    ⟨a.1.comp α.toOrderHom.monotone,fun _ => a.2 _⟩
  have e := X.comp i j k l.unop _ _ _ u w d (by
    intro t
    change insert i (s _) = {i,j} ∪ s _
    ext x
    simp only [Set.mem_insert_iff,Set.mem_union,Set.mem_singleton_iff]
    have hj := (h.2 (α.toOrderHom t)).1
    grind) z
  erw [X.natural i k _ _ a _ α d,X.natural j k _ _ h _ α w,← readRun X i j _ b] at e
  have ev {A B : SSet.{v}} (f : Mot.Family m A B) (z : A.obj l) :
      run (stdSimplex.map α ▷ A ≫ f) z = f.app l (stdSimplex.objEquiv.symm α,z) := by
    change f.app l (stdSimplex.objEquiv.symm ((𝟙 _) ≫ α),z) = _
    rw [Category.id_comp]
  rw [ev,ev] at e
  exact e
end GeoVolumeTwo.MotDay.Restriction.Relative.Long

namespace GeoVolumeTwo.MotDay.Restriction.Relative.Long
open Opposite
open Mot SSet MotMappingCore MotMappingCore.Pointwise MotMappingCore.Pointwise.Comparison
open HomotopicalAlgebra

open Mot.Day MotYonedaFree.Transport Transitions
variable {n l : SimplexCategory} {i j k : Index n}
  {T U : SSet.{v+1}} {F G E : SymmetricMonoidal.{v}}

lemma lineFunctor (X : cell.{v} n) (p : i ≤ j) :
    edgeFunctor (X.restrict (line p)) = Long.arrow X p := by
  have e : imageFlag (line p) (fun _ : Index ⦋0⦌ => Set.univ) = (short.{v} p).down.val := by
    funext t
    ext x
    change (∃ a : Fin 2, a ∈ Set.univ ∧ (if a = 0 then i else j) = x) ↔ x ∈ ({i,j} : Set _)
    constructor
    · rintro ⟨a,_,rfl⟩
      fin_cases a <;> simp
    · rintro (rfl|h)
      · exact ⟨0,trivial,rfl⟩
      · exact ⟨1,trivial,h.symm⟩
  unfold edgeFunctor CoherentSimplex.restrict Long.arrow Transitions.read
  dsimp only
  congr 2

def strip (d : T ⟶ Mapping Δ[1] Monoidal.Ambient.{v}) (x : base _⦋1⦌)
    (z : T _⦋1⦌) : cell.{v} ⦋1⦌ :=
  (uncurry (uncurry d)).app _ (x,intervalEdge,z)

lemma stripConst (d : Vertex (Mapping Δ[1] Monoidal.Ambient.{v})) (x : base _⦋1⦌)
    (z : T _⦋1⦌) : strip (SSet.const d) x z =
      (uncurry (unname d)).app _ (x,intervalEdge) := by
  have c : SSet.const (X := T) d = toUnit T ≫ SSet.const (X := 𝟙_ SSet) d := rfl
  rw [strip,c,uncurry_natural_left,uncurry_natural_left,unname,uncurry_natural_left]
  rfl

lemma tileLine (h : T ⟶ Mapping Δ[2] Monoidal.Ambient.{v}) (x : base.obj (op n))
    (t : n ⟶ ⦋2⦌) (z : T.obj (op n)) (p : i ≤ j) (a : Fin 3)
    (w : line p ≫ t = SimplexCategory.δ a) :
    (tile h x t z).restrict (line p) = strip (h ≫ edgeRestriction _ a)
      (base.map (line p).op x) (T.map (line p).op z) := by
  let y : (base ⊗ (Δ[2] ⊗ T)).obj (op n) := (x,stdSimplex.objEquiv.symm t,z)
  have hline := NatTrans.naturality_apply (panel h) (line p).op y
  change tile h (base.map (line p).op x) (line p ≫ t) (T.map (line p).op z) = (tile h x t z).restrict (line p) at hline
  rw [← hline,w,strip,edgeRestriction,uncurry_pre_app,uncurry_natural_left]
  change tile h _ _ _ = tile h _ ((𝟙 _) ≫ SimplexCategory.δ a) _
  rw [Category.id_comp]
  rfl

lemma stripVertex (d : T ⟶ Mapping Δ[1] Monoidal.Ambient.{v}) (x : base _⦋1⦌)
    (z : Vertex T) :
    strip d x (T.σ 0 z) = (uncurry (unname (d.app _ z))).app _ (x,intervalEdge) := by
  have h := stripConst (T := 𝟙_ SSet) (d.app _ z) x (PUnit.unit : (𝟙_ SSet.{v+1}) _⦋1⦌)
  rw [← h,← SSet.const_comp z,strip,strip,uncurry_natural_left,uncurry_natural_left]
  change _ = (uncurry (uncurry d)).app _ (x,intervalEdge,T.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z)
  rw [show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 from Subsingleton.elim _ _]
  rfl
end GeoVolumeTwo.MotDay.Restriction.Relative.Long

namespace GeoVolumeTwo.MotDay.Restriction.Relative.Long
open Opposite
open Mot SSet MotMappingCore MotMappingCore.Pointwise MotMappingCore.Pointwise.Comparison
open Mot.SmallCategories Transitions
variable {n l : SimplexCategory} {i j k : Index n}

abbrev acts (X : cell.{v} n) (i j : Index n) :=
  letI := (X.ob j).property
  MotDay.Core.homMap X i j

def cone (X : cell.{v} n) (p : i ≤ j) (q : j ≤ k) :=
  curry ((β_ _ _).hom ≫ fan p q ≫ acts X i k)

lemma coneSrc (X : cell.{v} n) (p : i ≤ j) (q : j ≤ k) :
    cone X p q ≫ src _ = SSet.const ((acts X i k).app _ (short (p.trans q))) := by
  rw [src,← end_uncurry,cone,uncurry_curry]
  change ι₀ ≫ fan p q ≫ acts X i k = _
  rw [← Category.assoc,fanZero,const_comp]

lemma coneTgt (X : cell.{v} n) (p : i ≤ j) (q : j ≤ k) :
    letI := (X.ob k).property
    cone X p q ≫ tgt _ = acts X j k ≫ MotDay.Core.induced ((MonoidalClosed.pre (Long.arrow X p)).app _) := by
  let := (X.ob k).property
  rw [tgt,← end_uncurry,cone,uncurry_curry]
  change ι₁ ≫ fan p q ≫ acts X i k = _
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  apply Function.LeftInverse.injective (@MotDay.Core.encode_family (X.ob i).val (X.ob k).val m.unop)
  change MotDay.Core.family (MotDay.Core.encode (X.act i k _ _ (sweepOk p q x.down.property (OrderHom.const _ 1)))) =
    MotDay.Core.family (((MonoidalClosed.pre (Long.arrow X p)).app _).app _ (MotDay.Core.encode (X.act j k _ _ x.down.property)))
  rw [MotDay.Core.family_encode,MotDay.Core.family_pre,MotDay.Core.family_encode,finishAct X p q]

lemma coneNatural (X : cell.{v} l) (p : i ≤ j) (q : j ≤ k) (α : n ⟶ l) :
    cone (X.restrict α) p q = onFlags α j k ≫
      cone X (α.toOrderHom.monotone p) (α.toOrderHom.monotone q) := by
  change curry ((β_ _ _).hom ≫ fan p q ≫ onFlags α i k ≫ acts X _ _) = _
  rw [← Category.assoc (fan ..),fanNatural,Category.assoc,cone,← curry_natural_left,
    ← Category.assoc,BraidedCategory.braiding_naturality_right_assoc,Category.assoc]
end GeoVolumeTwo.MotDay.Restriction.Relative.Long

namespace GeoVolumeTwo.MotDay.Restriction.Relative.Long
open Opposite
open Mot SSet MotMappingCore MotMappingCore.Pointwise MotMappingCore.Pointwise.Comparison
open Mot.Day MotYonedaFree.Transport Transitions Operations
variable {T : SSet.{v+1}} {G E : SymmetricMonoidal.{v}} {r k : ℕ}

lemma completeTriangle {A B C : SSet.{v}} (X : cell.{v} ⦋2⦌) {p : A ⟶ B} {q : B ⟶ C}
    (hp : Monoidal.Realizes (Categories.δ 2 X) p)
    (hq : Monoidal.Realizes (Categories.δ 0 X) q) :
    ∃ d, Monoidal.Realizes (Categories.δ 1 X) d ∧ NaturallyEquivalent d (p ≫ q) := by
  obtain ⟨a,b,rfl⟩ := hp
  obtain ⟨b₂,c,rfl⟩ := hq
  let d := eqToHom a.symm ≫ edgeFunctor (Categories.δ 1 X) ≫ eqToHom c
  have hd : Monoidal.Realizes (Categories.δ 1 X) d := ⟨a,c,rfl⟩
  exact ⟨_,hd,triangleRealizes X ⟨a,b,rfl⟩ ⟨b₂,c,rfl⟩ hd⟩

lemma moving (a : T ⟶ strong G E) (z : T _⦋1⦌) (φ : Fin r → Option (Fin k))
    {p : value G.val r ⟶ value E.val k}
    (hp : Monoidal.Realizes (Transitions.diagonal (F := G) (G := E) (a.app _ (T.δ 1 z)) φ) p) :
    ∃ d, Monoidal.Realizes (strip (a ≫ forgetEndpoints _ _) (arrowOf φ).edge z) d ∧
      NaturallyEquivalent d p := by
  let e := arrowOf.{v} φ
  let I : SSet.{v+1} := Δ[1]
  let t := intervalEdge.{v+1}
  let W := base.{v} ⊗ (I ⊗ T)
  let D := uncurry (uncurry (a ≫ forgetEndpoints _ _))
  let y : W _⦋2⦌ := (base.σ 1 e.edge,I.σ 1 t,T.σ 0 z)
  have l : Monoidal.Realizes (Categories.δ 2 (D.app _ y)) p := by
    have w : W.δ 2 y = (e.edge,t,T.σ 0 (T.δ 1 z)) :=
      Prod.ext (δ_comp_σ_succ_apply 1 e.edge) (Prod.ext (δ_comp_σ_succ_apply 1 t)
        (δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) z))
    rw [← δ_naturality_apply,w]
    change Monoidal.Realizes (strip (a ≫ forgetEndpoints _ _) e.edge _) p
    rw [stripVertex]
    exact hp
  have h : Monoidal.Realizes (Categories.δ 0 (D.app _ y)) (𝟙 (value E.val k)) := by
    have w : W.δ 0 y = (base.σ 0 (base.δ 0 e.edge),(MappingCore.atEnd 1 T).app _ z) :=
      Prod.ext (δ_comp_σ_of_le_apply (i := 0) (j := 0) (by decide) e.edge)
        (Prod.ext (by ext i; fin_cases i <;> rfl) (δ_comp_σ_self_apply 0 z))
    rw [← δ_naturality_apply,w,e.tgt_eq]
    have b : (base ◁ MappingCore.atEnd 1 T) ≫ D = fst _ _ ≫ E.val :=
      (prismEquiv T G.val E.val a).property.2
    change Monoidal.Realizes (((base ◁ MappingCore.atEnd 1 T) ≫ D).app _ (base.σ 0 (Transitions.pt k),z)) _
    rw [b]
    change Monoidal.Realizes (E.val.app _ (base.σ 0 (Transitions.pt k))) _
    rw [σ_naturality_apply]
    exact idReal _ rfl
  have w : W.δ 1 y = (e.edge,t,z) :=
    Prod.ext (δ_comp_σ_self_apply 1 e.edge) (Prod.ext (δ_comp_σ_self_apply 1 t) (δ_comp_σ_succ_apply 0 z))
  have b := completeTriangle _ l h
  rw [← δ_naturality_apply,w,Category.comp_id] at b
  exact b

variable {F : SymmetricMonoidal.{v}} {j : Vertex (strong F G)}
  {b : T ⟶ strong F E} {h a : T ⟶ Mapping Δ[2] Monoidal.Ambient.{v}}

lemma movingSide (H : Family.{u,v} j b h) (z : T _⦋1⦌)
    (c : Vertex (strong G E))
    (e : (forgetEndpoints _ _).app _ c = (h ≫ edgeRestriction _ 0).app _ (T.δ 1 z))
    (φ : Fin r → Option (Fin k)) {p : value G.val r ⟶ value E.val k}
    (hp : Monoidal.Realizes (Transitions.diagonal (F := G) (G := E) c φ) p) :
    ∃ d, Monoidal.Realizes (strip (h ≫ edgeRestriction _ 0) (arrowOf φ).edge z) d ∧
      NaturallyEquivalent d p := by
  have sj : (h ≫ edgeRestriction _ 0) ≫ src _ = SSet.const (Named G.val) := by
    rw [← (faceEnds h).2.2,H.1,← const_comp j]
    exact (MappingUniversal.mem (SSet.const j)).2
  have tj : (h ≫ edgeRestriction _ 0) ≫ tgt _ = SSet.const (Named E.val) := by
    rw [← (faceEnds h).2.1,H.2.1]
    exact (MappingUniversal.mem b).2
  let d := MappingUniversal.restrictTo _ sj tj
  apply moving d z φ
  unfold Transitions.diagonal prism at hp
  rw [e] at hp
  exact hp

lemma compareMoving (H : Family.{u,v} j b h) (A : Family.{u,v} j b a)
    {f : value F.val 1 ⟶ value G.val 1} (hj : component (F := F) (G := G) j f)
    (hf : Yoneda.free.{u,v} f) (he : Presentable.{v,u} (value E.val 1))
    (z : T _⦋1⦌) (φ : Fin r → Option (Fin k)) :
    ∃ d e : value G.val r ⟶ value E.val k,
      Monoidal.Realizes (strip (h ≫ edgeRestriction _ 0) (arrowOf φ).edge z) d ∧
      Monoidal.Realizes (strip (a ≫ edgeRestriction _ 0) (arrowOf φ).edge z) e ∧
      NaturallyEquivalent e d := by
  obtain ⟨c,s,_,_,l,m,_,_,_,_,_,w⟩ := compareAt H A hj hf he (T.δ 1 z)
  obtain ⟨_,_,x,y,t⟩ := w φ
  obtain ⟨_,u,u'⟩ := movingSide H z c l φ x
  obtain ⟨_,v,v'⟩ := movingSide A z s m φ y
  exact ⟨_,_,u,v,chain v' (chain t (rev u'))⟩

lemma linearTransport {P D : SSet.{v}} [D.Quasicategory]
    {p q : power P r ⟶ D} (e : NaturallyEquivalent p q)
    (l : Operations.Linear.{u,v} p) : Operations.Linear.{u,v} q := by
  intro i a hi ha
  exact Invariance.preservesNatural (preNat e a) (l i a hi ha)

lemma movingLinear (H : Family.{u,v} j b h) (hc : Compatible.{u,v} E)
    (z : T _⦋1⦌) (r : ℕ) :
    ∃ d : value G.val r ⟶ value E.val 1,
      Monoidal.Realizes (strip (h ≫ edgeRestriction _ 0) (arrowOf (collapse r)).edge z) d ∧
      Operations.Linear.{u,v} (chart G r ≫ d) := by
  obtain ⟨c,g,e,hg,pg⟩ := H.2.2 (T.δ 1 z)
  obtain ⟨a,_,coord,diag⟩ := strongComparison (F := G) (G := E) c g hg
  obtain ⟨_,hr,_,right,_⟩ := diag (collapse r)
  obtain ⟨d,hd,wd⟩ := movingSide H z c e _ hr
  have p := preNat (chain wd (chain right (preNat (Unary.viaOperation E r) (a r)))) (chart G r)
  have q := preNat (postNat (coord r) (operation E r)) (chart G r)
  have s := postNat (chartRight G r) (tuple g r ≫ operation E r)
  simp only [Category.assoc,Category.id_comp] at p q s
  have : (value E.val 1).Quasicategory := valueQuasi E 1
  exact ⟨d,hd,linearTransport (rev (chain p (chain q s))) (mixedLinear E g hc pg r)⟩
end GeoVolumeTwo.MotDay.Restriction.Relative.Long

namespace GeoVolumeTwo.MotDay.Restriction.Relative.Long
open Opposite
open Mot SSet MotMappingCore MotMappingCore.Pointwise MotMappingCore.Pointwise.Comparison
open Mot.SmallCategories MotYonedaFree Invariance SSet.HomotopyCategory Transitions
open MotYonedaFree.Transport MotYonedaFree.Contraction

lemma reflectGood {A B : SSet.{v}} {i : A ⟶ B} [Mono i] [B.Quasicategory]
    (h : FullOnVertices i) (e : A _⦋1⦌) (g : Good (i.app _ e)) : Good e := by
  let d := Edge.mk' e
  have : IsIso (homMk (d.map i)) := (good_iff _).mp g
  obtain ⟨a,ha⟩ := representative (inv (homMk (d.map i)))
  obtain ⟨f,hf⟩ := liftEdge h (x := A.δ 0 e) (y := A.δ 1 e) a
  apply (good_iff d).mpr
  exact ⟨homMk f,liftRelation h d f (by erw [hf,ha,IsIso.hom_inv_id]),
    liftRelation h f d (by erw [hf,ha,IsIso.inv_hom_id])⟩

def subCore {A U : SSet.{v}} [A.Quasicategory] (P : Vertex A → Prop)
    (f : U ⟶ (core A).toSSet) (h : ∀ x : Vertex U, P (f.app _ x).val) :
    letI := fullQuasi P
    U ⟶ (core (fullPart A P).toSSet).toSSet := by
  letI := fullQuasi P
  let w := intoPart (P := P) (f ≫ (core A).ι) h
  exact factor w fun e => reflectGood (fullSub P) _ (coreGood (f.app _ e))

variable {n : SimplexCategory} {i j k : Index n}

lemma allCuts (X : cell.{v} n) (q : j ≤ k) (x : Vertex (Core.flags.{v} j k)) :
    NaturallyEquivalent (unname ((acts X j k).app _ x).val) (Long.arrow X q) := by
  let := (X.ob k).property
  have e : ι₁ ≫ fan.{v} (le_refl j) q = 𝟙 _ := by
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro z
    apply ULift.ext
    apply Subtype.ext
    funext a
    exact Set.insert_eq_of_mem (z.down.property.2 a).1
  have h := corePath (fan (le_refl j) q ≫ acts X j k) x
  rw [← Category.assoc,e,Category.id_comp,← Category.assoc,fanZero,const_comp] at h
  have c : (SSet.const (X := Core.flags.{v} j k) ((acts X j k).app _ (short q))).app _ x =
      (acts X j k).app _ (short q) := by
    change (core (Mapping (X.ob j).val (X.ob k).val)).toSSet.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op ((acts X j k).app _ (short q)) = _
    rw [show (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 _ from Subsingleton.elim _ _,CategoryTheory.Functor.map_id]
    rfl
  rw [c] at h
  change NaturallyEquivalent _ (unname (Core.encode (X.act j k _ _ (short.{v} q).down.property))) at h
  rw [← readEncode,unnameNamed] at h
  exact h

lemma package (X : cell.{v} n) (p : i ≤ j) (q : j ≤ k)
    (P : Vertex (Mapping (X.ob j).val (X.ob k).val) → Prop)
    (h : ∀ d, NaturallyEquivalent d (Long.arrow X q) → P (Named d)) :
    ∃ a : Core.flags j k ⟶ proposals (Core.induced (testMap (Long.arrow X p) P)),
      a ≫ first _ _ ≫ Core.induced (fullPart _ P).ι = acts X j k ∧
      a ≫ second _ _ = cone X p q ∧
      a ≫ direct _ = SSet.const ((acts X i k).app _ (short (p.trans q))) := by
  let := (X.ob k).property
  have := MotMappingCore.exponentials.2 (X.ob j).val (X.ob k).val
  let b := subCore P (acts X j k) (by
    intro x
    have w := h _ (allCuts X q x)
    rwa [namedUnname] at w)
  have e : b ≫ Core.induced (testMap (Long.arrow X p) P) = cone X p q ≫ tgt _ :=
    (coneTgt X p q).symm
  exact ⟨pairOver b (cone X p q) e,rfl,rfl,coneSrc X p q⟩
end GeoVolumeTwo.MotDay.Restriction.Relative.Long

namespace GeoVolumeTwo.MotDay.Restriction.Relative.Long
open Opposite
open Mot SSet MotMappingCore MotMappingCore.Pointwise MotMappingCore.Pointwise.Comparison
open Mot.SmallCategories MotYonedaFree Invariance SSet.HomotopyCategory Transitions
open MotYonedaFree.Transport MotYonedaFree.Contraction

open Operations Mot.Day
variable {F G : SymmetricMonoidal.{v}} {D : SSet.{v}} {r : ℕ}

lemma chartTest (x : Vertex (Mapping (value G.val r) D)) :
    admissible.{u,v} (value G.val 1) D r (((MonoidalClosed.pre (chart G r)).app D).app _ x) ↔
      allowed.{u,v} G D r x := by
  rw [Substitution.admissibleLinear,← namedUnname x,namedPre,unnameNamed,allowed,unnameNamed]

def pullChart (G : SymmetricMonoidal.{v}) (D : SSet.{v}) (r : ℕ) :
    (fullPart _ (allowed.{u,v} G D r)).toSSet ⟶ (operations.{u,v} (value G.val 1) D r).toSSet :=
  intoPart (testMap (chart G r) (allowed.{u,v} G D r)) (fun x =>
    (chartTest _).mpr (onPart (P := allowed.{u,v} G D r) x))

lemma pullChartEquivalence [D.Quasicategory] :
    CategoricalEquivalence (pullChart.{u,v} G D r) := by
  let i := (operations.{u,v} (value G.val 1) D r).ι
  let j := (fullPart _ (allowed.{u,v} G D r)).ι
  let p := intoPart (P := allowed.{u,v} G D r) (i ≫ (MonoidalClosed.pre (segalMap G.val r)).app D) (by
    intro x
    have hx := (Substitution.admissibleLinear _).mp
      (onPart (P := admissible.{u,v} (value G.val 1) D r) x)
    change Linear.{u,v} (chart G r ≫ unname (((MonoidalClosed.pre (segalMap G.val r)).app D).app _ x.val))
    rw [← namedUnname x.val,namedPre,unnameNamed]
    have e := postNat (chartRight G r) (unname x.val)
    rw [Category.assoc,Category.id_comp] at e
    exact linearTransport (rev e) hx)
  refine ⟨p,?_,?_⟩
  · apply reflectNatural (fullSub (allowed.{u,v} G D r))
    have k := whisker (preEquiv (chartLeft G r) D) j (𝟙 _)
    simp only [pre_map,pre_id,NatTrans.comp_app,NatTrans.id_app,Category.comp_id] at k
    exact k
  · apply reflectNatural (fullSub (admissible.{u,v} (value G.val 1) D r))
    have k := whisker (preEquiv (chartRight G r) D) i (𝟙 _)
    simp only [pre_map,pre_id,NatTrans.comp_app,NatTrans.id_app,Category.comp_id] at k
    exact k

lemma restrictChart [D.Quasicategory]
    {f : value F.val 1 ⟶ value G.val 1} {a : value F.val r ⟶ value G.val r}
    (ha : NaturallyEquivalent (a ≫ segalMap G.val r) (segalMap F.val r ≫ tuple f r))
    (hy : CategoricalEquivalence (restriction.{u,v} f D r)) :
    CategoricalEquivalence (testMap a (allowed.{u,v} G D r)) := by
  have h := postNat (rev ha) (chart G r)
  have l := preNat (chartLeft G r) a
  simp only [Category.assoc,Category.comp_id] at h l
  have z := whisker (preEquiv (chain h l) D) (fullPart _ (allowed.{u,v} G D r)).ι (𝟙 _)
  simp only [pre_map,NatTrans.comp_app,Category.comp_id] at z
  have m := catComp (catComp (pullChartEquivalence (G := G) (D := D) (r := r)) hy) (catPre (F.property r) D)
  unfold Operations.restriction at m
  rw [Category.assoc,← Category.assoc (pullChart ..)] at m
  apply Invariance.changeMap z
  exact m
end GeoVolumeTwo.MotDay.Restriction.Relative.Long

namespace GeoVolumeTwo.MotDay.Restriction.Relative.Long
open Opposite
open Mot SSet MotMappingCore MotMappingCore.Pointwise MotMappingCore.Pointwise.Comparison
open Mot.SmallCategories MotYonedaFree Invariance SSet.HomotopyCategory Transitions
open MotYonedaFree.Transport MotYonedaFree.Contraction

open Operations Mot.Day
variable {n : SimplexCategory} {i j k : Index n}

/-- A comparison on the full flag complex, with a trivial fibration to the
direct action. The initial edge and the moving action may have nondefinitional
identifications with their arity models. -/
def hasComparison (X : cell.{v} n) (p : i ≤ j) (q : j ≤ k) : Prop :=
  ∃ P : Vertex (Mapping (X.ob j).val (X.ob k).val) → Prop,
    Mot.Kan.Trivial (direct (Core.induced (testMap (Long.arrow X p) P))) ∧
    ∃ a : Core.flags j k ⟶ proposals (Core.induced (testMap (Long.arrow X p) P)),
      a ≫ first _ _ ≫ Core.induced (fullPart _ P).ι = acts X j k ∧
      a ≫ second _ _ = cone X p q ∧
      a ≫ direct _ = SSet.const ((acts X i k).app _ (short (p.trans q)))

lemma testTrivial {A B D : SSet.{v}} [D.Quasicategory] {f : A ⟶ B}
    {P : Vertex (Mapping B D) → Prop} (he : CategoricalEquivalence (testMap f P)) :
    Mot.Kan.Trivial (direct (Core.induced (testMap f P))) := by
  have qi : (Mapping A D).Quasicategory := MotMappingCore.exponentials.2 _ _
  have qj : (Mapping B D).Quasicategory := MotMappingCore.exponentials.2 _ _
  have fq : (fullPart _ P).toSSet.Quasicategory := fullQuasi P
  have fk : (core (fullPart _ P).toSSet).toSSet.KanComplex := coreKan
  have ks : (core (Mapping A D)).toSSet.KanComplex := coreKan
  exact directTrivial _ (coreWeak he)

lemma ofRealized {A B D : SSet.{v}} (X : cell.{v} n) (p : i ≤ j) (q : j ≤ k)
    {f : A ⟶ B} {d : B ⟶ D}
    (hf : Monoidal.Realizes (X.restrict (line p)) f)
    (hd : Monoidal.Realizes (X.restrict (line q)) d)
    (P : Vertex (Mapping B D) → Prop)
    (he : CategoricalEquivalence (testMap f P))
    (h : ∀ g, NaturallyEquivalent g d → P (Named g)) : hasComparison X p q := by
  obtain ⟨s,t,rfl⟩ := hf
  obtain ⟨_,u,rfl⟩ := hd
  change (X.ob i).val = A at s
  change (X.ob j).val = B at t
  change (X.ob k).val = D at u
  subst A B D
  simp only [eqToHom_refl,Category.id_comp,lineFunctor] at he h
  let := (X.ob k).property
  exact ⟨P,testTrivial he,package X p q P h⟩

variable {T : SSet.{v+1}} {F G E : SymmetricMonoidal.{v}} {J : Vertex (strong F G)}
  {b : T ⟶ strong F E} {h : T ⟶ Mapping Δ[2] Monoidal.Ambient.{v}}

lemma activeTile (H : Family.{u,v} J b h) (hc : Compatible.{u,v} E)
    {f : value F.val 1 ⟶ value G.val 1} (hj : component (F := F) (G := G) J f)
    (r : ℕ) (hy : CategoricalEquivalence (Operations.restriction.{u,v} f (value E.val 1) r))
    (x : base.obj (op n)) (t : n ⟶ ⦋2⦌) (z : T.obj (op n))
    (p : i ≤ j) (q : j ≤ k)
    (l : line p ≫ t = SimplexCategory.δ 2) (m : line q ≫ t = SimplexCategory.δ 0)
    (a : base.map (line p).op x = (arrowOf (some : Fin r → Option (Fin r))).edge)
    (c : base.map (line q).op x = (arrowOf (collapse r)).edge) :
    hasComparison (tile h x t z) p q := by
  have : (value E.val 1).Quasicategory := valueQuasi E 1
  obtain ⟨w,hw,coord,_⟩ := strongComparison (F := F) (G := G) J f hj
  obtain ⟨d,hd,ld⟩ := movingLinear H hc (T.map (line q).op z) r
  refine ofRealized _ p q (f := w r) (d := d) ?_ ?_ (allowed.{u,v} G (value E.val 1) r)
    (restrictChart (F := F) (G := G) (coord r) hy) ?_
  · rw [tileLine _ _ _ _ _ _ l,H.1,a,stripConst]
    exact hw r
  · rw [tileLine _ _ _ _ _ _ m,c]
    exact hd
  · intro g e
    rw [allowed,unnameNamed]
    exact linearTransport (preNat (rev e) (chart G r)) ld
end GeoVolumeTwo.MotDay.Restriction.Relative.Long

namespace GeoVolumeTwo.MotDay.Restriction.Relative.Long
open Opposite
open Mot SSet MotMappingCore MotMappingCore.Pointwise MotMappingCore.Pointwise.Comparison
open Mot.SmallCategories MotYonedaFree Invariance SSet.HomotopyCategory Transitions
open MotYonedaFree.Transport MotYonedaFree.Contraction

open Operations Mot.Day
variable {n : SimplexCategory} {i j k : Index n}
variable {A B D : SSet.{v}}

def observes (X : cell.{v} n) (p : i ≤ j) (q : j ≤ k)
    {f : A ⟶ B} {P : Vertex (Mapping B D) → Prop}
    (a : Core.flags j k ⟶ bundle f P) : Prop :=
  ∃ (s : (X.ob i).val = A) (t : (X.ob j).val = B) (u : (X.ob k).val = D),
    a ≫ readAction f P = acts X j k ≫
      eqToHom (congrArg (fun Y => (core Y).toSSet) (congrArg₂ Mapping t u)) ∧
    a ≫ second _ _ = cone X p q ≫
      eqToHom (congrArg (fun Y => Mapping Δ[1] (core Y).toSSet) (congrArg₂ Mapping s u))

lemma canonicalLine (X : cell.{v} n) (p : i ≤ j)
    (s : ((X.restrict (line p)).ob 0).val = (X.ob i).val)
    (t : ((X.restrict (line p)).ob 1).val = (X.ob j).val) :
    eqToHom s.symm ≫ edgeFunctor (X.restrict (line p)) ≫ eqToHom t = Long.arrow X p := by
  change 𝟙 _ ≫ edgeFunctor (X.restrict (line p)) ≫ 𝟙 _ = _
  rw [Category.id_comp,Category.comp_id,lineFunctor]

lemma observeRealized (X : cell.{v} n) (p : i ≤ j) (q : j ≤ k)
    {f : A ⟶ B} {d : B ⟶ D} {g : A ⟶ D}
    (hf : Monoidal.Realizes (X.restrict (line p)) f)
    (hd : Monoidal.Realizes (X.restrict (line q)) d)
    (hg : Monoidal.Realizes (X.restrict (line (p.trans q))) g)
    (P : Vertex (Mapping B D) → Prop)
    (h : ∀ w, NaturallyEquivalent w d → P (Named w)) :
    ∃ a : Core.flags j k ⟶ bundle f P, observes X p q a ∧
      a ≫ direct _ ≫ (core _).ι = SSet.const (Named g) := by
  obtain ⟨s,t,rfl⟩ := hf
  obtain ⟨t₂,u,rfl⟩ := hd
  obtain ⟨s₂,u₂,rfl⟩ := hg
  change (X.ob i).val = A at s
  change (X.ob j).val = B at t
  change (X.ob k).val = D at u
  cases s; cases t; cases u
  erw [canonicalLine X q rfl rfl] at h
  erw [canonicalLine X p rfl rfl,canonicalLine X (p.trans q) rfl rfl]
  obtain ⟨a,l,r,w⟩ := package X p q P h
  refine ⟨a,⟨rfl,rfl,rfl,?_,?_⟩,?_⟩
  · rw [eqToHom_refl,Category.comp_id]
    exact l
  · rw [eqToHom_refl,Category.comp_id]
    exact r
  · rw [← Category.assoc,w,const_comp,Long.arrow,readEncode]
    rfl

variable {T : SSet.{v+1}} {F G E : SymmetricMonoidal.{v}} {J : Vertex (strong F G)}
  {b : T ⟶ strong F E}

lemma joint (hc : Compatible.{u,v} E)
    {f : value F.val 1 ⟶ value G.val 1} (hj : component (F := F) (G := G) J f)
    (r : ℕ) (hy : CategoricalEquivalence (Operations.restriction.{u,v} f (value E.val 1) r))
    (x : base.obj (op n)) (t : n ⟶ ⦋2⦌) (z : T.obj (op n))
    (p : i ≤ j) (q : j ≤ k)
    (l : line p ≫ t = SimplexCategory.δ 2) (m : line q ≫ t = SimplexCategory.δ 0)
    (o : line (p.trans q) ≫ t = SimplexCategory.δ 1)
    (a : base.map (line p).op x = (arrowOf (some : Fin r → Option (Fin r))).edge)
    (c : base.map (line q).op x = (arrowOf (collapse r)).edge)
    (e : base.map (line (p.trans q)).op x = (arrowOf (collapse r)).edge) :
    ∃ (w : value F.val r ⟶ value G.val r) (g : value F.val r ⟶ value E.val 1),
      Monoidal.Realizes (Transitions.diagonal (F := F) (G := G) J (some : Fin r → Option (Fin r))) w ∧
      Mot.Kan.Trivial (direct (Core.induced (testMap w (allowed.{u,v} G (value E.val 1) r)))) ∧
      ∀ h, Family.{u,v} J b h →
        ∃ d : Core.flags j k ⟶ bundle w (allowed.{u,v} G (value E.val 1) r),
          observes (tile h x t z) p q d ∧ d ≫ direct _ ≫ (core _).ι = SSet.const (Named g) := by
  have : (value E.val 1).Quasicategory := valueQuasi E 1
  obtain ⟨w,hw,coord,_⟩ := strongComparison (F := F) (G := G) J f hj
  let y := T.map (line (p.trans q)).op z
  obtain ⟨_,hg⟩ := diagonalExists (F := F) (G := E) (b.app _ (T.δ 1 y)) (collapse r)
  obtain ⟨g,eg,_⟩ := moving b y _ hg
  refine ⟨w r,g,hw r,testTrivial (restrictChart (F := F) (G := G) (coord r) hy),?_⟩
  intro h H
  obtain ⟨d,hd,ld⟩ := movingLinear H hc (T.map (line q).op z) r
  refine observeRealized _ p q (d := d) ?_ ?_ ?_ _ ?_
  · rw [tileLine _ _ _ _ _ _ l,H.1,a,stripConst]
    exact hw r
  · rw [tileLine _ _ _ _ _ _ m,c]
    exact hd
  · rw [tileLine _ _ _ _ _ _ o,H.2.1,e]
    exact eg
  · intro v hv
    rw [allowed,unnameNamed]
    exact linearTransport (preNat (rev hv) (chart G r)) ld

open MotKan HomotopicalAlgebra

lemma extendCuts {U : SSet.{v}} {f : A ⟶ B} {P : Vertex (Mapping B D) → Prop}
    (ht : Mot.Kan.Trivial (direct (Core.induced (testMap f P))))
    (S : U.Subcomplex) (a b : U ⟶ bundle f P)
    (g : A ⟶ D)
    (ha : a ≫ direct _ ≫ (core _).ι = SSet.const (Named g))
    (hb : b ≫ direct _ ≫ (core _).ι = SSet.const (Named g))
    (K : (S : SSet) ⊗ Δ[1] ⟶ bundle f P)
    (l : ι₀ ≫ K = S.ι ≫ a) (r : ι₁ ≫ K = S.ι ≫ b)
    (w : K ≫ direct _ ≫ (core _).ι = SSet.const (Named g)) :
    ∃ H : U ⊗ Δ[1] ⟶ bundle f P, ι₀ ≫ H = a ∧ ι₁ ≫ H = b ∧
      (S.ι ▷ _) ≫ H = K ∧ H ≫ direct _ ≫ (core _).ι = SSet.const (Named g) := by
  let R := S.unionProd ∂Δ[1]
  let Q := Subcomplex.unionProd.isPushout S ∂Δ[1]
  let i := Subcomplex.unionProd.ι₁ S ∂Δ[1]
  let j := Subcomplex.unionProd.ι₂ S ∂Δ[1]
  have e : (S.ι ▷ (∂Δ[1] : SSet)) ≫ both a b = (S : SSet) ◁ ∂Δ[1].ι ≫ K :=
    both_ext l.symm r.symm
  let L := Q.desc _ _ e
  have hi : i ≫ L = both a b := Q.inl_desc _ _ e
  have hj : j ≫ L = K := Q.inr_desc _ _ e
  let p := direct (Core.induced (testMap f P))
  have : HasLiftingProperty R.ι p := ht _ (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq L R.ι p (fst _ _ ≫ a ≫ p) := by
    constructor
    rw [← cancel_mono (core _).ι,Category.assoc L p,Category.assoc R.ι,Category.assoc (fst ..),Category.assoc a p]
    change L ≫ direct _ ≫ (core (Mapping A D)).ι = R.ι ≫ fst _ _ ≫ a ≫ direct _ ≫ (core (Mapping A D)).ι
    rw [ha,comp_const,comp_const]
    apply Q.hom_ext
    · change i ≫ _ = i ≫ _
      rw [← Category.assoc,hi,comp_const]
      apply both_ext
      · rw [comp_const]; exact ha
      · rw [comp_const]; exact hb
    · change j ≫ _ = j ≫ _
      rw [← Category.assoc,hj,comp_const]
      exact w
  have he : U ◁ ∂Δ[1].ι ≫ sq.lift = both a b := by
    change (i ≫ R.ι) ≫ _ = _
    rw [Category.assoc,sq.fac_left,hi]
  refine ⟨sq.lift,congrArg (ins U 0 ≫ ·) he,congrArg (ins U 1 ≫ ·) he,?_,?_⟩
  · change (j ≫ R.ι) ≫ _ = _
    rw [Category.assoc,sq.fac_left,hj]
  · change sq.lift ≫ p ≫ _ = _
    rw [← Category.assoc,sq.fac_right,Category.assoc,Category.assoc]
    exact (congrArg (fst U Δ[1] ≫ ·) ha).trans (comp_const ..)

lemma observesRestrict {m : SimplexCategory} (X : cell.{v} m) (p : i ≤ j) (q : j ≤ k)
    (α : n ⟶ m) {f : A ⟶ B} {P : Vertex (Mapping B D) → Prop}
    {a : Core.flags (α.toOrderHom j) (α.toOrderHom k) ⟶ bundle f P}
    (h : observes X (α.toOrderHom.monotone p) (α.toOrderHom.monotone q) a) :
    observes (X.restrict α) p q (onFlags α j k ≫ a) := by
  obtain ⟨s,t,u,l,r⟩ := h
  refine ⟨s,t,u,?_,?_⟩
  · rw [Category.assoc,l,← Category.assoc]
    rfl
  · rw [Category.assoc,r,← Category.assoc,coneNatural]
    rfl

lemma observesUnique (X : cell.{v} n) (p : i ≤ j) (q : j ≤ k)
    {f : A ⟶ B} {P : Vertex (Mapping B D) → Prop}
    {a b : Core.flags j k ⟶ bundle f P} (ha : observes X p q a) (hb : observes X p q b) : a = b := by
  obtain ⟨s,t,u,l,r⟩ := ha
  obtain ⟨_,_,_,l',r'⟩ := hb
  apply over_ext _ (r.trans r'.symm)
  have e := l.trans l'.symm
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  apply Subtype.ext
  have d := ConcreteCategory.congr_hom (NatTrans.congr_app e m) x
  exact congrArg (fun y => y.val) d
end GeoVolumeTwo.MotDay.Restriction.Relative.Long

namespace GeoVolumeTwo.MotDay.Restriction.Relative.Long
open Opposite Mot SSet Mot.SmallCategories MotKan HomotopicalAlgebra
open MotMappingCore MotMappingCore.Pointwise MotMappingCore.Pointwise.Comparison
open MotYonedaFree MotYonedaFree.Transport Operations Mot.Day Transitions

theorem extendPairs_conditional : Expected.extendPairs.{v} := by
  intro U A B D f P ht S a b K M l r ha hb w
  let R := S.unionProd ∂Δ[1]
  let Q := Subcomplex.unionProd.isPushout S ∂Δ[1]
  let i := Subcomplex.unionProd.ι₁ S ∂Δ[1]
  let j := Subcomplex.unionProd.ι₂ S ∂Δ[1]
  have e : (S.ι ▷ (∂Δ[1] : SSet)) ≫ both a b = (S : SSet) ◁ ∂Δ[1].ι ≫ K :=
    both_ext l.symm r.symm
  let L := Q.desc _ _ e
  have hi : i ≫ L = both a b := Q.inl_desc _ _ e
  have hj : j ≫ L = K := Q.inr_desc _ _ e
  let p := direct (Core.induced (testMap f P))
  have : HasLiftingProperty R.ι p := ht _ (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq L R.ι p M := by
    constructor
    apply Q.hom_ext
    · change i ≫ _ = i ≫ _
      rw [← Category.assoc,hi]
      exact both_ext ha.symm hb.symm
    · change j ≫ _ = j ≫ _
      rw [← Category.assoc,hj]
      exact w.symm
  have he : U ◁ ∂Δ[1].ι ≫ sq.lift = both a b := by
    change (i ≫ R.ι) ≫ _ = _
    rw [Category.assoc,sq.fac_left,hi]
  refine ⟨sq.lift,congrArg (ins U 0 ≫ ·) he,congrArg (ins U 1 ≫ ·) he,?_,sq.fac_right⟩
  change (j ≫ R.ι) ≫ _ = _
  rw [Category.assoc,sq.fac_left,hj]

end GeoVolumeTwo.MotDay.Restriction.Relative.Long

namespace GeoVolumeTwo.MotDay.Restriction.Relative.Long
open Opposite Mot SSet Core
variable {n m : SimplexCategory} {i j k : Index n}

def insertBit (i j : Index n) (s : Flag n m) (t : Index m →o Fin 2) : Flag n m :=
  fun a => insert i {x | x ∈ s a ∧ (x ≠ j ∨ t a = 1)}

lemma insertBit_ok (p : i < j) (q : j < k) {s : Flag n m} (h : Admissible j k s)
    (t : Index m →o Fin 2) : Admissible i k (insertBit i j s t) := by
  constructor
  · intro a b e x hx
    rcases hx with rfl | ⟨hx,hx'⟩
    · exact Or.inl rfl
    refine Or.inr ⟨h.1 e hx, hx'.imp_right fun ht => ?_⟩
    have := t.monotone e
    omega
  · intro a
    refine ⟨Or.inl rfl,Or.inr ⟨(h.2 a).2.1, Or.inl q.ne'⟩,?_⟩
    rintro x (rfl|⟨hx,_⟩)
    · exact ⟨le_rfl,(p.trans q).le⟩
    exact ⟨p.le.trans ((h.2 a).2.2 hx).1,((h.2 a).2.2 hx).2⟩

def addBit (p : i < j) (q : j < k) : flags.{v} j k ⊗ Δ[1] ⟶ flags i k where
  app _ := ↾fun x => ULift.up ⟨_,insertBit_ok p q x.1.down.property (stdSimplex.asOrderHom x.2)⟩
  naturality _ _ _ := rfl

open scoped Classical in
def membership (j : Index n) {s : Flag n m} (h : Monotone s) : Index m →o Fin 2 :=
  ⟨fun a => if j ∈ s a then 1 else 0, by
    intro a b e
    dsimp only
    split_ifs with ha hb hb
    · exact le_rfl
    · exact False.elim (hb (h e ha))
    · decide
    · exact le_rfl⟩

lemma forget_ok (p : i.val + 1 = j.val) (q : j < k) {s : Flag n m}
    (h : Admissible i k s) : Admissible j k (fun a => insert j (s a \ {i})) := by
  constructor
  · intro a b e
    exact Set.insert_subset_insert (fun _ hx => ⟨h.1 e hx.1,hx.2⟩)
  · intro a
    refine ⟨Or.inl rfl,Or.inr ⟨(h.2 a).2.1,show k ≠ i from ((show i < j from Fin.lt_def.mpr (Nat.lt_of_succ_le p.le)).trans q).ne'⟩,?_⟩
    rintro x (rfl|⟨hx,hn⟩)
    · exact ⟨le_rfl,q.le⟩
    change x ≠ i at hn
    have ⟨l,r⟩ := (h.2 a).2.2 hx
    exact ⟨Fin.le_def.mpr (p ▸ (Fin.lt_def.mp (lt_of_le_of_ne l hn.symm) : i.val + 1 ≤ x.val)),r⟩

def splitBit (p : i.val + 1 = j.val) (q : j < k) :
    flags.{v} i k ⟶ flags j k ⊗ Δ[1] where
  app _ := ↾fun x => (ULift.up ⟨_,forget_ok p q x.down.property⟩,
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk (membership j x.down.property.1)))
  naturality _ _ _ := rfl

def bitIso (p : i.val + 1 = j.val) (q : j < k) : Cube.{v} i j k where
  hom := addBit (Fin.lt_def.mpr (Nat.lt_of_succ_le p.le)) q
  inv := splitBit p q
  hom_inv_id := by
    classical
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    rintro ⟨s,t⟩
    have ij : i ≠ j := (show i < j from Fin.lt_def.mpr (Nat.lt_of_succ_le p.le)).ne
    apply Prod.ext
    · apply ULift.ext
      apply Subtype.ext
      funext a
      ext x
      change x ∈ insert j (insertBit i j s.down.val (stdSimplex.asOrderHom t) a \ {i}) ↔ x ∈ s.down.val a
      have hj := (s.down.property.2 a).1
      have hi : i ∉ s.down.val a := fun h => (not_le.mpr (show i < j from Fin.lt_def.mpr (Nat.lt_of_succ_le p.le))) ((s.down.property.2 a).2.2 h).1
      simp only [insertBit, Set.mem_insert_iff,Set.mem_sdiff,Set.mem_singleton_iff,Set.mem_ofPred_eq]
      grind
    · apply stdSimplex.ext
      intro a
      change (if j ∈ insertBit i j s.down.val (stdSimplex.asOrderHom t) a then (1 : Fin 2) else 0) =
        stdSimplex.asOrderHom t a
      simp [insertBit,ij.symm,(s.down.property.2 a).1]
      split <;> omega
  inv_hom_id := by
    classical
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro s
    apply ULift.ext
    apply Subtype.ext
    funext a
    ext x
    change x ∈ insert i {y | y ∈ insert j (s.down.val a \ {i}) ∧
      (y ≠ j ∨ (if j ∈ s.down.val a then (1 : Fin 2) else 0) = 1)} ↔ x ∈ s.down.val a
    have hi := (s.down.property.2 a).1
    simp only [Set.mem_insert_iff,Set.mem_sdiff,Set.mem_singleton_iff,Set.mem_ofPred_eq]
    split <;> grind

theorem flagCube_conditional : Expected.flagCube.{v} := by
  intro n i j k p q
  refine ⟨bitIso p q,fun _ _ _ _ => rfl,?_⟩
  intro m s a
  constructor
  · change insertBit i j s.down.val (OrderHom.const _ 1) a = _
    simp [insertBit]
  · change insertBit i j s.down.val (OrderHom.const _ 0) a = _
    ext x
    simp [insertBit]

end GeoVolumeTwo.MotDay.Restriction.Relative.Long

namespace GeoVolumeTwo.MotDay.Restriction.Relative.Long
open Opposite Mot SSet Mot.SmallCategories MotMappingCore MotMappingCore.Pointwise
open MotMappingCore.Pointwise.Comparison MotYonedaFree MotYonedaFree.Transport
open Operations Mot.Day Transitions
variable {n : SimplexCategory} {i j k : Index n} {A B D : SSet.{v}}

lemma upperFace (C : Cube.{v} i j k) (hc : Coordinates C) (p : i ≤ j) (q : j ≤ k) :
    ι₁ ≫ C.hom = ι₁ ≫ fan p q := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro s
  apply ULift.ext
  apply Subtype.ext
  funext a
  have h := hc m.unop s ((ι₁ : Core.flags.{v} j k ⟶ _).app _ s).2 a
  refine h.trans ?_
  change insert i {x | x ∈ s.down.val a ∧ (x ≠ j ∨ (1 : Fin 2) = 1)} = insert i (s.down.val a)
  simp

def fullPath (X : cell.{v} n) (C : Cube.{v} i j k) :=
  curry ((β_ _ _).hom ≫ C.hom ≫ acts X i k)

lemma fullPath_tgt (X : cell.{v} n) (C : Cube.{v} i j k) (hc : Coordinates C)
    (p : i ≤ j) (q : j ≤ k) : fullPath X C ≫ tgt _ = cone X p q ≫ tgt _ := by
  rw [tgt,← end_uncurry,← end_uncurry,fullPath,cone,uncurry_curry,uncurry_curry]
  change ι₁ ≫ C.hom ≫ acts X i k = ι₁ ≫ fan p q ≫ acts X i k
  rw [← Category.assoc,upperFace C hc p q,Category.assoc]

lemma fullPath_src (X : cell.{v} n) (C : Cube.{v} i j k) :
    fullPath X C ≫ src _ = ι₀ ≫ C.hom ≫ acts X i k := by
  rw [src,← end_uncurry,fullPath,uncurry_curry]
  rfl

lemma pairRealized (X : cell.{v} n) (p : i ≤ j) (q : j ≤ k)
    (C : Cube.{v} i j k) (hc : Coordinates C)
    {f : A ⟶ B} {d : B ⟶ D}
    (hf : Monoidal.Realizes (X.restrict (line p)) f)
    (hd : Monoidal.Realizes (X.restrict (line q)) d)
    (P : Vertex (Mapping B D) → Prop)
    (h : ∀ w, NaturallyEquivalent w d → P (Named w)) :
    ∃ a : Core.flags j k ⟶ bundle f P, Paired X C a := by
  obtain ⟨s,t,rfl⟩ := hf
  obtain ⟨_,u,rfl⟩ := hd
  change (X.ob i).val = A at s
  change (X.ob j).val = B at t
  change (X.ob k).val = D at u
  cases s; cases t; cases u
  erw [canonicalLine X q rfl rfl] at h
  erw [canonicalLine X p rfl rfl]
  let := (X.ob k).property
  have := MotMappingCore.exponentials.2 (X.ob j).val (X.ob k).val
  let b := subCore P (acts X j k) (by
    intro x
    have w := h _ (allCuts X q x)
    rwa [namedUnname] at w)
  have e : b ≫ Core.induced (testMap (Long.arrow X p) P) = fullPath X C ≫ tgt _ :=
    (coneTgt X p q).symm.trans (fullPath_tgt X C hc p q).symm
  refine ⟨pairOver b (fullPath X C) e,rfl,rfl,rfl,acts X j k,acts X i k,
    fun _ _ => rfl,fun _ _ => rfl,?_,?_,?_⟩
  · rw [eqToHom_refl,Category.comp_id]
    rfl
  · rw [eqToHom_refl,Category.comp_id]
    rfl
  · rw [eqToHom_refl,Category.comp_id]
    exact fullPath_src X C

theorem pairedFlags_conditional : Expected.pairedFlags.{u,v} := by
  intro n i j k T F G E J b hc f hj r hy x t z p q l m o a c e adj lt C hC
  have : (value E.val 1).Quasicategory := valueQuasi E 1
  obtain ⟨w,hw,coord,_⟩ := strongComparison (F := F) (G := G) J f hj
  refine ⟨w r,hw r,testTrivial (restrictChart (F := F) (G := G) (coord r) hy),?_⟩
  intro h H
  obtain ⟨d,hd,ld⟩ := movingLinear H hc (T.map (line q).op z) r
  refine pairRealized _ p q C hC (d := d) ?_ ?_ _ ?_
  · rw [tileLine _ _ _ _ _ _ l,H.1,a,stripConst]
    exact hw r
  · rw [tileLine _ _ _ _ _ _ m,c]
    exact hd
  · intro v hv
    rw [allowed,unnameNamed]
    exact linearTransport (preNat (rev hv) (chart G r)) ld

end GeoVolumeTwo.MotDay.Restriction.Relative.Long

theorem _root_.«GeoVolumeTwo».«MotDay».«Restriction».«Relative».«Long».«extendPairs» : _root_.«GeoVolumeTwo».«MotDay».«Restriction».«Relative».«Long».«Expected».«extendPairs» :=
  @_root_.«GeoVolumeTwo».«MotDay».«Restriction».«Relative».«Long».«extendPairs_conditional»
theorem _root_.«GeoVolumeTwo».«MotDay».«Restriction».«Relative».«Long».«flagCube» : _root_.«GeoVolumeTwo».«MotDay».«Restriction».«Relative».«Long».«Expected».«flagCube» :=
  @_root_.«GeoVolumeTwo».«MotDay».«Restriction».«Relative».«Long».«flagCube_conditional»
theorem _root_.«GeoVolumeTwo».«MotDay».«Restriction».«Relative».«Long».«pairedFlags» : _root_.«GeoVolumeTwo».«MotDay».«Restriction».«Relative».«Long».«Expected».«pairedFlags» :=
  @_root_.«GeoVolumeTwo».«MotDay».«Restriction».«Relative».«Long».«pairedFlags_conditional»
