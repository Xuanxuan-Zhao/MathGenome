import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayPowerTransport
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaFreeReduction

import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMonoidal
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
noncomputable section
universe v
namespace GeoVolumeTwo.MotDayPowerTransport
open Mot MotDay.Operations MotYonedaFree MotYonedaFree.Transport
variable {A B C X : SSet.{v}}

def onMaps (A B : SSet.{v}) (n : ℕ) : Mapping A B ⟶ Mapping (power A n) (power B n) :=
  curry (collect fun i => (entry A n i ▷ Mapping A B) ≫ (ihom.ev A).app B)

lemma onMaps_named (f : A ⟶ B) (n : ℕ) :
    (onMaps A B n).app _ (Named f) = Named (tuple f n) := by
  have w : name f ≫ onMaps A B n = name (tuple f n) := by
    apply uncurry_injective
    rw [onMaps, uncurry_natural_left, uncurry_curry, name, name, uncurry_curry]
    ext m x
    funext i
    have e := uncurry_curry ((ρ_ A).hom ≫ f)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e m) ((x.1 i,x.2) : (A ⊗ 𝟙_ SSet).obj m)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app w (op ⦋0⦌)) PUnit.unit

lemma powerEquivalence {f : A ⟶ B} (h : CategoricalEquivalence f) (n : ℕ) :
    CategoricalEquivalence (tuple f n) := by
  obtain ⟨g,l,r⟩ := h
  refine ⟨tuple g n,?_,?_⟩
  · have t := transportIso (onMaps A A n) l
    rw [onMaps_named,onMaps_named] at t
    exact t
  · have t := transportIso (onMaps B B n) r
    rw [onMaps_named,onMaps_named] at t
    exact t

lemma degenerate (x : Vertex Categories.{v}) :
    edgeFunctor (Categories.σ 0 x) = 𝟙 (underlying x) := by
  ext m a
  let b : m.unop ⟶ ⦋0⦌ := SimplexCategory.const _ _ 0
  let u : Flag ⦋0⦌ ⦋0⦌ := imageFlag (SimplexCategory.σ (0 : Fin 1)) (fun _ => Set.univ)
  have g : Admissible 0 0 u := admissible_image _ (i := 0) (j := 1)
    (s := fun _ => Set.univ) ⟨monotone_const, fun _ => ⟨Set.mem_univ _, Set.mem_univ _,
      fun _ _ => ⟨Fin.zero_le _,Fin.le_last _⟩⟩⟩
  have k : Admissible 0 0 (u ∘ b.toOrderHom) := ⟨fun _ _ l => g.1 (b.toOrderHom.monotone l),fun i => g.2 (b.toOrderHom i)⟩
  have t := x.unit 0 _ _ k (fun i => by
    ext j
    have e : j = 0 := @Subsingleton.elim (Fin 1) _ j 0
    subst j
    exact iff_of_true (k.2 _).1 rfl) a
  have l := x.natural 0 0 _ u g _ b k
  unfold run at t
  rw [l] at t
  exact t

def readEdge {x y : Vertex Categories.{v}} (e : Categories.Edge x y) :
    underlying x ⟶ underlying y :=
  eqToHom (congrArg underlying e.src_eq).symm ≫ edgeFunctor e.edge ≫
    eqToHom (congrArg underlying e.tgt_eq)

lemma projectionOne (F : MonoidalDiagram.{v}) :
    Mot.projection F 1 0 = 𝟙 _ := by
  change readEdge ((nerve.edgeMk (inert 1 0)).map F) = _
  have h : inert.{v+1} 1 0 = 𝟙 _ := by
    funext j
    have e : j = 0 := @Subsingleton.elim (Fin 1) _ j 0
    subst j
    rfl
  rw [h,nerve.edgeMk_id]
  erw [SSet.Edge.map_id _ F]
  change 𝟙 _ ≫ edgeFunctor (Categories.σ 0 (F.app _ (nerveEquiv.symm ⟨1⟩))) ≫ 𝟙 _ = _
  rw [degenerate]
  rfl

def singleton (C : SSet.{v}) : C ≅ power C 1 where
  hom := collect fun _ => 𝟙 _
  inv := entry C 1 0
  hom_inv_id := rfl
  inv_hom_id := by
    ext m x
    funext i
    have e : i = 0 := Subsingleton.elim _ _
    subst i
    rfl

def vertical (F : MonoidalDiagram.{v}) (f : value F 1 ⟶ C) (n : ℕ) :
    value F n ⟶ power C n := segalMap F n ≫ tuple f n

lemma vertical_one (F : MonoidalDiagram.{v}) (f : value F 1 ⟶ C) :
    vertical F f 1 = f ≫ (singleton C).hom := by
  ext m x
  funext i
  have e : i = 0 := Subsingleton.elim _ _
  subst i
  change f.app m ((Mot.projection F 1 0).app m x) = f.app m x
  rw [projectionOne]
  rfl

def pick (C : SSet.{v}) (n : ℕ) (i : Fin n) : power C n ⟶ power C 1 :=
  entry C n i ≫ (singleton C).hom

lemma square (F : MonoidalDiagram.{v}) (f : value F 1 ⟶ C) (n : ℕ) (i : Fin n) :
    Mot.projection F n i ≫ vertical F f 1 = vertical F f n ≫ pick C n i := by
  rw [vertical_one]
  rfl

abbrev Base := nerve PointedArity.{v+1}

lemma allCoordinates (D : SymmetricMonoidal.{v}) (h : ∀ n, value D.val n = power C n) :
    Coordinates D C := by
  intro n x i
  let a := SimplexCategory.const ⦋0⦌ n i
  have e : Base.map a.op x = nerveEquiv.symm (x.obj i) := by
    apply nerveEquiv.injective
    rw [Equiv.apply_symm_apply]
    rfl
  have l := NatTrans.naturality_apply D.val a.op x
  rw [e] at l
  exact (congrArg underlying l.symm).trans (h (x.obj i).size)

def tupleIso (p : A ≅ B) (n : ℕ) : power A n ≅ power B n where
  hom := tuple p.hom n
  inv := tuple p.inv n
  hom_inv_id := by
    change tuple (p.hom ≫ p.inv) n = _
    rw [Iso.hom_inv_id]
    rfl
  inv_hom_id := by
    change tuple (p.inv ≫ p.hom) n = _
    rw [Iso.inv_hom_id]
    rfl

lemma segal (D : MonoidalDiagram.{v}) (h : ∀ n, value D n = power C n)
    (s : ∀ n i, (eqToIso (h n)).inv ≫ Mot.projection D n i ≫ (eqToIso (h 1)).hom =
      pick C n i) (n : ℕ) : CategoricalEquivalence (segalMap D n) := by
  let p := singleton C ≪≫ (eqToIso (h 1)).symm
  let q := eqToIso (h n) ≪≫ tupleIso p n
  have w (i : Fin n) : Mot.projection D n i = q.hom ≫ entry _ _ i := by
    apply (cancel_epi (eqToIso (h n)).inv).mp
    apply (cancel_mono (eqToIso (h 1)).hom).mp
    rw [Category.assoc,s]
    change _ = ((eqToIso (h n)).inv ≫
      ((eqToIso (h n)).hom ≫ tuple p.hom n) ≫ entry _ _ i) ≫ _
    rw [Category.assoc (eqToIso (h n)).hom,Iso.inv_hom_id_assoc]
    change _ = (entry C n i ≫ (singleton C).hom ≫ (eqToIso (h 1)).inv) ≫ _
    simp [pick]
  have e : segalMap D n = q.hom := by
    ext m x
    funext i
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (w i) m) x
  rw [e]
  refine ⟨q.inv,?_,?_⟩
  · rw [Iso.hom_inv_id]; exact ⟨Iso.refl _⟩
  · rw [Iso.inv_hom_id]; exact ⟨Iso.refl _⟩

open Mot.MappingCore

abbrev Cylinder := (Δ[1] ⊗ Base.{v} : SSet.{v+1})

def side (H : Cylinder.{v} ⟶ Categories.{v}) (n : ℕ) : Categories.{v} _⦋1⦌ :=
  SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const (nerveEquiv.symm (⟨n⟩ : PointedArity.{v+1}))) ≫ H)

lemma extract {F D : SymmetricMonoidal.{v}} (H : Cylinder.{v} ⟶ Categories.{v})
    (l : atEnd 0 _ ≫ H = F.val) (r : atEnd 1 _ ≫ H = D.val)
    (f : value F.val 1 ⟶ value D.val 1) (h : Monoidal.Realizes (side H 1) f) :
    ∃ k : Vertex (Day.strong F D), Day.component (F := F) (G := D) k f := by
  let p := curry ((β_ Base Δ[1]).hom ≫ H)
  have e (i : Fin 2) : name p ≫ evalAt Monoidal.Ambient 1 i =
      SSet.const (Named (atEnd i _ ≫ H)) := by
    have a : name p ≫ evalAt Monoidal.Ambient 1 i = atVertex 1 i ≫ p := by
      rw [evalAt, ← Category.assoc, leftUnitor_inv_naturality,
        Category.assoc, ← Category.assoc (𝟙_ SSet ◁ name p),
        whisker_exchange, Category.assoc, ← uncurry_natural_left, Category.comp_id,
        name, uncurry_curry]
      rfl
    rw [a]
    have b : atVertex 1 i ≫ p = name (atEnd i _ ≫ H) := by
      apply uncurry_injective
      unfold p
      rw [uncurry_natural_left,uncurry_curry,name,uncurry_curry]
      rfl
    rw [b]
    ext m x
    exact NatTrans.naturality_apply (name _) (SimplexCategory.const m.unop ⦋0⦌ 0).op PUnit.unit
  have u : unname (Named p) = p := by
    have c : SSet.const (X := 𝟙_ SSet) (Named p) = name p := by
      ext m x
      exact (NatTrans.naturality_apply (name p) (SimplexCategory.const m.unop ⦋0⦌ 0).op
        PUnit.unit).symm
    rw [unname,c,name,uncurry_curry,← Category.assoc,Iso.inv_hom_id,Category.id_comp]
  refine ⟨⟨(PUnit.unit,Named p),Prod.ext ?_ ?_⟩,?_⟩
  · have b := e 0
    rw [l] at b
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app b (op ⦋0⦌)) PUnit.unit).symm
  · have b := e 1
    rw [r] at b
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app b (op ⦋0⦌)) PUnit.unit).symm
  · change Monoidal.Realizes (SSet.yonedaEquiv (unname (Named p) ≫ Monoidal.ev)) f
    rw [u]
    unfold Monoidal.ev MappingCore.evaluate
    rw [← Category.assoc,leftUnitor_inv_naturality,Category.assoc,
      ← Category.assoc (𝟙_ SSet ◁ p),whisker_exchange,Category.assoc,
      ← uncurry_natural_left,Category.comp_id]
    unfold p
    rw [uncurry_curry]
    exact h

/-- Data needed from the extension of the inert squares. -/
def Extends (F : MonoidalDiagram.{v}) (f : value F 1 ⟶ C) : Prop :=
  ∃ (H : Cylinder.{v} ⟶ Categories.{v}) (D : MonoidalDiagram.{v})
    (h : ∀ n, value D n = power C n),
    atEnd 0 _ ≫ H = F ∧ atEnd 1 _ ≫ H = D ∧
    (∀ n i, (eqToIso (h n)).inv ≫ Mot.projection D n i ≫ (eqToIso (h 1)).hom =
      pick C n i) ∧
    Monoidal.Realizes (side H 1) (vertical F f 1 ≫ (eqToIso (h 1)).inv)

lemma package (F : SymmetricMonoidal.{v}) (f : value F.val 1 ⟶ C)
    (w : Extends F.val f) :
    ∃ (D : SymmetricMonoidal.{v}) (c : Coordinates D C)
      (k : Vertex (Day.strong F D)),
      Strict c ∧ Day.component (F := F) (G := D) k (f ≫ single c) := by
  obtain ⟨H,G,h,l,r,s,z⟩ := w
  let D : SymmetricMonoidal := ⟨G,segal G h s⟩
  let c : Coordinates D C := allCoordinates D h
  rw [vertical_one,Category.assoc] at z
  obtain ⟨k,hk⟩ := extract (F := F) (D := D) H l r (f ≫ single c) z
  refine ⟨D,c,k,?_,hk⟩
  intro n i
  exact (congrArg (· ≫ entry C 1 0) (s n i)).trans rfl

lemma reduce (extend : ∀ (F : SymmetricMonoidal.{v}) (C : SSet.{v}) [C.Quasicategory]
    (f : value F.val 1 ⟶ C), (∀ n, CategoricalEquivalence (vertical F.val f n)) →
    Extends F.val f) : Expected.transport.{v} := by
  intro F X C _ _ e r he hr
  obtain ⟨g,l,t⟩ := he
  have hg : CategoricalEquivalence g := ⟨e,t,l⟩
  have hf := catComp hg hr
  obtain ⟨D,c,k,s,b⟩ := package F (g ≫ r)
    (extend F C _ (fun n => catComp (F.property n) (powerEquivalence hf n)))
  refine ⟨D,c,k,_,s,b,?_⟩
  have w := whisker l (𝟙 X) (r ≫ single c)
  simpa only [Category.assoc,Category.id_comp] using w

lemma categoriesQuasi (a : Monoidal.Expected.ambient.{v}) : Categories.{v}.Quasicategory := by
  obtain ⟨κ,h⟩ := a.1
  have : Monoidal.Ambient.{v}.Quasicategory := h.1
  have id : diagonal Base Categories.{v} ≫ Monoidal.ev = 𝟙 _ := by
    unfold Monoidal.ev MappingCore.evaluate diagonal
    rw [← Category.assoc,leftUnitor_inv_naturality,Category.assoc,
      ← Category.assoc (𝟙_ SSet ◁ _),whisker_exchange,Category.assoc,
      ← uncurry_natural_left,Category.comp_id,uncurry_curry]
    rfl
  constructor
  intro n i p l r
  obtain ⟨z,hz⟩ := SSet.Quasicategory.hornFilling l r (p ≫ diagonal Base Categories)
  exact ⟨z ≫ Monoidal.ev,by rw [← Category.assoc,← hz,Category.assoc,id,Category.comp_id]⟩

namespace Extension
open MotMappingCore Pointwise Pointwise.Dec SSet
variable {J E T : SSet.{v}}

def start (n : ℕ) : ⦋1⦌ ⟶ ⦋n+1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => ⟨i.val, by change _ < n+2; have h : i.val < 2 := i.isLt; omega⟩,fun _ _ h => h⟩

lemma start_face (n : ℕ) :
    start n ≫ SimplexCategory.δ (Fin.last (n+2)) = start (n+1) := by
  ext i : 3
  change (Fin.last (n+2)).succAbove ((start n).toOrderHom i) = _
  rw [Fin.succAbove_last]
  rfl

lemma special
    (n : ℕ) [E.Quasicategory] [T.Quasicategory] (p : E ⟶ T) [InnerFibration p]
    (x : Fin (n+3) → E _⦋n+1⦌) (y : T _⦋n+2⦌)
    (c : Compat 0 x) (w : ∀ j, j ≠ 0 → p.app _ (x j) = T.δ j y)
    (h : Good (E.map (start n).op (x (Fin.last _)))) :
    ∃ z : E _⦋n+2⦌, (∀ j, j ≠ 0 → E.δ j z = x j) ∧ p.app _ z = y := by
  induction n generalizing E T with
  | zero =>
    have a : start 0 = 𝟙 _ := rfl
    rw [a,op_id,E.map_id] at h
    obtain ⟨z,l,r,s⟩ := relativeTwo p (x 2) (x 1) h
      (c 1 2 (by decide) (by decide) (by decide)) y
      (w 2 (by decide)).symm (w 1 (by decide)).symm
    exact ⟨z,by intro j hj; fin_cases j; contradiction; exact r; exact l,s⟩
  | succ n ih =>
    let a : Fin (n+3) → (dec E) _⦋n+1⦌ := fun j => x j.castSucc
    let b : (fiberProduct p (drop T)) _⦋n+2⦌ :=
      ⟨(x (Fin.last _),y),w (Fin.last _) (by simp)⟩
    have d (j : Fin (n+3)) (hj : j ≠ 0) :
        (drop E).app _ (a j) = E.δ j (x (Fin.last _)) :=
      c j.castSucc (Fin.last _) (by simpa) (by simp) (Fin.castSucc_lt_last _)
    have g : Good ((dec E).map (start n).op (a (Fin.last _))) := by
      apply MotMappingPointwise.dropReflect
      rw [NatTrans.naturality_apply,d _ (by simp)]
      change Good (E.map _ (E.map _ _))
      rw [← ConcreteCategory.comp_apply,← E.map_comp,← op_comp,start_face]
      exact h
    have k : Compat (C := dec E) 0 a := by
      intro j l hj hl e
      rw [face,face]
      exact c _ _ (by simpa using hj) (by simpa using hl) (Fin.castSucc_lt_castSucc_iff.mpr e)
    obtain ⟨z,u,v⟩ := ih (relative p) a b k (fun j hj =>
      Subtype.ext (Prod.ext (d j hj) ((w j.castSucc (by simpa)).trans (face T j y).symm))) g
    refine ⟨z,?_,congrArg (fun t => t.val.2) v⟩
    intro j hj
    induction j using Fin.lastCases with
    | last => exact congrArg (fun t => t.val.1) v
    | cast j => exact (face E j z).symm.trans (u j (by simpa using hj))

open MotMappingColimits.Shuffle Prism
variable {n : ℕ}

lemma fillFirst [E.Quasicategory] (a : (Λ[n+2,0] : SSet) ⟶ E)
    (h : Good (E.map (start n).op (SSet.yonedaEquiv
      (horn.ι 0 (Fin.last (n+2)) (by simp) ≫ a)))) :
    ∃ g : Δ[n+2] ⟶ E, Λ[n+2,0].ι ≫ g = a := by
  classical
  let f (i : Fin (n+3)) (e : i ≠ 0) := SSet.yonedaEquiv (horn.ι 0 i e ≫ a)
  let x (i : Fin (n+3)) := if e : i ≠ 0 then f i e else f (Fin.last _) (by simp)
  have w (i) (e : i ≠ 0) : x i = SSet.yonedaEquiv (horn.ι 0 i e ≫ a) := dite_eq_left e
  have c : Compat 0 x := by
    intro j k hj hk l
    rw [w j hj,w k hk,← stdSimplex.yonedaEquiv_δ_comp,← stdSimplex.yonedaEquiv_δ_comp]
    exact congrArg SSet.yonedaEquiv ((horn.IsCompatible.of_hom a).δ_pred_comp j k hj hk l)
  have : InnerFibration (toUnit E) :=
    (quasicategory_iff_of_isTerminal _ CartesianMonoidalCategory.isTerminalTensorUnit).mp inferInstance
  have := unitKan.{v}
  obtain ⟨z,u,_⟩ := special n (toUnit E) x PUnit.unit c (fun _ _ => rfl)
    (by rw [w _ (by simp)]; exact h)
  refine ⟨SSet.yonedaEquiv.symm z,?_⟩
  apply horn.hom_ext'
  intro j hj
  rw [← Category.assoc,horn.ι_ι,stdSimplex.δ_comp_yonedaEquiv_symm,u _ hj,w _ hj,
    Equiv.symm_apply_apply]

def Part (n k : ℕ) : (Grid.{v} n).Subcomplex where
  obj _ := {z | Stage k z}
  map f _ h := stable f h

def hinge (i : Fin (n+1)) : (Λ[n+1,i.castSucc] : SSet.{v}) ⟶ (Part n (i.val+1) : SSet) where
  app _ := ↾fun x => ⟨(piece i).app _ x.val,(pieceOld i _).mp x.property⟩
  naturality := by
    intro m l f
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    exact NatTrans.naturality_apply (piece i) f x.val

lemma advance (i : Fin (n+1)) (p : (Part n (i.val+1) : SSet) ⟶ E) (g : Δ[n+1] ⟶ E)
    (e : Λ[n+1,i.castSucc].ι ≫ g = hinge i ≫ p) :
    ∃ q : (Part n i.val : SSet) ⟶ E, ∀ m (z : Chain n m) h h',
      q.app m ⟨z,h⟩ = p.app m ⟨z,h'⟩ := by
  classical
  let val {m} (z : Chain n m) :=
    if h : Stage (i.val+1) z then p.app m ⟨z,h⟩ else g.app m (idx z)
  have old {m} (z : Chain n m) (h : Stage (i.val+1) z) :
      val z = p.app m ⟨z,h⟩ := dite_eq_left h
  have cell {m} (x : (Δ[n+1] : SSet).obj m) :
      val ((piece i).app m x) = g.app m x := by
    by_cases h : Stage (i.val+1) ((piece i).app m x)
    · rw [old _ h]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app e m)
        (⟨x,(pieceOld i x).mpr h⟩ : (Λ[n+1,i.castSucc] : SSet).obj m)).symm
    · unfold val
      rw [dite_eq_right h,idx_piece]
  refine ⟨{app := fun _ => ↾fun x => val x.val, naturality := ?_},fun _ z _ h => old z h⟩
  intro m l f
  apply ConcreteCategory.hom_ext
  rintro ⟨z,hz⟩
  change val ((Grid n).map f z) = E.map f (val z)
  by_cases h : Stage (i.val+1) z
  · rw [old z h,old _ (stable f h)]
    exact NatTrans.naturality_apply p f (⟨z,h⟩ : (Part n (i.val+1) : SSet).obj m)
  · have t := piece_idx i z (newFits i z hz h)
    generalize idx z = x at t
    subst z
    rw [← NatTrans.naturality_apply,cell,cell,NatTrans.naturality_apply]

def corner (n : ℕ) : Chain.{v} (n+1) (op ⦋1⦌) :=
  (stdSimplex.objEquiv.symm (𝟙 _),stdSimplex.const _ 0 _)

lemma corner_mem (n : ℕ) : (corner.{v} n).2 ∈ ∂Δ[n+1].obj _ := by
  rw [mem_boundary_iff_notMem_range]
  refine ⟨Fin.last _,?_⟩
  rintro ⟨j,e⟩
  change (0 : Fin (n+2)) = Fin.last _ at e
  simp at e

lemma corner_eq (n : ℕ) :
    (SSet.yonedaEquiv (stdSimplex.map (start n) ≫
      horn.ι 0 (Fin.last (n+2)) (by simp) ≫ hinge (0 : Fin (n+2)))).val =
      corner.{v} n := by
  apply Prod.ext
  · apply stdSimplex.ext
    intro i
    fin_cases i <;> rfl
  · apply stdSimplex.ext
    intro i
    fin_cases i <;> rfl

lemma initialHorn [E.Quasicategory] (p : (Part (n+1) 1 : SSet) ⟶ E)
    (h : Good (p.app _ ⟨corner n,.inl (corner_mem n)⟩)) :
    ∃ g : Δ[n+2] ⟶ E, Λ[n+2,0].ι ≫ g = hinge (0 : Fin (n+2)) ≫ p := by
  apply fillFirst
  rw [SSet.yonedaEquiv_naturality]
  let z := SSet.yonedaEquiv (stdSimplex.map (start n) ≫
      horn.ι 0 (Fin.last (n+2)) (by simp) ≫ hinge (0 : Fin (n+2)))
  have hz : z = (⟨corner n,.inl (corner_mem n)⟩ : (Part (n+1) 1 : SSet.{v}) _⦋1⦌) :=
    Subtype.ext (corner_eq n)
  change Good (p.app _ z)
  rwa [hz]

lemma traverse [E.Quasicategory] (d : (Part (n+1) (n+2) : SSet) ⟶ E)
    (h : Good (d.app _ ⟨corner n,.inl (corner_mem n)⟩)) :
    ∃ g : Grid (n+1) ⟶ E, ∀ m (z : Chain (n+1) m) h, g.app m z = d.app m ⟨z,h⟩ := by
  have claim (k : ℕ) (l : k ≤ n+2) :
      ∃ p : (Part (n+1) k : SSet) ⟶ E, ∀ m (z : Chain (n+1) m) h h',
        p.app m ⟨z,h⟩ = d.app m ⟨z,h'⟩ := by
    induction l using Nat.decreasingInduction with
    | self => exact ⟨d,fun _ _ _ _ => rfl⟩
    | of_succ k l ih =>
      obtain ⟨p,w⟩ := ih
      let i : Fin (n+2) := ⟨k,l⟩
      have fill : ∃ g : Δ[n+2] ⟶ E, Λ[n+2,i.castSucc].ι ≫ g = hinge i ≫ p := by
        by_cases e : k = 0
        · subst k
          apply initialHorn p
          exact (congrArg Good (w _ (corner n) (.inl (corner_mem n)) (.inl (corner_mem n)))).mpr h
        · obtain ⟨g,hg⟩ := Quasicategory.hornFilling
            (show 0 < i.castSucc by simp [i,Fin.lt_def]; omega)
            (Fin.castSucc_lt_last _) (hinge i ≫ p)
          exact ⟨g,hg.symm⟩
      obtain ⟨g,e⟩ := fill
      obtain ⟨q,t⟩ := advance i p g e
      refine ⟨q,fun m z a b => ?_⟩
      have r : Stage (k+1) z := Or.imp_right (fun v j hj => Nat.le_trans l (v j hj))
        (show Stage (n+2) z from b)
      exact (t m z a r).trans (w m z r b)
  obtain ⟨p,w⟩ := claim 0 (Nat.zero_le _)
  let j : Grid (n+1) ⟶ (Part (n+1) 0 : SSet.{v}) :=
    { app _ := ↾fun z => ⟨z,.inr fun _ _ => Nat.zero_le _⟩
      naturality _ _ _ := rfl }
  exact ⟨j ≫ p,fun m z h => w m z _ h⟩

open Mot.MappingCore

lemma prismFill [E.Quasicategory] (a : Δ[n+1] ⟶ E)
    (b : Δ[1] ⊗ (∂Δ[n+1] : SSet) ⟶ E)
    (w : atEnd 0 _ ≫ b = ∂Δ[n+1].ι ≫ a)
    (h : Good (b.app _ ((corner n).1,⟨(corner n).2,corner_mem n⟩))) :
    ∃ g : Grid (n+1) ⟶ E, atEnd 0 _ ≫ g = a ∧ (Δ[1] ◁ ∂Δ[n+1].ι) ≫ g = b := by
  classical
  let v {m} (z : Chain (n+1) m) := if t : z.2 ∈ ∂Δ[n+1].obj m then
    b.app _ (z.1,⟨z.2,t⟩) else a.app _ z.2
  have side {m} (z : Chain (n+1) m) (t : z.2 ∈ ∂Δ[n+1].obj m) :
      v z = b.app _ (z.1,⟨z.2,t⟩) := dite_eq_left t
  have bottom {m} (x : (Δ[n+1] : SSet.{v}).obj m) : v ((atEnd 0 Δ[n+1]).app m x) = a.app m x := by
    unfold v
    split_ifs with t
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app w m) (⟨x,t⟩ : (∂Δ[n+1] : SSet).obj m)
    · rfl
  have nat {m l} (f : m ⟶ l) (z : Chain (n+1) m) (u : Stage (n+2) z) :
      v ((Grid _).map f z) = E.map f (v z) := by
    rcases u with u|u
    · rw [side z u,side ((Grid _).map f z) ((∂Δ[n+1]).map f u)]
      exact NatTrans.naturality_apply b f
        ((z.1,⟨z.2,u⟩) : (Δ[1] ⊗ (∂Δ[n+1] : SSet)).obj m)
    · have t := MotMappingColimits.Shuffle.first z u
      generalize z.2 = x at t
      subst z
      rw [← NatTrans.naturality_apply,bottom,bottom,NatTrans.naturality_apply]
  let p : (Part (n+1) (n+2) : SSet) ⟶ E :=
    {app _ := ↾fun x => v x.val
     naturality := by intro m l f; ext x; exact nat f x.val x.property}
  obtain ⟨g,hg⟩ := traverse p ((congrArg Good (side _ (corner_mem n))).mpr h)
  refine ⟨g,?_,?_⟩
  · ext m x
    exact (hg _ ((atEnd 0 Δ[n+1]).app m x)
      (.inr fun _ e => False.elim ((by decide : (0 : Fin 2) ≠ 1) e))).trans (bottom x)
  · ext m x
    exact (hg _ (x.1,x.2.val) (.inl x.2.property)).trans (side _ x.2.property)

def invertible (x : Vertex (Mapping Δ[1] E)) : Prop :=
  Good (SSet.yonedaEquiv (unname x))

abbrev equivalences (E : SSet.{v}) := fullPart (Mapping Δ[1] E) invertible

lemma edge_at (a : J ⟶ Mapping Δ[1] E) (x : Vertex J) :
    unname (a.app _ x) = lift (𝟙 Δ[1]) (SSet.const x) ≫ uncurry a := by
  rw [unname,← SSet.const_comp,uncurry_natural_left,← Category.assoc]
  rfl

lemma extendsArrow [E.Quasicategory] (a : (∂Δ[n+1] : SSet) ⟶ Mapping Δ[1] E)
    (b : Δ[n+1] ⟶ E) (e : a ≫ evalAt E 1 0 = ∂Δ[n+1].ι ≫ b)
    (h : ∀ x : Vertex (∂Δ[n+1] : SSet), invertible (a.app _ x)) :
    ∃ g : Δ[n+1] ⟶ Mapping Δ[1] E, ∂Δ[n+1].ι ≫ g = a ∧ g ≫ evalAt E 1 0 = b := by
  let x : Vertex (∂Δ[n+1] : SSet.{v}) := ⟨stdSimplex.const _ 0 _,by
    rw [mem_boundary_iff_notMem_range]
    refine ⟨Fin.last _,?_⟩
    rintro ⟨j,t⟩
    change (0 : Fin (n+2)) = Fin.last _ at t
    simp at t⟩
  have t := h x
  rw [invertible,edge_at] at t
  obtain ⟨g,l,r⟩ := prismFill b (uncurry a) ((end_uncurry a 0).trans e) t
  refine ⟨curry g,?_,?_⟩
  · rw [← curry_natural_left,r,curry_uncurry]
  · rw [← end_uncurry,uncurry_curry,l]

lemma evalTrivial (E : SSet.{v}) [E.Quasicategory] :
    Kan.Trivial ((equivalences E).ι ≫ evalAt E 1 0) := by
  apply (MotKan.boundary _).mp
  intro n
  refine ⟨fun {a b} w => ?_⟩
  cases n with
  | zero =>
    let g := curry (snd Δ[1] Δ[0] ≫ b)
    have hg (x : Vertex Δ[0]) : invertible (g.app _ x) := by
      rw [invertible,edge_at]
      unfold g
      rw [uncurry_curry,← Category.assoc,lift_snd,SSet.const_comp]
      convert goodConstant E (b.app _ x) using 1
      apply SSet.yonedaEquiv.symm.injective
      rw [Equiv.symm_apply_apply,← stdSimplex.σ_comp_yonedaEquiv_symm,yonedaEquiv_symm_zero,comp_const]
    have h₀ : Limits.IsInitial (∂Δ[0] : SSet.{v}) := by
      rw [boundary_zero]; exact Subcomplex.isInitialBot
    refine ⟨⟨intoPart g hg,h₀.hom_ext _ _,?_⟩⟩
    change g ≫ evalAt E 1 0 = b
    rw [← end_uncurry]
    unfold g
    rw [uncurry_curry]
    rfl
  | succ n =>
    obtain ⟨g,l,r⟩ := extendsArrow (a ≫ (equivalences E).ι) b
      (by rw [Category.assoc];exact w.w) (fun x => onPart (a.app _ x))
    have hg (x : Vertex Δ[n+1]) : invertible (g.app _ x) := by
      have hx : x ∈ ∂Δ[n+1].obj _ := by
        rw [mem_boundary_iff_notMem_range]
        by_contra! s
        have h : Function.Surjective (stdSimplex.asOrderHom x) := s
        have := Fintype.card_le_of_surjective _ h
        simp at this
      have t := ConcreteCategory.congr_hom (NatTrans.congr_app l _)
        (⟨x,hx⟩ : Vertex (∂Δ[n+1] : SSet))
      exact (congrArg invertible t).mpr (onPart (a.app _ _))
    refine ⟨⟨intoPart g hg,?_,r⟩⟩
    apply (cancel_mono (equivalences E).ι).mp
    rw [Category.assoc]
    exact l

theorem extend [E.Quasicategory] {K : SSet.{v}} (i : K ⟶ J) [Mono i]
    (F : J ⟶ E) (p : K ⟶ Mapping Δ[1] E)
    (s : p ≫ evalAt E 1 0 = i ≫ F)
    (h : ∀ x : Vertex K, invertible (p.app _ x)) :
    ∃ H : Δ[1] ⊗ J ⟶ E, atEnd 0 _ ≫ H = F ∧ Δ[1] ◁ i ≫ H = uncurry p := by
  let q := intoPart p h
  have := evalTrivial E i (MorphismProperty.monomorphisms.infer_property i)
  let sq : CommSq q i ((equivalences E).ι ≫ evalAt E 1 0) F := ⟨s⟩
  refine ⟨uncurry (sq.lift ≫ (equivalences E).ι),?_,?_⟩
  · rw [end_uncurry,Category.assoc,sq.fac_right]
  · rw [← uncurry_natural_left,← Category.assoc,sq.fac_left]
    rfl

end Extension

namespace Cells
open MotMappingCore Pointwise SSet
abbrev Obj := {A : SSet.{v} // A.Quasicategory}
abbrev Simplex (n : ℕ) := CoherentSimplex SSet.Quasicategory.{v} true ⦋n⦌

lemma upper {n m : SimplexCategory} {i j : Mot.Index n} {s : Mot.Flag n m}
    (h : Admissible i j s) : i ≤ j := ((h.2 0).2.2 (h.2 0).1).2

lemma idAct {n} (T : Simplex.{v} n) (i : Mot.Index ⦋n⦌) {m} {s : Mot.Flag ⦋n⦌ m}
    (h : Admissible i i s) : T.act i i m s h = snd _ _ := by
  ext l z
  obtain ⟨a,x⟩ := z
  obtain ⟨a,rfl⟩ := stdSimplex.objEquiv.symm.surjective a
  have k : Admissible i i (s ∘ a.toOrderHom) :=
    ⟨h.1.comp a.toOrderHom.monotone,fun j => h.2 _⟩
  have t := T.unit i _ _ k (LongHom.singletonFlag k) x
  rw [T.natural _ _ _ _ h _ a k] at t
  change (T.act i i m s h).app l (stdSimplex.objEquiv.symm (𝟙 _ ≫ a),x) = x at t
  rwa [Category.id_comp] at t

lemma longAct (T : Simplex.{v} 1) {m} {s : Mot.Flag ⦋1⦌ m}
    (h : Admissible 0 1 s) : T.act 0 1 m s h = snd _ _ ≫ edgeFunctor T := by
  obtain rfl := MotMappingEnriched.allFlag h
  exact T.natural _ _ _ _ (MotMappingEnriched.edgeFlag _) _
    (SimplexCategory.const m ⦋0⦌ 0) h

lemma edge_ext (T U : Simplex.{v} 1) (e : T.ob = U.ob)
    (h : HEq (edgeFunctor T) (edgeFunctor U)) : T = U := by
  obtain ⟨a,p,b,c,d,f⟩ := T
  obtain ⟨a',q,b',c',d',f'⟩ := U
  change a = a' at e
  subst a'
  apply CoherentSimplex.ext_act
  · rfl
  apply heq_of_eq
  let T : Simplex 1 := ⟨a,p,b,c,d,f⟩
  let U : Simplex 1 := ⟨a,q,b',c',d',f'⟩
  have w : edgeFunctor T = edgeFunctor U := eq_of_heq h
  change T.act = U.act
  funext i j m s g
  change Fin 2 at i j
  fin_cases i <;> fin_cases j
  · exact (idAct T 0 g).trans (idAct U 0 g).symm
  · exact (longAct T g).trans ((congrArg (snd _ _ ≫ ·) w).trans (longAct U g).symm)
  · exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) (upper g))
  · exact (idAct T 1 g).trans (idAct U 1 g).symm

lemma vertex_ext (T U : Vertex Categories.{v}) (h : underlying T = underlying U) : T = U := by
  have w : Categories.σ 0 T = Categories.σ 0 U := by
    apply edge_ext
    · funext i
      apply Subtype.ext
      change Fin 2 at i
      fin_cases i <;> exact h
    · rw [degenerate,degenerate]
      exact (show ∀ {V W : SSet.{v}}, V = W → HEq (𝟙 V) (𝟙 W) from by rintro _ _ rfl; rfl) h
  exact (δ_comp_σ_self_apply 0 T).symm.trans
    ((congrArg (Categories.δ 0) w).trans (δ_comp_σ_self_apply 0 U))

lemma fixedCore {m} (f : A ⟶ B) : CoreFamily (snd (stdSimplex.obj m) _ ≫ f) := by
  intro e x
  change Good (f.app _ (A.σ 0 x))
  exact good_map f (goodConstant _ _)

def point (A : Obj.{v}) : Vertex Categories.{v} where
  ob _ := A
  act _ _ _ _ _ := snd _ _
  inv _ _ _ _ _ _ := fixedCore (𝟙 _)
  natural _ _ _ _ _ _ _ _ := rfl
  unit _ _ _ _ _ _ := rfl
  comp _ _ _ _ _ _ _ _ _ _ _ _ := rfl

open MotDay.Core
lemma familyNamed (f : A ⟶ B) : family (Named f) = snd _ _ ≫ f := by
  have w : SSet.yonedaEquiv.symm (Named f) = toUnit _ ≫ name f := by
    rw [yonedaEquiv_symm_zero]
    ext m x
    exact (NatTrans.naturality_apply (name f) (SimplexCategory.const m.unop ⦋0⦌ 0).op
      PUnit.unit).symm
  rw [family,w,uncurry_natural_left,name,uncurry_curry]
  rfl

lemma core [B.Quasicategory] {e : (Mapping A B) _⦋1⦌} (h : Good e) :
    CoreFamily (family e) := by
  intro a x
  have t : Good ((MappingCore.evaluate B x).app _ e) := good_map _ h
  have s : Good (B.map a.op ((MappingCore.evaluate B x).app _ e)) := by
    by_cases g : a = 𝟙 _
    · rw [g,op_id,B.map_id]; exact t
    have eq : a = SimplexCategory.σ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ (a.toOrderHom 0) := by
      have d : a.toOrderHom 0 = a.toOrderHom 1 := by
        have r := a.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
        by_contra w
        apply g
        ext i : 3
        change Fin 2 at i
        obtain ⟨t₀,t₁⟩ := (show ∀ u v : Fin 2, u ≤ v → u ≠ v → u = 0 ∧ v = 1 by decide) _ _ r w
        fin_cases i
        · exact t₀
        · exact t₁
      ext i : 3
      change Fin 2 at i
      fin_cases i
      · rfl
      · exact d.symm
    rw [eq,op_comp,B.map_comp,ConcreteCategory.comp_apply]
    exact goodConstant B _
  rw [← SSet.yonedaEquiv_symm_app_objEquiv_symm,Prism.evaluate_un] at s
  change Good ((family e).app _ (stdSimplex.objEquiv.symm a,A.map (⦋1⦌.const ⦋0⦌ 0).op x)) at s
  rw [show ⦋1⦌.const ⦋0⦌ 0 = SimplexCategory.σ 0 by decide] at s
  exact s

open Classical in
def toggle {m} {i j : Mot.Index ⦋2⦌} {s : Mot.Flag ⦋2⦌ m} (h : Admissible i j s) :
    m ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun t => if 1 ∈ s t then 1 else 0,by
    intro a b r
    dsimp only
    split_ifs with l u
    · exact le_rfl
    · exact (u (h.1 r l)).elim
    · exact Fin.zero_le _
    · exact le_rfl⟩

variable {P Q R : Obj.{v}} (f : P.val ⟶ Q.val) (g : Q.val ⟶ R.val)
    {k : P.val ⟶ R.val} (e : (Mapping P.val R.val).Edge (Named k) (Named (f ≫ g)))

def objs (P Q R : Obj.{v}) : Fin 3 → Obj.{v} := ![P,Q,R]

def action (i j : Fin 3) (m : SimplexCategory) (s : Mot.Flag ⦋2⦌ m) (h : Admissible i j s) :
    Family m (objs P Q R i).val (objs P Q R j).val := by
  have l := upper h
  match i,j with
  | 0,0 => exact snd _ _
  | 0,1 => exact snd _ _ ≫ f
  | 0,2 => exact (stdSimplex.map (toggle h) ▷ _) ≫ family e.edge
  | 1,0 => contradiction
  | 1,1 => exact snd _ _
  | 1,2 => exact snd _ _ ≫ g
  | 2,0 => contradiction
  | 2,1 => contradiction
  | 2,2 => exact snd _ _


lemma act_comp (i j l : Fin 3) (m) (s t r : Mot.Flag ⦋2⦌ m)
    (a : Admissible i j s) (b : Admissible j l t) (c : Admissible i l r)
    (w : ∀ u, r u = s u ∪ t u) (x) :
    run (action f g e i l m r c) x =
      run (action f g e j l m t b) (run (action f g e i j m s a) x) := by
  rcases (upper a).eq_or_lt with u|u
  · subst j
    have d : r = t := by
      funext z
      rw [w,LongHom.singletonFlag a,Set.union_eq_self_of_subset_left
        (Set.singleton_subset_iff.mpr (b.2 z).1)]
    subst r
    fin_cases i <;> rfl
  rcases (upper b).eq_or_lt with v|v
  · subst l
    have d : r = s := by
      funext z
      rw [w,LongHom.singletonFlag b,Set.union_eq_self_of_subset_right
        (Set.singleton_subset_iff.mpr (a.2 z).2.1)]
    subst r
    fin_cases j <;> rfl
  obtain ⟨rfl,rfl,rfl⟩ := (show ∀ i j l : Fin 3, i < j → j < l → i = 0 ∧ j = 1 ∧ l = 2 by decide) _ _ _ u v
  have q : toggle c = SimplexCategory.const m ⦋0⦌ 0 ≫ SimplexCategory.δ 0 := by
    ext z : 3
    have hz : 1 ∈ r z := by rw [w];exact Or.inl (a.2 z).2.1
    exact ite_eq_left (e := (0 : Fin 2)) hz
  change run ((stdSimplex.map (toggle c) ▷ P.val) ≫ family e.edge) x = _
  rw [q,Functor.map_comp,comp_whiskerRight,Category.assoc,← family_natural]
  change run (_ ≫ family ((Mapping _ _).δ 0 e.edge)) x = _
  rw [e.tgt_eq,familyNamed]
  rfl

def triangleCell (h : Good e.edge) : Simplex.{v} 2 where
  ob := objs P Q R
  act := action f g e
  inv := by
    intro i j m s a _
    have u := upper a
    change Fin 3 at i j
    fin_cases i <;> fin_cases j
    · exact fixedCore (𝟙 P.val)
    · exact fixedCore f
    · have : R.val.Quasicategory := R.property
      intro b x
      exact core h (b ≫ toggle a) x
    · contradiction
    · exact fixedCore (𝟙 Q.val)
    · exact fixedCore g
    · contradiction
    · contradiction
    · exact fixedCore (𝟙 R.val)
  natural := by
    intro i j m s a l b c
    have u := upper a
    change Fin 3 at i j
    fin_cases i <;> fin_cases j <;> first | contradiction | rfl
  unit := by
    intro i m s a u x
    change Fin 3 at i
    fin_cases i <;> rfl
  comp := act_comp f g e

def straight (P Q : Obj.{v}) (f : P.val ⟶ Q.val) : Simplex.{v} 1 :=
  Categories.δ 2 (triangleCell (P := P) (Q := Q) (R := Q) f (𝟙 _)
    (Edge.id (Named (f ≫ 𝟙 _))) (goodConstant _ _))

lemma straight_read : edgeFunctor (straight P Q f) = f := rfl

lemma diagonal_read (h : Good e.edge) :
    edgeFunctor (Categories.δ 1 (triangleCell f g e h)) = k := by
  let s := imageFlag (SimplexCategory.δ (1 : Fin 3)) (m := ⦋0⦌) (fun _ => Set.univ)
  let c : Admissible 0 2 s :=
    admissible_image (SimplexCategory.δ 1) (MotMappingEnriched.edgeFlag ⦋0⦌)
  have q : toggle c = SimplexCategory.δ 1 := by
    ext z : 3
    have hz : (1 : Fin 3) ∉ s z := by
      rintro ⟨a,_,ha⟩
      exact Fin.ne_succAbove (1 : Fin 3) a ha.symm
    change Fin 1 at z
    fin_cases z
    exact ite_eq_right (t := (1 : Fin 2)) hz
  change lift (SSet.const (stdSimplex.const 0 0 _)) (𝟙 P.val) ≫
    (stdSimplex.map (toggle c) ▷ P.val) ≫ family e.edge = k
  rw [q,← family_natural]
  change _ ≫ family ((Mapping _ _).δ 1 e.edge) = k
  rw [e.src_eq,familyNamed]
  rfl

abbrev V := Vertex Categories.{v}
variable {x y z : V.{v}}

def arrowOf (x y : V.{v}) (f : underlying x ⟶ underlying y) : Categories.Edge x y :=
  Edge.mk (straight (x.ob 0) (y.ob 0) f) (vertex_ext _ _ rfl) (vertex_ext _ _ rfl)

lemma recover (a : Categories.Edge x y) : arrowOf x y (readEdge a) = a := by
  obtain ⟨e,rfl,rfl⟩ := a
  apply Edge.ext
  apply edge_ext
  · funext i
    change Fin 2 at i
    fin_cases i <;> rfl
  · apply heq_of_eq
    change 𝟙 _ ≫ edgeFunctor e ≫ 𝟙 _ = edgeFunctor e
    rfl

lemma read_arrow (x y : V.{v}) (f : underlying x ⟶ underlying y) :
    readEdge (arrowOf x y f) = f := rfl

lemma read_id (x : V.{v}) : readEdge (Edge.id x) = 𝟙 _ := by
  change 𝟙 _ ≫ edgeFunctor (Categories.σ 0 x) ≫ 𝟙 _ = _
  rw [degenerate]
  rfl

open SSet.HomotopyCategory

lemma composition (x y z : V.{v}) (a : underlying x ⟶ underlying y)
    (b : underlying y ⟶ underlying z) (c : underlying x ⟶ underlying z)
    (h : NaturallyEquivalent c (a ≫ b)) :
    Nonempty ((arrowOf x y a).CompStruct (arrowOf y z b) (arrowOf x z c)) := by
  have : (underlying z).Quasicategory := (z.ob 0).property
  obtain ⟨u⟩ := h
  obtain ⟨d,hd⟩ := representative u.hom
  have t : Good d.edge := (good_iff d).mpr (by rw [hd]; exact ⟨u.inv,u.hom_inv_id,u.inv_hom_id⟩)
  let T := triangleCell (P := x.ob 0) (Q := y.ob 0) (R := z.ob 0) a b (k := c) d t
  refine ⟨Edge.CompStruct.mk T ?_ ?_ ?_⟩
  · apply edge_ext
    · funext i; change Fin 2 at i; fin_cases i <;> rfl
    · rfl
  · apply edge_ext
    · funext i; change Fin 2 at i; fin_cases i <;> rfl
    · rfl
  · apply edge_ext
    · funext i; change Fin 2 at i; fin_cases i <;> rfl
    · exact heq_of_eq (diagonal_read (P := x.ob 0) (Q := y.ob 0) (R := z.ob 0)
        a b (k := c) d t)

lemma goodArrow (x y : V.{v}) (f : underlying x ⟶ underlying y) (hf : CategoricalEquivalence f) :
    Good (arrowOf x y f).edge := by
  obtain ⟨g,l,r⟩ := hf
  rw [good_iff]
  have id (x : V.{v}) : homMk (arrowOf x x (𝟙 _)) = 𝟙 _ := by
    rw [← read_id,recover,homMk_id]
  exact ⟨homMk (arrowOf y x g),
    (homMk_comp_homMk (composition x y x f g (𝟙 _) ⟨l.some.symm⟩).some).trans (id x),
    (homMk_comp_homMk (composition y x y g f (𝟙 _) ⟨r.some.symm⟩).some).trans (id y)⟩

def label {J : SSet.{v}} (e : J _⦋1⦌) : Vertex (Mapping Δ[1] J) :=
  Named (SSet.yonedaEquiv.symm e)

lemma un_label {J : SSet.{v}} (e : J _⦋1⦌) :
    unname (label e) = SSet.yonedaEquiv.symm e := by
  let p := SSet.yonedaEquiv.symm e
  have c : SSet.const (X := 𝟙_ SSet) (label e) = name p := by
    ext m x
    exact (NatTrans.naturality_apply (name p) (SimplexCategory.const m.unop ⦋0⦌ 0).op
      PUnit.unit).symm
  rw [unname,c,name,uncurry_curry,← Category.assoc,Iso.inv_hom_id,Category.id_comp]

lemma label_eval {J : SSet.{v}} {a b : Vertex J} (e : J.Edge a b) :
    (evalAt J 1 0).app _ (label e.edge) = a ∧ (evalAt J 1 1).app _ (label e.edge) = b := by
  have w (i : Fin 2) : (evalAt J 1 i).app _ (label e.edge) = J.δ i.rev e.edge := by
    let p := SSet.yonedaEquiv.symm e.edge
    have k : name p ≫ evalAt J 1 i = atVertex 1 i ≫ p := by
      rw [evalAt, ← Category.assoc, leftUnitor_inv_naturality,
        Category.assoc, ← Category.assoc (𝟙_ SSet ◁ name p),
        whisker_exchange, Category.assoc, ← uncurry_natural_left, Category.comp_id,
        name, uncurry_curry]
      rfl
    have t := ConcreteCategory.congr_hom (NatTrans.congr_app k (op ⦋0⦌)) PUnit.unit
    refine t.trans ?_
    change p.app _ (stdSimplex.const 1 i _) = _
    have o : stdSimplex.const 1 i (op ⦋0⦌) =
        stdSimplex.objEquiv.{v}.symm (SimplexCategory.δ i.rev) := by
      apply stdSimplex.objEquiv.injective; fin_cases i <;> decide
    rw [o]
    rfl
  exact ⟨(w 0).trans e.src_eq,(w 1).trans e.tgt_eq⟩

open MotMappingLimits.Interval Mot.MappingCore

lemma squareEdge (x y z w : V.{v}) (a : Categories.Edge x y)
    (l : underlying x ⟶ underlying z) (r : underlying y ⟶ underlying w)
    (b : underlying z ⟶ underlying w) (s : readEdge a ≫ r = l ≫ b) :
    ∃ q : Δ[1] ⟶ Mapping Δ[1] Categories.{v},
      q ≫ evalAt _ 1 0 = SSet.yonedaEquiv.symm a.edge ∧
      q ≫ evalAt _ 1 1 = SSet.yonedaEquiv.symm (arrowOf z w b).edge ∧
      q.app _ (stdSimplex.const 1 0 _) = label (arrowOf x z l).edge ∧
      q.app _ (stdSimplex.const 1 1 _) = label (arrowOf y w r).edge := by
  obtain ⟨t⟩ := composition x z w l b (l ≫ b) ⟨Iso.refl _⟩
  obtain ⟨u⟩ := composition x y w (readEdge a) r (l ≫ b) (by rw [s];exact ⟨Iso.refl _⟩)
  obtain ⟨q,h,k⟩ := MotMappingLimits.Interval.join t.simplex u.simplex (t.d₁.trans u.d₁.symm)
  have d : tri q 0 = t.simplex := by rw [tri,h,Equiv.apply_symm_apply]
  have j : tri q 1 = u.simplex := by rw [tri,k,Equiv.apply_symm_apply]
  have ends (i : Fin 2) : (curry q).app _ (stdSimplex.const 1 i _) =
      Named (MotKan.endpoint Δ[1] i ≫ q) := by
    have l : atVertex 1 i ≫ curry q = name (MotKan.endpoint Δ[1] i ≫ q) := by
      apply uncurry_injective
      rw [uncurry_natural_left,uncurry_curry,name,uncurry_curry]
      rfl
    exact ConcreteCategory.congr_hom (NatTrans.congr_app l (op ⦋0⦌)) PUnit.unit
  refine ⟨curry q,?_,?_,?_,?_⟩
  · rw [← end_uncurry,uncurry_curry]
    apply SSet.yonedaEquiv.injective
    rw [← left,j,u.d₂,recover,Equiv.apply_symm_apply]
  · rw [← end_uncurry,uncurry_curry]
    apply SSet.yonedaEquiv.injective
    rw [← right,d,t.d₀,Equiv.apply_symm_apply]
  · rw [ends,label,← t.d₂,← d,bottom,Equiv.symm_apply_apply]
  · rw [ends,label,← u.d₀,← j,top,Equiv.symm_apply_apply]
end Cells

namespace Skeleton
open SSet SSet.relativeCellComplexOfMono CategoryTheory.Limits
variable {J E T : SSet.{v}}

abbrev empty (J : SSet.{v}) := (⊥ : J.Subcomplex).ι
abbrev sk (J : SSet.{v}) := skeletonOfMono (empty J)

def cell {n} (x : J.nonDegenerate n) : Cell (empty J) n :=
  ⟨x.val,x.property,by rintro ⟨a,_⟩;exact a.property⟩

lemma attach {n} (p : E ⟶ T) (F : J ⟶ T) (q : (sk J n : SSet) ⟶ E)
    (hq : q ≫ p = (sk J n).ι ≫ F)
    (d : J.nonDegenerate n → (Δ[n] ⟶ E))
    (hd : ∀ x, d x ≫ p = SSet.yonedaEquiv.symm x.val ≫ F)
    (hb : ∀ c : Cell (empty J) n, ∂Δ[n].ι ≫ d ⟨c.simplex,c.nonDegenerate⟩ =
      c.ιSigmaBoundary ≫ t (empty J) n ≫ q) :
    ∃ z : (sk J (n+1) : SSet) ⟶ E, z ≫ p = (sk J (n+1)).ι ≫ F ∧
      r (empty J) n ≫ z = q ∧ ∀ x : J.nonDegenerate n,
        (cell x).ιSigmaStdSimplex ≫ b (empty J) n ≫ z = d x := by
  let i := empty J
  let g : sigmaStdSimplex i n ⟶ E := Sigma.desc fun c => d ⟨c.simplex,c.nonDegenerate⟩
  have w : t i n ≫ q = l i n ≫ g := by
    apply Sigma.hom_ext
    intro c
    change c.ιSigmaBoundary ≫ _ = c.ιSigmaBoundary ≫ _
    rw [c.ι_l_assoc]
    simpa only [g,Cell.ιSigmaStdSimplex,Sigma.ι_comp_desc] using (hb c).symm
  let u := isPushout i n
  let z := u.desc _ _ w
  have a : r i n ≫ z = q := u.inl_desc _ _ _
  have h : b i n ≫ z = g := u.inr_desc _ _ _
  refine ⟨z,?_,a,fun x => ?_⟩
  · apply u.hom_ext
    · rw [← Category.assoc,a,hq]; rfl
    · rw [← Category.assoc,h]
      apply Sigma.hom_ext
      intro c
      change c.ιSigmaStdSimplex ≫ g ≫ p = c.ιSigmaStdSimplex ≫ b i n ≫ _ ≫ F
      rw [← Category.assoc,c.ι_b_ι_assoc]
      simpa only [g,Cell.ιSigmaStdSimplex,Sigma.ι_comp_desc] using hd ⟨c.simplex,c.nonDegenerate⟩
  · rw [h]
    exact Sigma.ι_comp_desc _ _

lemma vertexStage (p : E ⟶ T) (F : J ⟶ T) (u : Vertex J → Vertex E)
    (hu : ∀ x, p.app _ (u x) = F.app _ x) :
    ∃ q : (sk J 1 : SSet) ⟶ E, q ≫ p = (sk J 1).ι ≫ F ∧
      ∀ x : Vertex (sk J 1 : SSet), q.app _ x = u x.val := by
  have hi : IsInitial (sk J 0 : SSet) := Subcomplex.isInitialBot.ofIso
    (relativeCellComplex J).isoBot.symm
  obtain ⟨q,hq,_,w⟩ := attach p F (hi.to E) (hi.hom_ext _ _)
    (fun x => SSet.yonedaEquiv.symm (u x.val))
    (fun x => by rw [SSet.yonedaEquiv_symm_comp,hu,SSet.yonedaEquiv_symm_comp])
    (fun _ => SSet.boundary.hom_ext₀)
  refine ⟨q,hq,fun x => ?_⟩
  let c : J.nonDegenerate 0 := ⟨x.val,by rw [nonDegenerate_zero]; trivial⟩
  have h : (cell c).ιSigmaStdSimplex ≫ b (empty J) 0 = SSet.yonedaEquiv.symm x := by
    apply (cancel_mono (sk J 1).ι).mp
    rw [Category.assoc,(cell c).ι_b_ι,SSet.yonedaEquiv_symm_comp]
    rfl
  have a := w c
  rw [← Category.assoc,h,SSet.yonedaEquiv_symm_comp] at a
  exact SSet.yonedaEquiv.symm.injective a

theorem solve (p : E ⟶ T) (hp : Kan.Trivial p) (F : J ⟶ T)
    (u : Vertex J → Vertex E) (hu : ∀ x, p.app _ (u x) = F.app _ x)
    (R : J _⦋1⦌ → (Δ[1] ⟶ E) → Prop)
    (step : ∀ x : J.nonDegenerate 1, ∀ d : (∂Δ[1] : SSet) ⟶ E,
      d ≫ p = ∂Δ[1].ι ≫ SSet.yonedaEquiv.symm x.val ≫ F →
      (∀ z : Vertex (∂Δ[1] : SSet), d.app _ z =
        u ((SSet.yonedaEquiv.symm x.val).app _ z.val)) →
      ∃ q : Δ[1] ⟶ E, ∂Δ[1].ι ≫ q = d ∧ q ≫ p = SSet.yonedaEquiv.symm x.val ≫ F ∧
        R x.val q) :
    ∃ z : J ⟶ E, z ≫ p = F ∧ (∀ x : Vertex J, z.app _ x = u x) ∧
      ∀ x : J.nonDegenerate 1, R x.val (SSet.yonedaEquiv.symm x.val ≫ z) := by
  obtain ⟨q,hq,v⟩ := vertexStage p F u hu
  let a (x : J.nonDegenerate 1) := (cell x).ιSigmaBoundary ≫ t (empty J) 1
  have eq (x) : a x ≫ (sk J 1).ι = ∂Δ[1].ι ≫ SSet.yonedaEquiv.symm x.val := by
    unfold a
    rw [Category.assoc,(cell x).ι_t_ι_eq_ι_l_b_ι,(cell x).ι_b_ι]
    rfl
  have aux (x : J.nonDegenerate 1) := step x (a x ≫ q)
    (by rw [Category.assoc,hq,← Category.assoc,eq,Category.assoc])
    (fun z => by
      have eqz := ConcreteCategory.congr_hom (NatTrans.congr_app (eq x) (op ⦋0⦌)) z
      exact (v ((a x).app _ z)).trans (congrArg u eqz))
  choose d h using aux
  obtain ⟨m,hm,l,r'⟩ := attach p F q hq d (fun x => (h x).2.1)
    (fun c => (h ⟨c.simplex,c.nonDegenerate⟩).1.trans (Category.assoc _ _ _))
  have := hp (sk J 2).ι (MorphismProperty.monomorphisms.infer_property _)
  let w : CommSq m (sk J 2).ι p F := ⟨hm⟩
  have g : (sk J 1).ι ≫ w.lift = q := by
    rw [← l]
    exact (Category.assoc (r (empty J) 1) (sk J 2).ι w.lift).trans (congrArg (_ ≫ ·) w.fac_left)
  refine ⟨w.lift,w.fac_right,fun x => ?_,fun x => ?_⟩
  · let y : Vertex (sk J 1 : SSet) := ⟨x,by
      exact skeleton_le_skeletonOfMono (empty J) 1 _ (mem_skeleton J x (by decide))⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app g _) y).trans (v y)
  · have b' := r' x
    rw [← w.fac_left,(cell x).ι_b_ι_assoc] at b'
    change SSet.yonedaEquiv.symm x.val ≫ w.lift = d x at b'
    rw [b']
    exact (h x).2.2
end Skeleton

namespace Assembly
open Cells Extension MotMappingCore SSet

abbrev SpaceOfEdges := (equivalences Categories.{v} : SSet.{v+1})
abbrev startMap := (equivalences Categories.{v}).ι ≫ evalAt _ 1 0
abbrev finishMap := (equivalences Categories.{v}).ι ≫ evalAt _ 1 1
abbrev node (n : ℕ) : Vertex Base.{v} := nerveEquiv.symm ⟨n⟩
abbrev projEdge (n : ℕ) (i : Fin n) := nerve.edgeMk (inert.{v+1} n i)
abbrev obj (C : SSet.{v}) [C.Quasicategory] (n : ℕ) : V.{v} :=
  point ⟨power C n,MotDay.Core.powerQuasi C n⟩

variable [C.Quasicategory] (F : MonoidalDiagram.{v}) (f : value F 1 ⟶ C)
    (hf : ∀ n, CategoricalEquivalence (vertical F f n))

abbrev up (n : ℕ) :=
  arrowOf (F.app _ (node n)) (obj C n) (vertical F f n)

abbrev across (C : SSet.{v}) [C.Quasicategory] (n : ℕ) (i : Fin n) :=
  arrowOf (obj C n) (obj C 1) (pick C n i)

def row (hf : ∀ n, CategoricalEquivalence (vertical F f n)) (n : ℕ) :
    Vertex SpaceOfEdges.{v} :=
  ⟨label (up F f n).edge,by
    intro a
    have e : a = 𝟙 _ := Subsingleton.elim _ _
    rw [e,CategoryTheory.Functor.map_id,ConcreteCategory.id_apply,invertible,un_label,Equiv.apply_symm_apply]
    exact goodArrow _ _ _ (hf n)⟩

def rows (hf : ∀ n, CategoricalEquivalence (vertical F f n)) (x : Vertex Base.{v}) :
    Vertex SpaceOfEdges.{v} := row F f hf (nerveEquiv x).size

lemma source (x : Vertex Base.{v}) :
    startMap.app _ (rows F f hf x) = F.app _ x := by
  obtain ⟨⟨n⟩,rfl⟩ := nerveEquiv.symm.surjective x
  exact (label_eval (up F f n)).1

lemma target (n : ℕ) :
    finishMap.app _ (rows F f hf (node n)) = obj C n :=
  (label_eval (up F f n)).2

lemma indices {n m : ℕ} {i : Fin n} {j : Fin m}
    (h : (projEdge.{v} n i).edge = (projEdge m j).edge) :
    n = m ∧ i.val = j.val := by
  have t : n = m := congrArg (fun x : Base.{v} _⦋1⦌ => (x.obj 0).size) h
  subst m
  have u : projEdge.{v} n i = projEdge n j := Edge.ext h
  have e := congrArg nerve.homEquiv u
  unfold projEdge at e
  rw [nerve.homEquiv_edgeMk,nerve.homEquiv_edgeMk] at e
  have w := congrFun e i
  change (if i = i then some (0 : Fin 1) else none) =
    (if i = j then some 0 else none) at w
  by_cases g : i = j
  · exact ⟨rfl,congrArg Fin.val g⟩
  · simp [g] at w

lemma nondeg {n : ℕ} (i : Fin n) (hn : n ≠ 1) :
    (projEdge.{v} n i).edge ∈ Base.nonDegenerate 1 := by
  rw [mem_nonDegenerate_iff_notMem_degenerate,mem_degenerate_iff]
  rintro ⟨m,hm,a,_,x,h⟩
  have e : m = 0 := by omega
  subst m
  have t : a = SimplexCategory.σ 0 := Subsingleton.elim _ _
  subst a
  have u := congrArg (fun z : Base.{v} _⦋1⦌ => (z.obj 0).size) h
  have w := congrArg (fun z : Base.{v} _⦋1⦌ => (z.obj 1).size) h
  exact hn (u.symm.trans w)

lemma ends {J : SSet.{v}} {a b : Vertex J} (e : J.Edge a b) :
    (SSet.yonedaEquiv.symm e.edge).app _ (stdSimplex.const 1 0 _) = a ∧
    (SSet.yonedaEquiv.symm e.edge).app _ (stdSimplex.const 1 1 _) = b := by
  have h (i : Fin 2) : (SSet.yonedaEquiv.symm e.edge).app _ (stdSimplex.const 1 i _) =
      J.δ i.rev e.edge := by
    rw [show stdSimplex.const 1 i (op ⦋0⦌) =
        stdSimplex.objEquiv.{v}.symm (SimplexCategory.δ i.rev) by
      apply stdSimplex.objEquiv.injective; fin_cases i <;> decide]
    rfl
  exact ⟨(h 0).trans e.src_eq,(h 1).trans e.tgt_eq⟩

lemma agree {J : SSet.{v}} {p q : (∂Δ[1] : SSet) ⟶ J}
    (h : ∀ x : Vertex (∂Δ[1] : SSet), p.app _ x = q.app _ x) : p = q := by
  apply SSet.boundary.hom_ext
  intro i
  apply SSet.yonedaEquiv.injective
  exact h _

lemma onEnds {J T : SSet.{v}} {a b : Vertex J} (e : J.Edge a b) (u : Vertex J → Vertex T)
    (q : Δ[1] ⟶ T) (l : q.app _ (stdSimplex.const 1 0 _) = u a)
    (r : q.app _ (stdSimplex.const 1 1 _) = u b) (x : Vertex Δ[1]) :
    q.app _ x = u ((SSet.yonedaEquiv.symm e.edge).app _ x) := by
  obtain ⟨j,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  change q.app _ (stdSimplex.const 1 j _) = u ((SSet.yonedaEquiv.symm e.edge).app _ (stdSimplex.const 1 j _))
  fin_cases j
  · exact l.trans (congrArg u (ends e).1.symm)
  · exact r.trans (congrArg u (ends e).2.symm)

lemma prescribed (n : ℕ) (i : Fin n) (d : (∂Δ[1] : SSet) ⟶ SpaceOfEdges.{v})
    (hd : ∀ z : Vertex (∂Δ[1] : SSet), d.app _ z =
      rows F f hf ((SSet.yonedaEquiv.symm (projEdge n i).edge).app _ z.val)) :
    ∃ p : Δ[1] ⟶ SpaceOfEdges.{v}, ∂Δ[1].ι ≫ p = d ∧
      p ≫ startMap = SSet.yonedaEquiv.symm (projEdge n i).edge ≫ F ∧
      p ≫ finishMap = SSet.yonedaEquiv.symm (across C n i).edge := by
  obtain ⟨q,a,b,l,r⟩ := squareEdge (F.app _ (node n)) (F.app _ (node 1)) (obj C n) (obj C 1)
    ((projEdge n i).map F) (vertical F f n) (vertical F f 1) (pick C n i) (square F f n i)
  have w (x : Vertex Δ[1]) : q.app _ x =
      (rows F f hf ((SSet.yonedaEquiv.symm (projEdge n i).edge).app _ x)).val := by
    exact onEnds (projEdge n i) (fun y => (rows F f hf y).val) q l r x
  let p := intoPart (P := Extension.invertible) q (fun x => by rw [w]; exact onPart _)
  refine ⟨p,agree (fun x => Subtype.ext ((w x.val).trans (congrArg Subtype.val (hd x)).symm)),?_,b⟩
  rw [SSet.yonedaEquiv_symm_comp]
  exact a

def Inert (C : SSet.{v}) [C.Quasicategory] (x : Base.{v} _⦋1⦌)
    (p : Δ[1] ⟶ SpaceOfEdges.{v}) :=
  ∀ n i, x = (projEdge n i).edge →
    p ≫ finishMap = SSet.yonedaEquiv.symm (across C n i).edge

lemma build [Categories.{v}.Quasicategory] (hf : ∀ n, CategoricalEquivalence (vertical F f n)) :
    ∃ z : Base.{v} ⟶ SpaceOfEdges.{v}, z ≫ startMap = F ∧
      (∀ x : Vertex Base.{v}, z.app _ x = rows F f hf x) ∧
      ∀ x : Base.{v}.nonDegenerate 1, Inert C x.val (SSet.yonedaEquiv.symm x.val ≫ z) := by
  apply Skeleton.solve startMap (evalTrivial Categories) F _ (source F f hf)
  intro x d e h
  by_cases u : ∃ n i, x.val = (projEdge n i).edge
  · obtain ⟨n,i,a⟩ := u
    rw [a] at h ⊢
    obtain ⟨p,hp,l,r⟩ := prescribed F f hf n i d h
    refine ⟨p,hp,l,?_⟩
    intro m j t
    obtain ⟨rfl,w⟩ := indices t
    obtain rfl := Fin.ext w
    exact r
  · have := evalTrivial Categories ∂Δ[1].ι (MorphismProperty.monomorphisms.infer_property _)
    let sq : CommSq d ∂Δ[1].ι startMap (SSet.yonedaEquiv.symm x.val ≫ F) := ⟨e⟩
    exact ⟨sq.lift,sq.fac_left,sq.fac_right,fun n i t => False.elim (u ⟨n,i,t⟩)⟩

lemma castRead {x y x' y' : V.{v}} (u : x = x') (w : y = y')
    (a : Categories.Edge x y) (b : Categories.Edge x' y') (e : a.edge = b.edge) :
    (eqToIso (congrArg underlying u)).inv ≫ readEdge a ≫
      (eqToIso (congrArg underlying w)).hom = readEdge b := by
  subst x' y'
  rw [show a = b from Edge.ext e]
  simp

lemma normalized {D : MonoidalDiagram.{v}}
    (h : ∀ n, D.app _ (node n) = obj C n)
    (s : ∀ n i, n ≠ 1 → D.app _ (projEdge n i).edge = (across C n i).edge) :
    ∀ n i, (eqToIso (congrArg underlying (h n))).inv ≫ Mot.projection D n i ≫
      (eqToIso (congrArg underlying (h 1))).hom = pick C n i := by
  intro n i
  by_cases e : n = 1
  · subst n
    have u : i = 0 := Subsingleton.elim _ _
    subst i
    rw [projectionOne]
    exact (eqToIso (congrArg underlying (h 1))).inv_hom_id.trans (singleton C).inv_hom_id.symm
  · exact castRead (h n) (h 1) ((projEdge n i).map D) (across C n i) (s n i e)

lemma transportPrism [Categories.{v}.Quasicategory]
    (hf : ∀ n, CategoricalEquivalence (vertical F f n)) : Extends F f := by
  obtain ⟨z,a,b,r⟩ := build F f hf
  let p := z ≫ (equivalences Categories).ι
  let D := z ≫ finishMap
  have h (n : ℕ) : D.app _ (node n) = obj C n :=
    (congrArg (finishMap.app _) (b (node n))).trans (target F f hf n)
  have s (n : ℕ) (i : Fin n) (w : n ≠ 1) :
      D.app _ (projEdge n i).edge = (across C n i).edge := by
    have t := r ⟨_,nondeg i w⟩ n i rfl
    rw [Category.assoc,SSet.yonedaEquiv_symm_comp] at t
    exact SSet.yonedaEquiv.symm.injective t
  refine ⟨uncurry p,D,fun n => congrArg underlying (h n),
    (end_uncurry p 0).trans a,end_uncurry p 1,normalized h s,?_⟩
  have t : side (uncurry p) 1 = (up F f 1).edge := by
    change SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const (node 1)) ≫ uncurry p) = _
    rw [← Extension.edge_at]
    have u : p.app _ (node 1) = label (up F f 1).edge :=
      congrArg Subtype.val (b (node 1))
    rw [u,un_label,Equiv.apply_symm_apply]
  rw [t]
  exact ⟨rfl,(congrArg underlying (h 1)).symm,rfl⟩
end Assembly

theorem transport_conditional (a : Monoidal.Expected.ambient.{v}) :
    Expected.transport.{v} := by
  have := categoriesQuasi a
  apply reduce
  intro F C _ f h
  exact Assembly.transportPrism F.val f h

end GeoVolumeTwo.MotDayPowerTransport

universe v8_closure_cc84ae31712e6db4_u0
theorem _root_.«GeoVolumeTwo».«MotDayPowerTransport».«transport» : _root_.«GeoVolumeTwo».«MotDayPowerTransport».«Expected».«transport».{v8_closure_cc84ae31712e6db4_u0} :=
  @_root_.«GeoVolumeTwo».«MotDayPowerTransport».«transport_conditional».{v8_closure_cc84ae31712e6db4_u0} (@_root_.«GeoVolumeTwo».«MotMonoidal».«ambient».{v8_closure_cc84ae31712e6db4_u0})
