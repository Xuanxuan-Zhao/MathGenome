import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCategories
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaFreeReduction
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotInversionTensor
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotInversionDescent
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotRelations
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCategoriesConservative
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotInversionPrecomposition
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotInversionDiagramTriangles

import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotInversionDiagramTriangles
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotInversionPrecomposition
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotInversionTensor
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotInversionDescent
open Mot Mot.Relations Mot.MappingUniversal MotMappingCore MotMappingCore.Pointwise
open MotMappingCore.Pointwise.Comparison MotRelations MotRelations.Classes
open MotDay.Operations SSet

variable {P X E : SSet.{u}}

def powerUnit (H : P ⟶ Arr P) (n : ℕ) : power P n ⟶ Arr (power P n) :=
  curry (collect fun i => (Δ[1] ◁ entry P n i) ≫ uncurry H)

lemma powerUnit_end (H : P ⟶ Arr P) (n : ℕ) (j : Fin 2) :
    powerUnit H n ≫ evalAt _ 1 j = tuple (H ≫ evalAt _ 1 j) n := by
  rw [← end_uncurry,powerUnit,uncurry_curry,← end_uncurry]
  rfl

lemma powerUnit_component (H : P ⟶ Arr P) (n : ℕ) (x : Vertex (power P n)) (i : Fin n) :
    component (powerUnit H n) x i = component H (x i) := by
  unfold component
  rw [← const_comp (X := 𝟙_ SSet) x (powerUnit H n),uncurry_natural_left,
    ← const_comp (X := 𝟙_ SSet) (x i) H,uncurry_natural_left,powerUnit,uncurry_curry]
  rfl

lemma powerUnit_src {H : P ⟶ Arr P} (s : H ≫ src P = 𝟙 P) (n : ℕ) :
    powerUnit H n ≫ src _ = 𝟙 _ := by
  rw [src,powerUnit_end,show H ≫ evalAt _ 1 0 = _ from s]
  rfl

lemma powerUnit_tgt {H : P ⟶ Arr P} {L : P ⟶ X} {r : X ⟶ P}
    (s : H ≫ tgt P = L ≫ r) (n : ℕ) :
    powerUnit H n ≫ tgt _ = tuple L n ≫ tuple r n := by
  rw [tgt,powerUnit_end,show H ≫ evalAt _ 1 1 = _ from s]
  rfl

open SSet.HomotopyCategory in
private lemma tupleGood [X.Quasicategory] {n : ℕ} (a : Relations.Arrow (power X n))
    (ha : ∀ i, Good (C := X) (a i)) : Good a := by
  let e := Edge.mk' a
  let f (i : Fin n) := e.map (entry X n i)
  have h (i : Fin n) : IsIso (homMk (f i)) := (good_iff _).mp (ha i)
  choose g hg using fun i => representative (inv (homMk (f i)))
  let d : Edge ((power X n).δ 0 a) ((power X n).δ 1 a) :=
    ⟨fun i => (g i).edge,funext (fun i => (g i).src_eq),funext (fun i => (g i).tgt_eq)⟩
  refine ⟨homMk d,?_,?_⟩
  · let t := fun i => (triangle (f i) (g i) (.id _)
      (by erw [hg i,IsIso.hom_inv_id,homMk_id])).some
    rw [← homMk_id]
    exact homMk_comp_homMk (Edge.CompStruct.mk (fun i => (t i).simplex)
      (funext fun i => (t i).d₂) (funext fun i => (t i).d₀) (funext fun i => (t i).d₁))
  · let t := fun i => (triangle (g i) (f i) (.id _)
      (by erw [hg i,IsIso.inv_hom_id,homMk_id])).some
    rw [← homMk_id]
    exact homMk_comp_homMk (Edge.CompStruct.mk (fun i => (t i).simplex)
      (funext fun i => (t i).d₂) (funext fun i => (t i).d₀) (funext fun i => (t i).d₁))

lemma powerUnit_good [X.Quasicategory] (H : P ⟶ Arr P) (L : P ⟶ X)
    (h : ∀ x, Good (L.app _ (component H x))) (n : ℕ) (x : Vertex (power P n)) :
    Good ((tuple L n).app _ (component (powerUnit H n) x)) := by
  apply tupleGood
  intro i
  change Good (L.app _ (component (powerUnit H n) x i))
  rw [powerUnit_component]
  exact h _

variable [P.Quasicategory] [X.Quasicategory] [E.Quasicategory]
variable {S : Set (Relations.Arrow P)} {L : P ⟶ X} {r : X ⟶ P}

open MotMappingPointwise MotCategoriesConservative Cores

namespace Transitions
open SSet.HomotopyCategory MotMappingPointwise
open MotRelationsCells.Classes (encode encode_end read_encode)
variable {D : SSet.{u}}
open MotRelationsCells.Classes (read_square)
open MotRelationsCells.Transport (rawEdge raw_src raw_tgt raw_named)
open MotRelations.Transport (pre_named descent_iso)

set_option maxHeartbeats 320000 in
lemma goodTransfer {x y : Vertex (Arr D)} (e : Edge x y) (he : Good e.edge)
    (hx : Good (rawEdge x)) : Good (rawEdge y) := by
  let a : Edge ((src D).app _ x) ((tgt D).app _ x) := ⟨rawEdge x,raw_src x,raw_tgt x⟩
  let b : Edge ((src D).app _ y) ((tgt D).app _ y) := ⟨rawEdge y,raw_src y,raw_tgt y⟩
  have h := read_square (encode e.edge) a (e.map (tgt D)) (e.map (src D)) b
    (by rw [(encode_end e).1]; rfl)
    (by
      change readSimplex (encode e.edge ≫ act (tgt D)) = _
      rw [readAct]
      exact congrArg ((tgt D).app _) (read_encode e.edge))
    (by
      change readSimplex (encode e.edge ≫ act (src D)) = _
      rw [readAct]
      exact congrArg ((src D).app _) (read_encode e.edge))
    (by rw [(encode_end e).2]; rfl)
  have := (good_iff a).mp hx
  have := (good_iff (e.map (src D))).mp (good_map (src D) he)
  have := (good_iff (e.map (tgt D))).mp (good_map (tgt D) he)
  apply (good_iff b).mpr
  apply (isIso_comp_left_iff (homMk (e.map (src D))) _).mp
  rw [← h]
  infer_instance

omit [P.Quasicategory] in
lemma goodCongr [D.Quasicategory] {F G : P ⟶ D} (h : NaturallyEquivalent F G)
    (a : Relations.Arrow P) (hf : Good (F.app _ a)) : Good (G.app _ a) := by
  obtain ⟨i⟩ := h
  obtain ⟨e,k⟩ := representative i.hom
  have he : Good e.edge := (good_iff e).mpr (by rw [k]; exact ⟨i.inv,i.hom_inv_id,i.inv_hom_id⟩)
  let r := (pre (SSet.yonedaEquiv.symm a)).app D
  have hr (U : P ⟶ D) : rawEdge (r.app _ (Named U)) = U.app _ a := by
    rw [show r.app _ (Named U) = _ from pre_named _ U,
      SSet.yonedaEquiv_symm_comp,raw_named]
  rw [← hr F] at hf
  rw [← hr G]
  exact goodTransfer (e.map r) (good_map r he) hf

omit [P.Quasicategory] [X.Quasicategory] [E.Quasicategory] in
lemma postEquivalent {F G : P ⟶ X} (h : NaturallyEquivalent F G) (p : X ⟶ E) :
    NaturallyEquivalent (F ≫ p) (G ≫ p) := by
  unfold NaturallyEquivalent
  rw [← Param.named_map,← Param.named_map]
  exact ⟨(mapHomotopyCategory ((ihom P).map p)).mapIso h.some⟩

universe v
omit [X.Quasicategory] [P.Quasicategory] in
lemma saturated (h : Relations.Universal.{u,v} S L)
    (F : P ⟶ E) (pr : Preserves.{u,v} F) (inv : Inverts S F) : sends L F := by
  obtain ⟨G,_,k⟩ := (h E).2.1 F pr inv
  exact fun a ha => goodCongr k a (good_map G ha)

lemma goodPair (a b : Relations.Arrow X) (ha : Good a) (hb : Good b) :
    Good (C := X ⊗ X) (a,b) := by
  let p : power X 2 ⟶ X ⊗ X := lift (entry X 2 0) (entry X 2 1)
  let e : Relations.Arrow (power X 2) := fun i => if i = 0 then a else b
  have k : Good e := by
    apply tupleGood
    intro i
    change Good (C := X) (if i = 0 then a else b)
    split <;> assumption
  exact good_map p k

open Mot.Extension
variable {H : SM.{u}} {Y : SSet.{u+1}} [Y.Quasicategory]
variable {q : base H ⟶ Y} {n : ℕ}

def Marked (H : SM.{u}) (q : base H ⟶ Y) {n : ℕ}
    (e : Relations.Arrow (value H.val n)) : Prop :=
  ∀ i, Good ((Mot.projection H.val n i ≫ q).app _ e)

theorem foldMarked (ht : MotInversionTensor.Expected.tensor.{u})
    {t : base H ⊗ base H ⟶ base H} (h : Day.Tensor H t)
    {m : Y ⊗ Y ⟶ Y} (c : NaturallyEquivalent ((q ⊗ₘ q) ≫ m) (t ≫ q))
    (e : Relations.Arrow (value H.val 2)) (he : Marked H q e) :
    Good ((Monoidal.fold H.val ≫ q).app _ e) := by
  obtain ⟨_,k⟩ := (ht H t h).1
  simp only [Category.comp_id] at k
  apply goodCongr (postEquivalent (F := lift (Mot.projection H.val 2 0)
    (Mot.projection H.val 2 1) ≫ t) (G := Monoidal.fold H.val) ⟨k.some.symm⟩ q) e
  let a := (lift (Mot.projection H.val 2 0) (Mot.projection H.val 2 1)).app _ e
  exact goodCongr c a (good_map m (goodPair _ _ (he 0) (he 1)))

end Transitions

namespace Transitions
open Mot.Extension

abbrev ar (n : ℕ) : PointedArity.{u+2} := ⟨n⟩
variable {n k l : ℕ}
abbrev binary : ar.{u} 2 ⟶ ar.{u} 1 := fun _ => some 0

/-- A predicate on pointed maps into arity one can be proved by isolating
one input at a time. The empty support accounts for the monoidal unit. -/
lemma bySupport (W : (ar.{u} n ⟶ ar 1) → Prop)
    (empty : W (fun _ => none))
    (single : ∀ i, W (inert n i))
    (merge : ∀ f : ar n ⟶ ar 2, W (f ≫ inert 2 0) → W (f ≫ inert 2 1) →
      W (f ≫ binary)) : ∀ f, W f := by
  let encode (s : Finset (Fin n)) : ar.{u} n ⟶ ar 1 :=
    fun i => if i ∈ s then some 0 else none
  have h (s : Finset (Fin n)) : W (encode s) := by
    induction s using Finset.induction_on with
    | empty =>
      have e : encode ∅ = (fun _ => none) := by funext i; simp [encode]
      rw [e]
      exact empty
    | @insert i s hi ih =>
      let f : ar.{u} n ⟶ ar 2 :=
        fun j => if j = i then some 0 else if j ∈ s then some 1 else none
      have l : f ≫ inert 2 0 = inert n i := by
        funext j
        change (f j).bind (inert 2 0) = _
        by_cases e : j = i <;> by_cases d : j ∈ s <;> simp [f,e,d,inert]
      have r : f ≫ inert 2 1 = encode s := by
        funext j
        change (f j).bind (inert 2 1) = _
        by_cases e : j = i
        · subst j; simp [f,hi,inert,encode]
        · by_cases d : j ∈ s <;> simp [f,e,d,inert,encode]
      have b : f ≫ binary = encode (insert i s) := by
        funext j
        change (f j).bind binary = _
        by_cases e : j = i <;> by_cases d : j ∈ s <;> simp [f,e,d,binary,encode]
      rw [← b]
      exact merge f (l.symm ▸ single i) (r.symm ▸ ih)
  intro f
  let s := Finset.univ.filter (fun i : Fin n => f i = some 0)
  have d : encode s = f := by
    funext j
    change (if j ∈ s then some 0 else none) = f j
    cases e : f j with
    | none => simp [s,e]
    | some i =>
      have : i = 0 := Subsingleton.elim _ _
      subst i
      simp [s,e]
  exact d ▸ h s

def transition (H : SM.{u}) (f : ar n ⟶ ar k) : value H.val n ⟶ value H.val k :=
  let e := (nerve.edgeMk f).map H.val
  eqToHom (congrArg underlying e.src_eq).symm ≫ edgeFunctor e.edge ≫
    eqToHom (congrArg underlying e.tgt_eq)

lemma quasi (H : SM.{u}) (n : ℕ) : (value H.val n).Quasicategory :=
  ((H.val.app (Opposite.op ⦋0⦌) (nerveEquiv.symm (ar.{u} n)) : CoherentSimplex SSet.Quasicategory true ⦋0⦌).ob 0).property

lemma zeroGood (H : SM.{u}) (a : Relations.Arrow (value H.val 0)) : Good a := by
  have := quasi H 0
  have := quasi H 1
  obtain ⟨r,h,_⟩ := H.property 0
  exact goodCongr h a (good_map r (tupleGood _ fun i => Fin.elim0 i))

end Transitions

namespace Transitions
open Mot.Extension
variable {H : SM.{u}} {Y : SSet.{u+1}} [Y.Quasicategory]
variable {q : base H ⟶ Y} {n k : ℕ}

def Composes (H : SM.{u}) : Prop :=
  ∀ {a b : ℕ} (f : ar a ⟶ ar b) (g : ar b ⟶ ar 1),
    NaturallyEquivalent (transition H f ≫ transition H g) (transition H (f ≫ g))

theorem marked_of_composes (hc : Composes H)
    (hf : ∀ e : Relations.Arrow (value H.val 2), Marked H q e →
      Good ((Monoidal.fold H.val ≫ q).app _ e))
    (a : Relations.Arrow (value H.val n)) (ha : Marked H q a)
    (f : ar n ⟶ ar k) : Marked H q ((transition H f).app _ a) := by
  let W (g : ar.{u} n ⟶ ar 1) := Good ((transition H g ≫ q).app _ a)
  have comp {l : ℕ} (p : ar n ⟶ ar l) (g : ar l ⟶ ar 1) :
      Good ((transition H g ≫ q).app _ ((transition H p).app _ a)) ↔ W (p ≫ g) := by
    have h := postEquivalent (hc p g) q
    exact ⟨goodCongr h a,goodCongr ⟨h.some.symm⟩ a⟩
  have empty : W (fun _ => none) := by
    let p : ar.{u} n ⟶ ar 0 := fun _ => none
    let g : ar.{u} 0 ⟶ ar 1 := fun _ => none
    exact (comp p g).mp (good_map (transition H g ≫ q) (zeroGood H _))
  have merge (p : ar.{u} n ⟶ ar 2) (l : W (p ≫ inert 2 0)) (r : W (p ≫ inert 2 1)) :
      W (p ≫ binary.{u}) := by
    apply (comp p binary.{u}).mp
    apply hf
    intro i
    fin_cases i
    · exact (comp p (inert 2 0)).mpr l
    · exact (comp p (inert 2 1)).mpr r
  intro i
  exact (comp f (inert k i)).mpr (bySupport W empty ha merge _)

end Transitions

namespace DiagramLift
open MotMappingPointwise.Border Mot.MappingCore MotMappingPointwise.Family
open MotYonedaFree.Transport
variable {I C K : SSet.{u}} {F : I ⟶ C}

lemma realize (a : I ⟶ Arr C) (ha : a ≫ src C = F) :
    ∃ l : Vertex (mappingSpace (Named F) (Named (a ≫ tgt C))),
      ∀ i : Vertex I, unname l.val.2 ≫ evaluate C i = unname (a.app _ i) := by
  let p := turn a
  have s : (src (Mapping I C)).app _ (Named p) = Named F := by
    rw [← SSet.yonedaEquiv.symm_apply_apply p,MotRelationsCells.named_src]
    change p.app _ ((Δ[1] : SSet.{u}).δ 1 (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) = _
    rw [show (Δ[1] : SSet.{u}).δ 1 (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
      stdSimplex.const 1 0 _ from by apply stdSimplex.objEquiv.injective; decide,show p = turn a from rfl,turnAt]
    exact congrArg Named ha
  have t : (tgt (Mapping I C)).app _ (Named p) = Named (a ≫ tgt C) := by
    rw [← SSet.yonedaEquiv.symm_apply_apply p,MotRelationsCells.named_tgt]
    change p.app _ ((Δ[1] : SSet.{u}).δ 0 (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) = _
    rw [show (Δ[1] : SSet.{u}).δ 0 (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
      stdSimplex.const 1 1 _ from by apply stdSimplex.objEquiv.injective; decide,show p = turn a from rfl,turnAt]
    rfl
  refine ⟨⟨(PUnit.unit, Named p), Prod.ext ?_ ?_⟩,?_⟩
  · exact (constVertex _ _).trans s.symm
  · exact (constVertex _ _).trans t.symm
  intro i
  change unname (Named p) ≫ evaluate C i = _
  have k : unname (Named p) = p := by
    rw [unname,constName,uncurry_natural_left,name,uncurry_curry]
    rfl
  rw [k,unname,← const_comp (X := 𝟙_ SSet) i a,uncurry_natural_left]
  rw [← atK]
  unfold p turn
  rw [uncurry_curry]
  rfl

end DiagramLift

namespace Localization
open Mot.MappingCore
variable {A B C : SSet.{u}}

variable {p : A ⟶ B}

theorem Data.descend (d : Data p) (F : A ⟶ E) (h : sends p F) :
    NaturallyEquivalent (p ≫ d.right ≫ F) F := by
  rw [← Category.assoc]
  exact Transport.descent_iso d.unit d.start _ d.finish F fun x => h _ (d.inverted x)

lemma path [A.Quasicategory] {f g : A ⟶ A} (h : NaturallyEquivalent f g) :
    ∃ H : A ⟶ Arr A, H ≫ src A = f ∧ H ≫ tgt A = g ∧ ∀ x, Good (component H x) := by
  obtain ⟨H,s,t,w⟩ := MotYonedaFree.Transport.homotopy h
  refine ⟨H,s,t,fun x => ?_⟩
  have k := good_map (evaluate (J := 𝟙_ SSet) A (PUnit.unit : Vertex (𝟙_ SSet))) ((w x).good _)
  rw [eval_flip,constVertex] at k
  exact k

lemma join {f g h : A ⟶ A} [A.Quasicategory] (p : A ⟶ B) (a b : A ⟶ Arr A)
    (s : a ≫ src A = f) (t : a ≫ tgt A = g)
    (u : b ≫ src A = g) (v : b ≫ tgt A = h)
    (ha : ∀ x, Good (p.app _ (component a x)))
    (hb : ∀ x, Good (p.app _ (component b x))) :
    ∃ d : A ⟶ Arr A, d ≫ src A = f ∧ d ≫ tgt A = h ∧
      ∀ x, Good (p.app _ (component d x)) := by
  obtain ⟨z,l,r⟩ := Comparison.compose a b (t.trans u.symm)
  refine ⟨z ≫ edgeRestriction A 1,by rw [(faceEnds z).1,l,s],
    by rw [(faceEnds z).2.1,r,v],fun x => ?_⟩
  let tri := (evaluate A x).app _ ((Pointwise.flip A A 2).symm z)
  have e (i : Fin 3) : B.δ i (p.app _ tri) = p.app _ (component (z ≫ edgeRestriction A i) x) := by
    unfold tri
    rw [← δ_naturality_apply,← δ_naturality_apply,face_flip,eval_flip]
    rfl
  rw [← e]
  apply goodComposite <;> rw [e]
  · rw [l]; exact ha _
  · rw [r]; exact hb _

end Localization

namespace Localization
variable {A B C : SSet.{u}} {p : B ⟶ C}

lemma Data.before [A.Quasicategory] [B.Quasicategory] [C.Quasicategory]
    (d : Data p) {f : A ⟶ B} (h : CategoricalEquivalence f) :
    Nonempty (Data (f ≫ p)) := by
  obtain ⟨g,l,r⟩ := h
  obtain ⟨H,s,t,w⟩ := path (f := 𝟙 A) (g := f ≫ g) ⟨l.some.symm⟩
  let b := f ≫ d.unit ≫ act g
  have bs : b ≫ src A = f ≫ g := by
    rw [show b = _ from rfl,Category.assoc,src,ev,
      show d.unit ≫ evalAt _ 1 0 = _ from d.start,Category.id_comp]
  have bt : b ≫ tgt A = (f ≫ p) ≫ d.right ≫ g := by
    unfold b
    rw [Category.assoc,tgt,ev,show d.unit ≫ evalAt _ 1 1 = _ from d.finish]
    simp only [Category.assoc]
  have bg (x : Vertex A) : Good ((f ≫ p).app _ (component b x)) := by
    have k := Transitions.goodCongr (Transitions.postEquivalent
      (F := 𝟙 B) (G := g ≫ f) ⟨r.some.symm⟩ p) _ (d.inverted (f.app _ x))
    change Good ((f ≫ p).app _ (component (d.unit ≫ act g) (f.app _ x)))
    rw [Transport.raw_post]
    exact k
  obtain ⟨U,a,c,k⟩ := join (f ≫ p) H b s t bs bt (fun x => good_map _ (w x)) bg
  have m := MotYonedaFree.whisker (f := 𝟙 B) (g := g ≫ f) ⟨r.some.symm⟩ d.right p
  rw [Category.id_comp,Category.assoc] at m
  obtain ⟨K,u,v,z⟩ := path m
  obtain ⟨V,o,e,i⟩ := join (𝟙 C) d.counit K d.left d.rightEnd u v d.good z
  refine ⟨⟨d.right ≫ g,U,a,c,k,V,o,?_,i⟩⟩
  rw [e,Category.assoc]

lemma ofReflection (hi : LocalImage S r) (hu : UnitProperty S L r) :
    Nonempty (Data L) := by
  obtain ⟨K,a,b,k⟩ := unit_on_image L hi hu
  obtain ⟨H,s,t,h⟩ := hu
  exact ⟨⟨r,H,s,t,fun x => unit_inversion L hi ⟨H,s,t,h⟩ _ (h x),K,a,b,k⟩⟩

def Data.powerMap {p : P ⟶ X} (d : Data p) (n : ℕ) : Data (tuple p n) :=
  ⟨tuple d.right n,powerUnit d.unit n,powerUnit_src d.start n,powerUnit_tgt d.finish n,
    powerUnit_good _ _ d.inverted n,powerUnit d.counit n,powerUnit_src d.left n,
    powerUnit_tgt d.rightEnd n,powerUnit_good _ (𝟙 X) d.good n⟩

end Localization

namespace Localization
variable {A B C : SSet.{u}} {p : A ⟶ B} {q : A ⟶ C}

lemma preEq {a b : B ⟶ C} (h : NaturallyEquivalent a b) (f : A ⟶ B) :
    NaturallyEquivalent (f ≫ a) (f ≫ b) := by
  have k := MotYonedaFree.whisker h f (𝟙 C)
  rwa [Category.comp_id,Category.comp_id] at k

lemma Data.cancel [C.Quasicategory] (d : Data p) {a b : B ⟶ C}
    (h : NaturallyEquivalent (p ≫ a) (p ≫ b)) : NaturallyEquivalent a b := by
  have k (m : B ⟶ C) : NaturallyEquivalent (d.right ≫ p ≫ m) m := by
    rw [← Category.assoc]
    exact Transport.descent_iso d.counit d.left _ d.rightEnd m
      fun x => good_map m (d.good x)
  exact ⟨(k a).some.symm ≪≫ (preEq h d.right).some ≪≫ (k b).some⟩

theorem Data.comparison [B.Quasicategory] [C.Quasicategory] (d : Data p) (e : Data q)
    (f : B ⟶ C) (h : NaturallyEquivalent (p ≫ f) q) (r : sends q p) :
    CategoricalEquivalence f := by
  let g := e.right ≫ p
  have k : NaturallyEquivalent (q ≫ g) p := e.descend _ r
  refine ⟨g,d.cancel ?_,e.cancel ?_⟩
  · rw [← Category.assoc,Category.comp_id]
    exact ⟨(Transitions.postEquivalent h g).some ≪≫ k.some⟩
  · rw [← Category.assoc,Category.comp_id]
    exact ⟨(Transitions.postEquivalent k f).some ≪≫ h.some⟩

end Localization

namespace Transitions
open Mot.Extension GeoVolumeTwo.MotInversionDescent.Localization
variable {H : SM.{u}} {Y : SSet.{u+1}} [Y.Quasicategory]
variable {q : base H ⟶ Y} {n : ℕ}

abbrev atArity (H : SM.{u}) (q : base H ⟶ Y) (n : ℕ) :=
  segalMap H.val n ≫ tuple q n

theorem arityData (d : Data q) (n : ℕ) : Nonempty (Data (atArity H q n)) := by
  have := quasi H n
  have := MotDay.Core.powerQuasi Y n
  have := quasi H 1
  have := MotDay.Core.powerQuasi (value H.val 1) n
  exact (d.powerMap n).before (H.property n)

lemma arityMarked (a : Relations.Arrow (value H.val n)) :
    Good ((atArity H q n).app _ a) ↔ Marked H q a :=
  ⟨fun h i => good_map (entry Y n i) h,fun h => tupleGood _ h⟩

/-- A diagram whose components localize exactly the marked arrows satisfies
the Segal condition once the comparison squares commute up to equivalence. -/
lemma segal {G : MonoidalDiagram.{u+1}} (p : value H.val n ⟶ value G n)
    (q : base H ⟶ value G 1) (d : Data p) (e : Data q)
    (r : ∀ a, Marked H q a → Good (p.app _ a))
    (h : NaturallyEquivalent (p ≫ segalMap G n) (atArity H q n)) :
    CategoricalEquivalence (segalMap G n) := by
  have v (k : ℕ) : (value G k).Quasicategory :=
    ((G.app (Opposite.op ⦋0⦌) (nerveEquiv.symm (ar.{u} k)) :
      CoherentSimplex SSet.Quasicategory true ⦋0⦌).ob 0).property
  have := v 1
  have := v n
  have := MotDay.Core.powerQuasi (value G 1) n
  exact d.comparison (arityData e n).some _ h (fun a ha => r a ((arityMarked a).mp ha))

end Transitions

namespace Transitions
open Mot.MappingCore SSet.HomotopyCategory
variable {A B : SSet.{u}} {n : ℕ}

lemma asPath [B.Quasicategory] {f g : A ⟶ B} (h : NaturallyEquivalent f g) :
    ∃ a : A ⟶ Arr B, a ≫ src B = f ∧ a ≫ tgt B = g ∧ Valid a := by
  obtain ⟨e,k⟩ := representative h.some.hom
  let a := Pointwise.flip A B 1 e.edge
  have he : ed a = e.edge := Equiv.symm_apply_apply _ _
  have inj : Function.Injective (Named (A := A) (B := B)) := by
    intro f g h
    simpa only [MotYonedaFree.Transport.unnameNamed] using
      congrArg MotYonedaFree.Transport.unname h
  refine ⟨a,inj ?_,inj ?_,?_⟩
  · exact (edFace a 1).symm.trans ((congrArg ((Mapping A B).δ 1) he).trans e.src_eq)
  · exact (edFace a 0).symm.trans ((congrArg ((Mapping A B).δ 0) he).trans e.tgt_eq)
  · change Good (ed a)
    rw [he,good_iff,k]
    exact ⟨h.some.inv,h.some.hom_inv_id,h.some.inv_hom_id⟩

lemma powerNE [B.Quasicategory] (f g : A ⟶ power B n)
    (h : ∀ i, NaturallyEquivalent (f ≫ entry B n i) (g ≫ entry B n i)) :
    NaturallyEquivalent f g := by
  choose a s t v using fun i => asPath (h i)
  let b : A ⟶ Arr (power B n) := curry (collect fun i => uncurry (a i))
  have part (i) : b ≫ act (entry B n i) = a i := by
    apply uncurry_injective
    rw [act,uncurry_natural_right]
    unfold b
    rw [uncurry_curry]
    rfl
  have eq {p q : A ⟶ power B n} (e : ∀ i, p ≫ entry B n i = q ≫ entry B n i) : p = q := by
    ext m x
    funext i
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (e i) m) x
  have bs : b ≫ src _ = f := eq fun i => by rw [src,← ev,part]; exact s i
  have bt : b ≫ tgt _ = g := eq fun i => by rw [tgt,← ev,part]; exact t i
  rw [← bs,← bt]
  apply edValid
  have := MotDay.Core.powerQuasi B n
  apply Pointwise.detect
  intro x
  apply tupleGood
  intro i
  have k : Valid (b ≫ act (entry B n i)) := by rw [part]; exact v i
  rw [Valid,act,flip_map] at k
  rw [eval_flip]
  have m := good_map (evaluate B x) k
  rw [← flip_map,eval_flip] at m
  change Good (component (b ≫ act (entry B n i)) x) at m
  rw [Transport.raw_post] at m
  exact m

def unpackTwo (B : SSet.{u}) : power B 2 ⟶ B ⊗ B := lift (entry B 2 0) (entry B 2 1)
def packTwo (B : SSet.{u}) : B ⊗ B ⟶ power B 2 :=
  collect fun i => if i = 0 then fst _ _ else snd _ _

lemma pairNE [B.Quasicategory] (f g : A ⟶ B ⊗ B)
    (l : NaturallyEquivalent (f ≫ fst _ _) (g ≫ fst _ _))
    (r : NaturallyEquivalent (f ≫ snd _ _) (g ≫ snd _ _)) : NaturallyEquivalent f g := by
  have h := powerNE (f ≫ packTwo B) (g ≫ packTwo B) (by
    intro i
    fin_cases i
    · exact l
    · exact r)
  exact postEquivalent h (unpackTwo B)

end Transitions

namespace Transitions
open Mot.Extension GeoVolumeTwo.MotInversionDescent.Localization

abbrev pair (F : MonoidalDiagram.{u}) :=
  lift (Mot.projection F 2 0) (Mot.projection F 2 1)

lemma tensor_of_fold (D : SM.{u}) (m : base D ⊗ base D ⟶ base D)
    (h : NaturallyEquivalent (Monoidal.fold D.val) (pair D.val ≫ m)) :
    Day.Tensor D m := by
  have : (base D).Quasicategory := quasi D 1
  obtain ⟨r,_,k⟩ := D.property 2
  let s := packTwo (base D) ≫ r
  have p : NaturallyEquivalent (s ≫ pair D.val) (𝟙 _) := by
    have w := MotYonedaFree.whisker k (packTwo (base D)) (unpackTwo (base D))
    rw [Category.id_comp] at w
    exact w
  refine ⟨s,?_,?_,?_⟩
  · exact postEquivalent p (fst _ _)
  · exact postEquivalent p (snd _ _)
  · exact ⟨(preEq h s).some ≪≫ (postEquivalent p m).some⟩

theorem descendedTensor (ht : MotInversionTensor.Expected.tensor.{u})
    (H D : SM.{u}) (q : base H ⟶ base D) (p : value H.val 2 ⟶ value D.val 2)
    (d : Data p)
    {t : base H ⊗ base H ⟶ base H} (h : Day.Tensor H t)
    {m : base D ⊗ base D ⟶ base D}
    (c : NaturallyEquivalent ((q ⊗ₘ q) ≫ m) (t ≫ q))
    (pr : ∀ i, NaturallyEquivalent (p ≫ Mot.projection D.val 2 i)
      (Mot.projection H.val 2 i ≫ q))
    (fold : NaturallyEquivalent (p ≫ Monoidal.fold D.val) (Monoidal.fold H.val ≫ q)) :
    Day.Tensor D m := by
  have : (base D).Quasicategory := quasi D 1
  apply tensor_of_fold
  apply d.cancel
  have l : NaturallyEquivalent (p ≫ pair D.val) (pair H.val ≫ (q ⊗ₘ q)) :=
    pairNE _ _ (pr 0) (pr 1)
  have a : NaturallyEquivalent (Monoidal.fold H.val) (pair H.val ≫ t) := (ht H t h).1.2
  exact ⟨fold.some ≪≫ (postEquivalent a q).some ≪≫ (preEq c (pair H.val)).some.symm ≪≫
    (postEquivalent l m).some.symm⟩

end Transitions

namespace Relative
open scoped SSet.modelCategoryQuillen

/-- Restrict the mapping space to the chosen vertices. Its full subcategory
is a quasicategory, and every left two-horn still has an inverse triangle. -/
private lemma selectedKan {C : SSet.{u}} [C.Quasicategory] {x y : Vertex C}
    (P : Vertex (mappingSpace x y) → Prop) : (fullPart P).toSSet.KanComplex := by
  have := mappingKan x y
  have : (fullPart P).toSSet.Quasicategory := by
    rw [show fullPart P = MotYonedaFree.fullPart _ P by
      ext n t
      exact ⟨fun h j => h j.unop,fun h j => h j.op⟩]
    exact MotYonedaFree.fullQuasi P
  apply MotYoneda.Twisted.kanOfLeftTwo
  refine ⟨fun {a b} _ => ?_⟩
  obtain ⟨d,hd⟩ := KanComplex.hornFilling (a ≫ (fullPart P).ι)
  have h (t : Vertex Δ[2]) : P (d.app _ t) := by
    let z : Vertex (Λ[2,0] : SSet) := ⟨t,by rw [horn_obj_zero]; trivial⟩
    have e : (a.app _ z).val = d.app _ t := by
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hd (Opposite.op ⦋0⦌)) z
    rw [← e]
    exact here _
  refine ⟨⟨toFull P d h,?_,SemiCartesianMonoidalCategory.toUnit_unique _ _⟩⟩
  apply (cancel_mono (fullPart P).ι).mp
  rw [Category.assoc]
  exact hd.symm

end Relative

namespace Relative
open MotMappingExistence Mot.MappingUniversal.Square
open scoped SSet.modelCategoryQuillen
variable {A B C T : SSet.{u}}

/-- A map of the form "take the other endpoint of an arrow from c"
which lands in a specified subspace and is a weak equivalence onto it
has relative lifts over that subspace. -/
lemma endpoint [C.Quasicategory] [B.KanComplex] (c : Vertex C) (g : A ⟶ C)
    (j : B ⟶ A) [Mono j] (p : paths (SSet.const c) g ⟶ B)
    [(paths (SSet.const c) g).KanComplex]
    (k : p ≫ j = base (SSet.const c) g) (h : Mot.WeakEquivalence p) :
    Mot.Kan.Trivial p := by
  apply (MotKan.boundary _).mp
  intro n
  refine ⟨fun {a z} sq => ?_⟩
  obtain ⟨d,H,l,s,t,r⟩ := straighten p h a z sq.w
  let e := a ≫ leg (SSet.const c) g
  have u (i : Fin 2) : (H ≫ act (j ≫ g)) ≫ evalAt C 1 i =
      (H ≫ evalAt B 1 i) ≫ j ≫ g := ev _ _ _
  have w : deg 1 e ≫ edgeRestriction C 0 = ∂Δ[n].ι ≫ H ≫ act (j ≫ g) := by
    rw [degOther 1 e 0 (.inr ⟨rfl,rfl⟩),← Category.assoc ∂Δ[n].ι,r]
    change curry (snd _ _ ≫ (a ≫ leg _ _) ≫ tgt C) = _
    rw [(endsOf a).2,← k]
    apply uncurry_injective
    rw [uncurry_curry,act,uncurry_natural_right,uncurry_curry]
    simp only [Category.assoc]
  obtain ⟨y,b,v,m⟩ := liftSpine ∂Δ[n].ι (d ≫ leg (SSet.const c) g)
    (H ≫ act (j ≫ g)) (deg 1 e)
    (by rw [(endsOf d).2,← k,src,u,show H ≫ evalAt B 1 0 = _ from s]
        simp only [Category.assoc])
    (by rw [← Category.assoc,l]; exact degId 1 e 2 (.inr rfl)) w
  let f := y ≫ edgeRestriction C 1
  have fs : f ≫ src C = (z ≫ j) ≫ SSet.const c := by
    unfold f; rw [(faceEnds y).1,b,(endsOf d).1,comp_const,comp_const]
  have ft : f ≫ tgt C = (z ≫ j) ≫ g := by
    unfold f; rw [(faceEnds y).2.1,v,tgt,u,show H ≫ evalAt B 1 1 = _ from t,Category.assoc]
  have fe : ∂Δ[n].ι ≫ f = e := by
    unfold f; rw [← Category.assoc,m]; exact degId 1 e 1 (.inl rfl)
  refine ⟨⟨pack (z ≫ j) f fs ft,over_ext ?_ fe,?_⟩⟩
  · change ∂Δ[n].ι ≫ z ≫ j = a ≫ base _ _
    rw [← Category.assoc,← sq.w,Category.assoc,k]
  · apply (cancel_mono j).mp
    rw [Category.assoc,k]
    rfl

end Relative

namespace Relative
open MotMappingExistence Mot.MappingUniversal.Square
open scoped SSet.modelCategoryQuillen
variable {A B C T : SSet.{u}} [A.Quasicategory] [C.Quasicategory]
variable {y : Vertex C} {g : A ⟶ C}
local notation "fixed" => (SSet.const (X := A) y)

lemma trivial (c : Vertex (paths fixed g)) (x : Vertex A)
    [B.KanComplex] (j : B ⟶ fiberAt fixed g x) [Mono j]
    (r : R 0 c x ⟶ B) (hr : r ≫ j = q 0 c x)
    (e : mappingSpace (foot c) x ⟶ B) (a : mappingSpace (foot c) x ⟶ Tri C)
    (he : Mot.WeakEquivalence e)
    (k : a ≫ edgeRestriction C 2 = SSet.const (bar c))
    (m : a ≫ edgeRestriction C 0 = forgetEndpoints _ _ ≫ act g)
    (l : a ≫ edgeRestriction C 1 = e ≫ j ≫ inc fixed g x) :
    Mot.Kan.Trivial r := by
  have : (paths fixed g).Quasicategory := pathsQuasi _ _
  have hf : Fill 0 c x := by
    intro U T i _ v w s l r
    exact fillCol i (v ≫ incl 0 (foot c) x) y g _ w
      (barPair 0 c x v).1 (barPair 0 c x v).2 s l r
  let b := a ≫ edgeRestriction C 1
  have ds : b ≫ atI 0 C = SSet.const y := by
    change (a ≫ edgeRestriction C 1) ≫ src C = _
    rw [(faceEnds a).1,k,(barEnds c _).1,comp_const]
  obtain ⟨z,u,v⟩ := Square.glue a (deg 0 b) (degId 0 b 1 (.inr rfl)).symm
  obtain ⟨p,hp⟩ := Mot.MappingUniversal.projection 0 c x
  have ht := pTrivial (show Projects p from hp) hf
  obtain ⟨d,w,hd⟩ := Mot.MappingUniversal.realize (show Projects p from hp) (𝟙 _) z
    (by erw [← left,v,Category.id_comp]; exact degConst 0 b _ y 2 ds (.inl ⟨rfl,rfl⟩))
    (by erw [← right,u,m,Category.id_comp]; rfl) (by erw [atI,← bottom,u,k]; rfl)
  have := MotKan.trivialFib p ht
  have : (between 0 (foot c) x).KanComplex := mappingKan _ _
  have : (R 0 c x).KanComplex := HomotopicalAlgebra.isFibrant_of_fibration p
  have : (paths (SSet.const c) (intoPaths fixed g x)).KanComplex := (inferInstance : (R 0 c x).KanComplex)
  apply endpoint c (intoPaths fixed g x) j r hr
  apply cancelSection p ht d w
  have eq : d ≫ r = e := by
    apply (cancel_mono j).mp
    apply mapExt
    change ((d ≫ r) ≫ j) ≫ inc fixed g x = (e ≫ j) ≫ inc fixed g x
    rw [Category.assoc d r,hr,Category.assoc,← (wEnds _ _ _).2,← Category.assoc,hd,
      Category.assoc]
    change z ≫ tgt _ = _
    rw [← top,v,degId 0 b 0 (.inl rfl)]
    exact l
  rwa [eq]

end Relative

namespace Relative
open Mot.MappingUniversal.Square
variable {A B C U T : SSet.{u}} [C.Quasicategory]
variable {y : Vertex C} {g : A ⟶ C}
local notation "fixed" => (SSet.const (X := A) y)

/-- Lift a partially specified triangle whose diagonal belongs to the
selected subspace. The map along the remaining side is lifted as well. -/
lemma triangleLift (c : Vertex (paths fixed g)) (x : Vertex A)
    (j : B ⟶ fiberAt fixed g x) [Mono j]
    (r : R 0 c x ⟶ B) (hr : r ≫ j = q 0 c x) (tr : Mot.Kan.Trivial r)
    (i : U ⟶ T) [Mono i] (z : T ⟶ B)
    (d : U ⟶ mappingSpace (foot c) x) (v : U ⟶ Tri C)
    (l : v ≫ edgeRestriction C 2 = SSet.const (bar c))
    (k : v ≫ edgeRestriction C 0 = (d ≫ forgetEndpoints _ _) ≫ act g)
    (t : v ≫ edgeRestriction C 1 = i ≫ z ≫ j ≫ inc fixed g x) :
    ∃ (d' : T ⟶ mappingSpace (foot c) x) (a : T ⟶ Tri C), i ≫ d' = d ∧ i ≫ a = v ∧
      a ≫ edgeRestriction C 2 = SSet.const (bar c) ∧
      a ≫ edgeRestriction C 0 = (d' ≫ forgetEndpoints _ _) ≫ act g ∧
      a ≫ edgeRestriction C 1 = z ≫ j ≫ inc fixed g x := by
  let b := v ≫ edgeRestriction C 1
  have bs : b ≫ src C = SSet.const y := by
    unfold b; rw [(faceEnds v).1,l,(barEnds c _).1,comp_const]
  obtain ⟨w,w₀,w₁⟩ := Square.glue v (deg 0 b) (degId 0 b 1 (.inr rfl)).symm
  obtain ⟨p,hp⟩ := Mot.MappingUniversal.projection 0 c x
  obtain ⟨u,hu,hw⟩ := Mot.MappingUniversal.realize (show Projects p from hp) d w
    (by erw [← left,w₁]; exact degConst 0 b _ y 2 bs (.inl ⟨rfl,rfl⟩))
    (by erw [← right,w₀,k]; rfl) (by erw [atI,← bottom,w₀,l])
  have sq : CommSq u i r z := by
    constructor
    apply (cancel_mono j).mp
    apply mapExt
    change ((u ≫ r) ≫ j) ≫ inc fixed g x = ((i ≫ z) ≫ j) ≫ inc fixed g x
    rw [Category.assoc u r,hr,Category.assoc,← (wEnds _ _ _).2,← Category.assoc,hw]
    change w ≫ tgt _ = _
    rw [← top,w₁,degId 0 b 0 (.inl rfl),Category.assoc,Category.assoc]
    exact t
  have : HasLiftingProperty i r := tr i inferInstance
  let v' := sq.lift ≫ W 0 c x
  have iw : i ≫ v' = w := by unfold v'; rw [← Category.assoc,sq.fac_left,hw]
  have S : v' ≫ src _ = SSet.const (bar c) := by
    unfold v'; rw [Category.assoc]
    exact (congrArg (sq.lift ≫ ·) (wEnds 0 c x).1).trans (comp_const _ _)
  have Z : v' ≫ tgt _ = z ≫ j ≫ inc fixed g x := by
    change (sq.lift ≫ W 0 c x) ≫ atI (Fin.rev (0 : Fin 2)) _ = _
    rw [Category.assoc,(wEnds _ _ _).2,← hr,Category.assoc r,
      ← Category.assoc,sq.fac_right]
  have L : v' ≫ act (src C) = (sq.lift ≫ p ≫ incl 0 (foot c) x) ≫ act fixed := by
    rw [hp,Category.assoc,Category.assoc]
    exact congrArg (sq.lift ≫ ·) (arrSides (MappingUniversal.arrow 0 c x)).1
  have R' : v' ≫ act (tgt C) = ((sq.lift ≫ p) ≫ incl 0 (foot c) x) ≫ act g := by
    rw [Category.assoc sq.lift p,hp,Category.assoc,Category.assoc]
    exact congrArg (sq.lift ≫ ·) (arrSides (MappingUniversal.arrow 0 c x)).2
  have D : tri v' 0 ≫ edgeRestriction C 2 = SSet.const (bar c) := (bottom v').trans S
  have E : tri v' 1 ≫ edgeRestriction C 2 =
      deg 0 (tri v' 0 ≫ edgeRestriction C 2) ≫ edgeRestriction C 2 := by
    rw [left,L,D]
    exact (degConst 0 _ _ y 2 (by rw [atI,(barEnds c _).1,comp_const]) (.inl ⟨rfl,rfl⟩)).symm
  obtain ⟨a,a₂,a₀,a₁,ia⟩ := rectify i 0 (tri v' 0) (tri v' 1) v (seam v') E
    (by rw [← triPre,iw,w₀]) (by rw [← triPre,iw,w₁])
  exact ⟨sq.lift ≫ p,a,by erw [← Category.assoc,sq.fac_left,hu],ia,a₂.trans D,
    a₀.trans ((right v').trans R'),a₁.trans ((top v').trans Z)⟩

end Relative

namespace Relative
open Mot.MappingUniversal.Square
variable {A C : SSet.{u}} [A.Quasicategory] [C.Quasicategory]
variable {y : Vertex C} {g : A ⟶ C}
local notation "fixed" => (SSet.const (X := A) y)

lemma factor (c : Vertex (paths fixed g)) (x : Vertex A)
    (P : Vertex (fiberAt fixed g x) → Prop)
    (stable : ∀ {a b}, Edge a b → (P a ↔ P b))
    (e : mappingSpace (foot c) x ⟶ (fullPart P).toSSet)
    (a : mappingSpace (foot c) x ⟶ Tri C)
    (he : Mot.WeakEquivalence e)
    (k : a ≫ edgeRestriction C 2 = SSet.const (bar c))
    (m : a ≫ edgeRestriction C 0 = forgetEndpoints _ _ ≫ act g)
    (l : a ≫ edgeRestriction C 1 = e ≫ (fullPart P).ι ≫ inc fixed g x) :
    ∃ r : R 0 c x ⟶ (fullPart P).toSSet,
      r ≫ (fullPart P).ι = q 0 c x ∧ Mot.Kan.Trivial r := by
  have : (fiberAt fixed g x).KanComplex := mappingKan _ _
  have : (fullPart P).toSSet.KanComplex := selectedKan P
  have hf : Fill 0 c x := by
    intro U T i _ v w s l r
    exact fillCol i (v ≫ incl 0 (foot c) x) y g _ w
      (barPair 0 c x v).1 (barPair 0 c x v).2 s l r
  let b := a ≫ edgeRestriction C 1
  have ds : b ≫ atI 0 C = SSet.const y := by
    change (a ≫ edgeRestriction C 1) ≫ src C = _
    rw [(faceEnds a).1,k,(barEnds c _).1,comp_const]
  obtain ⟨z,u,v⟩ := Square.glue a (deg 0 b) (degId 0 b 1 (.inr rfl)).symm
  obtain ⟨p,hp⟩ := Mot.MappingUniversal.projection 0 c x
  have ht := pTrivial (show Projects p from hp) hf
  obtain ⟨d,w,hd⟩ := Mot.MappingUniversal.realize (show Projects p from hp) (𝟙 _) z
    (by erw [← left,v,Category.id_comp]; exact degConst 0 b _ y 2 ds (.inl ⟨rfl,rfl⟩))
    (by erw [← right,u,m,Category.id_comp]; rfl) (by erw [atI,← bottom,u,k]; rfl)
  have eq : d ≫ q 0 c x = e ≫ (fullPart P).ι := by
    apply mapExt
    change (d ≫ q 0 c x) ≫ inc fixed g x = (e ≫ (fullPart P).ι) ≫ inc fixed g x
    rw [Category.assoc,← (wEnds _ _ _).2,← Category.assoc,hd,Category.assoc]
    change z ≫ tgt _ = _
    rw [← top,v,degId 0 b 0 (.inl rfl)]
    exact l
  have all (t : Vertex (R 0 c x)) : P ((q 0 c x).app _ t) := by
    obtain ⟨o,ho⟩ := (MotKan.sectionIso p ht d w).1.2 (π₀.mk t)
    obtain ⟨i,rfl⟩ := π₀.mk_surjective o
    let test := π₀.lift P (fun _ _ edge => propext (stable edge))
    have v := congrArg (fun z => test (mapπ₀ (q 0 c x) z)) ho
    change P ((d ≫ q 0 c x).app _ i) = P ((q 0 c x).app _ t) at v
    rw [← v,eq]
    exact here (e.app _ i)
  exact ⟨toFull P _ all,rfl,trivial c x _ _ rfl e a he k m l⟩

end Relative

namespace Transitions
open Mot.Extension MotCategories.Arrows
open GeoVolumeTwo.MotInversionDescent.Localization

lemma composes (H : SM.{u}) : Composes H := by
  intro n k f g
  obtain ⟨a⟩ := (nerve.nonempty_compStruct_iff f g _).mpr rfl
  exact edgeMap_comp (a.map H.val)

lemma one (F : MonoidalDiagram.{u+1}) (i : Fin 1) : Mot.projection F 1 i = 𝟙 _ := by
  have e : inert.{u+2} 1 i = 𝟙 (ar 1) := by
    funext j
    have h : j = i := Subsingleton.elim _ _
    have k : j = 0 := Subsingleton.elim _ _
    change (if j = i then some 0 else none) = some j
    rw [ite_eq_left h,k]
  change edgeMap ((nerve.edgeMk (inert 1 i)).map F) = _
  rw [e,nerve.edgeMk_id]
  let v := nerveEquiv.symm (ar.{u} 1)
  have k : (Edge.id v).map F = Edge.id _ := by
    apply Edge.ext
    exact SSet.σ_naturality_apply F 0 v
  erw [k,edgeMap_id]
  rfl

variable {H : SM.{u}} {Y : SSet.{u+1}} [Y.Quasicategory]
variable {q : base H ⟶ Y} {n k : ℕ}

omit [Y.Quasicategory] in
lemma oneMarked (a : Relations.Arrow (base H)) :
    Marked H q (n := 1) a ↔ Good (q.app _ a) := by
  unfold Marked
  simp only [one,Category.id_comp]
  exact ⟨fun h => h 0,fun h _ => h⟩

theorem transitionMarked (ht : MotInversionTensor.Expected.tensor.{u})
    {t : base H ⊗ base H ⟶ base H} (h : Day.Tensor H t)
    {m : Y ⊗ Y ⟶ Y} (c : NaturallyEquivalent ((q ⊗ₘ q) ≫ m) (t ≫ q))
    (a : Relations.Arrow (value H.val n)) (ha : Marked H q a)
    (f : ar n ⟶ ar k) : Marked H q ((transition H f).app _ a) :=
  marked_of_composes (composes H) (foldMarked ht h c) a ha f

end Transitions

namespace Components
open MotCategories.Arrows SSet.HomotopyCategory
open MotRelationsCells.Transport (rawEdge raw_src raw_tgt raw_named)
open MotRelationsCells.Classes (encode encode_end read_encode read_square)
section
variable {I C : SSet.{u}} {F G : I ⟶ C}
def arrowAt (a : I ⟶ Arr C) (s : a ≫ src _ = F) (t : a ≫ tgt _ = G)
    (i : Vertex I) : Edge (F.app _ i) (G.app _ i) :=
  ⟨rawEdge (a.app _ i),(raw_src _).trans (congrArg (fun f : I ⟶ C => f.app _ i) s),
    (raw_tgt _).trans (congrArg (fun f : I ⟶ C => f.app _ i) t)⟩

lemma square (a : I ⟶ Arr C) (s : a ≫ src _ = F) (t : a ≫ tgt _ = G)
    {i j : Vertex I} (f : Edge i j) :
    homMk (arrowAt a s t i) ≫ homMk (f.map G) = homMk (f.map F) ≫ homMk (arrowAt a s t j) := by
  let e := f.map a
  have h := read_square (encode e.edge) (arrowAt a s t i) (f.map G)
    (f.map F) (arrowAt a s t j)
    (by rw [(encode_end e).1]; rfl)
    (by
      change readSimplex (encode e.edge ≫ act (tgt _)) = _
      rw [readAct]
      exact (congrArg ((tgt C).app _) (read_encode e.edge)).trans (congrArg (fun v : I ⟶ C => v.app _ f.edge) t))
    (by
      change readSimplex (encode e.edge ≫ act (src _)) = _
      rw [readAct]
      exact (congrArg ((src C).app _) (read_encode e.edge)).trans (congrArg (fun v : I ⟶ C => v.app _ f.edge) s))
    (by rw [(encode_end e).2]; rfl)
  exact h
end
variable {I : SSet.{u+1}} {F G : I ⟶ Categories.{u}}

lemma natural (a : I ⟶ Arr Categories.{u}) (s : a ≫ src _ = F) (t : a ≫ tgt _ = G)
    {i j : Vertex I} (f : Edge i j) :
    NaturallyEquivalent (edgeMap (arrowAt a s t i) ≫ edgeMap (f.map G))
      (edgeMap (f.map F) ≫ edgeMap (arrowAt a s t j)) := by
  have : Categories.{u}.Quasicategory := MotCategoriesQuasi.quasi
  have h := square a s t f
  obtain ⟨d,k⟩ := representative (homMk (arrowAt a s t i) ≫ homMk (f.map G))
  obtain ⟨p⟩ := triangle (arrowAt a s t i) (f.map G) d k.symm
  obtain ⟨q⟩ := triangle (f.map F) (arrowAt a s t j) d (h.symm.trans k.symm)
  exact ⟨(edgeMap_comp p).some ≪≫ (edgeMap_comp q).some.symm⟩

end Components
-- Assembly
namespace Components
open MotCategories.Arrows Transitions MotYonedaFree.Transport
open GeoVolumeTwo.MotInversionDescent.Localization
abbrev IndexCat := nerve PointedArity.{u+2}
abbrev objAt (n : ℕ) : Vertex IndexCat.{u} := nerveEquiv.symm (ar n)

variable {H : Mot.Extension.SM.{u}} {G : MonoidalDiagram.{u+1}}

def levelMap (a : IndexCat.{u} ⟶ Arr Categories.{u+1}) (s : a ≫ src _ = H.val)
    (t : a ≫ tgt _ = G) (n : ℕ) : value H.val n ⟶ value G n :=
  edgeMap (arrowAt a s t (objAt n))

lemma inertSquare (a : IndexCat.{u} ⟶ Arr Categories.{u+1}) (s : a ≫ src _ = H.val)
    (t : a ≫ tgt _ = G) (n : ℕ) (i : Fin n) :
    NaturallyEquivalent (levelMap a s t n ≫ Mot.projection G n i)
      (Mot.projection H.val n i ≫ levelMap a s t 1) :=
  natural a s t (nerve.edgeMk (inert n i))

lemma segalSquare (a : IndexCat.{u} ⟶ Arr Categories.{u+1}) (s : a ≫ src _ = H.val)
    (t : a ≫ tgt _ = G) (n : ℕ) :
    NaturallyEquivalent (levelMap a s t n ≫ segalMap G n)
      (atArity H (levelMap a s t 1) n) := by
  have : (value G 1).Quasicategory :=
    ((G.app _ (objAt 1) : CoherentSimplex SSet.Quasicategory true ⦋0⦌).ob 0).property
  exact powerNE _ _ (inertSquare a s t n)

/-- Upgrade a pointwise localization prism to a compatible Segal diagram
with the specified multiplication and an actual strong functor. -/
theorem upgrade (ht : MotInversionTensor.Expected.tensor.{u})
    (a : IndexCat.{u} ⟶ Arr Categories.{u+1}) (s : a ≫ src _ = H.val)
    (t : a ≫ tgt _ = G)
    (d : ∀ n, Nonempty (Data (levelMap a s t n)))
    (r : ∀ n (e : Relations.Arrow (value H.val n)), Marked H (levelMap a s t 1) e →
      Good ((levelMap a s t n).app _ e))
    {b : Mot.Extension.base H ⊗ Mot.Extension.base H ⟶ Mot.Extension.base H}
    (h : Day.Tensor H b) {m : value G 1 ⊗ value G 1 ⟶ value G 1}
    (c : NaturallyEquivalent ((levelMap a s t 1 ⊗ₘ levelMap a s t 1) ≫ m)
      (b ≫ levelMap a s t 1)) :
    ∃ (hg : ∀ n, CategoricalEquivalence (segalMap G n))
      (l : Vertex (Mot.Extension.strong H ⟨G,hg⟩)),
      Mot.Extension.Underlying l (levelMap a s t 1) ∧ Day.Tensor ⟨G,hg⟩ m ∧
      ∀ i : Vertex IndexCat, unname l.val.2 ≫ MappingCore.evaluate Categories i =
        unname (a.app _ i) := by
  have hg (n) := segal (levelMap a s t n) (levelMap a s t 1) (d n).some
    (d 1).some (r n) (segalSquare a s t n)
  have tensor := descendedTensor ht H ⟨G,hg⟩ (levelMap a s t 1) (levelMap a s t 2)
    (d 2).some h c (inertSquare a s t 2) (natural a s t (nerve.edgeMk binary.{u}))
  subst G
  obtain ⟨l,k⟩ := DiagramLift.realize a s
  refine ⟨hg,l,?_,tensor,k⟩
  change Mot.Monoidal.Realizes (SSet.yonedaEquiv (unname l.val.2 ≫
    MappingCore.evaluate Categories (objAt 1))) (levelMap a s rfl 1)
  rw [k (objAt 1)]
  unfold Mot.Monoidal.Realizes
  exact ⟨congrArg underlying (arrowAt a s rfl (objAt 1)).src_eq,
    congrArg underlying (arrowAt a s rfl (objAt 1)).tgt_eq,rfl⟩

end Components

namespace Components
open MotCategories.Arrows Transitions Mot.Extension
open GeoVolumeTwo.MotInversionDescent.Localization
open DiagramLift

lemma fromFunctor (A : Vertex Categories.{u}) (B : InfinityCategory.{u})
    (f : underlying A ⟶ B.val) :
    ∃ e : Edge A (point B), edgeMap e = f := by
  revert f
  rw [MotCategories.Panels.vertex A]
  intro f
  exact ⟨edge (A := A.ob 0) (B := B) f,rfl⟩

variable {H : SM.{u}} {Y : SSet.{u+1}} {q : base H ⟶ Y}

structure Level (H : SM.{u}) (q : base H ⟶ Y) (n : ℕ) where
  out : Vertex Categories.{u+1}
  map : Edge (H.val.app _ (objAt n)) out
  data : Data (edgeMap map)
  marked : ∀ a : Relations.Arrow (value H.val n),
    Good ((edgeMap map).app _ a) ↔ Marked H q a

def Level.vertex {n} (l : Level H q n) : Vertex (DiagramLift.Total H.val) :=
  ⟨(objAt n,Named (SSet.yonedaEquiv.symm l.map.edge)),
    ((MotRelationsCells.named_src _).trans l.map.src_eq).symm⟩

lemma levels [Y.Quasicategory] (d : Data q) :
    ∃ f : ∀ n, Level H q n, ∃ h : underlying (f 1).out = Y,
      edgeMap (f 1).map ≫ eqToHom h = q := by
  have existsLevel (n : ℕ) : Nonempty (Level H q n) := by
    let B : InfinityCategory := ⟨power Y n,MotDay.Core.powerQuasi Y n⟩
    obtain ⟨e,w⟩ := fromFunctor (H.val.app _ (objAt n)) B (atArity H q n)
    refine ⟨⟨point B,e,?_,?_⟩⟩
    · rw [w]; exact (arityData d n).some
    · intro a; rw [w]; exact arityMarked a
  let B : InfinityCategory := ⟨Y,inferInstance⟩
  obtain ⟨e,w⟩ := fromFunctor (H.val.app _ (objAt 1)) B q
  let l : Level H q 1 := ⟨point B,e,by rw [w]; exact d,by
    intro a
    rw [w]
    exact (oneMarked a).symm⟩
  let f := Function.update (fun n => (existsLevel n).some) 1 l
  have k : f 1 = l := Function.update_self ..
  refine ⟨f,?_⟩
  rw [k]
  exact ⟨rfl,w⟩

end Components

namespace Components
open MotCategories.Arrows Transitions Mot.Extension
open GeoVolumeTwo.MotInversionDescent.Localization
open MotRelationsCells.Transport (rawEdge raw_tgt raw_named)
variable {H : SM.{u}} {Y : SSet.{u+1}} {q : base H ⟶ Y}

abbrev sizeAt (x : Vertex IndexCat.{u}) : ℕ := (nerveEquiv x).size

lemma index_at (x : Vertex IndexCat.{u}) : objAt (sizeAt x) = x :=
  nerveEquiv.symm_apply_apply x

lemma size_at (n : ℕ) : sizeAt (objAt.{u} n) = n := by
  unfold sizeAt objAt
  rw [Equiv.apply_symm_apply]

lemma build (f : ∀ n, Level H q n)
    (hf : ∀ n k, Border.Local (DiagramLift.index H.val) (f n).vertex (f k).vertex) :
    ∃ (a : IndexCat.{u} ⟶ Arr Categories.{u+1}) (_s : a ≫ src _ = H.val),
      ∀ n, a.app _ (objAt n) = Named (SSet.yonedaEquiv.symm (f n).map.edge) := by
  have : Categories.{u+1}.Quasicategory := MotCategoriesQuasi.quasi
  have : InnerFibration (src Categories.{u+1}) := MotCellsContract.sourceInner
  have : InnerFibration (DiagramLift.index H.val) := Dec.baseInner _ _
  have : (DiagramLift.Total H.val).Quasicategory :=
    quasicategory_of_innerFibration (DiagramLift.index H.val)
  let v (x : Vertex IndexCat.{u}) := (f (sizeAt x)).vertex
  obtain ⟨p,k,w⟩ := MotMappingPointwise.Border.sectionOfLocal (DiagramLift.index H.val) (𝟙 IndexCat) v
    (fun x => index_at x) (fun x y => hf _ _)
  refine ⟨p ≫ DiagramLift.line H.val,?_,fun n => ?_⟩
  · rw [Category.assoc,show DiagramLift.line H.val ≫ src _ =
      DiagramLift.index H.val ≫ H.val from (fiberProductSquare _ _).w.symm,
      ← Category.assoc,k,Category.id_comp]
  · change (DiagramLift.line H.val).app _ (p.app _ (objAt n)) = _
    rw [w]
    unfold v
    rw [size_at]
    rfl

lemma edge_transport {x y z : Vertex Categories.{u}} {e : Edge x y} {d : Edge x z}
    (h : e.edge = d.edge) :
    ∃ k : underlying y = underlying z, edgeMap e ≫ eqToHom k = edgeMap d := by
  have eq : y = z := e.tgt_eq.symm.trans ((congrArg (Categories.δ 0) h).trans d.tgt_eq)
  subst z
  have : e = d := Edge.ext h
  subst d
  exact ⟨rfl,Category.comp_id _⟩

lemma level_transport {G : MonoidalDiagram.{u+1}}
    (a : IndexCat.{u} ⟶ Arr Categories.{u+1})
    (s : a ≫ src _ = H.val) (t : a ≫ tgt _ = G) {n : ℕ} (l : Level H q n)
    (w : a.app _ (objAt n) = Named (SSet.yonedaEquiv.symm l.map.edge)) :
    ∃ k : value G n = underlying l.out,
      levelMap a s t n ≫ eqToHom k = edgeMap l.map := by
  apply edge_transport (e := arrowAt a s t (objAt n))
  change rawEdge (a.app _ (objAt n)) = _
  rw [w,raw_named]

end Components

namespace Components
open MotCategories.Arrows Transitions Mot.Extension
open GeoVolumeTwo.MotInversionDescent.Localization
open MotYonedaFree.Transport

lemma transportLevel {A B C : SSet.{u}} {p : A ⟶ B} {q : A ⟶ C}
    (k : B = C) (h : p ≫ eqToHom k = q) (d : Data q) :
    Nonempty (Data p) ∧ ∀ a : Relations.Arrow A, Good (q.app _ a) → Good (p.app _ a) := by
  subst C
  subst q
  exact ⟨⟨d⟩,fun _ => id⟩

variable {H : SM.{u}} {Y : SSet.{u+1}} {q : base H ⟶ Y}

def PointwiseLevels {D : SM.{u}} (l : Vertex (strong H D)) (q : Mot.Extension.base H ⟶ Y) : Prop :=
  ∀ n : ℕ, ∃ i : Level H q n,
    unname l.val.2 ≫ MappingCore.evaluate Categories (objAt n) =
      SSet.yonedaEquiv.symm i.map.edge

/-- Given the local relative factorization for the pointwise choices,
assemble all the finite-pointed-set coherences, including the unit.
At arity one the new base is identified by equality with the given image. -/
theorem coherent (ht : MotInversionTensor.Expected.tensor.{u})
    {S : Set (Relations.Arrow (Mot.Extension.base H))} (ref : Reflection S q)
    {b : Mot.Extension.base H ⊗ Mot.Extension.base H ⟶ Mot.Extension.base H}
    (h : Day.Tensor H b) {m : Y ⊗ Y ⟶ Y}
    (sep : Day.Separately.{u,u+1} m) (c : NaturallyEquivalent ((q ⊗ₘ q) ≫ m) (b ≫ q))
    (hf : ∀ n k (i : Level H q n) (j : Level H q k),
      Border.Local (DiagramLift.index H.val) i.vertex j.vertex) :
    ∃ (D : SM.{u}) (l : Vertex (strong H D)) (p : Mot.Extension.base H ⟶ Mot.Extension.base D),
      Day.Compatible.{u,u+1} D ∧ Underlying l p ∧ Reflection S p ∧
      PointwiseLevels l p ∧ ∃ k : Mot.Extension.base D = Y, p ≫ eqToHom k = q := by
  have : (Mot.Extension.base H).Quasicategory := quasi H 1
  obtain ⟨_,qy,_⟩ := ref.1.1
  obtain ⟨r,hi,hu⟩ := ref.2.2.2.2
  obtain ⟨d⟩ := ofReflection hi hu
  obtain ⟨f,e,w⟩ := levels d
  obtain ⟨a,s,u⟩ := build f (fun n k => hf n k _ _)
  let G := a ≫ tgt _
  have t : a ≫ tgt _ = G := rfl
  have tr (n : ℕ) := level_transport a s t (f n) (u n)
  have dl (n : ℕ) :=
    transportLevel (tr n).choose (tr n).choose_spec (f n).data
  obtain ⟨r₁,e₁⟩ := tr 1
  have v : value G 1 = Y := r₁.trans e
  have hq : levelMap a s t 1 ≫ eqToHom v = q := by
    have aux {A B C D : SSet.{u+1}} (p : A ⟶ B) (k : B = C) (l : C = D) :
        p ≫ eqToHom (k.trans l) = (p ≫ eqToHom k) ≫ eqToHom l := by
      rw [Category.assoc,eqToHom_trans]
    exact (aux (levelMap a s t 1) r₁ e).trans ((congrArg (· ≫ eqToHom e) e₁).trans w)
  subst Y
  rw [eqToHom_refl,Category.comp_id] at hq
  subst q
  have mark (n : ℕ) (z : Relations.Arrow (value H.val n))
      (hz : Marked H (levelMap a s t 1) z) : Good ((levelMap a s t n).app _ z) :=
    (dl n).2 z (((f n).marked z).mpr hz)
  obtain ⟨hg,l,hl,hm,eval⟩ := upgrade ht a s t (fun n => (dl n).1) mark h c
  refine ⟨⟨G,hg⟩,l,_,⟨m,hm,sep⟩,hl,ref,?_,rfl,rfl⟩
  intro n
  refine ⟨f n,?_⟩
  rw [eval,u n,unnameNamed]

end Components

namespace Relative
open MotCategoriesConservative
variable {C T U : SSet.{u}} {x y z : Vertex C}

def StableAt (x z : Vertex C) (P : Vertex (Arr C) → Prop) :=
  ∀ {a b : Vertex (mappingSpace x z)}, Edge a b → (P a.val.2 ↔ P b.val.2)

lemma extend [C.Quasicategory] {p : Vertex (Arr C)} (s : (src C).app _ p = x)
    (t : (tgt C).app _ p = y) {P : Vertex (Arr C) → Prop}
    (hs : StableAt x z P) (hc : Classifies x y z p P)
    (i : U ⟶ T) [Mono i] (b : T ⟶ Arr C) (bs : b ≫ src C = SSet.const x)
    (bt : b ≫ tgt C = SSet.const z) (bp : ∀ j : Vertex T, P (b.app _ j))
    (v : U ⟶ Tri C) (l : v ≫ edgeRestriction C 2 = SSet.const p)
    (k : v ≫ edgeRestriction C 1 = i ≫ b) :
    ∃ a : T ⟶ Tri C, i ≫ a = v ∧ a ≫ edgeRestriction C 2 = SSet.const p ∧
      a ≫ edgeRestriction C 1 = b := by
  let f := SSet.const (X := C) x
  let c : Vertex (paths f (𝟙 C)) :=
    ⟨(y,p),Prod.ext ((constVertex x y).trans s.symm) t.symm⟩
  have hx : f.app _ z = x := constVertex _ _
  rw [← hx] at hs hc bs
  let W (a : Vertex (fiberAt f (𝟙 C) z)) := P a.val.2
  obtain ⟨e,a,he,h₂,h₀,h₁⟩ := hc
  have e₀ : a ≫ edgeRestriction C 0 = forgetEndpoints y z ≫ act (𝟙 C) := by
    rw [h₀,act,CategoryTheory.Functor.map_id,Category.comp_id]
  obtain ⟨r,hr,tr⟩ := factor (g := 𝟙 C) c z W hs e a he h₂ e₀ h₁
  let b' := toFull W (restrictTo b bs bt) bp
  have vs : (v ≫ edgeRestriction C 0) ≫ src C = SSet.const y := by
    rw [← (faceEnds v).2.2,l,const_comp,t]
  have vt : (v ≫ edgeRestriction C 0) ≫ tgt C = SSet.const z := by
    rw [← (faceEnds v).2.1,k,Category.assoc,bt,comp_const]
  let d := restrictTo _ vs vt
  have eq : v ≫ edgeRestriction C 0 = (d ≫ forgetEndpoints _ _) ≫ act (𝟙 C) := by
    rw [act,CategoryTheory.Functor.map_id,Category.comp_id]
    rfl
  obtain ⟨_,u,_,iu,l',_,k'⟩ := triangleLift c z _ r hr tr i b' d v l eq k
  exact ⟨u,iu,l',k'⟩

end Relative

namespace Components
open MotCategories.Arrows Transitions Mot.Extension Cores SSet.HomotopyCategory MotMappingPointwise
open GeoVolumeTwo.MotInversionDescent.Localization
open MotRelationsCells.Transport (rawEdge raw_src raw_tgt raw_named)
open MotRelationsCells.Classes (asEdge asEdge_rel)

variable {A B D : Vertex Categories.{u}}

lemma edgeEq {f g : Edge A B} (h : homMk f = homMk g) :
    NaturallyEquivalent (edgeMap f) (edgeMap g) := by
  have : Categories.{u}.Quasicategory := MotCategoriesQuasi.quasi
  obtain ⟨s⟩ := triangle f (Edge.id B) g (by rw [homMk_id,Category.comp_id,h])
  have k := edgeMap_comp s
  rwa [edgeMap_id,Category.comp_id] at k

lemma stable (p : Edge A B) (D : Vertex Categories.{u}) : Relative.StableAt A D (Eligible p D) := by
  intro a b e
  have : (underlying D).Quasicategory := (D.ob 0).property
  have eq (x : Vertex (mappingSpace A D)) : (asEdge x).edge = rawEdge x.val.2 := by
    change MotRelationsCells.Classes.readSimplex (SSet.const x ≫ forgetEndpoints _ _) = _
    rw [const_comp]
    rfl
  have k := edgeEq (asEdge_rel e)
  constructor
  · intro ha f hf w hw
    have r : f = asEdge b := Edge.ext (hf.trans (eq b).symm)
    subst f
    exact goodCongr k w (ha _ (eq a) w hw)
  · intro hb f hf w hw
    have r : f = asEdge a := Edge.ext (hf.trans (eq a).symm)
    subst f
    exact goodCongr ⟨k.some.symm⟩ w (hb _ (eq b) w hw)

section
variable {I C T : SSet.{u}} {F : I ⟶ C} {i j : Vertex I} {z : Vertex C}

lemma readTriangle (g : Edge (F.app _ j) z)
    (e : T ⟶ Arr I) (s : e ≫ src I = SSet.const i) (t : e ≫ tgt I = SSet.const j)
    (a : T ⟶ Tri C) (l : a ≫ edgeRestriction C 2 = e ≫ act F)
    (r : a ≫ edgeRestriction C 0 = SSet.const (Named (SSet.yonedaEquiv.symm g.edge)))
    (x : Vertex T) (f : Edge (F.app _ i) z)
    (h : f.edge = rawEdge ((a ≫ edgeRestriction C 1).app _ x)) :
    ∃ d : Edge i j, Nonempty ((d.map F).CompStruct g f) := by
  let d := MotRelationsCells.Classes.edgeOf (SSet.const x ≫ e)
    (by rw [Category.assoc,s,comp_const]) (by rw [Category.assoc,t,comp_const])
  let u := MotRelationsCells.Classes.readSimplex (SSet.const x ≫ a)
  refine ⟨d,⟨Edge.CompStruct.mk u ?_ ?_ ?_⟩⟩
  · unfold u
    rw [MotRelationsCells.Classes.readFace,Category.assoc,l,← Category.assoc]
    exact readAct _ F
  · unfold u
    rw [MotRelationsCells.Classes.readFace,Category.assoc,r,comp_const]
    exact raw_named _
  · unfold u
    rw [MotRelationsCells.Classes.readFace,Category.assoc,const_comp]
    exact h.symm

end
end Components

namespace Components
open MotCategories.Arrows Transitions Mot.Extension Cores
open GeoVolumeTwo.MotInversionDescent.Localization
open MotRelationsCells (named_src named_tgt)
open MotRelationsCells.Transport (rawEdge)

variable {H : SM.{u}} {Y : SSet.{u+1}}
variable {q : base H ⟶ Y} {n k : ℕ}

/-- Stability of the coordinatewise class under every finite pointed map. -/
def StableTransitions (H : SM.{u}) (q : base H ⟶ Y) : Prop :=
  ∀ {n k : ℕ} (w : Relations.Arrow (value H.val n)), Marked H q w →
    ∀ g : ar n ⟶ ar k, Marked H q ((transition H g).app _ w)

def targetVertex {H : SM.{u}} {k : ℕ} {z : Vertex Categories.{u+1}}
    (g : Edge (H.val.app _ (objAt k)) z) : Vertex (DiagramLift.Total H.val) :=
  ⟨(objAt k, Named (SSet.yonedaEquiv.symm g.edge)), ((named_src _).trans g.src_eq).symm⟩

/-- The source is a localization. At the target it suffices to send the
marked arrows to equivalences, even without a converse. -/
lemma factorsTo (hc : Precomposition.{u+1}) (hm : StableTransitions H q)
    (i : Level H q n) {z : Vertex Categories.{u+1}} (g : Edge (H.val.app _ (objAt k)) z)
    (hg : ∀ w : Relations.Arrow (value H.val k), Marked H q w → Good ((edgeMap g).app _ w)) :
    DiagramLift.Factors H.val i.vertex (targetVertex (H := H) (k := k) g) := by
  have : Categories.{u+1}.Quasicategory := MotCategoriesQuasi.quasi
  have : (underlying z).Quasicategory := (z.ob 0).property
  intro T U e s r a l b v hv kv
  let L := Named (SSet.yonedaEquiv.symm i.map.edge)
  have sa : (a ≫ edgeRestriction _ 1) ≫ src _ = SSet.const (H.val.app _ (objAt n)) := by
    rw [(faceEnds a).1,l,src,ev,s,const_comp]
    rfl
  have ta : (a ≫ edgeRestriction _ 1) ≫ tgt _ = SSet.const z := by
    rw [(faceEnds a).2.1,b,const_comp]
    exact congrArg (fun o => SSet.const (X := T) o) ((named_tgt _).trans g.tgt_eq)
  refine Relative.extend (p := L) ((named_src _).trans i.map.src_eq)
    ((named_tgt _).trans i.map.tgt_eq) (stable i.map z) (hc i.map i.data z)
    U.ι _ sa ta ?_ v hv kv
  intro x f hf w hw
  obtain ⟨d,⟨dd⟩⟩ := readTriangle (F := H.val) (i := objAt n) (j := objAt k)
    g e s r a l b x f hf
  obtain ⟨φ,rfl⟩ := nerve.edgeMk_surjective (x := ar n) (y := ar k) d
  exact goodCongr (edgeMap_comp dd) w (hg _ (hm w ((i.marked _).mp hw) φ))

open MotMappingPointwise.Border Mot.MappingUniversal.Square in
/-- For the particular arity choices, lift all squares over an index arrow.
This supplies the local hypothesis of the section construction. -/
private lemma levelLocal (hc : Precomposition.{u+1}) (hm : StableTransitions H q)
    (i : Level H q n) (j : Level H q k) :
    Border.Local (DiagramLift.index H.val) i.vertex j.vertex := by
  have : Categories.{u+1}.Quasicategory := MotCategoriesQuasi.quasi
  have fac : DiagramLift.Factors H.val i.vertex j.vertex :=
    factorsTo hc hm i (k := k) j.map (fun w => (j.marked w).mpr)
  let F := H.val
  let C := Categories.{u+1}
  let p := DiagramLift.index F
  let r := DiagramLift.line F
  have sq : IsPullback p r F (src C) := fiberProductSquare _ _
  intro T U a e s t l u w
  let b := a ≫ act r
  have bs : b ≫ src _ = SSet.const (r.app _ i.vertex) := by
    unfold b
    rw [src,ev,s,const_comp]
  have bt : b ≫ tgt _ = SSet.const (r.app _ j.vertex) := by
    unfold b
    rw [tgt,ev,t,const_comp]
  have be : b ≫ act (src C) = U.ι ≫ e ≫ act F := by
    unfold b
    rw [actComp,← sq.w,← actComp,w,Category.assoc]
  obtain ⟨z,hz,kz,uz⟩ := liftSpine U.ι (e ≫ act F) (SSet.const (r.app _ j.vertex))
    (tri b 1) (by
      rw [tgt,ev,u,const_comp,const_comp]
      exact congrArg (fun v => SSet.const (X := T) v) j.vertex.property)
    ((left b).trans be) (by rw [top,bt,comp_const])
  obtain ⟨d,ud,hd,kd⟩ := fac U e l u z hz kz (tri b 0) ((bottom b).trans bs)
    (by rw [← Category.assoc,uz,seam])
  obtain ⟨v,hv,kv⟩ := Square.glue d z kd
  have glue : e ≫ act F = v ≫ act (src C) := by rw [← left,kv,hz]
  obtain ⟨m,mp,mr⟩ := MotCompactTransport.pbArrow sq e v glue
  refine ⟨m,sq.hom_ext ?_ ?_,sq.hom_ext ?_ ?_,MotCompactTransport.pbExt sq ?_ ?_,mp⟩
  · rw [← ev,mp,l,const_comp]
  · rw [← ev,mr,← bottom,hv,hd,const_comp]
  · rw [tgt,← ev,mp,u,const_comp]
  · rw [tgt,← ev,mr,← top,kv,kz,const_comp]
  · rw [Category.assoc,mp,w]
  · rw [Category.assoc,mr]
    change U.ι ≫ v = b
    apply Square.ext
    · rw [triPre,hv,ud]
    · rw [triPre,kv,uz]

variable [Y.Quasicategory]

theorem coherent_of_precomposition (hc : Precomposition.{u+1})
    (ht : MotInversionTensor.Expected.tensor.{u})
    {S : Set (Relations.Arrow (base H))} (ref : Reflection S q)
    {b : base H ⊗ base H ⟶ base H}
    (h : Day.Tensor H b) {m : Y ⊗ Y ⟶ Y}
    (sep : Day.Separately.{u,u+1} m) (c : NaturallyEquivalent ((q ⊗ₘ q) ≫ m) (b ≫ q)) :
    ∃ (D : SM.{u}) (l : Vertex (strong H D)) (p : base H ⟶ base D),
      Day.Compatible.{u,u+1} D ∧ Underlying l p ∧ Reflection S p ∧
      PointwiseLevels l p ∧ ∃ k : base D = Y, p ≫ eqToHom k = q :=
  coherent ht ref h sep c fun _ _ =>
    levelLocal hc (fun a ha g => transitionMarked ht h c a ha g)

end Components

-- Restriction
namespace Relative
open MotMappingCopowers Mot.MappingCore
open scoped SSet.modelCategoryQuillen
variable {A B C T : SSet.{u}} {p : Vertex (Arr C)} {a : A ⟶ Arr C} {b : B ⟶ Arr C}

/-- Both projections of the triangle correspondence have the relative extension
property. The two selected spaces need not be the entire mapping spaces. -/
def Correspondence (p : Vertex (Arr C)) (a : A ⟶ Arr C) (b : B ⟶ Arr C) : Prop :=
  ∀ {T U : SSet.{u}} (i : U ⟶ T) [Mono i] (v : U ⟶ Tri C),
    v ≫ edgeRestriction C 2 = SSet.const p →
    (∀ f : T ⟶ A, v ≫ edgeRestriction C 0 = i ≫ f ≫ a →
      ∃ (g : T ⟶ B) (w : T ⟶ Tri C), i ≫ w = v ∧ w ≫ edgeRestriction C 2 = SSet.const p ∧
        w ≫ edgeRestriction C 0 = f ≫ a ∧ w ≫ edgeRestriction C 1 = g ≫ b) ∧
    (∀ g : T ⟶ B, v ≫ edgeRestriction C 1 = i ≫ g ≫ b →
      ∃ (f : T ⟶ A) (w : T ⟶ Tri C), i ≫ w = v ∧ w ≫ edgeRestriction C 2 = SSet.const p ∧
        w ≫ edgeRestriction C 0 = f ≫ a ∧ w ≫ edgeRestriction C 1 = g ≫ b)

lemma sides {X Y : SSet.{u}} (f g : T ⟶ X) (e : X ⟶ Y) (k : T ⟶ Y)
    (l : f ≫ e = k) (r : g ≫ e = k) :
    MotKan.both f g ≫ e = (T ◁ ∂Δ[1].ι) ≫ fst _ _ ≫ k :=
  MotKan.both_ext l r

lemma endsBoth {X : SSet.{u}} {f g : T ⟶ X} {k : T ⊗ Δ[1] ⟶ X}
    (e : (T ◁ ∂Δ[1].ι) ≫ k = MotKan.both f g) :
    ι₀ ≫ k = f ∧ ι₁ ≫ k = g :=
  ⟨congrArg (MotKan.ins T 0 ≫ ·) e,congrArg (MotKan.ins T 1 ≫ ·) e⟩

lemma correspond [A.KanComplex] [B.KanComplex] [Mono a] [Mono b]
    (h : Correspondence p a b) :
    ∃ (f : A ⟶ B) (w : A ⟶ Tri C), Mot.WeakEquivalence f ∧
      w ≫ edgeRestriction C 2 = SSet.const p ∧ w ≫ edgeRestriction C 0 = a ∧
      w ≫ edgeRestriction C 1 = f ≫ b := by
  have monoBoundary (K : SSet.{u}) : Mono (K ◁ ∂Δ[1].ι) := by
    constructor; intro Z a b e
    apply NatTrans.ext; funext m; ext u
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app e m) u
    have l := congrArg Prod.fst h
    have r := congrArg Prod.snd h
    exact Prod.ext l (Subtype.ext r)
  have := monoBoundary A
  have := monoBoundary B
  have z (X : SSet.{u}) := SSet.Subcomplex.isInitialBot (X := X)
  obtain ⟨f,w,_,l,r,s⟩ := (h (⊥ : A.Subcomplex).ι ((z A).to _) ((z A).hom_ext _ _)).1
    (𝟙 A) ((z A).hom_ext _ _)
  obtain ⟨g,v,_,m,n,o⟩ := (h (⊥ : B.Subcomplex).ι ((z B).to _) ((z B).hom_ext _ _)).2
    (𝟙 B) ((z B).hom_ext _ _)
  rw [Category.id_comp] at r o
  refine ⟨f,w,isoOfInverse f g (.rel _ _ ?_) (.rel _ _ ?_),l,r,s⟩
  · have e := sides (f ≫ v) w (edgeRestriction C 2) (SSet.const p)
      (by rw [Category.assoc,m,comp_const]) l
    rw [comp_const,comp_const] at e
    obtain ⟨d,u,k,_,t,_⟩ := (h (A ◁ ∂Δ[1].ι) _ e).2 (fst A Δ[1] ≫ f)
      (by rw [Category.assoc (fst _ _)]; exact sides _ _ _ _ (by rw [Category.assoc,o]) s)
    refine ⟨d,(cancel_mono a).mp ?_,(cancel_mono a).mp ?_⟩
    · rw [Category.assoc,← t,← Category.assoc,(endsBoth k).1,Category.assoc,n,Category.assoc]
    · rw [Category.assoc,← t,← Category.assoc,(endsBoth k).2,r,Category.id_comp]
  · have e := sides (g ≫ w) v (edgeRestriction C 2) (SSet.const p)
      (by rw [Category.assoc,l,comp_const]) m
    rw [comp_const,comp_const] at e
    obtain ⟨d,u,k,_,_,t⟩ := (h (B ◁ ∂Δ[1].ι) _ e).1 (fst B Δ[1] ≫ g)
      (by rw [Category.assoc (fst _ _)]; exact sides _ _ _ _ (by rw [Category.assoc,r]) n)
    refine ⟨d,(cancel_mono b).mp ?_,(cancel_mono b).mp ?_⟩
    · rw [Category.assoc,← t,← Category.assoc,(endsBoth k).1,Category.assoc,s,Category.assoc]
    · rw [Category.assoc,← t,← Category.assoc,(endsBoth k).2,o,Category.id_comp]

end Relative

namespace Relative
open MotCategoriesConservative MotMappingPointwise
variable {C : SSet.{u}} {x y z : Vertex C}

def inclusion {x y : Vertex C} (P : Vertex (mappingSpace x y) → Prop) :=
  (fullPart P).ι ≫ forgetEndpoints x y

lemma inclusion_mono (P : Vertex (mappingSpace x y) → Prop) : Mono (inclusion P) := by
  have : Mono (forgetEndpoints x y) := ⟨fun _ _ h => mapExt h⟩
  unfold inclusion
  infer_instance

def Fills (p : Vertex (Arr C)) (Q : Vertex (mappingSpace x z) → Prop) : Prop :=
  ∀ {T U : SSet.{u}} (i : U ⟶ T) [Mono i] (g : T ⟶ (fullPart Q).toSSet)
    (v : U ⟶ Tri C), v ≫ edgeRestriction C 2 = SSet.const p →
    v ≫ edgeRestriction C 1 = i ≫ g ≫ inclusion Q →
    ∃ w : T ⟶ Tri C, i ≫ w = v ∧ w ≫ edgeRestriction C 2 = SSet.const p ∧
      w ≫ edgeRestriction C 1 = g ≫ inclusion Q

def Tests (p : Vertex (Arr C)) (P : Vertex (mappingSpace y z) → Prop)
    (Q : Vertex (mappingSpace x z) → Prop) : Prop :=
  ∀ (w : Vertex (Tri C)) (a : Vertex (mappingSpace y z)) (b : Vertex (mappingSpace x z)),
    (edgeRestriction C 2).app _ w = p → (edgeRestriction C 0).app _ w = a.val.2 →
    (edgeRestriction C 1).app _ w = b.val.2 → (P a ↔ Q b)

lemma atVertex {A B T : SSet.{u}} {f : T ⟶ A} {g : A ⟶ B} {r : T ⟶ B}
    (h : f ≫ g = r) (u : Vertex T) : g.app _ (f.app _ u) = r.app _ u := by
  rw [← ConcreteCategory.comp_apply,← NatTrans.comp_app,h]

lemma selectedEquivalence [C.Quasicategory] (p : Vertex (mappingSpace x y))
    (P : Vertex (mappingSpace y z) → Prop) (Q : Vertex (mappingSpace x z) → Prop)
    (test : Tests p.val.2 P Q) (fill : Fills p.val.2 Q) :
    ∃ (f : (fullPart P).toSSet ⟶ (fullPart Q).toSSet)
      (w : (fullPart P).toSSet ⟶ Tri C), Mot.WeakEquivalence f ∧
      w ≫ edgeRestriction C 2 = SSet.const p.val.2 ∧ w ≫ edgeRestriction C 0 = inclusion P ∧
      w ≫ edgeRestriction C 1 = f ≫ inclusion Q := by
  have := mappingKan y z
  have := mappingKan x z
  have := selectedKan P
  have := selectedKan Q
  have := inclusion_mono P
  have := inclusion_mono Q
  apply correspond
  intro T U i _ v l
  have ends := mem (SSet.const (X := T) p)
  rw [const_comp] at ends
  constructor
  · intro a e
    have ha := mem (a ≫ (fullPart P).ι)
    rw [Category.assoc] at ha
    obtain ⟨w,k,r,j⟩ := liftSpine i (SSet.const p.val.2) (a ≫ inclusion P) v
      (ends.2.trans ha.1.symm) (by rw [comp_const]; exact l) e
    have s := (faceEnds w).1.trans (by rw [k]; exact ends.1 :
      (w ≫ edgeRestriction C 2) ≫ src _ = SSet.const x)
    have t := (faceEnds w).2.1.trans (by rw [r]; exact ha.2 :
      (w ≫ edgeRestriction C 0) ≫ tgt _ = SSet.const z)
    let b := restrictTo _ s t
    have hb (u : Vertex T) : Q (b.app _ u) := by
      apply (test (w.app _ u) (a.app _ u).val (b.app _ u)
        ((atVertex k u).trans (constVertex p.val.2 u))
        (atVertex r u) rfl).mp
      exact here (a.app _ u)
    exact ⟨toFull _ b hb,w,j,k,r,rfl⟩
  · intro b e
    obtain ⟨w,j,k,r⟩ := fill i b v l e
    have hb := mem (b ≫ (fullPart Q).ι)
    rw [Category.assoc] at hb
    have s : (w ≫ edgeRestriction C 0) ≫ src _ = SSet.const y := by
      rw [← (faceEnds w).2.2,k]; exact ends.2
    have t : (w ≫ edgeRestriction C 0) ≫ tgt _ = SSet.const z := by
      rw [← (faceEnds w).2.1,r]; exact hb.2
    let a := restrictTo _ s t
    have ha (u : Vertex T) : P (a.app _ u) := by
      apply (test (w.app _ u) (a.app _ u) (b.app _ u).val
        ((atVertex k u).trans (constVertex p.val.2 u))
        rfl (atVertex r u)).mpr
      exact here (b.app _ u)
    exact ⟨toFull _ a ha,w,j,k,rfl,r⟩

end Relative

namespace Components
open Mot.Extension
variable {H D E : SM.{u}} {S : Set (Relations.Arrow (base H))}

def Left (D E : SM.{u}) (a : Vertex (strong D E)) : Prop :=
  ∃ f, Underlying a f ∧ Relations.Preserves.{u+1,u} f

def Inverting (E : SM.{u}) (S : Set (Relations.Arrow (base H))) (a : Vertex (strong H E)) : Prop :=
  ∃ f, Underlying a f ∧ Relations.Preserves.{u+1,u} f ∧ Relations.Inverts S f

lemma restriction (l : Vertex (strong H D))
    (test : Relative.Tests l.val.2 (Left D E) (Inverting (H := H) E S))
    (fill : Relative.Fills l.val.2 (Inverting (H := H) E S)) :
    Restriction S l E := by
  have : Categories.{u+1}.Quasicategory := MotCategoriesQuasi.quasi
  have : diagrams.{u}.Quasicategory := MotMappingCore.exponentials.2 _ _
  have h : Day.leftMaps.{u,u+1} D E = MotCategoriesConservative.fullPart (Left D E) := by
    ext n x
    exact ⟨fun h j => h j.op,fun h j => h j.unop⟩
  have k : selected H E (fun f => Relations.Preserves.{u+1,u} f ∧ Relations.Inverts S f) =
      MotCategoriesConservative.fullPart (Inverting (H := H) E S) := by
    ext n x
    exact ⟨fun h j => h j.op,fun h j => h j.unop⟩
  unfold Restriction
  rw [h,k]
  exact Relative.selectedEquivalence l (Left D E) (Inverting (H := H) E S) test fill

end Components

-- Preservation
namespace Preservation
open MotCategoriesConservative MotRelations.Transport MotMappingPointwise
open MotRelations.Param MotMappingPointwise.Border SSet.HomotopyCategory
open MotRelationsCells.Transport (equiv_of_good rawEdge)
open MotRelationsCells.Param (obj Hom leg_src leg_tgt)
variable {A B J T : SSet.{u}} {f g : A ⟶ B}

def along (h : A ⟶ Arr B) (J : SSet.{u}) : Mapping J A ⟶ Arr (Mapping J B) :=
  (swapSurj (uncurry (𝟙 (Mapping J A)) ≫ h)).choose

lemma alongEnd (h : A ⟶ Arr B) (i : Fin 2) :
    along h J ≫ evalAt _ 1 i = (ihom J).map (h ≫ evalAt _ 1 i) := by
  apply uncurry_injective
  rw [← swapEnd,along,(swapSurj _).choose_spec,Category.assoc,
    uncurry_id_eq_ev,uncurry_ihom_map]

lemma alongDiag (h : A ⟶ Arr B) :
    diagonal J A ≫ along h J = h ≫ act (diagonal J B) := by
  apply swapInj
  rw [swapLeft,along,(swapSurj _).choose_spec,← Category.assoc,← uncurry_natural_left,
    Category.comp_id,diagonal,uncurry_curry]
  apply uncurry_injective
  rw [uncurry_natural_left,MotMappingPointwise.Border.swap,uncurry_curry,act,uncurry_natural_right,
    uncurry_natural_left,diagonal,uncurry_curry]
  rfl

lemma alongGood [B.Quasicategory] (h : A ⟶ Arr B) (v : Valid h)
    (x : Vertex (Mapping J A)) : Good (component (along h J) x) := by
  apply Pointwise.detect
  intro j
  have e : along h J ≫ act (MappingCore.evaluate B j) = MappingCore.evaluate A j ≫ h := by
    have k := congrArg uncurry (show MotMappingPointwise.Border.swap (along h J) = _ from (swapSurj _).choose_spec)
    unfold MotMappingPointwise.Border.swap at k
    rw [uncurry_curry,uncurry_natural_left] at k
    apply uncurry_injective
    rw [act,uncurry_natural_right,uncurry_natural_left]
    let X := Mapping J A
    exact congrArg ((Δ[1] ◁ ((λ_ X).inv ≫ (SSet.const j ▷ X))) ≫ ·) k
  rw [← raw_post,e]
  have w := validAt h v ((MappingCore.evaluate A j).app _ x)
  rw [const_comp] at w
  exact w

lemma isoRead [B.Quasicategory] (h : A ⟶ Arr B) (x : Vertex A)
    {y z : Vertex B} (s : (SSet.const (X := T) x ≫ h) ≫ src B = SSet.const y)
    (t : (SSet.const (X := T) x ≫ h) ≫ tgt B = SSet.const z)
    (k : Good (component h x)) : IsIso (read _ s t) := by
  apply (good_iff _).mp
  change Good ((Pointwise.flip T B 1).symm (SSet.const x ≫ h))
  rw [const_comp]
  exact equiv_of_good _ k _

universe v
lemma transfer [A.Quasicategory] [B.Quasicategory] (k : NaturallyEquivalent f g)
    (pr : Preserves.{u,v} f) : Preserves.{u,v} g := by
  obtain ⟨h,s,t,vh⟩ := Transitions.asPath k
  intro J sj d c hc
  obtain ⟨b,hb,p⟩ := pr J sj d c hc
  let a := (mapCocone d g).app _ c
  have ha : Diagram.imageCocone g d c a := ⟨rfl,rfl⟩
  refine ⟨a,ha,?_⟩
  refine (change_colimit (f := d ≫ f) (c := b) (g := d ≫ g) (d := a) ?_).mpr p
  intro T
  let r := SSet.const (X := T) (apex d c) ≫ h
  let q := SSet.const (X := T) (Named d) ≫ along h J
  have rs : r ≫ src B = SSet.const (apex _ b) := by
    unfold r; rw [Category.assoc,s,const_comp]; exact congrArg SSet.const hb.1.symm
  have rt : r ≫ tgt B = SSet.const (apex _ a) := by
    unfold r; rw [Category.assoc,t,const_comp]; exact congrArg SSet.const ha.1.symm
  have qs : q ≫ src _ = SSet.const (Named (d ≫ f)) := by
    unfold q; rw [Category.assoc,src,alongEnd,show h ≫ evalAt _ 1 0 = _ from s,const_comp,named_map]
  have qt : q ≫ tgt _ = SSet.const (Named (d ≫ g)) := by
    unfold q; rw [Category.assoc,tgt,alongEnd,show h ≫ evalAt _ 1 1 = _ from t,const_comp,named_map]
  have u := validAt h vh (apex d c)
  rw [const_comp] at u
  refine ⟨read r rs rt,read q qs qt,isoRead h _ _ _ u,isoRead _ _ _ _ (alongGood h vh _),?_⟩
  let m := r ≫ act (diagonal J B)
  have ms : m ≫ src _ = SSet.const (obj J (apex _ b)) := by
    unfold m; rw [src,ev,show r ≫ evalAt _ 1 0 = _ from rs,const_comp]
  have mt : m ≫ tgt _ = SSet.const (obj J (apex _ a)) := by
    unfold m; rw [tgt,ev,show r ≫ evalAt _ 1 1 = _ from rt,const_comp]
  rw [push_read (p := ms) (q := mt) _ _ _ rfl]
  unfold legClass
  apply read_square (SSet.const c.val.2 ≫ act (along h J))
  · rw [src,ev,show SSet.const c.val.2 ≫ evalAt _ 1 0 = _ from leg_src T d c]
  · rw [actComp,tgt,alongEnd,show h ≫ evalAt _ 1 1 = _ from t,const_comp,ha.2]
  · rw [actComp,src,alongEnd,show h ≫ evalAt _ 1 0 = _ from s,const_comp,hb.2]
  · rw [tgt,ev,show SSet.const c.val.2 ≫ evalAt _ 1 1 = _ from leg_tgt T d c]
    unfold m r
    rw [← const_comp,Category.assoc,alongDiag,Category.assoc]

end Preservation

namespace Components
open Mot.Extension MotCategories.Arrows MotYonedaFree.Transport
open MotRelationsCells.Classes (asEdge readSimplex readFace)
open MotRelationsCells.Transport (rawEdge)
open Transitions
open GeoVolumeTwo.MotInversionDescent.Localization

variable {H D E : SM.{u}} {S : Set (Relations.Arrow (base H))}

lemma align (H : SM.{u}) : base H = underlying (Monoidal.ev.app _ (Named H.val)) := by
  rw [← Inverse.obEq,Inverse.Ob,unnameNamed]

def ordinary (l : Vertex (strong H D)) : base H ⟶ base D :=
  eqToHom (align H) ≫ edgeMap ((asEdge l).map Monoidal.ev) ≫ eqToHom (align D).symm

lemma realizeOrdinary (l : Vertex (strong H D)) : Underlying l (ordinary l) := by
  let e := (asEdge l).map Monoidal.ev
  have r : (asEdge l).edge = rawEdge l.val.2 := by
    change MotRelationsCells.Classes.readSimplex (SSet.const l ≫ forgetEndpoints _ _) = _
    rw [const_comp]; rfl
  change Monoidal.Realizes (SSet.yonedaEquiv (unname l.val.2 ≫ Monoidal.ev)) _
  rw [SSet.yonedaEquiv_comp]
  change Monoidal.Realizes (Monoidal.ev.app _ (rawEdge l.val.2)) _
  rw [← r]
  refine ⟨(congrArg underlying e.src_eq).trans (align H).symm,
    (congrArg underlying e.tgt_eq).trans (align D).symm,?_⟩
  unfold ordinary edgeMap
  simp only [Category.assoc,eqToHom_trans_assoc]
  rfl

lemma uniqueOrdinary {l : Vertex (strong H D)} {f : base H ⟶ base D} (h : Underlying l f) :
    ordinary l = f := by
  obtain ⟨_,_,e⟩ := realizeOrdinary l
  obtain ⟨_,_,d⟩ := h
  exact e.symm.trans d

lemma ordinaryComp (w : Vertex (Tri diagrams.{u})) (l : Vertex (strong H D))
    (a : Vertex (strong D E)) (b : Vertex (strong H E))
    (i : (edgeRestriction _ 2).app _ w = l.val.2)
    (j : (edgeRestriction _ 0).app _ w = a.val.2)
    (k : (edgeRestriction _ 1).app _ w = b.val.2) :
    NaturallyEquivalent (ordinary l ≫ ordinary a) (ordinary b) := by
  have t : (asEdge l).CompStruct (asEdge a) (asEdge b) :=
    Edge.CompStruct.mk (MotRelationsCells.Classes.readSimplex (SSet.const w))
      (by rw [MotRelationsCells.Classes.readFace,const_comp,i]; change _ = MotRelationsCells.Classes.readSimplex (SSet.const l ≫ forgetEndpoints _ _)
          rw [const_comp]; rfl)
      (by rw [MotRelationsCells.Classes.readFace,const_comp,j]; change _ = MotRelationsCells.Classes.readSimplex (SSet.const a ≫ forgetEndpoints _ _)
          rw [const_comp]; rfl)
      (by rw [MotRelationsCells.Classes.readFace,const_comp,k]; change _ = MotRelationsCells.Classes.readSimplex (SSet.const b ≫ forgetEndpoints _ _)
          rw [const_comp]; rfl)
  have h := preEq (postEquivalent (edgeMap_comp (t.map Monoidal.ev)) (eqToHom (align E).symm))
    (eqToHom (align H))
  simp only [ordinary,Category.assoc,eqToHom_trans_assoc,eqToHom_refl,Category.id_comp] at h ⊢
  exact h

lemma tests (l : Vertex (strong H D)) {p : base H ⟶ base D}
    (hl : Underlying l p) (ref : Reflection S p) :
    Relative.Tests l.val.2 (Left D E) (Inverting (H := H) E S) := by
  have : (base H).Quasicategory := quasi H 1
  have : (base D).Quasicategory := quasi D 1
  have : (base E).Quasicategory := quasi E 1
  have u := ref.2.2.2.1 (base E)
  obtain ⟨r,hi,hu⟩ := ref.2.2.2.2
  obtain ⟨d⟩ := ofReflection hi hu
  intro w a b i j k
  have c := ordinaryComp w l a b i j k
  rw [uniqueOrdinary hl] at c
  constructor
  · rintro ⟨f,hf,pr⟩
    rw [uniqueOrdinary hf] at c
    obtain ⟨q,t⟩ := u.1 f pr
    exact ⟨_,realizeOrdinary b,Preservation.transfer c q,fun x hx => goodCongr c x (t x hx)⟩
  · rintro ⟨g,hg,pr,inv⟩
    rw [uniqueOrdinary hg] at c
    obtain ⟨f,hf,e⟩ := u.2.1 g pr inv
    exact ⟨_,realizeOrdinary a,Preservation.transfer (d.cancel ⟨e.some ≪≫ c.some.symm⟩) hf⟩

end Components


namespace Components
open Mot.Extension MotCategories.Arrows MotYonedaFree.Transport
open MotMappingPointwise.Family Transitions

/-- Transpose a point of the diagram mapping space to its family of components. -/
lemma componentFamily {I C : SSet.{u}} {F G : I ⟶ C}
    (b : Vertex (mappingSpace (Named F) (Named G))) :
    ∃ a : I ⟶ Arr C, a ≫ src C = F ∧ a ≫ tgt C = G ∧
      ∀ i : Vertex I, a.app _ i = Named (unname b.val.2 ≫ MappingCore.evaluate C i) := by
  let a := turn (unname b.val.2)
  have h : Named (turn a) = b.val.2 := by unfold a; rw [turnTwice,namedUnname]
  refine ⟨a,?_,?_,turnAt (unname b.val.2)⟩
  · have e : Named (a ≫ evalAt C 1 0) = Named F := by
      rw [← turnEndpoint,h]
      exact (congrArg Prod.fst b.property.symm).trans (constVertex _ _)
    exact (unnameNamed _).symm.trans ((congrArg unname e).trans (unnameNamed _))
  · have e : Named (a ≫ evalAt C 1 1) = Named G := by
      rw [← turnEndpoint,h]
      exact (congrArg Prod.snd b.property.symm).trans (constVertex _ _)
    exact (unnameNamed _).symm.trans ((congrArg unname e).trans (unnameNamed _))

variable {H D E : SM.{u}} {S : Set (Relations.Arrow (base H))} {p : base H ⟶ base D}

/-- A strong functor inverting the relations takes each marked arrow to an
equivalence, since the inert projections jointly detect equivalences. -/
lemma invertingLevel (ref : Reflection S p) (b : Vertex (strong H E))
    (hb : Inverting (H := H) E S b) (k : ℕ) :
    ∃ g : Edge (H.val.app _ (objAt k)) (E.val.app _ (objAt k)),
      Named (SSet.yonedaEquiv.symm g.edge) =
        Named (unname b.val.2 ≫ MappingCore.evaluate Categories (objAt k)) ∧
      ∀ w : Relations.Arrow (value H.val k), Marked H p w → Good ((edgeMap g).app _ w) := by
  have : (base E).Quasicategory := quasi E 1
  have : (value E.val k).Quasicategory := quasi E k
  have := MotDay.Core.powerQuasi (base E) k
  obtain ⟨a,s,t,v⟩ := componentFamily b
  have h (n : ℕ) : SSet.yonedaEquiv.symm (arrowAt a s t (objAt n)).edge =
      unname b.val.2 ≫ MappingCore.evaluate Categories (objAt n) := by
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (unname (a.app _ (objAt n)))) = _
    rw [Equiv.symm_apply_apply,v,unnameNamed]
  have ha : Underlying b (levelMap a s t 1) := by
    change Monoidal.Realizes (SSet.yonedaEquiv (unname b.val.2 ≫
      MappingCore.evaluate Categories (objAt 1))) _
    rw [← h 1,Equiv.apply_symm_apply]
    exact ⟨congrArg underlying (arrowAt a s t (objAt 1)).src_eq,
      congrArg underlying (arrowAt a s t (objAt 1)).tgt_eq,rfl⟩
  obtain ⟨f,hf,pr,inv⟩ := hb
  have eq := (uniqueOrdinary hf).symm.trans (uniqueOrdinary ha)
  rw [eq] at pr inv
  have sat := saturated ref.2.2.2.1 (levelMap a s t 1) pr inv
  refine ⟨arrowAt a s t (objAt k),congrArg Named (h k),?_⟩
  intro w hw
  have hm : Marked H (levelMap a s t 1) w :=
    fun i => sat ((Mot.projection H.val k i).app _ w) (hw i)
  have hg : Good ((levelMap a s t k ≫ segalMap E.val k).app _ w) :=
    goodCongr (F := atArity H (levelMap a s t 1) k)
      ⟨(segalSquare a s t k).some.symm⟩ w ((arityMarked (q := levelMap a s t 1) w).mpr hm)
  obtain ⟨r,hr,_⟩ := E.property k
  exact goodCongr hr ((levelMap a s t k).app _ w) (good_map r hg)

end Components

namespace Components
open Mot.Extension Transitions
open DiagramLift (sectionAt)

private lemma atArityVertex (x : Vertex IndexCat.{u}) : ∃ n, objAt n = x :=
  ⟨sizeAt x,index_at x⟩

/-- For restriction, the first section consists of the chosen level
localizations. The other section may vary over the entire selected space. -/
lemma relativeDescent (pre : Precomposition.{u+1})
    (atVertex : DiagramLift.Expected.sectionVertex.{u+2})
    (triangles : DiagramLift.Expected.triangleExtension.{u+2})
    {H D E : SM.{u}} {S : Set (Relations.Arrow (base H))} {p : base H ⟶ base D}
    (l : Vertex (strong H D)) (ref : Reflection S p) (levels : PointwiseLevels l p)
    (hm : StableTransitions H p) :
    Relative.Fills l.val.2 (Inverting (H := H) E S) := by
  have : Categories.{u+1}.Quasicategory := MotCategoriesQuasi.quasi
  intro T U j _ g v hv kv
  let Q := Inverting (H := H) E S
  let a := SSet.const (X := T) l.val.2
  let b := g ≫ Relative.inclusion Q
  have s : a ≫ src _ = SSet.const (Named H.val) := by
    have h := (mem (SSet.const (X := T) l)).1
    rw [const_comp] at h
    exact h
  have t : b ≫ src _ = SSet.const (Named H.val) := by
    have h := (mem (g ≫ (fullPart Q).ι)).1
    rw [Category.assoc] at h
    exact h
  refine triangles a b s t ?_ j v (by rw [hv]; unfold a; rw [comp_const]) kv
  rintro ⟨x,u⟩ ⟨y,w⟩
  obtain ⟨n,rfl⟩ := atArityVertex x
  obtain ⟨k,rfl⟩ := atArityVertex y
  obtain ⟨i,hi⟩ := levels n
  obtain ⟨f,hf,hg⟩ := invertingLevel ref (g.app _ w).val (here (g.app _ w)) k
  have ha : (sectionAt a s).app _ (objAt n,u) = i.vertex := by
    obtain ⟨e,h⟩ := atVertex a s (objAt n) u
    refine Subtype.ext (Prod.ext e ?_)
    unfold a at h
    rw [constVertex,hi] at h
    exact h
  have hb : (sectionAt b t).app _ (objAt k,w) = targetVertex (H := H) (k := k) f := by
    obtain ⟨e,h⟩ := atVertex b t (objAt k) w
    exact Subtype.ext (Prod.ext e (h.trans hf.symm))
  rw [ha,hb]
  intro V B
  exact factorsTo pre hm i (k := k) f hg B

end Components

open Components Transitions Mot.Extension

/-- Conditional descent in the original universe. The precomposition
comparison lives one universe higher, and the diagram extensions take
place in the universe of the nerve of the finite pointed sets. -/
theorem descent_conditional
    (ht : MotInversionTensor.Expected.tensor.{u})
    (pre : Components.Precomposition.{u+1})
    (atVertex : DiagramLift.Expected.sectionVertex.{u+2})
    (triangles : DiagramLift.Expected.triangleExtension.{u+2}) :
    Expected.descent.{u} := by
  intro H _ t h _ S X L ref m sep c
  obtain ⟨_,qx,_⟩ := ref.1.1
  obtain ⟨D,l,p,k,hp,r,w,e,hq⟩ := coherent_of_precomposition pre ht ref h sep c
  subst X
  rw [eqToHom_refl,Category.comp_id] at hq
  subst L
  have hm : StableTransitions H p := fun a ha f => transitionMarked ht h c a ha f
  refine ⟨D,l,p,k,hp,r,?_⟩
  intro E _ _
  exact restriction l (tests l hp r) (relativeDescent pre atVertex triangles l r w hm)

end GeoVolumeTwo.MotInversionDescent

universe v8_closure_8062d930e3056244_u0
theorem _root_.«GeoVolumeTwo».«MotInversionDescent».«descent» : _root_.«GeoVolumeTwo».«MotInversionDescent».«Expected».«descent».{v8_closure_8062d930e3056244_u0} :=
  @_root_.«GeoVolumeTwo».«MotInversionDescent».«descent_conditional».{v8_closure_8062d930e3056244_u0} (@_root_.«GeoVolumeTwo».«MotInversionTensor».«tensor».{v8_closure_8062d930e3056244_u0}) (@_root_.«GeoVolumeTwo».«MotInversionDescent».«Components».«precomposition».{(v8_closure_8062d930e3056244_u0 + 1)}) (@_root_.«GeoVolumeTwo».«MotInversionDescent».«DiagramLift».«sectionVertex».{((v8_closure_8062d930e3056244_u0 + 1) + 1)}) (@_root_.«GeoVolumeTwo».«MotInversionDescent».«DiagramLift».«triangleExtension».{((v8_closure_8062d930e3056244_u0 + 1) + 1)})
