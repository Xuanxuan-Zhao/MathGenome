import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCategories
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotInversion
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotRelations
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotInversionPresheaves
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotInversionCompactModel
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotInversionDescent
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotInversionLift
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotInversionTensor

import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDay
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotExtension
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotInverse
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotInversionCompactModel
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotInversionDescent
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotInversionLift
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotInversionTensor
/-!
# Formal tensor inversion in the pointed motivic category

The finite comparison arrows are reduced to a small set before applying
reflection. Detection on representables then gives the binary descent
needed by the coherent descent premise. All restriction equivalences are
combined on full subspaces of the spaces of strong maps. Composition is
represented by triangles in the category of pointed-arity diagrams.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotInversion
open Mot Mot.Inversion Mot.Extension Mot.Relations Mot.MappingUniversal
open MotMappingCore MotMappingCore.Pointwise MotMappingCore.Pointwise.Comparison
open MotMappingPointwise SSet
open MotRelationsCells.Classes (encode encode_end read_encode)

variable {A B P D : SSet.{u+1}}

lemma finiteSmall (J : SSet.{u+1}) (h : Filtered.Below Cardinal.aleph0.{u} J) :
    Small.{u} J.N := by
  rw [Filtered.Below, Cardinal.lift_aleph0, Cardinal.lift_lt_aleph0,
    Cardinal.mk_lt_aleph0_iff] at h
  infer_instance

lemma comparisonCriterion (j : A ⟶ P) (L : P ⟶ D) [P.Quasicategory] [D.Quasicategory]
    (col : HasSmallColimits.{u+1,u} P) (pres : Preserves.{u+1,u} L) :
    Inverts (comparisons j) L ↔ FinitePreserving (j ≫ L) := by
  constructor
  · intro inv J hj f c hc
    let g := f ≫ j
    let d := (mapCocone f j).app _ c
    have hd : Diagram.imageCocone j f c d := ⟨rfl,rfl⟩
    have hs := finiteSmall J hj
    obtain ⟨b,hb⟩ := col J hs g
    let m := mapCocone g L
    have hm : IsColimit (g ≫ L) (m.app _ b) :=
      (imageCocone_iff g L b).mp (pres J hs g b hb)
    have : (cocones (g ≫ L)).Quasicategory := pathsQuasi _ _
    obtain ⟨a,_⟩ := obtainArrow (hb d)
    let e := edgeOf _ (mem a).1 (mem a).2
    have h : Good (L.app _ e.edge.val.1) := inv _ ⟨J,hj,f,c,d,b,hc,hd,hb,e,rfl⟩
    refine ⟨m.app _ d,MotRelations.Param.image_of_image j L hd ⟨rfl,rfl⟩,?_⟩
    let r := e.map m
    apply moveInitial (encode r.edge) (encode_end r).1 (encode_end r).2 _ hm
    have eq : readSimplex (encode r.edge) = r.edge := read_encode r.edge
    rw [eq]
    exact pathsGood r.edge h
  · rintro fin _ ⟨J,hj,f,c,d,b,hc,hd,hb,e,rfl⟩
    let g := f ≫ j
    let m := mapCocone g L
    have hm : IsColimit (g ≫ L) (m.app _ b) :=
      (imageCocone_iff g L b).mp (pres J (finiteSmall J hj) g b hb)
    have hn : IsColimit (g ≫ L) (m.app _ d) := by
      have hh := (imageCocone_iff f (j ≫ L) c).mp (fin J hj f c hc)
      have k := MotRelations.Param.image_of_image j L hd
        (b := m.app _ d) ⟨rfl,rfl⟩
      rwa [show m.app _ d = (mapCocone f (j ≫ L)).app _ c from Subtype.ext (Prod.ext k.1 k.2)]
    have : (cocones (g ≫ L)).Quasicategory := pathsQuasi _ _
    let r := e.map m
    have hr := goodBetween 0 (x := m.app _ b) (y := m.app _ d) hm hn
      (encode r.edge) (encode_end r).1 (encode_end r).2
    have eq : readSimplex (encode r.edge) = r.edge := read_encode r.edge
    rw [eq] at hr
    exact good_map (first (ends (fixedDiagram (g ≫ L)) (diagonal J D)) _) hr

open SSet.HomotopyCategory
namespace Reduction
variable {X Y : P.HomotopyCategory}

def passes (f : X ⟶ Y) {E : SSet.{u+1}} (G : P.HomotopyCategory ⥤ E.HomotopyCategory)
    (z : E.HomotopyCategory) : Prop :=
  Function.Bijective (fun g : G.obj Y ⟶ z => G.map f ≫ g)

lemma passes_iso {W Z : P.HomotopyCategory} (f : X ⟶ Y)
    (i : W ≅ X) (j : Y ≅ Z) {E : SSet.{u+1}}
    (G : P.HomotopyCategory ⥤ E.HomotopyCategory) (z : E.HomotopyCategory) :
    passes (i.hom ≫ f ≫ j.hom) G z ↔ passes f G z := by
  have pre {a b : P.HomotopyCategory} (k : a ≅ b) :
      Function.Bijective (fun g : G.obj b ⟶ z => G.map k.hom ≫ g) :=
    ⟨fun _ _ h => (cancel_epi _).mp h,
     fun g => ⟨G.map k.inv ≫ g, by dsimp only; rw [← Category.assoc, ← G.map_comp, k.hom_inv_id,
       G.map_id, Category.id_comp]⟩⟩
  unfold passes
  simp only [G.map_comp,Category.assoc]
  exact (Function.Bijective.of_comp_iff' (pre i)
    (fun g : G.obj Z ⟶ z => G.map f ≫ G.map j.hom ≫ g)).trans
    (Function.Bijective.of_comp_iff (fun g : G.obj Y ⟶ z => G.map f ≫ g) (pre j))

def equivalent (a b : Relations.Arrow P) : Prop :=
  ∀ {E : SSet.{u+1}} (G : P.HomotopyCategory ⥤ E.HomotopyCategory)
    (z : E.HomotopyCategory),
    passes (homMk (Edge.mk' a)) G z ↔ passes (homMk (Edge.mk' b)) G z

lemma map {a b : Relations.Arrow P} (h : equivalent a b) (F : P ⟶ D) :
    equivalent (F.app _ a) (F.app _ b) := by
  intro E G z
  have aux (r : Relations.Arrow P) :
      passes (homMk (Edge.mk' (F.app _ r))) G z ↔
      passes (homMk (Edge.mk' r)) (mapHomotopyCategory F ⋙ G) z := by
    unfold passes
    simp only [Functor.comp_map,mapHomotopyCategory_map_homMk]
    have e {x y : Vertex D} (s : Edge x y) : passes (homMk (Edge.mk' s.edge)) G z ↔
        passes (homMk s) G z := by
      obtain ⟨v,r,t⟩ := s
      subst x y
      exact Iff.rfl
    exact e ((Edge.mk' r).map F)
  exact (aux a).trans ((h _ z).trans (aux b).symm)

def covers (R S : Set (Relations.Arrow P)) : Prop :=
  R ⊆ S ∧ ∀ a ∈ S, ∃ b ∈ R, equivalent a b

lemma smallFamily (S : Set (Relations.Arrow P)) (U V : Set (Vertex P))
    [Small.{u} U] [Small.{u} V]
    (loc : ∀ x y : Vertex P, Small.{u} (mk x ⟶ mk y))
    (ends : ∀ a ∈ S, ∃ (x : U) (y : V), Nonempty (mk x.val ≅ mk (P.δ 1 a)) ∧
      Nonempty (mk (P.δ 0 a) ≅ mk y.val)) :
    ∃ R : Set (Relations.Arrow P), Small.{u} R ∧ covers R S := by
  classical
  choose x y i j using fun a : S => ends a a.property
  let W := Σ p : U, Σ q : V, mk p.val ⟶ mk q.val
  have : Small.{u} W := by unfold W; infer_instance
  let code : S → W := fun a => ⟨x a,y a,(i a).some.hom ≫ homMk (Edge.mk' a.val) ≫ (j a).some.hom⟩
  choose rep hr using fun t : Set.range code => t.property
  refine ⟨Set.range (fun t => (rep t).val),inferInstance,?_,?_⟩
  · rintro _ ⟨t,rfl⟩
    exact (rep t).property
  intro a ha
  let t : Set.range code := ⟨_,⟨a,ha⟩,rfl⟩
  refine ⟨_,⟨t,rfl⟩,?_⟩
  intro E G z
  let test : W → Prop := fun w => passes w.2.2 G z
  have h (b : S) : test (code b) ↔ passes (homMk (Edge.mk' b.val)) G z :=
    passes_iso _ _ _ _ _
  exact (h ⟨a,ha⟩).symm.trans ((iff_of_eq (congrArg test (hr t).symm)).trans (h (rep t)))

end Reduction
namespace Reduction
lemma translates (i : A ⟶ B) (y : B ⟶ P) (t : P ⊗ P ⟶ P)
    (s : Small.{u} B.N) {R : Set (Relations.Arrow P)}
    (r : Small.{u} R) (h : covers R (comparisons (i ≫ y))) :
    ∃ S : Set (Relations.Arrow P), Small.{u} S ∧ covers S (relations i y t) := by
  let g (b : Vertex B) := lift (𝟙 P) (SSet.const (y.app _ b)) ≫ t
  let F : (Vertex B × R) → Relations.Arrow P := fun p => (g p.1).app _ p.2.val
  have : Small.{u} (Vertex B) := MotMappingExistence.smallLevels s _
  let f : R ⊕ (Vertex B × R) → Relations.Arrow P := Sum.elim Subtype.val F
  refine ⟨Set.range f,inferInstance,?_,?_⟩
  · rintro _ ⟨a|⟨b,a⟩,rfl⟩
    · exact Or.inl (h.1 a.property)
    · exact Or.inr ⟨b,a.val,h.1 a.property,rfl⟩
  rintro a (ha|⟨b,c,hc,rfl⟩)
  · obtain ⟨d,hd,e⟩ := h.2 a ha
    exact ⟨_,⟨Sum.inl ⟨d,hd⟩,rfl⟩,e⟩
  · obtain ⟨d,hd,e⟩ := h.2 c hc
    exact ⟨_,⟨Sum.inr (b,⟨d,hd⟩),rfl⟩,map e (g b)⟩

lemma endpoints (j : A ⟶ P) (U : Set (Vertex P))
    (family : ∀ K : SSet.{u+1}, Filtered.Below Cardinal.aleph0.{u} K → ∀ f : K ⟶ A,
        ∃ c, IsColimit (f ≫ j) c ∧ apex _ c ∈ U)
    (unique : ∀ {K : SSet.{u+1}} {g : K ⟶ P} {w b : Vertex (cocones g)},
      IsColimit g w → IsColimit g b → Nonempty (mk (apex g w) ≅ mk (apex g b))) :
    ∀ a ∈ comparisons j, ∃ (x : U) (y : Set.range (j.app (Opposite.op ⦋0⦌))),
      Nonempty (mk x.val ≅ mk (P.δ 1 a)) ∧ Nonempty (mk (P.δ 0 a) ≅ mk y.val) := by
  rintro _ ⟨K,hK,f,c,d,b,_,hd,hb,e,rfl⟩
  obtain ⟨w,hw,hU⟩ := family K hK f
  refine ⟨⟨_,hU⟩,⟨apex _ d,_,hd.1.symm⟩,?_,?_⟩
  · rw [(e.map (first _ _)).src_eq]
    exact unique hw hb
  · rw [(e.map (first _ _)).tgt_eq]
    exact ⟨Iso.refl _⟩

end Reduction

namespace Reduction
open MotRelationsCells.Param (orth_iff test obj)

lemma orthogonal [P.Quasicategory] {a b : Relations.Arrow P}
    (h : equivalent a b) (z : Vertex P) : Orthogonal a z ↔ Orthogonal b z := by
  refine (orth_iff (Edge.mk' a) z).trans (Iff.trans ?_ (orth_iff (Edge.mk' b) z).symm)
  apply forall_congr'
  intro T
  have k := h (mapHomotopyCategory (diagonal T P)) (mk (obj T z))
  simp only [passes,mapHomotopyCategory_map_homMk] at k
  exact k

lemma localEq [P.Quasicategory] {R S : Set (Relations.Arrow P)}
    (h : covers R S) (z : Vertex P) : Local R z ↔ Local S z := by
  refine ⟨?_,fun hz a ha => hz a (h.1 ha)⟩
  intro hz a ha
  obtain ⟨b,hb,e⟩ := h.2 a ha
  exact (orthogonal e z).mpr (hz b hb)

lemma reflect [P.Quasicategory] (p : Presentable.{u+1,u} P)
    {R S : Set (Relations.Arrow P)} (s : Small.{u} R) (h : covers R S) :
    ∃ (D : SSet.{u+1}) (L : P ⟶ D), Reflects S L := by
  obtain ⟨D,L,i,hD,hi,hu,pr,_,_,univ⟩ := MotRelations.reflection P p R s
  obtain ⟨_,q,_⟩ := hD.1
  have hi' : LocalImage S i :=
    ⟨fun x => (localEq h _).mp (hi.1 x),
      fun T f hf => hi.2 T f (fun t => (localEq h _).mpr (hf t))⟩
  obtain ⟨H,l,r,k⟩ := hu
  have hu' : UnitProperty S L i :=
    ⟨H,l,r,fun x z hz => k x z ((localEq h _).mpr hz)⟩
  have inv := MotRelations.Classes.inverts_of_unit L hi' hu'
  refine ⟨D,L,hD,pr,inv,?_,i,hi',hu'⟩
  intro Y qY
  exact ⟨fun F hp => ⟨((univ Y).1 F hp).1,MotRelations.inverts_comp S L F inv⟩,
    fun F hp hv => (univ Y).2.1 F hp (fun a ha => hv a (h.1 ha)),(univ Y).2.2⟩

lemma uniqueApex [P.Quasicategory] {K : SSet.{u+1}} {g : K ⟶ P}
    {w b : Vertex (cocones g)} (hw : IsColimit g w) (hb : IsColimit g b) :
    Nonempty (mk (apex g w) ≅ mk (apex g b)) := by
  have : (cocones g).Quasicategory := pathsQuasi _ _
  obtain ⟨a,_⟩ := obtainArrow (hw b)
  let e := edgeOf _ (mem a).1 (mem a).2
  have he : Good e.edge := goodBetween 0 (x := w) (y := b) hw hb _
    (mem a).1 (mem a).2
  have := (good_iff e).mp he
  let π : cocones g ⟶ P := first _ _
  exact ⟨(mapHomotopyCategory π).mapIso (asIso (homMk e))⟩

theorem smallRelations (i : A ⟶ B) (y : B ⟶ P) (t : P ⊗ P ⟶ P)
    (sa : Small.{u} A.N) (sb : Small.{u} B.N) (p : Presentable.{u+1,u} P) :
    ∃ R : Set (Relations.Arrow P), Small.{u} R ∧ covers R (relations i y t) := by
  obtain ⟨_,q,_⟩ := p.1
  have loc (x z : Vertex P) : Small.{u} (mk x ⟶ mk z) := by
    have := (MotRelationsRank.accessible_local p.1 x z).1
    exact small_of_surjective (MotRelationsCells.Classes.toHom_surj (x := x) (y := z))
  let j := i ≫ y
  have : Small.{u} (Vertex A) := MotMappingExistence.smallLevels sa _
  obtain ⟨U,sU,family⟩ := MotRelationsRank.Coding.small_family Cardinal.isRegular_aleph0
    (MotMappingExistence.smallLevels sa) j p.2
  obtain ⟨R,sR,h⟩ := smallFamily (comparisons j) U (Set.range (j.app (Opposite.op ⦋0⦌)))
    loc (endpoints j U family uniqueApex)
  exact translates i y t sb sR h

end Reduction

/-- Localize on the entire class of comparisons using a small set of
representatives. In particular the composite on the compact source
preserves finite colimits, including the empty one. -/
theorem localize (i : A ⟶ B) (y : B ⟶ P) (t : P ⊗ P ⟶ P)
    (sa : Small.{u} A.N) (sb : Small.{u} B.N) (p : Presentable.{u+1,u} P) :
    ∃ (D : SSet.{u+1}) (L : P ⟶ D), Reflects (relations i y t) L ∧
      FinitePreserving (i ≫ y ≫ L) := by
  obtain ⟨_,q,_⟩ := p.1
  obtain ⟨R,sR,hR⟩ := Reduction.smallRelations i y t sa sb p
  obtain ⟨D,L,hL⟩ := Reduction.reflect p sR hR
  obtain ⟨_,qD,_⟩ := hL.1.1
  exact ⟨D,L,hL,(comparisonCriterion (i ≫ y) L p.2 hL.2.1).mp
    (fun a ha => hL.2.2.1 a (Or.inl ha))⟩

namespace Binary

def left (H : P ⟶ Arr P) : P ⊗ P ⟶ Arr (P ⊗ P) :=
  curry (lift ((Δ[1] ◁ fst P P) ≫ uncurry H) (snd _ _ ≫ snd P P))

def right (H : P ⟶ Arr P) : P ⊗ P ⟶ Arr (P ⊗ P) :=
  curry (lift (snd _ _ ≫ fst P P) ((Δ[1] ◁ snd P P) ≫ uncurry H))

lemma leftEnd (H : P ⟶ Arr P) (i : Fin 2) :
    left H ≫ evalAt _ 1 i = (H ≫ evalAt _ 1 i) ⊗ₘ 𝟙 P := by
  rw [← end_uncurry,left,uncurry_curry,← end_uncurry]
  rfl

lemma rightEnd (H : P ⟶ Arr P) (i : Fin 2) :
    right H ≫ evalAt _ 1 i = 𝟙 P ⊗ₘ (H ≫ evalAt _ 1 i) := by
  rw [← end_uncurry,right,uncurry_curry,← end_uncurry]
  rfl

lemma component_formula (H : A ⟶ Arr B) (x : Vertex A) :
    component H x = (uncurry H).app _
      (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), (SSet.const (X := 𝟙_ SSet) x).app _ PUnit.unit) := by
  unfold component
  rw [← const_comp (X := 𝟙_ SSet) x H,uncurry_natural_left]
  rfl

lemma leftAt (H : P ⟶ Arr P) (x : Vertex (P ⊗ P)) :
    component (left H) x =
      (lift (𝟙 P) (SSet.const x.2)).app _ (component H x.1) := by
  rw [component_formula,component_formula,left,uncurry_curry]
  rfl

lemma rightAt (H : P ⟶ Arr P) (x : Vertex (P ⊗ P)) :
    component (right H) x =
      (lift (SSet.const x.1) (𝟙 P)).app _ (component H x.2) := by
  rw [component_formula,component_formula,right,uncurry_curry]
  rfl

lemma leftUnit (H : P ⟶ Arr P) (s : H ≫ src P = 𝟙 P) :
    left H ≫ src _ = 𝟙 _ := by
  rw [src,leftEnd,show H ≫ evalAt _ 1 0 = _ from s]
  rfl

lemma rightUnit (H : P ⟶ Arr P) (s : H ≫ src P = 𝟙 P) :
    right H ≫ src _ = 𝟙 _ := by
  rw [src,rightEnd,show H ≫ evalAt _ 1 0 = _ from s]
  rfl

lemma leftTarget (H : P ⟶ Arr P) {R : P ⟶ P} (s : H ≫ tgt P = R) :
    left H ≫ tgt _ = R ⊗ₘ 𝟙 P := by
  rw [tgt,leftEnd,show H ≫ evalAt _ 1 1 = _ from s]

lemma rightTarget (H : P ⟶ Arr P) {R : P ⟶ P} (s : H ≫ tgt P = R) :
    right H ≫ tgt _ = 𝟙 P ⊗ₘ R := by
  rw [tgt,rightEnd,show H ≫ evalAt _ 1 1 = _ from s]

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

variable {S : Set (Relations.Arrow P)} {L : P ⟶ D} {i : D ⟶ P}

lemma saturated (univ : Relations.Universal.{u+1,u} S L)
    {E : SSet.{u+1}} [E.Quasicategory] (F : P ⟶ E) (pr : Preserves.{u+1,u} F)
    (inv : Inverts S F) (a : Relations.Arrow P) (ha : Good (L.app _ a)) :
    Good (F.app _ a) := by
  obtain ⟨G,_,hG⟩ := (univ E).2.1 F pr inv
  exact goodCongr hG a (good_map G ha)

/-- Once translated relations are inverted in both variables, the product
on local objects preserves colimits separately and pulls back to the
localized product on presheaves. -/
theorem descend [P.Quasicategory] [D.Quasicategory] (col : HasSmallColimits.{u+1,u} P)
    (hi : LocalImage S i) (hu : UnitProperty S L i)
    (univ : Relations.Universal.{u+1,u} S L)
    (m : P ⊗ P ⟶ D) (sep : Day.Separately.{u,u+1} m)
    (inv : ∀ x : Vertex P, Inverts S (lift (SSet.const x) (𝟙 P) ≫ m) ∧
      Inverts S (lift (𝟙 P) (SSet.const x) ≫ m)) :
    Day.Separately.{u,u+1} ((i ⊗ₘ i) ≫ m) ∧
      NaturallyEquivalent ((L ⊗ₘ L) ≫ (i ⊗ₘ i) ≫ m) m := by
  obtain ⟨H,s,t,h⟩ := hu
  let R := L ≫ i
  have hu' (x : Vertex P) : Good (L.app _ (component H x)) :=
    MotRelations.Classes.unit_inversion L hi ⟨H,s,t,h⟩ _ (h x)
  have h₁ (x y : Vertex P) :
      Good ((lift (SSet.const x) (𝟙 P) ≫ m).app _ (component H y)) :=
    saturated univ _ (sep x).1 (inv x).1 _ (hu' y)
  have h₂ (x y : Vertex P) :
      Good ((lift (𝟙 P) (SSet.const x) ≫ m).app _ (component H y)) :=
    saturated univ _ (sep x).2 (inv x).2 _ (hu' y)
  constructor
  · intro x
    let u : MotRelations.Param.UnitData P := ⟨R,H,s,t⟩
    constructor
    · have a := MotRelations.Param.descends L hi u rfl h col _ (sep (i.app _ x)).1 (h₁ _)
      rw [← const_comp x i] at a
      exact a
    · have a := MotRelations.Param.descends L hi u rfl h col _ (sep (i.app _ x)).2 (h₂ _)
      rw [← const_comp x i] at a
      exact a
  · obtain ⟨a⟩ := descent_iso (left H) (leftUnit H s) _ (leftTarget H t) m
      (fun x => by rw [leftAt]; exact h₂ x.2 x.1)
    obtain ⟨b⟩ := descent_iso (right H) (rightUnit H s) _ (rightTarget H t)
      ((R ⊗ₘ 𝟙 P) ≫ m) (fun x => by
        rw [rightAt]
        have e : lift (SSet.const x.1) (𝟙 P) ≫ (R ⊗ₘ 𝟙 P) =
            lift (SSet.const (R.app _ x.1)) (𝟙 P) := by
          rw [← const_comp x.1 R]
          rfl
        have g := h₁ (R.app _ x.1) x.2
        rw [← e] at g
        exact g)
    exact ⟨b ≪≫ a⟩
end Binary
open Mot.MappingCore

lemma postNat {f g : A ⟶ P} (i : P ⟶ D) (h : NaturallyEquivalent f g) :
    NaturallyEquivalent (f ≫ i) (g ≫ i) := by
  obtain ⟨e⟩ := h
  have s := (mapHomotopyCategory ((ihom A).map i)).mapIso e
  unfold NaturallyEquivalent
  rw [← MotRelations.Param.named_map,← MotRelations.Param.named_map i g]
  exact ⟨s⟩

lemma detectRepresentables [D.Quasicategory] (col : HasSmallColimits.{u+1,u} D)
    (y : B ⟶ P) (free : Yoneda.free.{u,u+1} y) (m : P ⊗ A ⟶ D)
    (pr : ∀ x : Vertex A, Preserves.{u+1,u} (lift (𝟙 P) (SSet.const x) ≫ m))
    (a : Relations.Arrow A)
    (h : ∀ b : Vertex B, Good ((lift (SSet.const (y.app _ b)) (𝟙 A) ≫ m).app _ a)) :
    ∀ p : Vertex P, Good ((lift (SSet.const p) (𝟙 A) ≫ m).app _ a) := by
  let X := Yoneda.colimitFunctors.{u,u+1} P D
  have aux (x : Vertex A) : Yoneda.preserves.{u,u+1} ((curry m).app _ x) := by
    unfold Yoneda.preserves
    rw [← const_comp (X := 𝟙_ SSet) x (curry m),uncurry_natural_left,uncurry_curry]
    exact pr x
  let v : Relations.Arrow X.toSSet := ⟨(curry m).app _ a,by
    intro i
    rw [← NatTrans.naturality_apply]
    exact aux _⟩
  have eval (p : Vertex P) : curry m ≫ evaluate D p = lift (SSet.const p) (𝟙 A) ≫ m := by
    have e := uncurry_natural_left (curry m) (𝟙 (Mapping P D))
    rw [Category.comp_id,uncurry_curry] at e
    unfold evaluate
    conv_rhs => rw [e]
    rfl
  let r := X.ι ≫ (pre y).app D
  have hr : Good (r.app _ v) := by
    apply detect
    intro b
    change Good ((curry m ≫ (pre y).app D ≫ evaluate D b).app _ a)
    rw [eval_pre,eval]
    exact h _
  obtain ⟨g,k,_⟩ := free D col
  have hk : NaturallyEquivalent ((r ≫ g) ≫ X.ι) X.ι := by
    simpa [r,X] using postNat X.ι k
  have hv := Binary.goodCongr hk v (good_map (g ≫ X.ι) hr)
  intro p
  rw [← eval]
  exact good_map (evaluate D p) hv

abbrev multiply (t : P ⊗ P ⟶ P) (p : Vertex P) := lift (𝟙 P) (SSet.const p) ≫ t
abbrev multiplyLeft (t : P ⊗ P ⟶ P) (p : Vertex P) := lift (SSet.const p) (𝟙 P) ≫ t

/-- On representables the composite of two translations is another
translation, by the tensor product in the small monoidal category. -/
def ClosedTranslations (y : B ⟶ P) (t : P ⊗ P ⟶ P) : Prop :=
  ∀ b c : Vertex B, ∃ d : Vertex B, NaturallyEquivalent (multiply t (y.app _ d))
    (multiply t (y.app _ b) ≫ multiply t (y.app _ c))

lemma translated [P.Quasicategory] [D.Quasicategory] (i : A ⟶ B) (y : B ⟶ P)
    (t : P ⊗ P ⟶ P) (closed : ClosedTranslations y t)
    (L : P ⟶ D) (inv : Inverts (relations i y t) L) (b : Vertex B) :
    Inverts (relations i y t) (multiply t (y.app _ b) ≫ L) := by
  rintro a (ha|⟨c,r,hr,rfl⟩)
  · exact inv _ (Or.inr ⟨b,a,ha,rfl⟩)
  obtain ⟨d,hd⟩ := closed c b
  exact Binary.goodCongr (postNat L hd) r (inv _ (Or.inr ⟨d,r,hr,rfl⟩))

theorem localizeTensor (i : A ⟶ B) (y : B ⟶ P) (t : P ⊗ P ⟶ P)
    (sa : Small.{u} A.N) (sb : Small.{u} B.N) (p : Presentable.{u+1,u} P)
    (free : Yoneda.free.{u,u+1} y) (sep : Day.Separately.{u,u+1} t)
    (symm : ∀ x : Vertex P, NaturallyEquivalent (multiply t x) (multiplyLeft t x))
    (closed : ClosedTranslations y t) :
    ∃ (D : SSet.{u+1}) (L : P ⟶ D) (m : D ⊗ D ⟶ D),
      Reflects (relations i y t) L ∧ FinitePreserving (i ≫ y ≫ L) ∧
      Day.Separately.{u,u+1} m ∧ NaturallyEquivalent ((L ⊗ₘ L) ≫ m) (t ≫ L) := by
  obtain ⟨_,q,_⟩ := p.1
  obtain ⟨D,L,hL,hf⟩ := localize i y t sa sb p
  obtain ⟨_,qD,_⟩ := hL.1.1
  obtain ⟨hD,pr,inv,univ,r,hi,hu⟩ := hL
  have s : Day.Separately.{u,u+1} (t ≫ L) :=
    fun x => ⟨MotRelations.preserves_comp (multiplyLeft t x) L (sep x).1 pr,
      MotRelations.preserves_comp (multiply t x) L (sep x).2 pr⟩
  have allRight (x : Vertex P) : Inverts (relations i y t) (multiply t x ≫ L) := by
    intro a ha
    have e := detectRepresentables hD.2 y free ((β_ P P).hom ≫ t ≫ L)
      (fun z => (s z).1) a (fun b => translated i y t closed L inv b a ha) x
    exact e
  refine ⟨D,L,_,⟨hD,pr,inv,univ,r,hi,hu⟩,hf,
    Binary.descend p.2 hi hu univ _ s ?_⟩
  intro x
  exact ⟨fun a ha => Binary.goodCongr (postNat L (symm x)) a (allRight x a ha),allRight x⟩

/-- For a functor equipped with its tensor comparison, adding the
translated relations does not impose any new inversion conditions. -/
theorem strongCriterion [P.Quasicategory] [D.Quasicategory] (i : A ⟶ B) (y : B ⟶ P)
    (t : P ⊗ P ⟶ P) (F : P ⟶ D) (m : D ⊗ D ⟶ D)
    (col : HasSmallColimits.{u+1,u} P) (pres : Preserves.{u+1,u} F)
    (tensor : ∀ x : Vertex P,
      NaturallyEquivalent (F ≫ multiply m (F.app _ x)) (multiply t x ≫ F)) :
    Inverts (relations i y t) F ↔ FinitePreserving ((i ≫ y) ≫ F) := by
  rw [← comparisonCriterion (i ≫ y) F col pres]
  refine ⟨fun h a ha => h a (Or.inl ha),?_⟩
  rintro h a (ha|⟨b,r,hr,rfl⟩)
  · exact h a ha
  exact Binary.goodCongr (tensor (y.app _ b)) r (good_map (multiply m _) (h r hr))

lemma mapSame {x y : Vertex A} (f : A ⟶ B) (h : Inverse.Same x y) :
    Inverse.Same (f.app _ x) (f.app _ y) :=
  MotYonedaFree.transportIso f h

lemma atPoint {f g : A ⟶ B} (h : NaturallyEquivalent f g) (x : Vertex A) :
    Inverse.Same (f.app _ x) (g.app _ x) :=
  InversionPresheaves.atVertexIso h x

lemma preNat (i : A ⟶ B) {f g : B ⟶ P} (h : NaturallyEquivalent f g) :
    NaturallyEquivalent (i ≫ f) (i ≫ g) := by
  have e := mapSame ((pre i).app P) (x := Named f) (y := Named g) h
  rw [MotRelations.Transport.pre_named,MotRelations.Transport.pre_named] at e
  exact e

lemma invertibleOfSame {E : SM.{u}} {x y : Vertex (Extension.base E)}
    (h : Inverse.Same x y) (hy : Inverse.Invertible E.val y) :
    Inverse.Invertible E.val x := by
  obtain ⟨b,e,hu,w,k,l,r⟩ := hy
  exact ⟨b,e,hu,w,⟨k.some ≪≫ h.some.symm⟩,l,r⟩

end GeoVolumeTwo.MotInversion
end

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.MotInversion
open Mot Mot.Extension Mot.Inversion MotYonedaFree MotYonedaFree.Transport

namespace Raised

def up (X : SSet.{u+1}) : X ≅ SSet.uliftFunctor.{u,u+1}.obj X :=
  { hom := {app _ := ↾fun x => ULift.up x, naturality _ _ _ := rfl}
    inv := {app _ := ↾fun x => x.down, naturality _ _ _ := rfl}
    hom_inv_id := rfl
    inv_hom_id := rfl }

lemma catIso {X Y : SSet.{u+1}} (e : X ≅ Y) : CategoricalEquivalence e.hom :=
  ⟨e.inv,by rw [e.hom_inv_id]; exact ⟨Iso.refl _⟩,
    by rw [e.inv_hom_id]; exact ⟨Iso.refl _⟩⟩

lemma composite {X Y Z : SSet.{u+1}} (e : X ≅ Y) (f : Y ⟶ Z)
    (hf : CategoricalEquivalence f) : CategoricalEquivalence (e.hom ≫ f) := by
  obtain ⟨g,l,r⟩ := hf
  refine ⟨g ≫ e.inv,?_,?_⟩
  · have w := postNat e.inv (preNat e.hom l)
    simpa only [Category.assoc,Category.id_comp,e.hom_inv_id] using w
  · rwa [Category.assoc,e.inv_hom_id_assoc]

lemma quasi (C : SymmetricMonoidal.{v}) : (value C.val 1).Quasicategory :=
  ((C.val.app (op ⦋0⦌) (nerveEquiv.symm (⟨1⟩ : PointedArity.{v+1}))).ob 0).property

theorem day (conv : Day.Expected.convolution.{u,u}) (B : SM.{u})
    (s : Small.{u} (base B).N) :
    ∃ (H : SM.{u}) (y : Vertex (strong B H)) (h : base B ⟶ base H)
      (p : base B ⟶ Yoneda.presheaves (base B)) (q : Yoneda.presheaves (base B) ⟶ base H),
      Underlying y h ∧ Yoneda.represents p ∧ Yoneda.fullyFaithful p ∧
      Yoneda.dense.{u,u+1} p ∧ CategoricalEquivalence q ∧ NaturallyEquivalent h (p ≫ q) ∧
      HasSmallColimits.{u+1,u} (base H) ∧ Day.Compatible.{u,u+1} H ∧
      Day.Universal.{u,u+1} (F := B) (G := H) y := by
  have := quasi B
  obtain ⟨p,r,ff,d,H,q,y,h,qe,c,w,col,t,j⟩ :=
    conv (base B) s B (up _).inv (catIso (up _).symm)
  refine ⟨H,y,h,p,(up _).hom ≫ q,c,r,ff,d,composite _ q qe,?_,col,t,j⟩
  have l := preNat (up (base B)).hom w
  rw [Iso.hom_inv_id_assoc] at l
  exact l

end Raised
namespace Raised
open MotMappingCore.Pointwise MotMappingCore.Pointwise.Comparison
open MotRelationsCells.Transport (rawEdge raw_src raw_tgt raw_named)
open MotRelationsCells.Families (named_raw)
open MotRelationsCells (named_src named_tgt)
open Inverse (Ob)

variable {X : SSet.{v}} {x y : Vertex X}

lemma atZero {T : SSet.{v}} (a : Vertex X) (t : Vertex T) :
    (SSet.const a).app _ t = a := by simp

def packed (e : Edge x y) : Vertex (mappingSpace x y) :=
  ⟨(PUnit.unit, Named (SSet.yonedaEquiv.symm e.edge)), by
    apply Prod.ext
    · exact (atZero (T := 𝟙_ SSet) x PUnit.unit).trans ((named_src e.edge).trans e.src_eq).symm
    · exact (atZero (T := 𝟙_ SSet) y PUnit.unit).trans ((named_tgt e.edge).trans e.tgt_eq).symm⟩

def unpack (z : Vertex (mappingSpace x y)) : Edge x y :=
  ⟨rawEdge z.val.2,(raw_src _).trans ((congrArg Prod.fst z.property).symm.trans (atZero x z.val.1)),
    (raw_tgt _).trans ((congrArg Prod.snd z.property).symm.trans (atZero y z.val.1))⟩

lemma packed_unpack (z : Vertex (mappingSpace x y)) : packed (unpack z) = z :=
  Subtype.ext (Prod.ext (by cases z.val.1; rfl) (named_raw z.val.2))

lemma weakTop {Y : SSet.{v}} {p : X ⟶ Y} (h : Mot.WeakEquivalence p) :
    Mot.WeakEquivalence ((⊤ : X.Subcomplex).ι ≫ p) := by
  obtain ⟨A,B,i,j,g,hi,hj,hg,h₀,hπ⟩ := h
  refine ⟨A,B,(Subcomplex.topIso X).hom ≫ i,j,g,?_,hj,by simp [hg],h₀,hπ⟩
  exact anodyneExtensions.comp_mem _ _ (anodyneExtensions.of_isIso _) hi

variable {U V : Vertex Monoidal.Ambient.{v}}
def functorOf (a : Edge U V) : Ob U ⟶ Ob V :=
  let e := a.map Monoidal.ev
  eqToHom ((congrArg underlying e.src_eq).trans (Inverse.obEq _).symm).symm ≫
    edgeFunctor e.edge ≫ eqToHom ((congrArg underlying e.tgt_eq).trans (Inverse.obEq _).symm)

lemma imageOf (a : Edge U V) (x : Vertex (Ob U)) :
    (eqToHom (congrArg Ob a.tgt_eq)).app _
      (Inverse.image a.edge ((eqToHom (congrArg Ob a.src_eq).symm).app _ x)) =
    (functorOf a).app _ x := by
  obtain ⟨a,s,t⟩ := a
  subst U V
  rfl

def outgoing (U V : Vertex Monoidal.Ambient.{v}) (x : Vertex (Ob U)) :=
  fullPart (mappingSpace U V) fun f => ∃ a : Edge U V,
    (forgetEndpoints _ _).app _ f = Named (SSet.yonedaEquiv.symm a.edge) ∧
    Inverse.Invertible (unname V)
      ((eqToHom (congrArg Ob a.tgt_eq)).app _
        (Inverse.image a.edge ((eqToHom (congrArg Ob a.src_eq).symm).app _ x)))

lemma edgeTest (x : Vertex (Ob U)) (f : Vertex (mappingSpace U V)) :
    (∃ a : Edge U V, (forgetEndpoints _ _).app _ f = Named (SSet.yonedaEquiv.symm a.edge) ∧
    Inverse.Invertible (unname V)
      ((eqToHom (congrArg Ob a.tgt_eq)).app _
        (Inverse.image a.edge ((eqToHom (congrArg Ob a.src_eq).symm).app _ x)))) ↔
      Inverse.Invertible (unname V) ((functorOf (unpack f)).app _ x) := by
  constructor
  · rintro ⟨a,h,k⟩
    rw [imageOf] at k
    have e : unpack f = a := Edge.ext ((congrArg rawEdge h).trans (raw_named a.edge))
    rwa [e]
  · intro h
    exact ⟨unpack f,(named_raw f.val.2).symm,by rwa [imageOf]⟩

def FreeAt (a : Edge U V) (x : Vertex (Ob U)) : Prop :=
  ∀ W : Vertex Monoidal.Ambient.{v}, Monoidal.Segal W →
    let X := mappingSpace V W
    let Y := outgoing U W x
    ∃ (r : X ⟶ Y.toSSet) (h : X ⟶ Mapping Δ[2] Monoidal.Ambient.{v}),
      Mot.WeakEquivalence r ∧
      h ≫ edgeRestriction _ 2 = SSet.const (Named (SSet.yonedaEquiv.symm a.edge)) ∧
      h ≫ edgeRestriction _ 0 = forgetEndpoints _ _ ∧
      h ≫ edgeRestriction _ 1 = r ≫ Y.ι ≫ forgetEndpoints _ _

lemma freeAt (a : Edge U V) (x : Vertex (Ob U))
    (h : Inverse.Universal a.edge ((eqToHom (congrArg Ob a.src_eq).symm).app _ x)) :
    FreeAt a x := by
  obtain ⟨a,s,t⟩ := a
  subst U V
  intro W hw
  obtain ⟨r,⟨p,l,k,m⟩,q⟩ := h W hw
  exact ⟨r,p,q,l,k,m⟩

lemma raisedSmall (A : SSet.{u}) :
    Small.{u} (SSet.uliftFunctor.{u+1,u}.obj A).N := by
  apply MotYoneda.smallN
  intro n
  exact small_of_injective (f := fun x : ULift.{u+1} (A.obj n) => x.down) ULift.down_injective

lemma lastOb (a : Relations.Arrow Monoidal.Ambient.{v}) :
    Ob (Monoidal.Ambient.δ 0 a) =
    (((uncurry (SSet.yonedaEquiv.symm a)).app (op ⦋0⦌)
      (nerveEquiv.symm (⟨1⟩ : PointedArity.{v+1}),
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ 0))).ob 0).val := by
  rw [Inverse.obEq]
  have k := uncurry_natural_left (SSet.yonedaEquiv.symm a) (𝟙 Monoidal.Ambient.{v})
  rw [Category.comp_id] at k
  rw [k]
  have d : (SSet.yonedaEquiv.symm a).app (op ⦋0⦌)
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ 0)) =
      Monoidal.Ambient.δ 0 a := by
    rw [SSet.yonedaEquiv_symm_app]
    rfl
  let i : Vertex (nerve PointedArity.{v+1}) := nerveEquiv.symm (⟨1⟩ : PointedArity.{v+1})
  let e := (uncurry (𝟙 Monoidal.Ambient.{v})).app (op ⦋0⦌)
  change underlying (e ((SSet.const (X := Monoidal.Ambient) i).app _
      (Monoidal.Ambient.δ 0 a),Monoidal.Ambient.δ 0 a)) =
    underlying (e (i,(SSet.yonedaEquiv.symm a).app (op ⦋0⦌)
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ 0))))
  erw [atZero,d]

lemma raisedTarget {a : Relations.Arrow Monoidal.Ambient.{u}}
    {b : Relations.Arrow Monoidal.Ambient.{u+1}} (h : Inverse.Raises.{u,u+1} a b) :
    Small.{u} (Ob (Monoidal.Ambient.δ 0 b)).N := by
  obtain ⟨e,_⟩ := h ⦋0⦌ (nerveEquiv.symm (⟨1⟩ : PointedArity.{u+1})) (SimplexCategory.δ 0)
  rw [lastOb]
  have k := e 0
  erw [← k]
  exact raisedSmall _

theorem rawInverse (inv : Inverse.Expected.inversion.{u,u+1}) (A : Vertex Inverse.SM.{u})
    (T : Vertex (Ob A.val)) :
    ∃ (U V : Vertex Monoidal.Ambient.{u+1}) (a : Edge U V) (x : Vertex (Ob U)),
      Monoidal.Segal U ∧ Monoidal.Segal V ∧ Small.{u} (Ob U).N ∧ Small.{u} (Ob V).N ∧
      FreeAt a x ∧ ∃ (i : SSet.uliftFunctor.{u+1,u}.obj (Ob A.val) = Ob U),
        (eqToHom i).app _ (ULift.up T) = x ∧
        ∃ (B : Vertex Inverse.SM.{u}) (j : Edge A B),
          Inverse.Construction T j ∧ Inverse.Raises.{u,u+1} (j.map Inverse.inc).edge a.edge := by
  obtain ⟨B,j,c,_,a,h,s,t,i,p⟩ := inv A T
  refine ⟨_,_,Edge.mk' a,_,s,t,?_,raisedTarget h,freeAt (Edge.mk' a) _ p,i,rfl,B,j,c,h⟩
  rw [← i]
  exact raisedSmall _

variable {K B : SM.{u}}

lemma segalNamed (K : SM.{u}) : Monoidal.Segal (Named K.val) := by
  unfold Monoidal.Segal
  rw [unnameNamed]
  exact K.property

lemma obNamed (K : SM.{u}) : Ob (Named K.val) = base K := by
  unfold Ob
  rw [unnameNamed]

def onBase (a : Edge (Named K.val) (Named B.val)) : base K ⟶ base B :=
  eqToHom (obNamed K).symm ≫ functorOf a ≫ eqToHom (obNamed B)

lemma onBase_underlying (a : Edge (Named K.val) (Named B.val)) :
    Underlying (packed a) (onBase a) := by
  change Monoidal.Realizes
    (SSet.yonedaEquiv (unname (Named (SSet.yonedaEquiv.symm a.edge)) ≫ Monoidal.ev)) _
  rw [unnameNamed,SSet.yonedaEquiv_comp,Equiv.apply_symm_apply]
  let e := a.map Monoidal.ev
  have s := ((congrArg underlying e.src_eq).trans (Inverse.obEq _).symm).trans (obNamed K)
  have t := ((congrArg underlying e.tgt_eq).trans (Inverse.obEq _).symm).trans (obNamed B)
  refine ⟨s,t,?_⟩
  unfold onBase functorOf
  simp only [← Category.assoc]
  simp only [Category.assoc,eqToHom_trans]
  rfl

lemma underlying_unique {a : Vertex (strong K B)} {f g : base K ⟶ base B}
    (hf : Underlying a f) (hg : Underlying a g) : f = g := by
  obtain ⟨s,t,rfl⟩ := hf
  obtain ⟨u,v,rfl⟩ := hg
  rfl

lemma outTest (x : Vertex (Ob (Named K.val))) :
    outgoing (Named K.val) (Named B.val) x =
    selected K B (fun g => Inverse.Invertible B.val (g.app _ ((eqToHom (obNamed K)).app _ x))) := by
  apply congrArg (fullPart (strong K B))
  funext z
  apply propext
  refine (edgeTest x z).trans ?_
  have h : Underlying z (onBase (unpack z)) := by
    have w := onBase_underlying (unpack z)
    rwa [packed_unpack] at w
  have k : ∀ (F G : MonoidalDiagram.{u+1}) (e : F = G) (t : Vertex (value F 1)),
      Inverse.Invertible F t ↔ Inverse.Invertible G
        ((eqToHom (congrArg (fun a => value a 1) e)).app _ t) := by
    rintro F _ rfl t
    exact Iff.rfl
  have m := k _ _ (unnameNamed B.val) ((functorOf (unpack z)).app _ x)
  have l : (onBase (unpack z)).app _ ((eqToHom (obNamed K)).app _ x) =
      (eqToHom (obNamed B)).app _ ((functorOf (unpack z)).app _ x) := by
    unfold onBase
    rw [← ConcreteCategory.comp_apply,← NatTrans.comp_app,eqToHom_trans_assoc,eqToHom_refl,
      Category.id_comp]
    rfl
  constructor
  · intro hz
    refine ⟨_,h,?_⟩
    dsimp only
    rw [l]
    exact m.mp hz
  · rintro ⟨f,hf,hz⟩
    rw [underlying_unique hf h,l] at hz
    exact m.mpr hz

lemma restricts (a : Edge (Named K.val) (Named B.val)) (x : Vertex (Ob (Named K.val)))
    (h : FreeAt a x) (E : SM.{u}) :
    Restricts (packed a) E ⊤
      (selected K E fun g => Inverse.Invertible E.val (g.app _ ((eqToHom (obNamed K)).app _ x))) := by
  rw [← outTest]
  obtain ⟨r,p,w,s,t,d⟩ := h _ (segalNamed E)
  let i := (⊤ : (strong B E).Subcomplex).ι
  refine ⟨i ≫ r,i ≫ p,weakTop w,?_,?_,?_⟩
  · rw [Category.assoc,s,comp_const]; rfl
  · rw [Category.assoc,t]
  · rw [Category.assoc,d,Category.assoc]

lemma namedModel (U : Vertex Monoidal.Ambient.{u+1}) (s : Monoidal.Segal U) :
    ∃ C : SM.{u}, Named C.val = U := ⟨⟨unname U,s⟩,namedUnname U⟩

lemma chosen {Z : SSet.{v}} {P : Vertex Z → Prop} (x : Vertex (fullPart Z P).toSSet) :
    P x.val := by
  have h := x.property (𝟙 _)
  rw [Z.map_id] at h
  exact h

open MotRelationsCells.Classes (readFace read_encode encode)

lemma readNamed {Z : SSet.{v}} {n : ℕ} (t : Z _⦋n⦌) :
    MotRelationsCells.Classes.readSimplex
      (SSet.const (X := 𝟙_ SSet) (Named (SSet.yonedaEquiv.symm t))) = t := by
  rw [MotMappingCore.constName,show toUnit (𝟙_ SSet.{v}) = 𝟙 _ from
    SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp]
  exact read_encode t

lemma triangleAt {Z : SSet.{v}} {x y z : Vertex Z}
    {a : Edge x y} {b : Edge y z} {c : Edge x z}
    (v : Vertex (Mapping Δ[2] Z))
    (s : (edgeRestriction _ 2).app _ v = Named (SSet.yonedaEquiv.symm a.edge))
    (t : (edgeRestriction _ 0).app _ v = Named (SSet.yonedaEquiv.symm b.edge))
    (d : (edgeRestriction _ 1).app _ v = Named (SSet.yonedaEquiv.symm c.edge)) :
    Nonempty (a.CompStruct b c) := by
  refine ⟨Edge.CompStruct.mk (MotRelationsCells.Classes.readSimplex (SSet.const v)) ?_ ?_ ?_⟩
  · rw [readFace,const_comp,s,readNamed]
  · rw [readFace,const_comp,t,readNamed]
  · rw [readFace,const_comp,d,readNamed]

lemma identityTest (a : Edge (Named K.val) (Named B.val)) (x : Vertex (Ob (Named K.val)))
    (h : FreeAt a x) :
    ∃ c : Edge (Named K.val) (Named B.val), Nonempty (a.CompStruct (Edge.id _) c) ∧
      Inverse.Invertible B.val ((onBase c).app _ ((eqToHom (obNamed K)).app _ x)) := by
  obtain ⟨r,p,w,s,t,d⟩ := h _ (segalNamed B)
  let z := packed (Edge.id (Named B.val))
  let f := r.app _ z
  let c := unpack f.val
  refine ⟨c,triangleAt (p.app _ z) ?_ ?_ ?_,?_⟩
  · rw [← ConcreteCategory.comp_apply,← NatTrans.comp_app,s,atZero]
  · rw [← ConcreteCategory.comp_apply,← NatTrans.comp_app,t]
    rfl
  · rw [← ConcreteCategory.comp_apply,← NatTrans.comp_app,d]
    exact (named_raw f.val.val.2).symm
  · have l : f.val ∈ (selected K B (fun g => Inverse.Invertible B.val
        (g.app _ ((eqToHom (obNamed K)).app _ x)))).obj (op ⦋0⦌) := by
      rw [← outTest]
      exact f.property
    obtain ⟨g,hg,k⟩ := chosen ⟨f.val,l⟩
    have u := onBase_underlying c
    unfold c at u
    rw [packed_unpack] at u
    rwa [← underlying_unique hg u]
end Raised

namespace Selected
open MotMappingCopowers (Rel Step inverse isoOfInverse)
variable {A B T : SSet.{v}} {P : Vertex A → Prop} {Q : Vertex B → Prop}

lemma kan [A.KanComplex] (P : Vertex A → Prop) : (fullPart A P).toSSet.KanComplex := by
  rw [KanComplex.iff]
  intro n i f hf
  cases n with
  | zero =>
    have unit (j : Fin 2) : stdSimplex.δ j ≫ stdSimplex.σ 0 = 𝟙 (Δ[0] : SSet.{v}) := by
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.objEquiv.injective
      fin_cases j <;> decide
    have e : 1-i ≠ i := by fin_cases i <;> decide
    refine ⟨stdSimplex.σ 0 ≫ f (1-i) e,?_⟩
    intro j hj
    have t : j = 1-i := by fin_cases i <;> fin_cases j <;> first | contradiction | rfl
    subst j
    rw [← Category.assoc,unit,Category.id_comp]
  | succ n =>
    obtain ⟨h,e⟩ := hf.exists_desc
    obtain ⟨b,w⟩ := KanComplex.hornFilling (h ≫ (fullPart A P).ι)
    have k (x : Vertex Δ[n+2]) : P (b.app _ x) := by
      let a : Vertex (Λ[n+2,i] : SSet) := ⟨x,by rw [horn_obj_zero]; trivial⟩
      change P ((Λ[n+2,i].ι ≫ b).app _ a)
      rw [← w]
      exact onPart _
    refine ⟨intoPart b k,fun j hj => (cancel_mono (fullPart A P).ι).mp ?_⟩
    rw [← horn.ι_ι i j hj,Category.assoc,Category.assoc]
    change horn.ι i j hj ≫ Λ[n+2,i].ι ≫ b = _
    rw [← w,← Category.assoc,e]

lemma stepDiff [A.KanComplex] {f g h : T ⟶ A} (p : Step f g) (q : Step f h) : Step g h := by
  obtain ⟨L,l,r⟩ := p
  obtain ⟨K,j,k⟩ := q
  obtain ⟨R,s,t,_⟩ := MotKan.moveStart ⊥ K L (l.trans j.symm) (by
    ext m x
    exact False.elim x.1.property)
  exact ⟨R,s.trans r,t.trans k⟩

lemma single [A.KanComplex] {f g : T ⟶ A} (h : Rel f g) : Step f g := by
  have refl (a : T ⟶ A) : Step a a := ⟨fst _ _ ≫ a,by simp,by simp⟩
  induction h with
  | rel _ _ h => exact h
  | refl a => exact refl a
  | symm a b _ s => exact stepDiff s (refl a)
  | trans a b c _ _ s t => exact stepDiff (stepDiff s (refl a)) t

lemma liftStep {f g : T ⟶ (fullPart A P).toSSet}
    (s : Step (f ≫ (fullPart A P).ι) (g ≫ (fullPart A P).ι)) : Step f g := by
  obtain ⟨h,l,r⟩ := s
  have k (z : Vertex (T ⊗ Δ[1])) : P (h.app _ z) := by
    rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) (stdSimplex.obj₀Equiv z.2) with e|e
    · have a : (ι₀ (X := T)).app _ z.1 = z := by
        refine Prod.ext rfl ?_
        apply stdSimplex.obj₀Equiv.injective
        exact e.symm
      rw [← a,← ConcreteCategory.comp_apply,← NatTrans.comp_app,l]
      exact onPart _
    · have a : (ι₁ (X := T)).app _ z.1 = z := by
        refine Prod.ext rfl ?_
        apply stdSimplex.obj₀Equiv.injective
        exact e.symm
      rw [← a,← ConcreteCategory.comp_apply,← NatTrans.comp_app,r]
      exact onPart _
  exact ⟨intoPart h k,(cancel_mono (fullPart A P).ι).mp l,(cancel_mono (fullPart A P).ι).mp r⟩

lemma restrictWeak [A.KanComplex] [B.KanComplex] (f : A ⟶ B) (w : Mot.WeakEquivalence f)
    (matchQ : ∀ x, P x ↔ Q (f.app _ x))
    (closed : ∀ (x y : Vertex B), Nonempty (Edge x y) → Q x → Q y) :
    ∃ r : (fullPart A P).toSSet ⟶ (fullPart B Q).toSSet,
      r ≫ (fullPart B Q).ι = (fullPart A P).ι ≫ f ∧ Mot.WeakEquivalence r := by
  obtain ⟨g,⟨H,l,r⟩,k⟩ := inverse f w
  let i := (fullPart A P).ι
  let j := (fullPart B Q).ι
  let a := intoPart (P := Q) (i ≫ f) (fun x => (matchQ _).mp (onPart x))
  have m (x : Vertex (fullPart B Q).toSSet) : P ((j ≫ g).app _ x) := by
    apply (matchQ _).mpr
    apply closed x.val _ _ (onPart x)
    let d := curry ((β_ Δ[1] B).hom ≫ H)
    have s : d ≫ evalAt _ 1 0 = 𝟙 B := by
      unfold d
      rw [← MotMappingCore.end_uncurry,uncurry_curry,← Category.assoc]
      exact l
    have t : d ≫ evalAt _ 1 1 = g ≫ f := by
      unfold d
      rw [← MotMappingCore.end_uncurry,uncurry_curry,← Category.assoc]
      exact r
    exact ⟨MotMappingPointwise.edgeOf (SSet.const x.val ≫ d)
      (by rw [Category.assoc,s,Category.comp_id])
      (by rw [Category.assoc,t,const_comp]; rfl)⟩
  let b := intoPart (j ≫ g) m
  have := kan P
  have := kan Q
  refine ⟨a,rfl,isoOfInverse a b (.symm _ _ (.rel _ _ (liftStep ?_)))
    (.symm _ _ (.rel _ _ (liftStep ?_)))⟩
  · obtain ⟨K,u,v⟩ := k
    exact ⟨(i ▷ _) ≫ K,by rw [ι₀_comp_assoc,u,Category.comp_id,Category.id_comp],
      by rw [ι₁_comp_assoc,v]; rfl⟩
  · exact ⟨(j ▷ _) ≫ H,by rw [ι₀_comp_assoc,l,Category.comp_id,Category.id_comp],
      by rw [ι₁_comp_assoc,r]; rfl⟩

open MotMappingCore MotMappingCore.Pointwise MotMappingCore.Pointwise.Comparison MotRelationsCells.Param
open MotYoneda.Points (weakComp weakMove weakCancel)
variable {C : SSet.{v}} {x y z w : Vertex C}

/-- Precomposition tested on all parameter spaces. Equality of classes
is in the homotopy category of the diagram category with parameter T. -/
def Via (a : Vertex (mappingSpace x y)) (P : Vertex (mappingSpace y z) → Prop)
    (Q : Vertex (mappingSpace x z) → Prop) : Prop :=
  ∃ r : (fullPart _ P).toSSet ⟶ (fullPart _ Q).toSSet,
    Mot.WeakEquivalence r ∧ ∀ (T : SSet.{v}) (f : T ⟶ (fullPart _ P).toSSet),
      cls (SSet.const a) ≫ cls (f ≫ (fullPart _ P).ι) = cls (f ≫ r ≫ (fullPart _ Q).ι)

lemma triangles [C.Quasicategory] (a : T ⟶ mappingSpace x y)
    (b : T ⟶ mappingSpace y z) (c : T ⟶ mappingSpace x z)
    (e : cls a ≫ cls b = cls c) :
    ∃ t : T ⟶ Tri C, t ≫ edgeRestriction C 2 = a ≫ forgetEndpoints _ _ ∧
      t ≫ edgeRestriction C 0 = b ≫ forgetEndpoints _ _ ∧
      t ≫ edgeRestriction C 1 = c ≫ forgetEndpoints _ _ := by
  obtain ⟨s⟩ := triangle (asEdge a) (asEdge b) (asEdge c) e
  refine ⟨Pointwise.flip T C 2 s.simplex,?_,?_,?_⟩
  all_goals
    apply (Pointwise.flip T C 1).symm.injective
    rw [← face_flip,Equiv.symm_apply_apply]
  · exact s.d₂
  · exact s.d₀
  · exact s.d₁

variable {L : Vertex (mappingSpace y z) → Prop} {M : Vertex (mappingSpace x z) → Prop}
  {N : Vertex (mappingSpace w z) → Prop}

lemma ofTriangles (a : Vertex (mappingSpace x y))
    (r : (fullPart _ L).toSSet ⟶ (fullPart _ M).toSSet)
    (p : (fullPart _ L).toSSet ⟶ Tri C) (h : Mot.WeakEquivalence r)
    (s : p ≫ edgeRestriction _ 2 = SSet.const a.val.2)
    (t : p ≫ edgeRestriction _ 0 = (fullPart _ L).ι ≫ forgetEndpoints _ _)
    (d : p ≫ edgeRestriction _ 1 = r ≫ (fullPart _ M).ι ≫ forgetEndpoints _ _) :
    Via a L M := by
  refine ⟨r,h,fun T f => compose_cls _ _ _ (f ≫ p) ?_ ?_ ?_⟩
  · rw [Category.assoc,s,comp_const,const_comp]; rfl
  · rw [Category.assoc,t,Category.assoc]
  · rw [Category.assoc,d]; simp only [Category.assoc]

lemma ofEquality [C.Quasicategory] (a : Vertex (mappingSpace x y))
    (r : (fullPart _ L).toSSet ⟶ (fullPart _ M).toSSet) (h : Mot.WeakEquivalence r)
    (e : cls (SSet.const a) ≫ cls (fullPart _ L).ι = cls (r ≫ (fullPart _ M).ι)) :
    Via a L M := by
  obtain ⟨p,s,t,d⟩ := triangles _ _ _ e
  rw [const_comp] at s
  exact ofTriangles a r p h s t (d.trans (Category.assoc ..))

def Product (a : Vertex (mappingSpace w x)) (b : Vertex (mappingSpace x y))
    (c : Vertex (mappingSpace w y)) : Prop :=
  ∀ T : SSet.{v}, cls (SSet.const (X := T) a) ≫ cls (SSet.const b) = cls (SSet.const c)

lemma comp [C.Quasicategory] {a : Vertex (mappingSpace w x)}
    {b : Vertex (mappingSpace x y)} {c : Vertex (mappingSpace w y)}
    (ab : Product a b c) (u : Via b L M) (v : Via a M N) : Via c L N := by
  obtain ⟨r,h,k⟩ := u
  obtain ⟨s,g,l⟩ := v
  have := mappingKan x z
  have := mappingKan y z
  have := mappingKan w z
  have := kan L
  have := kan M
  have := kan N
  refine ⟨r ≫ s,weakComp h g,fun T f => ?_⟩
  rw [← ab T,Category.assoc,k]
  simpa only [Category.assoc] using l T (f ≫ r)

/-- Cancel restriction along the compact embedding once both longer
restriction maps are known equivalences on the corresponding spaces. -/
lemma cancel [C.Quasicategory] {a : Vertex (mappingSpace w x)}
    {b : Vertex (mappingSpace x y)} {c : Vertex (mappingSpace w y)}
    (ab : Product a b c) (u : Via c L N) (v : Via a M N)
    (closed : ∀ (f : Vertex (mappingSpace y z)) (g : Vertex (mappingSpace x z)),
      L f → Product b f g → M g) : Via b L M := by
  obtain ⟨r,h,k⟩ := u
  obtain ⟨s,g,l⟩ := v
  have := mappingKan x z
  have := mappingKan y z
  have := mappingKan w z
  have := kan L
  have := kan M
  have := kan N
  let I := (fullPart _ L).ι
  obtain ⟨p,t,d⟩ := compose (SSet.const b ≫ forgetEndpoints _ _) (I ≫ forgetEndpoints _ _)
    ((MappingUniversal.mem (SSet.const b)).2.trans (MappingUniversal.mem I).1.symm)
  let q := MappingUniversal.restrictTo (x := x) (y := z) (p ≫ edgeRestriction C 1)
    (by rw [(faceEnds _).1,t]; exact (MappingUniversal.mem (SSet.const b)).1)
    (by rw [(faceEnds _).2.1,d]; exact (MappingUniversal.mem I).2)
  have m (f : Vertex (fullPart _ L).toSSet) : M (q.app _ f) := by
    apply closed f.val _ (onPart f)
    intro T
    apply compose_cls _ _ _ (SSet.const f ≫ p)
    · rw [Category.assoc,t,← Category.assoc,comp_const]
    · rw [Category.assoc,d,← Category.assoc,const_comp]; rfl
    · rw [Category.assoc,← const_comp f q]; rfl
  let j := intoPart q m
  have e : cls (SSet.const b) ≫ cls I = cls (j ≫ (fullPart _ M).ι) :=
    compose_cls _ _ _ p t d rfl
  apply ofEquality b j _ e
  have eq : cls ((j ≫ s) ≫ (fullPart _ N).ι) = cls (r ≫ (fullPart _ N).ι) := by
    rw [Category.assoc,← l,← e,← Category.assoc,ab]
    simpa only [Category.id_comp] using k _ (𝟙 _)
  have step : Step (j ≫ s) r := liftStep (single (rel_of_cls eq))
  exact weakCancel g (weakMove (.symm _ _ (.rel _ _ step)) h)

end Selected

namespace Selected
open MotMappingCore MotMappingCore.Pointwise MotMappingCore.Pointwise.Comparison
open Raised MotRelationsCells.Param
open MotRelationsCells.Families (named_raw)

variable {Z : SSet.{v}} {w x y z : Vertex Z}

lemma productOfTriangle (a : Vertex (mappingSpace w x)) (b : Vertex (mappingSpace x y))
    (c : Vertex (mappingSpace w y)) (s : (unpack a).CompStruct (unpack b) (unpack c)) :
    Product a b c := by
  intro T
  let p := Named (SSet.yonedaEquiv.symm s.simplex)
  have e (j : Fin 3) : (edgeRestriction Z j).app _ p =
      Named (SSet.yonedaEquiv.symm (Z.δ j s.simplex)) := by
    unfold p edgeRestriction
    rw [MotRelations.Transport.pre_named]
    change Named (stdSimplex.δ j ≫ SSet.yonedaEquiv.symm s.simplex) = _
    rw [stdSimplex.δ_comp_yonedaEquiv_symm]
  apply compose_cls _ _ _ (SSet.const p)
  · rw [const_comp,const_comp,e,show Z.δ 2 s.simplex = _ from s.d₂]
    exact congrArg SSet.const (named_raw a.val.2)
  · rw [const_comp,const_comp,e,show Z.δ 0 s.simplex = _ from s.d₀]
    exact congrArg SSet.const (named_raw b.val.2)
  · rw [const_comp,const_comp,e,show Z.δ 1 s.simplex = _ from s.d₁]
    exact congrArg SSet.const (named_raw c.val.2)

lemma diagonalEdge (a : Edge w x) (b : Edge x y) (t : Z _⦋2⦌)
    (s : Z.δ 2 t = a.edge) (k : Z.δ 0 t = b.edge) :
    ∃ c : Vertex (mappingSpace w y), (unpack c).edge = Z.δ 1 t := by
  let c : Edge w y := Edge.mk (Z.δ 1 t)
    (by rw [← show Z.δ 1 (Z.δ 2 t) = Z.δ 1 (Z.δ 1 t) from
      δ_comp_δ_apply (i := 1) (j := 1) (by decide) t,s,a.src_eq])
    (by rw [show Z.δ 0 (Z.δ 1 t) = Z.δ 0 (Z.δ 0 t) from
      δ_comp_δ_apply (i := 0) (j := 0) (by decide) t,k,b.tgt_eq])
  exact ⟨packed c,MotRelationsCells.Transport.raw_named c.edge⟩

variable {K B H C D E : SM.{u}}

lemma viaRestriction {a : Vertex (strong C D)} {P : Vertex (strong D E) → Prop}
    {Q : Vertex (strong C E) → Prop}
    (h : Restricts a E (fullPart _ P) (fullPart _ Q)) : Via a P Q := by
  obtain ⟨r,p,w,s,t,d⟩ := h
  exact ofTriangles a r p w s t d

lemma restrictionVia [diagrams.{u}.Quasicategory] {a : Vertex (strong C D)}
    {P : Vertex (strong D E) → Prop} {Q : Vertex (strong C E) → Prop}
    (h : Via a P Q) : Restricts a E (fullPart _ P) (fullPart _ Q) := by
  obtain ⟨r,w,k⟩ := h
  have m := k _ (𝟙 _)
  rw [Category.id_comp,Category.id_comp] at m
  obtain ⟨t,l,p,q⟩ := triangles _ _ _ m
  rw [const_comp] at l
  exact ⟨r,t,w,l,p,q.trans (Category.assoc ..)⟩

theorem square [diagrams.{u}.Quasicategory]
    (a : Vertex (strong K C)) (i : Vertex (strong K B)) (y : Vertex (strong B H))
    (l : Vertex (strong H D)) (j : Vertex (strong C D))
    (sq : Square a i y l j) (E : SM.{u})
    (P : Vertex (strong D E) → Prop) (Q : Vertex (strong H E) → Prop)
    (R : Vertex (strong B E) → Prop) (S : Vertex (strong K E) → Prop)
    (U : Vertex (strong C E) → Prop)
    (hl : Restricts l E (fullPart _ P) (fullPart _ Q))
    (hy : Restricts y E (fullPart _ Q) (fullPart _ R))
    (hi : Restricts i E (fullPart _ R) (fullPart _ S))
    (ha : Restricts a E (fullPart _ U) (fullPart _ S))
    (closed : ∀ (f : Vertex (strong D E)) (g : Vertex (strong C E)),
      P f → Product j f g → U g) :
    Restricts j E (fullPart _ P) (fullPart _ U) := by
  obtain ⟨x,z,w,hx,kx,hz,kz,hw,kw,d⟩ := sq
  obtain ⟨u,hu⟩ := diagonalEdge (unpack i) (unpack y) x hx kx
  obtain ⟨v,hv⟩ := diagonalEdge (unpack a) (unpack j) w hw kw
  have p := productOfTriangle i y u (Edge.CompStruct.mk x hx kx hu.symm)
  have q := productOfTriangle u l v (Edge.CompStruct.mk z (hz.trans hu.symm) kz (d.trans hv.symm))
  have r := productOfTriangle a j v (Edge.CompStruct.mk w hw kw hv.symm)
  exact restrictionVia (cancel r (comp q (viaRestriction hl)
    (comp p (viaRestriction hy) (viaRestriction hi))) (viaRestriction ha) closed)

end Selected
namespace Raised
open MotCategories.Arrows
open Inverse (Ob)
variable {K B H : SM.{u}}

lemma alignment (K : SM.{u}) : base K = underlying (Monoidal.ev.app _ (Named K.val)) :=
  (obNamed K).symm.trans (Inverse.obEq _)

lemma onBase_edge (a : Edge (Named K.val) (Named B.val)) :
    onBase a = eqToHom (alignment K) ≫ edgeMap (a.map Monoidal.ev) ≫ eqToHom (alignment B).symm := by
  unfold onBase functorOf edgeMap
  simp only [← Category.assoc]
  simp only [Category.assoc,eqToHom_trans]
  rfl

lemma onBase_comp {a : Edge (Named K.val) (Named B.val)} {b : Edge (Named B.val) (Named H.val)}
    {c : Edge (Named K.val) (Named H.val)} (s : a.CompStruct b c) :
    NaturallyEquivalent (onBase a ≫ onBase b) (onBase c) := by
  have h := preNat (eqToHom (alignment K)) (postNat (eqToHom (alignment H).symm)
    (edgeMap_comp (s.map Monoidal.ev)))
  simp only [onBase_edge,Category.assoc,eqToHom_trans_assoc,eqToHom_refl,Category.id_comp] at *
  exact h

lemma onBase_id (K : SM.{u}) : onBase (Edge.id (Named K.val)) = 𝟙 _ := by
  have k : (Edge.id (Named K.val)).map Monoidal.ev = Edge.id _ := by
    apply Edge.ext
    exact SSet.σ_naturality_apply Monoidal.ev 0 (Named K.val)
  rw [onBase_edge,k,edgeMap_id,Category.id_comp,eqToHom_trans,eqToHom_refl]

lemma inverse (a : Edge (Named K.val) (Named B.val)) (x : Vertex (Ob (Named K.val)))
    (h : FreeAt a x) :
    Inverse.Invertible B.val ((onBase a).app _ ((eqToHom (obNamed K)).app _ x)) := by
  obtain ⟨c,⟨s⟩,i⟩ := identityTest a x h
  have w := onBase_comp s
  rw [onBase_id,Category.comp_id] at w
  exact invertibleOfSame (E := B) (atPoint w _) i

structure Stage (A : Vertex Inverse.SM.{u}) (T : Vertex (Ob A.val)) where
  K : SM.{u}
  B : SM.{u}
  H : SM.{u}
  smallK : Small.{u} (base K).N
  smallB : Small.{u} (base B).N
  t : Vertex (base K)
  liftT : ∃ e : SSet.uliftFunctor.{u+1,u}.obj (Ob A.val) = base K,
    (eqToHom e).app _ (ULift.up T) = t
  i : Vertex (strong K B)
  raised : ∃ (Z : Vertex Inverse.SM.{u}) (z : Edge A Z) (a : Edge (Named K.val) (Named B.val)),
    Inverse.Construction T z ∧ Inverse.Raises.{u,u+1} (z.map Inverse.inc).edge a.edge ∧ packed a = i
  f : base K ⟶ base B
  inclusion : Underlying i f
  inverted : Inverse.Invertible B.val (f.app _ t)
  free : ∀ E : SM.{u}, Restricts i E ⊤
    (selected K E fun g => Inverse.Invertible E.val (g.app _ t))
  y : Vertex (strong B H)
  h : base B ⟶ base H
  yoneda : Underlying y h
  p : base B ⟶ Yoneda.presheaves (base B)
  q : Yoneda.presheaves (base B) ⟶ base H
  represents : Yoneda.represents p
  ff : Yoneda.fullyFaithful p
  dense : Yoneda.dense.{u,u+1} p
  equiv : CategoricalEquivalence q
  comparison : NaturallyEquivalent h (p ≫ q)
  colimits : HasSmallColimits.{u+1,u} (base H)
  tensor : base H ⊗ base H ⟶ base H
  day : Day.Tensor H tensor
  separate : Day.Separately.{u,u+1} tensor
  extension : Day.Universal.{u,u+1} (F := B) (G := H) y

theorem inverseDay (inv : Inverse.Expected.inversion.{u,u+1})
    (conv : Day.Expected.convolution.{u,u}) (A : Vertex Inverse.SM.{u})
    (T : Vertex (Ob A.val)) : Nonempty (Stage A T) := by
  obtain ⟨U,V,a,x,s,t,sk,sb,h,e,hx,Z,z,cz,rz⟩ := rawInverse inv A T
  obtain ⟨K,rfl⟩ := namedModel U s
  obtain ⟨B,rfl⟩ := namedModel V t
  rw [obNamed] at sk sb
  obtain ⟨H,y,g,p,q,c,r,ff,d,qe,w,col,⟨tensor,j,m⟩,univ⟩ := day conv B sb
  refine ⟨K,B,H,sk,sb,(eqToHom (obNamed K)).app _ x,?_,packed a,⟨Z,z,a,cz,rz,rfl⟩,onBase a,
    onBase_underlying a,inverse a x h,restricts a x h,y,g,c,p,q,r,ff,d,qe,w,col,
    tensor,j,m,univ⟩
  refine ⟨e.trans (obNamed K),?_⟩
  rw [← hx,← eqToHom_trans e (obNamed K),NatTrans.comp_app]; rfl
end Raised
namespace Selected
open MotMappingCore MotMappingCore.Pointwise MotMappingCore.Pointwise.Comparison MotRelationsCells.Param
open MotYoneda.Points (weakComp isoWeak)
variable {A : SSet.{v}} {P P' : Vertex A → Prop}

def flatten (s : ∀ x, P' x → P x) :
    (fullPart (fullPart A P).toSSet (fun x => P' x.val)).toSSet ≅ (fullPart A P').toSSet where
  hom := intoPart ((fullPart _ _).ι ≫ (fullPart _ P).ι) (fun x => onPart x)
  inv := intoPart (intoPart (fullPart _ P').ι (fun x => s _ (onPart x))) (fun x => onPart x)
  hom_inv_id := rfl
  inv_hom_id := rfl

variable {C : SSet.{v}} {x y z : Vertex C}
variable {L L' : Vertex (mappingSpace y z) → Prop} {M M' : Vertex (mappingSpace x z) → Prop}

lemma narrow [C.Quasicategory] {a : Vertex (mappingSpace x y)} (h : Via a L M)
    (s : ∀ f, L' f → L f) (t : ∀ g, M' g → M g)
    (test : ∀ f g, L f → M g → Product a f g → (L' f ↔ M' g))
    (closed : ∀ f g, Nonempty (Edge f g) → M g → M' f → M' g) : Via a L' M' := by
  obtain ⟨r,w,k⟩ := h
  have := mappingKan x z
  have := mappingKan y z
  have := kan L
  have := kan M
  let U : Vertex (fullPart _ L).toSSet → Prop := fun f => L' f.val
  let V : Vertex (fullPart _ M).toSSet → Prop := fun g => M' g.val
  have matchV (f : Vertex (fullPart _ L).toSSet) : U f ↔ V (r.app _ f) := by
    apply test f.val _ (onPart f) (onPart (r.app _ f))
    intro T
    simpa only [const_comp] using! k T (SSet.const f)
  obtain ⟨q,e,v⟩ := restrictWeak (P := U) (Q := V) r w matchV
    (fun f g d => closed _ _ (d.map fun b => b.map (fullPart _ M).ι) (onPart g))
  have := kan L'
  have := kan M'
  have := kan U
  have := kan V
  refine ⟨(flatten s).inv ≫ q ≫ (flatten t).hom,
    weakComp (isoWeak _) (weakComp v (isoWeak _)),fun T f => ?_⟩
  have b := k T (f ≫ (flatten s).inv ≫ (fullPart _ U).ι)
  have d := congrArg (fun p => p ≫ (fullPart _ M).ι) e
  simp only [Category.assoc] at d b
  rw [← d] at b
  exact b

end Selected
namespace Selected
open Raised
open MotRelationsCells.Families (named_raw)
variable {Z : SSet.{v}} {w x y : Vertex Z}

lemma triangleOfProduct [Z.Quasicategory] {a : Vertex (mappingSpace w x)}
    {b : Vertex (mappingSpace x y)} {c : Vertex (mappingSpace w y)}
    (h : Product a b c) : Nonempty ((unpack a).CompStruct (unpack b) (unpack c)) := by
  obtain ⟨p,s,t,d⟩ := triangles _ _ _ (h (𝟙_ SSet))
  apply triangleAt (p.app _ PUnit.unit)
  · rw [← ConcreteCategory.comp_apply,← NatTrans.comp_app,s,const_comp,atZero]
    exact (named_raw a.val.2).symm
  · rw [← ConcreteCategory.comp_apply,← NatTrans.comp_app,t,const_comp,atZero]
    exact (named_raw b.val.2).symm
  · rw [← ConcreteCategory.comp_apply,← NatTrans.comp_app,d,const_comp,atZero]
    exact (named_raw c.val.2).symm

variable {K B H : SM.{u}}

lemma realizes (a : Vertex (strong K B)) : Underlying a (onBase (unpack a)) := by
  have m := onBase_underlying (unpack a)
  rwa [packed_unpack] at m

lemma ordinaryProduct [diagrams.{u}.Quasicategory] {a : Vertex (strong K B)}
    {b : Vertex (strong B H)} {c : Vertex (strong K H)}
    {f : base K ⟶ base B} {g : base B ⟶ base H} {k : base K ⟶ base H}
    (h : Product a b c) (ha : Underlying a f) (hb : Underlying b g) (hc : Underlying c k) :
    NaturallyEquivalent (f ≫ g) k := by
  rw [underlying_unique ha (realizes a),underlying_unique hb (realizes b),
    underlying_unique hc (realizes c)]
  exact onBase_comp (triangleOfProduct h).some
end Selected
namespace Selected
open Raised MotRelationsCells.Param
open MotRelationsCells (named_src named_tgt)
variable {K B : SM.{u}}

lemma unpack_packed {X : SSet.{v}} {x y : Vertex X} (a : Edge x y) : unpack (packed a) = a := by
  apply Edge.ext
  change SSet.yonedaEquiv (unname (Named (SSet.yonedaEquiv.symm a.edge))) = _
  rw [unnameNamed,Equiv.apply_symm_apply]

lemma edgeEquiv [diagrams.{u}.Quasicategory] {a b : Vertex (strong K B)}
    (e : Edge a b) :
    NaturallyEquivalent (onBase (unpack a)) (onBase (unpack b)) := by
  let j := packed (Edge.id (Named B.val))
  have s : (unpack a).CompStruct (unpack j) (unpack a) := by
    unfold j
    rw [unpack_packed]
    exact Edge.CompStruct.compId _
  have p := productOfTriangle a j a s
  have q : Product a j b := by
    intro T
    rw [p T]
    apply cls_of_rel
    refine .rel _ _ ⟨snd _ _ ≫ SSet.yonedaEquiv.symm e.edge,?_,?_⟩
    · rw [← Category.assoc,ι₀_snd,const_comp]
      exact congrArg SSet.const (by rw [SSet.yonedaEquiv_symm_app]; rw [show stdSimplex.objEquiv (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) = SimplexCategory.δ 1 by decide]; exact e.src_eq)
    · rw [← Category.assoc,ι₁_snd,const_comp]
      exact congrArg SSet.const (by rw [SSet.yonedaEquiv_symm_app]; rw [show stdSimplex.objEquiv (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) = SimplexCategory.δ 0 by decide]; exact e.tgt_eq)
  have r := onBase_comp (triangleOfProduct q).some
  unfold j at r
  rw [unpack_packed,onBase_id,Category.comp_id] at r
  exact r
end Selected
namespace Selected
open Raised
variable {K C E : SM.{u}}

lemma inverseIff {x y : Vertex (base E)} (h : Inverse.Same x y) :
    Inverse.Invertible E.val x ↔ Inverse.Invertible E.val y :=
  ⟨invertibleOfSame (E := E) ⟨h.some.symm⟩,invertibleOfSame (E := E) h⟩

theorem retainInverse [diagrams.{u}.Quasicategory]
    {a : Vertex (strong K C)} {k : base K ⟶ base C}
    {t : Vertex (base K)} {x : Vertex (base C)}
    (u : Underlying a k) (hx : Inverse.Same (k.app _ t) x)
    (P : (base C ⟶ base E) → Prop) (Q : (base K ⟶ base E) → Prop)
    (h : Restricts a E (selected C E P) (selected K E Q)) :
    Restricts a E (selected C E fun f => P f ∧ Inverse.Invertible E.val (f.app _ x))
      (selected K E fun g => Q g ∧ Inverse.Invertible E.val (g.app _ t)) := by
  apply restrictionVia
  refine narrow (viaRestriction h) ?_ ?_ ?_ ?_
  · rintro _ ⟨f,w,p,_⟩
    exact ⟨f,w,p⟩
  · rintro _ ⟨g,w,q,_⟩
    exact ⟨g,w,q⟩
  · rintro b c ⟨f,hf,p⟩ q prod
    have d := ordinaryProduct prod u hf (realizes c)
    have v := inverseIff (E := E) (mapSame f hx)
    have w := inverseIff (E := E) (atPoint d t)
    constructor
    · rintro ⟨l,hl,_,j⟩
      rw [underlying_unique hl hf] at j
      obtain ⟨g,hg,qg⟩ := q
      rw [underlying_unique hg (realizes c)] at qg
      exact ⟨_,realizes c,qg,w.mp (v.mpr j)⟩
    · rintro ⟨l,hl,_,j⟩
      rw [underlying_unique hl (realizes c)] at j
      exact ⟨_,hf,p,v.mp (w.mpr j)⟩
  · rintro b c ⟨e⟩ ⟨g,hg,q⟩ ⟨f,hf,_,i⟩
    rw [underlying_unique hf (realizes b)] at i
    refine ⟨g,hg,q,?_⟩
    rw [underlying_unique hg (realizes c)]
    exact (inverseIff (E := E) (atPoint (edgeEquiv e) t)).mp i
end Selected

namespace Selected
theorem compactRestriction [diagrams.{u}.Quasicategory] {K C E : SM.{u}}
    {a : Vertex (strong K C)} {k : base K ⟶ base C}
    {t : Vertex (base K)} {x : Vertex (base C)}
    (u : Underlying a k) (hx : Inverse.Same (k.app _ t) x)
    (h : StrongRestriction a E) :
    Restricts a E
      (selected C E fun f => Relations.Preserves.{u+1,u} f ∧ Inverse.Invertible E.val (f.app _ x))
      (selected K E fun g => FinitePreserving g ∧ Inverse.Invertible E.val (g.app _ t)) :=
  retainInverse u hx Relations.Preserves.{u+1,u} FinitePreserving h
end Selected
end GeoVolumeTwo.MotInversion
end

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotInversion
open Mot MotMappingCore MotMappingCore.Pointwise MotMappingCore.Pointwise.Comparison
open Mot.MappingUniversal MotMappingPointwise
open Mot.MappingCore
namespace Cylinder
variable {A B J : SSet.{u}}

lemma parameter {F G : A ⟶ B} [B.Quasicategory] (e : NaturallyEquivalent F G) :
    ∃ h : Δ[1] ⊗ A ⟶ B, atEnd 0 A ≫ h = F ∧ atEnd 1 A ≫ h = G ∧
      ∀ x : Vertex A, Good (h.app (op ⦋1⦌)
        (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), A.σ 0 x)) := by
  have : (Mapping A B).Quasicategory := MotMappingCore.exponentials.2 _ _
  obtain ⟨i⟩ := e
  obtain ⟨a,ha⟩ := representative i.hom
  have g := (good_iff a).mpr (by rw [ha]; exact ⟨i.inv,i.hom_inv_id,i.inv_hom_id⟩)
  let H := Pointwise.flip A B 1 a.edge
  have k (j : Fin 2) (f : A ⟶ B) (d : (Mapping A B).δ j a.edge = Named f) :
      atEnd j.rev A ≫ uncurry H = f := by
    have := diagZeroMono B
    rw [end_uncurry]
    apply (cancel_mono (diagonal Δ[0] B)).mp
    rw [Category.assoc,← flip_ends,show (Pointwise.flip A B 1).symm H = a.edge from
      Equiv.symm_apply_apply _ _,d,MotRelationsCells.Param.flip_zero]
  refine ⟨uncurry H,k 1 F a.src_eq,k 0 G a.tgt_eq,fun x => ?_⟩
  have w := eval_flip H x
  rw [show (Pointwise.flip A B 1).symm H = a.edge from Equiv.symm_apply_apply _ _] at w
  have l := good_map (evaluate B x) g
  rw [w,← const_comp x H,uncurry_natural_left] at l
  have q : (SSet.const (X := 𝟙_ SSet) x).app (op ⦋1⦌) PUnit.unit = A.σ 0 x := by
    have m := σ_naturality_apply (n := 0) (SSet.const (X := 𝟙_ SSet) x) 0 PUnit.unit
    simpa using! m
  rw [← q]
  exact l

lemma moved (A : SSet.{u}) (x : Vertex (Δ[1] ⊗ A)) :
    ((α_ _ _ _).inv ≫ (expand 1 ▷ A)).app (op ⦋1⦌)
      (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), (Δ[1] ⊗ A).σ 0 x) =
      (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), A.σ 0 x.2) ∨
    ((α_ _ _ _).inv ≫ (expand 1 ▷ A)).app (op ⦋1⦌)
      (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), (Δ[1] ⊗ A).σ 0 x) =
      (Δ[1] ⊗ A).σ 0 x := by
  obtain ⟨i,y⟩ := x
  obtain ⟨j,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
  fin_cases j
  · left
    refine Prod.ext ?_ rfl
    apply stdSimplex.ext
    intro t
    fin_cases t <;> rfl
  · right
    refine Prod.ext ?_ rfl
    apply stdSimplex.ext
    intro t
    fin_cases t <;> rfl

open MotYoneda.DensityTransport (advance advance_zero advance_one)

lemma contraction (A : SSet.{u}) (x : Vertex (Δ[1] ⊗ A)) :
    (uncurry (SSet.const (X := 𝟙_ SSet) ((curry (advance A)).app _ x))).app _
      (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), PUnit.unit) =
    (advance A).app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), (Δ[1] ⊗ A).σ 0 x) := by
  rw [← const_comp x (curry _),uncurry_natural_left,uncurry_curry]
  have q : (SSet.const (X := 𝟙_ SSet) x).app (op ⦋1⦌) PUnit.unit = (Δ[1] ⊗ A).σ 0 x := by
    have m := σ_naturality_apply (n := 0) (SSet.const (X := 𝟙_ SSet) x) 0 PUnit.unit
    simpa using! m
  rw [← q]
  rfl

lemma intervalQuasi : (Δ[1] : SSet.{u}).Quasicategory := by
  let e := stdSimplex.isoNerve.{u} (1 : ℕ)
  have : InnerFibration e.hom := ⟨innerFibrations.of_isIso _⟩
  exact quasicategory_of_innerFibration e.hom

def Image (f : J ⟶ A) (c : Vertex (cocones f)) (F : A ⟶ B) :=
  IsColimit _ ((mapCocone f F).app _ c)

lemma twoSteps {C : SSet.{u}} (f : J ⟶ A) (c : Vertex (cocones f)) (F : A ⟶ B) (G : B ⟶ C) :
    Image f c (F ≫ G) ↔ Image (f ≫ F) ((mapCocone f F).app _ c) G := by
  unfold Image
  have eq : (mapCocone f (F ≫ G)).app _ c =
      (mapCocone (f ≫ F) G).app _ ((mapCocone f F).app _ c) := by
    refine Subtype.ext (Prod.ext rfl ?_)
    change ((ihom Δ[1]).map ((ihom J).map (F ≫ G))).app _ c.val.2 = _
    rw [(ihom J).map_comp,(ihom Δ[1]).map_comp]
    rfl
  rw [eq]; rfl

open MotRelations.Param Mot.Relations
/-- A natural equivalence can be used without replacing either diagram
by a strict equality. Apply the change of cocone lemma on the cylinder,
where the contraction becomes invertible after evaluation by h. -/
lemma transport [A.Quasicategory] [B.Quasicategory] {F G : A ⟶ B}
    (e : NaturallyEquivalent F G) (f : J ⟶ A) (c : Vertex (cocones f)) :
    Image f c F ↔ Image f c G := by
  obtain ⟨h,rfl,rfl,k⟩ := parameter e
  have := intervalQuasi.{u}
  have : (Δ[1] ⊗ A).Quasicategory := productQuasi
  let U : UnitData (Δ[1] ⊗ A) :=
    ⟨snd _ _ ≫ atEnd 1 A,curry (advance A),
      by rw [src,← end_uncurry,uncurry_curry,advance_zero],
      by rw [tgt,← end_uncurry,uncurry_curry,advance_one]⟩
  have v (x : Vertex (Δ[1] ⊗ A)) : Good (h.app _ (component U.H x)) := by
    change Good (h.app _ (component (curry (advance A)) x))
    rw [component,contraction]
    rcases moved A x with w|w
    · unfold advance
      rw [w]
      exact k _
    · unfold advance
      rw [w,σ_naturality_apply]
      exact goodConstant _ _
  let a := atEnd 0 A
  let d := (mapCocone f a).app _ c
  let b := (mapCocone (f ≫ a) U.R).app _ d
  have m := post_change U h v (f := f ≫ a) (c := d) (b := b) ⟨rfl,rfl⟩
    (p := (mapCocone _ h).app _ d) ⟨rfl,rfl⟩
    (q := (mapCocone _ h).app _ b) ⟨rfl,rfl⟩
  have e₁ : a ≫ U.R = atEnd 1 A := rfl
  rw [← e₁,Category.assoc,twoSteps f c a h,twoSteps f c a (U.R ≫ h),twoSteps _ _ U.R h]
  exact m.symm

end Cylinder

open Mot.Extension Mot.Relations
variable {X Y : SSet.{u+1}}

lemma finiteCongr [X.Quasicategory] [Y.Quasicategory] {F G : X ⟶ Y}
    (h : NaturallyEquivalent F G) : FinitePreserving F ↔ FinitePreserving G := by
  unfold FinitePreserving
  refine forall_congr' fun J => forall_congr' fun _ => forall_congr' fun f =>
    forall_congr' fun c => forall_congr' fun _ => ?_
  rw [imageCocone_iff,imageCocone_iff]
  exact Cylinder.transport h f c

lemma preservesCongr [X.Quasicategory] [Y.Quasicategory] {F G : X ⟶ Y}
    (h : NaturallyEquivalent F G) : Preserves.{u+1,u} F ↔ Preserves.{u+1,u} G := by
  unfold Preserves
  refine forall_congr' fun J => forall_congr' fun _ => forall_congr' fun f =>
    forall_congr' fun c => forall_congr' fun _ => ?_
  rw [imageCocone_iff,imageCocone_iff]
  exact Cylinder.transport h f c

end GeoVolumeTwo.MotInversion
end

open CategoryTheory SSet
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotInversion
open Mot Mot.Extension Mot.Inversion MotYonedaFree MotYonedaFree.Transport Raised Selected

/-- Compose in the category of finite-pointed-set diagrams and compare the
arity-one evaluation of the long edge to the ordinary composite. -/
lemma composeStrong [diagrams.{u}.Quasicategory] {A B C : SM.{u}}
    {a : Vertex (strong A B)} {b : Vertex (strong B C)}
    {f : base A ⟶ base B} {g : base B ⟶ base C}
    (ua : Underlying a f) (ub : Underlying b g) :
    ∃ (c : Vertex (strong A C)) (k : base A ⟶ base C) (s : diagrams.{u} _⦋2⦌),
      Underlying c k ∧ NaturallyEquivalent (f ≫ g) k ∧
      diagrams.δ 2 s = (unpack a).edge ∧ diagrams.δ 0 s = (unpack b).edge ∧
      diagrams.δ 1 s = (unpack c).edge := by
  obtain ⟨⟨e,w⟩⟩ := Truncated.Quasicategory₂.fill21 (unpack a).toTruncated (unpack b).toTruncated
  let c : Vertex (strong A C) := packed (Edge.ofTruncated e)
  have s : (unpack a).CompStruct (unpack b) (unpack c) := by
    unfold c
    rw [unpack_packed]
    exact Edge.CompStruct.ofTruncated w
  exact ⟨c,_,s.simplex,realizes c,ordinaryProduct (productOfTriangle a b c s) ua ub (realizes c),
    s.d₂,s.d₀,s.d₁⟩

/-- Extend the strong functor from the compact model. The triangle from
the lift has the prescribed long edge, so the comparison square also
transports invertibility of the image of the chosen compact object. -/
theorem liftSquare [diagrams.{u}.Quasicategory]
    (liftStrong : InversionLift.Expected.lift.{u})
    (keeps : MotInversionTensor.Expected.preserves.{u}) {K C B H D : SM.{u}}
    {a : Vertex (strong K C)} {k : base K ⟶ base C}
    {i : Vertex (strong K B)} {f : base K ⟶ base B}
    {y : Vertex (strong B H)} {h : base B ⟶ base H}
    {l : Vertex (strong H D)} {L : base H ⟶ base D}
    (ua : Underlying a k) (ui : Underlying i f) (uy : Underlying y h) (ul : Underlying l L)
    (res : StrongRestriction a D) (t : Vertex (base K))
    (inv : Inverse.Invertible B.val (f.app _ t)) (fin : FinitePreserving (f ≫ h ≫ L)) :
    ∃ (j : Vertex (strong C D)) (F : base C ⟶ base D),
      Underlying j F ∧ Relations.Preserves.{u+1,u} F ∧ Square a i y l j ∧
      Inverse.Invertible D.val (F.app _ (k.app _ t)) := by
  have : (base K).Quasicategory := Raised.quasi K
  have : (base D).Quasicategory := Raised.quasi D
  obtain ⟨r,g,x,ur,e,hx,kx,dx⟩ := composeStrong ui uy
  obtain ⟨v,m,z,uv,d,hz,kz,dz⟩ := composeStrong ur ul
  have n : NaturallyEquivalent (f ≫ h ≫ L) m := ⟨(postNat L e).some ≪≫ d.some⟩
  obtain ⟨j,F,uj,p,w,hw,kw,dw⟩ := liftStrong K C D a v res ⟨m,uv,(finiteCongr n).mp fin⟩
  have prod := productOfTriangle a j v (Edge.CompStruct.mk w hw kw dw)
  have nt := ordinaryProduct prod ua uj uv
  refine ⟨j,F,uj,p,⟨x,z,w,hx,kx,hz.trans dx.symm,kz,hw,kw,dz.trans dw.symm⟩,?_⟩
  have im := keeps H D l L ul _ (keeps B H y h uy _ inv)
  exact (inverseIff (E := D) (atPoint nt t)).mpr ((inverseIff (E := D) (atPoint n t)).mp im)

end GeoVolumeTwo.MotInversion
end

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.MotInversion.Selected
open Mot Mot.Extension Mot.Inversion MotYonedaFree MotYonedaFree.Transport Raised
open Mot.Relations (Preserves Inverts)

variable {K C B H D E : SM.{u}}

lemma target (ten : MotInversionTensor.Expected.tensor.{u}) {E : SM.{u}}
    (pe : Presentable.{u+1,u} (base E)) (ce : Day.Compatible.{u,u+1} E) : Target E := by
  obtain ⟨m,hm,s⟩ := ce
  exact ⟨pe,m,s,(ten E m hm).1⟩

lemma fullAll (A : SSet.{v}) : fullPart A (fun _ => True) = ⊤ := by
  refine le_antisymm le_top ?_
  exact fun _ _ _ _ => trivial

lemma postTop {X Y : SSet.{v}} {p : X ⟶ Y} (h : Mot.WeakEquivalence p) :
    Mot.WeakEquivalence (p ≫ (Subcomplex.topIso Y).inv) := by
  obtain ⟨A,B,i,j,g,hi,hj,hg,h₀,hπ⟩ := h
  refine ⟨A,B,i,(Subcomplex.topIso Y).hom ≫ j,g,hi,?_,?_,h₀,hπ⟩
  · exact anodyneExtensions.comp_mem _ _ (anodyneExtensions.of_isIso _) hj
  · rw [Category.assoc,Iso.inv_hom_id_assoc,hg]

lemma dayAll {y : Vertex (strong B H)}
    (day : Day.Universal.{u,u+1} (F := B) (G := H) y)
    (pe : Presentable.{u+1,u} (base E)) (ce : Day.Compatible.{u,u+1} E) :
    Restricts y E (selected H E Preserves.{u+1,u}) (fullPart _ fun _ => True) := by
  rw [fullAll]
  obtain ⟨r,h,w,s,t,d⟩ := day E pe ce
  exact ⟨r ≫ (Subcomplex.topIso _).inv,h,postTop w,s,t,d⟩

/-- Restrict the inverse adjunction to those maps whose restriction to K
preserves finite colimits, retaining all the higher simplices. -/
lemma inverseRestriction [diagrams.{u}.Quasicategory]
    {i : Vertex (strong K B)} {f : base K ⟶ base B} {t : Vertex (base K)}
    (inc : Underlying i f)
    (fre : Restricts i E ⊤ (selected K E fun g => Inverse.Invertible E.val (g.app _ t))) :
    Restricts i E (selected B E fun g => FinitePreserving (f ≫ g))
      (selected K E fun g => FinitePreserving g ∧ Inverse.Invertible E.val (g.app _ t)) := by
  have := quasi K
  have := quasi E
  rw [← fullAll] at fre
  apply restrictionVia
  refine narrow (viaRestriction fre) (fun _ _ => trivial) ?_ ?_ ?_
  · rintro _ ⟨g,w,_,j⟩
    exact ⟨g,w,j⟩
  · rintro b c _ ⟨g,hg,j⟩ prod
    have d := ordinaryProduct prod inc (realizes b) hg
    constructor
    · rintro ⟨l,hl,pl⟩
      rw [underlying_unique hl (realizes b)] at pl
      exact ⟨_,hg,(finiteCongr d).mp pl,j⟩
    · rintro ⟨l,hl,pl,_⟩
      rw [underlying_unique hl hg] at pl
      exact ⟨_,realizes b,(finiteCongr d).mpr pl⟩
  · rintro b c ⟨e⟩ ⟨g,hg,j⟩ ⟨l,hl,pl,_⟩
    rw [underlying_unique hl (realizes b)] at pl
    refine ⟨_,hg,?_,j⟩
    rw [underlying_unique hg (realizes c)]
    exact (finiteCongr (edgeEquiv e)).mp pl

/-- A strong map from Day convolution inverts all imposed relations exactly
when its restriction to K preserves finite colimits. -/
lemma dayRestriction [diagrams.{u}.Quasicategory]
    (cmp : MotInversionTensor.Expected.comparison.{u})
    (f : base K ⟶ base B) {y : Vertex (strong B H)} {h : base B ⟶ base H}
    (yon : Underlying y h) (col : HasSmallColimits.{u+1,u} (base H))
    {m : base H ⊗ base H ⟶ base H} (hm : Day.Tensor H m)
    (day : Day.Universal.{u,u+1} (F := B) (G := H) y)
    (pe : Presentable.{u+1,u} (base E)) (ce : Day.Compatible.{u,u+1} E) :
    Restricts y E (selected H E fun g => Preserves.{u+1,u} g ∧ Inverts (relations f h m) g)
      (selected B E fun g => FinitePreserving (f ≫ g)) := by
  have := quasi K
  have := quasi H
  have := quasi E
  have r := dayAll day pe ce
  obtain ⟨n,hn,_⟩ := ce
  apply restrictionVia
  refine narrow (viaRestriction r) ?_ (fun _ _ => trivial) ?_ ?_
  · rintro _ ⟨g,w,p,_⟩
    exact ⟨g,w,p⟩
  · rintro b c ⟨g,hg,pg⟩ _ prod
    have d := preNat f (ordinaryProduct prod yon hg (realizes c))
    have k := strongCriterion f h m g n col pg (cmp H E b g hg m n hm hn)
    constructor
    · rintro ⟨l,hl,_,j⟩
      rw [underlying_unique hl hg] at j
      exact ⟨_,realizes c,(finiteCongr d).mp (k.mp j)⟩
    · rintro ⟨l,hl,pl⟩
      rw [underlying_unique hl (realizes c)] at pl
      exact ⟨_,hg,pg,k.mpr ((finiteCongr d).mpr pl)⟩
  · rintro b c ⟨e⟩ _ ⟨l,hl,pl⟩
    rw [underlying_unique hl (realizes b)] at pl
    exact ⟨_,realizes c,(finiteCongr (preNat f (edgeEquiv e))).mp pl⟩

/-- Compare the four restrictions on the full spaces of strong maps. -/
theorem universal [diagrams.{u}.Quasicategory]
    {x : Vertex (base C)} {j : Vertex (strong C D)} {F : base C ⟶ base D}
    (ten : MotInversionTensor.Expected.tensor.{u})
    (cmp : MotInversionTensor.Expected.comparison.{u})
    (pres : MotInversionTensor.Expected.preserves.{u})
    (p : Presentation C D x j)
    (compact : ∀ E : SM.{u}, Target E → StrongRestriction p.a E)
    (desc : ∀ E : SM.{u}, Presentable.{u+1,u} (base E) → Day.Compatible.{u,u+1} E →
      MotInversionDescent.Restriction (relations p.f p.h p.tensor) p.l E)
    (hj : Underlying j F) (pf : Preserves.{u+1,u} F)
    (inv : Inverse.Invertible D.val (F.app _ x)) : Inversion.Universal x j := by
  intro E pe ce
  have := quasi C
  have := quasi E
  have hy := dayRestriction cmp p.f p.yoneda p.presentable.2 p.day p.extension pe ce
  have hi := inverseRestriction p.inclusion (p.free E)
  have ha := compactRestriction p.underlying p.representsT (compact E (target ten pe ce))
  refine square p.a p.i p.y p.l j p.square E
    (fun a => ∃ g, Underlying a g ∧ Preserves.{u+1,u} g)
    (fun a => ∃ g, Underlying a g ∧ Preserves.{u+1,u} g ∧ Inverts (relations p.f p.h p.tensor) g)
    (fun a => ∃ g, Underlying a g ∧ FinitePreserving (p.f ≫ g))
    (fun a => ∃ g, Underlying a g ∧ FinitePreserving g ∧ Inverse.Invertible E.val (g.app _ p.t))
    (fun a => ∃ g, Underlying a g ∧ Preserves.{u+1,u} g ∧ Inverse.Invertible E.val (g.app _ x))
    (desc E pe ce) hy hi ha ?_
  rintro b c ⟨g,hg,pg⟩ prod
  have d := ordinaryProduct prod hj hg (realizes c)
  exact ⟨_,realizes c,(preservesCongr d).mp (MotRelations.preserves_comp F g pf pg),
    (inverseIff (E := E) (atPoint d x)).mp (pres D E b g hg _ inv)⟩

end GeoVolumeTwo.MotInversion.Selected
end

open CategoryTheory MonoidalCategory
open scoped Simplicial
noncomputable section
universe u

namespace GeoVolumeTwo.MotInversion
open Mot Mot.Extension Mot.Inversion Mot.CompactSmash

/-- The Day object realizes presheaves through an equivalence. Localize its
actual tensor and then use coherent descent. The new reflection may have a
different codomain, so we check finite colimits for its own localization map. -/
theorem Raised.Stage.reflect
    (ten : MotInversionTensor.Expected.tensor.{u})
    (closed : MotInversionTensor.Expected.closure.{u})
    (descend : MotInversionDescent.Expected.descent.{u})
    {A : Vertex Inverse.SM.{u}} {t₀ : Vertex (Inverse.Ob A.val)} (s : Raised.Stage A t₀) :
    Presentable.{u+1,u} (base s.H) ∧
    ∃ (D : SM.{u}) (l : Vertex (strong s.H D)) (L : base s.H ⟶ base D),
      Day.Compatible.{u,u+1} D ∧ Underlying l L ∧ Reflects (relations s.f s.h s.tensor) L ∧
      FinitePreserving (s.f ≫ s.h ≫ L) ∧
      ∀ E : SM.{u}, Presentable.{u+1,u} (base E) → Day.Compatible.{u,u+1} E →
        MotInversionDescent.Restriction (relations s.f s.h s.tensor) l E := by
  have := Raised.quasi s.B
  have := Raised.quasi s.H
  obtain ⟨p,free⟩ := InversionPresheaves.presheaves (base s.B) (base s.H) s.smallB
    s.colimits s.p s.represents s.ff s.dense s.q s.equiv s.h s.comparison
  obtain ⟨X,L,m,r,_,sep,w⟩ := localizeTensor s.f s.h s.tensor s.smallK s.smallB p free
    s.separate (ten s.H s.tensor s.day).2 (closed s.B s.H s.y s.h s.yoneda s.tensor s.day)
  obtain ⟨D,l,L',hD,u,v,e⟩ :=
    descend s.H p s.tensor s.day s.separate (relations s.f s.h s.tensor) X L r m sep w
  have := Raised.quasi D
  refine ⟨p,D,l,L',hD,u,v,?_,e⟩
  exact (comparisonCriterion (s.f ≫ s.h) L' s.colimits v.2.1).mp
    (fun a ha => v.2.2.1 a (Or.inl ha))

/-- The compact inclusion and the localization give two paths with the
same composite in the diagram category. Retain this comparison for the
restriction equivalence and for the presentation of the target. -/
theorem Raised.Stage.extendStrong [diagrams.{u}.Quasicategory]
    (ten : MotInversionTensor.Expected.tensor.{u})
    (closed : MotInversionTensor.Expected.closure.{u})
    (cmp : MotInversionTensor.Expected.comparison.{u})
    (keeps : MotInversionTensor.Expected.preserves.{u})
    (descend : MotInversionDescent.Expected.descent.{u})
    (liftStrong : InversionLift.Expected.lift.{u})
    {A : Vertex Inverse.SM.{u}} {t₀ : Vertex (Inverse.Ob A.val)} (s : Raised.Stage A t₀)
    {C : SM.{u}} {a : Vertex (strong s.K C)} {k : base s.K ⟶ base C}
    (ua : Underlying a k)
    (compact : ∃ b : base s.K ⟶ (compacts (base C)).toSSet, CategoricalEquivalence b ∧
      NaturallyEquivalent k (b ≫ (compacts (base C)).ι))
    (res : ∀ E, Target E → StrongRestriction a E) :
    ∃ (D : SM.{u}) (j : Vertex (strong C D)) (F : base C ⟶ base D),
      Presentable.{u+1,u} (base D) ∧ Day.Compatible.{u,u+1} D ∧
      Underlying j F ∧ Relations.Preserves.{u+1,u} F ∧
      Inverse.Invertible D.val (F.app _ (k.app _ s.t)) ∧
      Nonempty (Presentation C D (k.app _ s.t) j) ∧ Universal (k.app _ s.t) j := by
  obtain ⟨p,D,l,L,cd,ul,r,fin,rest⟩ := s.reflect ten closed descend
  obtain ⟨j,F,hj,pf,sq,inv⟩ := liftSquare liftStrong keeps ua s.inclusion s.yoneda ul
    (res D (Selected.target ten r.1 cd)) s.t s.inverted fin
  let q : Presentation C D (k.app _ s.t) j := {
    K := s.K
    B := s.B
    H := s.H
    smallK := s.smallK
    smallB := s.smallB
    a := a
    k := k
    underlying := ua
    compact := compact
    t := s.t
    representsT := ⟨Iso.refl _⟩
    i := s.i
    f := s.f
    inclusion := s.inclusion
    inverse := s.inverted
    free := s.free
    y := s.y
    h := s.h
    yoneda := s.yoneda
    presheaf := ⟨s.p,s.q,s.represents,s.equiv,s.comparison⟩
    presentable := p
    tensor := s.tensor
    day := s.day
    separate := s.separate
    extension := s.extension
    l := l
    L := L
    descends := ul
    reflection := r
    finite := fin
    square := sq }
  exact ⟨D,j,F,r.1,cd,hj,pf,inv,⟨q⟩,Selected.universal ten cmp keeps q res rest hj pf inv⟩

/-- Transfer the extension to all pointed objects through the chosen
equivalence of the smash model with the pointed motivic category. -/
lemma suspension {P : SSet.{u+1}} [P.Quasicategory] {C D : SM.{u}}
    {e : base C ⟶ P} (equiv : CategoricalEquivalence e)
    {x : Vertex (base C)} {T : Vertex P} (hx : Inverse.Same (e.app _ x) T)
    {F : base C ⟶ base D} (pf : Relations.Preserves.{u+1,u} F)
    (inv : Inverse.Invertible D.val (F.app _ x)) :
    ∃ σ : P ⟶ base D, NaturallyEquivalent (e ≫ σ) F ∧ Relations.Preserves.{u+1,u} σ ∧
      Inverse.Invertible D.val (σ.app _ T) := by
  obtain ⟨g,eg,ge⟩ := equiv
  have := Raised.quasi C
  have pg := InversionPresheaves.Transport.preserves (f := g) ⟨e,ge,eg⟩
  have h := postNat F eg
  rw [Category.assoc,Category.id_comp] at h
  have v := mapSame (g ≫ F) hx
  refine ⟨g ≫ F,h,MotRelations.preserves_comp g F pg pf,?_⟩
  have w := invertibleOfSame (E := D) (atPoint h x) inv
  exact invertibleOfSame (E := D) (y := (g ≫ F).app _ (e.app _ x)) ⟨v.some.symm⟩ w

/-- Formal tensor inversion, conditional on the small compact model, the
free inverse, Day convolution, the tensor comparisons and coherent descent
and extension. No choice of a particular compact object is required. -/
theorem inversion_conditional
    (conv : Day.Expected.convolution.{u,u})
    (ext : Extension.Expected.extension.{u})
    (inv : Inverse.Expected.inversion.{u,u+1})
    (model : InversionCompactModel.Expected.compactModel.{u})
    (descend : MotInversionDescent.Expected.descent.{u})
    (liftStrong : InversionLift.Expected.lift.{u})
    (closed : MotInversionTensor.Expected.closure.{u})
    (cmp : MotInversionTensor.Expected.comparison.{u})
    (keeps : MotInversionTensor.Expected.preserves.{u})
    (ten : MotInversionTensor.Expected.tensor.{u}) : Inversion.Expected.inversion.{u} := by
  intro k hk
  obtain ⟨M,p,hp,_,m⟩ := ext k
  obtain ⟨C,e,he⟩ := p.coherent
  refine ⟨M,p,hp,C,e,he,?_⟩
  intro T ht
  obtain ⟨A,t₀,ha⟩ := model k M p hp m C e he T ht
  obtain ⟨s⟩ := Raised.inverseDay inv conv A t₀
  obtain ⟨Z,z,a,_,r,_⟩ := s.raised
  obtain ⟨d,hd⟩ := s.liftT
  have b := ha Z z s.K s.B a r d
  dsimp only at b
  rw [hd] at b
  obtain ⟨i,f,f₀,u,v,w,same,res⟩ := b
  have : Categories.{u+1}.Quasicategory := MotCategoriesQuasi.quasi
  have : diagrams.{u}.Quasicategory := MotMappingCore.exponentials.2 _ _
  obtain ⟨D,j,F,pr,cd,hj,pf,hF,q,univ⟩ :=
    s.extendStrong ten closed cmp keeps descend liftStrong u ⟨f₀,v,w⟩ res
  have : (category p).Quasicategory := p.presentable.1.choose_spec.1
  obtain ⟨σ,triangle,ps,hσ⟩ := suspension (C := C) (D := D) (x := f.app _ s.t)
    (e := e) (F := F) he.1 same pf hF
  exact ⟨_,D,j,F,σ,same,pr,cd,hj,pf,triangle,ps,hσ,q,univ⟩

end GeoVolumeTwo.MotInversion
end

universe v8_closure_246d588348bba1c9_u0
theorem _root_.«GeoVolumeTwo».«MotInversion».«inversion» : _root_.«GeoVolumeTwo».«Mot».«Inversion».«Expected».«inversion».{v8_closure_246d588348bba1c9_u0} :=
  @_root_.«GeoVolumeTwo».«MotInversion».«inversion_conditional».{v8_closure_246d588348bba1c9_u0} (@_root_.«GeoVolumeTwo».«MotDay».«convolution».{v8_closure_246d588348bba1c9_u0, v8_closure_246d588348bba1c9_u0}) (@_root_.«GeoVolumeTwo».«MotExtension».«extension».{v8_closure_246d588348bba1c9_u0}) (@_root_.«GeoVolumeTwo».«MotInverse».«inversion».{v8_closure_246d588348bba1c9_u0, (v8_closure_246d588348bba1c9_u0 + 1)}) (@_root_.«GeoVolumeTwo».«MotInversionCompactModel».«compactModel».{v8_closure_246d588348bba1c9_u0}) (@_root_.«GeoVolumeTwo».«MotInversionDescent».«descent».{v8_closure_246d588348bba1c9_u0}) (@_root_.«GeoVolumeTwo».«MotInversionLift».«lift».{v8_closure_246d588348bba1c9_u0}) (@_root_.«GeoVolumeTwo».«MotInversionTensor».«closure».{v8_closure_246d588348bba1c9_u0}) (@_root_.«GeoVolumeTwo».«MotInversionTensor».«comparison».{v8_closure_246d588348bba1c9_u0}) (@_root_.«GeoVolumeTwo».«MotInversionTensor».«preserves».{v8_closure_246d588348bba1c9_u0}) (@_root_.«GeoVolumeTwo».«MotInversionTensor».«tensor».{v8_closure_246d588348bba1c9_u0})
